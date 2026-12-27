import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s24223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776894657298456) (lf 90117) (lf 90117)) (node (lf 7449600047) (lf 954863183272247350) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 138002668585030) (lf 14295802005) (lf 14295802005)) (lf 3449251)) (node (node (lf 80999653353768227677749252) (lf 109961632350236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1414164371814629402) (lf 8265123241897275113548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 8559955859918876213260) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (node (lf 112713432342661) (lf 1130485979237498892) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742821) (lf 107764488126532) (lf 7315742821) (lf 7315742821)) (lf 3506545)) (node (node (lf 2617548835) (lf 7822338316140471222316) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1130507971080994852) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 16643981323))) (node (node (node (lf 1335431) (lf 15704342552) (lf 1335431) (lf 1335431)) (node (lf 105564995961004) (lf 900822186766958650) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 1130534363252768862) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 139275) (lf 819740900799725596) (lf 139275) (lf 139275)) (node (lf 4362592303) (lf 1053958868151599188) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304034852) (lf 909804095509413900) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408201)) (node (node (lf 100065692762246) (lf 112163608428616) (lf 100065692762246) (lf 100065692762246)) (node (lf 57729796874311) (lf 1130534357749841932) (lf 57729796874311) (lf 57729796874311)) (node (lf 909415) (lf 1044942872669372484) (lf 909415) (lf 909415)) (lf 3391869)) (node (node (lf 94569074278532) (lf 1116987273641754668) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 134701315047462) (lf 6376005711) (lf 6376005711)) (lf 2023655) (lf 6711312395))) (node (node (node (lf 10000343173) (lf 1053942375476805656) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461703188) (lf 900825485301841984) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224362949183415074970) (lf 855785093397463048) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391773)) (node (node (lf 1140957193) (lf 1008892085149630492) (lf 1140957193) (lf 1140957193)) (node (lf 12953575613) (lf 1117021358502264932) (lf 12953575613) (lf 12953575613)) (node (lf 1108016365720846502) (lf 828759098526138390) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285)) (node (node (lf 119857237680274) (lf 14227898452) (lf 119857237680274) (lf 119857237680274)) (node (lf 15638012041) (lf 1130531059751780372) (lf 15638012041) (lf 15638012041)) (lf 7315726385) (lf 109960223064088)) (node (node (lf 8486322024707295297670) (lf 1117002666804314164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395977) (lf 1103496269726875696) (lf 53331750395977) (lf 53331750395977)) (lf 25502318700) (lf 981890277923356683))) (node (node (node (lf 1368199) (lf 954875276826345496) (lf 1368199) (lf 1368199)) (node (lf 135802505322663) (lf 9150503904843137646664) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 8560199052099731406856) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 1543675923) (lf 12482723892) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1130507969201946632) (lf 4765294659) (lf 4765294659)) (node (lf 16644907208) (lf 7674755346455666966554) (lf 16644907208) (lf 16644907208)) (lf 3375461)) (node (node (lf 14832345237) (lf 864785690750517292) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478226456770) (lf 1130494776270176282) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13651122103079349665842) (lf 1053928081825431563)) (node (node (lf 59926672416781) (lf 136347495727156) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 1130511271360757822) (lf 14698586323) (lf 14698586323)) (lf 7449862207) (lf 116554944118795)))) (node (node (node (node (lf 155659) (lf 1116978477548142616) (lf 155659) (lf 155659)) (node (lf 16040468655) (lf 981884781036519478) (lf 16040468655) (lf 16040468655)) (node (lf 2023575) (lf 138004682096710) (lf 2023575) (lf 2023575)) (lf 3178761)) (node (node (lf 95118293082253) (lf 10469802012) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325083) (lf 8634085144969901506636) (lf 12819325083) (lf 12819325083)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3375425)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (node (lf 954873085387358340) (lf 1130494775330652172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893005) (lf 1044942878038360132) (lf 893005) (lf 893005)) (lf 3506547)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 1130514568150859812) (lf 130305886871693) (lf 130305886871693)) (lf 958517) (lf 864785690750451723))) (node (node (node (lf 1597603) (lf 954857684640038936) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 8486421110491804434490) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 7674476113383164837896) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227927)) (node (node (lf 385055) (lf 7822284264148849655836) (lf 385055) (lf 385055)) (node (lf 106115691405495) (lf 1008926170010091610) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273252903) (lf 7453178241490100633620) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 1269787) (lf 13422592072) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 1103478675661520916) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994799) (lf 8560226106682844512324) (lf 131407411994799) (lf 131407411994799)) (lf 3506557)) (node (node (lf 1368103) (lf 100062269456436) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1103496269055787046) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583272) (lf 981884780365135883))) (node (node (node (lf 11074117765) (lf 102261292744728) (lf 11074117765) (lf 11074117765)) (node (lf 34638307581975) (lf 9150503900445091135552) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 936849886690279432) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 5435957257) (lf 11543150636) (lf 5435957257) (lf 5435957257)) (node (lf 12953575601) (lf 1103463281693196296) (lf 12953575601) (lf 12953575601)) (node (lf 8121032807) (lf 1044917583901933590) (lf 8121032807) (lf 8121032807)) (lf 3473755)) (node (node (lf 1286173) (lf 14630551642) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1130493676490096662) (lf 58829979623499) (lf 58829979623499)) (lf 1657385143260479536) (lf 123151744958475)) (node (node (lf 15772000419) (lf 1117004865827602484) (lf 15772000419) (lf 15772000419)) (node (lf 101553310987325458780586000) (lf 1130534360165761072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056381) (lf 918844280247222283))) (node (node (node (lf 9740205138888510980100) (lf 116554944118808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 981894676641169480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373646) (lf 5534689831825006821388) (lf 123160269373646) (lf 123160269373646)) (lf 3309873)) (node (node (lf 10403094675) (lf 14630469684) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 137997836664840) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545496281186) (lf 936849888569327652) (lf 1630363545496281186) (lf 1630363545496281186)) (lf 3506533)) (node (node (lf 6375596059) (lf 1116987273641361452) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173263995074) (lf 1130511268944838682) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2007219) (lf 12214919222)) (node (node (lf 1351139264859242508) (lf 8043618185729653817398) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728707) (lf 1130517868430622782) (lf 1728707) (lf 1728707)) (lf 17249018081) (lf 119853479051275)))) (node (node (node (node (lf 548883) (lf 12482723864) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 8634085132875273601078) (lf 12819226791) (lf 12819226791)) (node (lf 2040021) (lf 1103509465611436106) (lf 2040021) (lf 2040021)) (lf 3326217)) (node (node (lf 112710479093893) (lf 7822194192156302082076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685107357) (lf 9150621000632472748108) (lf 12685107357) (lf 12685107357)) (node (lf 15772442819) (lf 7453232280287582666764) (lf 15772442819) (lf 15772442819)) (lf 3522881)) (node (node (lf 116558232961156) (lf 109964048269376) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 127555697705030) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 1466531) (lf 9150539918246993887276) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132676) (lf 1103512761596231716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 991351) (lf 1116987273641295883))) (node (node (node (lf 1409359877) (lf 1116987273641295896) (lf 1409359877) (lf 1409359877)) (node (lf 3959873587) (lf 954865382295502906) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 8559955857719852957704) (lf 121510733373595) (lf 121510733373595)) (lf 3408153)) (node (node (lf 1187975) (lf 9150485866255372320796) (lf 1187975) (lf 1187975)) (node (lf 105565935550638) (lf 9150621008329054142554) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407277777063) (lf 101165002440724) (lf 131407277777063) (lf 131407277777063)) (lf 3457357)) (node (node (lf 50031738740763) (lf 116561923440716) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101532530700077006856) (lf 1103486372243030036) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407344681134) (lf 8560289163674697580624) (lf 131407344681134) (lf 131407344681134)) (lf 3408255)) (node (node (lf 10847144912193109417990) (lf 1116994970222805044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 1103512761730449446) (lf 14027448523) (lf 14027448523)) (lf 17249018089) (lf 918836583665713163))) (node (node (node (lf 13221798021) (lf 105559827677208) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957911) (lf 981890278594658368) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 882780298453483528) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (node (lf 12953559225) (lf 1103472077786349576) (lf 12953559225) (lf 12953559225)) (node (lf 66527500738633) (lf 7674638252865355120666) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 156132597514252) (lf 128657893703776) (lf 156132597514252) (lf 156132597514252)) (node (lf 120410416455883) (lf 1130507970141470742) (lf 120410416455883) (lf 120410416455883)) (lf 958563) (lf 85765396856843)) (node (node (lf 15772115107) (lf 1117009263874179124) (lf 15772115107) (lf 15772115107)) (node (lf 8265082710607389065360) (lf 16845832262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105533) (lf 1053952271081603083))) (node (node (node (lf 900799099506311300) (lf 1053962166686400536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886417590) (lf 1117002666804543560) (lf 12886417590) (lf 12886417590)) (node (lf 193520556818512) (lf 6493920523659648335884) (lf 193520556818512) (lf 193520556818512)) (lf 3473717)) (node (node (lf 12013723795) (lf 15704342580) (lf 12013723795) (lf 12013723795)) (node (lf 1017928978064244931) (lf 1130517864806744072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906726115) (lf 936849888703545382) (lf 15906726115) (lf 15906726115)) (lf 3457387)) (node (node (lf 12953297041) (lf 9150404810258172526636) (lf 12953297041) (lf 12953297041)) (node (lf 59928820162635) (lf 1130517866014703642) (lf 59928820162635) (lf 59928820162635)) (lf 2023603) (lf 13690830859)) (node (node (lf 15906218125) (lf 9150449851752004452406) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 134703328313412) (lf 1744981) (lf 1744981)) (lf 3162371) (lf 1117015860944044043)))) (node (node (node (node (lf 1204357) (lf 14227767320) (lf 1204357) (lf 1204357)) (node (lf 4362477613) (lf 9150639002936354357302) (lf 4362477613) (lf 4362477613)) (node (lf 16711950549) (lf 1103509466014089296) (lf 16711950549) (lf 16711950549)) (lf 3326221)) (node (node (lf 918820095555379332) (lf 981870486713958428) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564735) (lf 8634058127770183745620) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 909828289194442764) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 10256524826167014998022) (lf 123158187999296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1646665) (lf 1103496267310956556) (lf 1646665) (lf 1646665)) (node (lf 130307833036972) (lf 1044949475108126800) (lf 130307833036972) (lf 130307833036972)) (lf 3539321)) (node (node (lf 10773132750418740527108) (lf 1008900881242652716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898083468) (lf 138001058676774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974903) (lf 109955995041803))) (node (node (node (lf 2483134469) (lf 6711312408) (lf 2483134469) (lf 2483134469)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 1695879) (lf 9150539909450900865052) (lf 1695879) (lf 1695879)) (node (lf 21475369022) (lf 9150621011627589025888) (lf 21475369022) (lf 21475369022)) (node (lf 9076870068535266394278) (lf 936830091722801172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391829)) (node (node (lf 120407060603027) (lf 128656551526476) (lf 120407060603027) (lf 120407060603027)) (node (lf 13490495625) (lf 137998641971220) (lf 13490495625) (lf 13490495625)) (lf 7449976913) (lf 3539327)) (node (node (lf 819750800901554310) (lf 1053947873035026484) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 1103489672657010736) (lf 16040714443) (lf 16040714443)) (lf 9445854497302812360888) (lf 1053944574500093963))) (node (node (node (lf 319495) (lf 954873077803057176) (lf 319495) (lf 319495)) (node (lf 135802102669479) (lf 1053947873035321408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1450129) (lf 11543543852) (lf 1450129) (lf 1450129)) (node (lf 17248559289) (lf 1103478674856214536) (lf 17248559289) (lf 17248559289)) (node (lf 16644907238) (lf 936849887898239002) (lf 16644907238) (lf 16644907238)) (lf 3473761)) (node (node (lf 10537361549) (lf 16643981412) (lf 10537361549) (lf 10537361549)) (node (lf 120410416439491) (lf 1130517865746268182) (lf 120410416439491) (lf 120410416439491)) (lf 974899) (lf 918820090991050763)) (node (node (lf 128655344107682) (lf 123152013983796) (lf 128655344107682) (lf 128655344107682)) (node (lf 1008921229187940496) (lf 134705074077790) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1941725) (lf 112156897542155))) (node (node (node (lf 221195) (lf 128649974808600) (lf 221195) (lf 221195)) (node (lf 136352328261814) (lf 8043735291414593568844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 666609715362562060) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 1103512759717183496) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442827) (lf 8560226095687728234544) (lf 15772442827) (lf 15772442827)) (lf 3408241)) (node (node (lf 15033663632) (lf 8043645201829859950636) (lf 15033663632) (lf 15033663632)) (node (lf 12248998395249496195084) (lf 1130494776941264932) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1859795) (lf 1106020)) (node (node (lf 4228259887) (lf 8265060179407863906358) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685190164) (lf 1103512763743715396) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3252619) (lf 1117021358502264843))))) (node (node (node (node (node (lf 155653) (lf 981870486713761816) (lf 155653) (lf 155653)) (node (lf 1450159) (lf 8634031089679745056822) (lf 1450159) (lf 1450159)) (node (lf 9003002017000365523092) (lf 138003608223814) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023)) (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 172627486793754) (lf 981896875664425036) (lf 172627486793754) (lf 172627486793754)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 1130488178260787212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742797) (lf 909834889216999492) (lf 7315742797) (lf 7315742797)) (lf 3359091)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (lf 991349) (lf 94561490010123))) (node (node (node (lf 1597575) (lf 16643981336) (lf 1597575) (lf 1597575)) (node (lf 105564995960976) (lf 9150485882748046737466) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 1103512766159634536) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 253969) (lf 7822257242551085383708) (lf 253969) (lf 253969)) (node (lf 4362592287) (lf 1117009263874310228) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8191264172823892541452) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 1103464382010146836) (lf 44535120453641) (lf 44535120453641)) (node (lf 909359) (lf 7674755369545411149892) (lf 909359) (lf 909359)) (lf 3416479)) (node (node (lf 11074289796) (lf 9150620983040286703660) (lf 11074289796) (lf 11074289796)) (node (lf 7449747535) (lf 137999849930790) (lf 7449747535) (lf 7449747535)) (lf 16577781943) (lf 136347495333899))) (node (node (node (lf 11074084997) (lf 1116992771199516696) (lf 11074084997) (lf 11074084997)) (node (lf 11363716796102272647188) (lf 9150485886046581620800) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 882806691161735176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440925)) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389105) (lf 9150639029324633423974) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 855785094336987158) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 119859250954395) (lf 128657088397396) (lf 119859250954395) (lf 119859250954395)) (node (lf 1044949476249731208) (lf 1103512760522489876) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315529777) (lf 116553869885451)) (node (node (lf 12550791341) (lf 1008918473160097844) (lf 12550791341) (lf 12550791341)) (node (lf 5436448841) (lf 1130517867491098672) (lf 5436448841) (lf 5436448841)) (lf 2105595) (lf 1008911876090232843))) (node (node (node (lf 40133852274697) (lf 1008918473160097816) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 954873078876897352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321435) (lf 8191291192222633558024) (lf 15101321435) (lf 15101321435)) (lf 3506477)) (node (node (lf 1812111379) (lf 12885426228) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 8560226083593100328986) (lf 1925227) (lf 1925227)) (lf 3391845)) (node (node (lf 8117414155484147122316) (lf 954857684640104492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981897982156300482) (lf 1130500273828397082) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023669) (lf 11543085067)) (node (node (lf 59926403915789) (lf 1117019159478976564) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 138001460543550) (lf 14295916739) (lf 14295916739)) (lf 210014640652382) (lf 1053958868151468043)))) (node (node (node (node (lf 286731) (lf 11543085080) (lf 286731) (lf 286731)) (node (lf 1433767) (lf 8634058111277509328950) (lf 1433767) (lf 1433767)) (node (lf 135254830104726) (lf 1103496271471706186) (lf 135254830104726) (lf 135254830104726)) (lf 3211529)) (node (node (lf 112710479126669) (lf 128653330300956) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150620029082) (lf 9150593979034708475980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 7674539165976971395084) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 117108525670533) (lf 12483067962) (lf 117108525670533) (lf 117108525670533)) (node (lf 954875284410613892) (lf 1103478675124649996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 892973) (lf 111063023042630) (lf 892973) (lf 892973)) (lf 3252619)) (node (node (lf 1368227) (lf 8043735273822407524396) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 1103496268921569316) (lf 130306155323589) (lf 130306155323589)) (lf 2040053) (lf 918828887084204043))) (node (node (node (lf 873787397950718084) (lf 1008900880973791256) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3959857203) (lf 8633995063081749282874) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 828743704423596040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079)) (node (node (lf 647199) (lf 8043645193033766928412) (lf 647199) (lf 647199)) (node (lf 864796144299327662) (lf 1053962166686482522) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029808136231) (lf 828759098391920660) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 50029725442067) (lf 126457259802696) (lf 50029725442067) (lf 50029725442067)) (node (lf 57729259970569) (lf 1130500273425743892) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877774) (lf 8560289157077627813956) (lf 131407344877774) (lf 131407344877774)) (lf 3539325)) (node (node (lf 10846928735012479320070) (lf 1116992771199516724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 1130517866820010022) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583272) (lf 1008906378532012043))) (node (node (node (lf 13221601413) (lf 1116994970222805016) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 8043735284817523802176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 999900281473581064) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 141300197744817) (lf 1130484879457419272) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274569) (lf 8560226081394077073430) (lf 7047274569) (lf 7047274569)) (lf 3490139)) (node (node (lf 1279038238836817932) (lf 128657491050586) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99739700883462732043010058) (lf 1130494776001740822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657385143260282928) (lf 6711083019)) (node (node (lf 15772115117) (lf 981901273039798324) (lf 15772115117) (lf 15772115117)) (node (lf 114912858317001) (lf 134702926594110) (lf 114912858317001) (lf 114912858317001)) (lf 2105589) (lf 954873077803057163))) (node (node (node (lf 9740205143286557491204) (lf 1117009263874179096) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 9150566955237920948296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 12013707411) (lf 15033172020) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 1103492968507588616) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545496281162) (lf 1044936279626416164) (lf 1630363545496281162) (lf 1630363545496281162)) (lf 3359083)) (node (node (lf 4228112407) (lf 7084369473998944649260) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173398212802) (lf 137999044624410) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2056439) (lf 12214255627)) (node (node (lf 11879686309) (lf 837769592960401462) (lf 11879686309) (lf 11879686309)) (node (lf 1728659) (lf 1130525565012131902) (lf 1728659) (lf 1728659)) (lf 17249018049) (lf 1053962166686400523)))) (node (node (node (node (lf 548899) (lf 12885426200) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 1843401) (lf 1103512764146368586) (lf 1843401) (lf 1843401)) (lf 3178765)) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 9150639015030982262860) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 828759097855049740) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 116558702747780) (lf 112163071557696) (lf 116558702747780) (lf 116558702747780)) (node (lf 12027736542807803314182) (lf 134699570216972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726093) (lf 130854232637510) (lf 15906726093) (lf 15906726093)) (lf 3449251)) (node (node (lf 1859747) (lf 981879283478380588) (lf 1859747) (lf 1859747)) (node (lf 8117504253868195217548) (lf 1130534359360454692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147495) (lf 100059182432267))) (node (node (node (lf 2483101701) (lf 102258474123288) (lf 2483101701) (lf 2483101701)) (node (lf 12550856883) (lf 9150539925943575281722) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 828744803935240200) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 1433745) (lf 9150503880653881835548) (lf 1433745) (lf 1433745)) (node (lf 105015844192430) (lf 9150639022727563657306) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407143526567) (lf 936849887495585812) (lf 131407143526567) (lf 131407143526567)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 119860458373196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14027399365) (lf 1130507970007253012) (lf 14027399365) (lf 14027399365)) (node (lf 131407076245678) (lf 8781695128555888640080) (lf 131407076245678) (lf 131407076245678)) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 954868679756480564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1130534359494672422) (lf 14966989007) (lf 14966989007)) (lf 141303956185273) (lf 954865381221548043))) (node (node (node (lf 7231862348606289805445) (lf 1053947873035026456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091751) (lf 8634058116775067467840) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 7453367386077380771848) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1187977) (lf 116559775957036) (lf 1187977) (lf 1187977)) (node (lf 12953559217) (lf 1130493675550572552) (lf 12953559217) (lf 12953559217)) (node (lf 8121032777) (lf 882806692369694746) (lf 8121032777) (lf 8121032777)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 136354475212896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129206509478091) (lf 137998776188950) (lf 129206509478091) (lf 129206509478091)) (lf 958547) (lf 837755296490422283)) (node (node (lf 102266259734690) (lf 1008926169741606964) (lf 102266259734690) (lf 102266259734690)) (node (lf 941365585509941392) (lf 138002266783818) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007277) (lf 954875276826345483))) (node (node (node (lf 109960827576454) (lf 1117012562409111576) (lf 109960827576454) (lf 109960827576454)) (node (lf 136352328261814) (lf 8634112164368642523208) (lf 136352328261814) (lf 136352328261814)) (node (lf 23623114832) (lf 828743704692031500) (lf 23623114832) (lf 23623114832)) (lf 3522869)) (node (node (lf 14161207443) (lf 16643981364) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 1130525561388253192) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1071957877524906022) (lf 15906726091) (lf 15906726091)) (lf 3506539)) (node (node (lf 15101075613) (lf 8633913990591875072044) (lf 15101075613) (lf 15101075613)) (node (lf 44535388921869) (lf 1130525562596212762) (lf 44535388921869) (lf 44535388921869)) (lf 2056419) (lf 14228185172)) (node (node (lf 8707709976289488437388) (lf 8265042165009354391606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531287650685304900) (lf 1103496271069052996) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3187075) (lf 128649974808587)))) (node (node (node (node (lf 1335429) (lf 14630469656) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681342992) (lf 7822284280641524072506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711852233) (lf 1103512764549021776) (lf 16711852233) (lf 16711852233)) (lf 3162383)) (node (node (lf 918828891648401540) (lf 85768618278940) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35738356244535) (lf 9150566961834990714964) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280644) (lf 936849886958714892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 10256632912558071889926) (lf 12885721152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 44535120453701) (lf 1130517865075179532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 8634085127377715462188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 1130507971215212582) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 112155286732811))) (node (node (node (lf 4630618117) (lf 136347495333912) (lf 4630618117) (lf 4630618117)) (node (lf 12550824083) (lf 1053944574500438074) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 7674539163777948139528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 1695919) (lf 8265123215508996046876) (lf 1695919) (lf 1695919)) (node (lf 21475369008) (lf 9150639026026098540640) (lf 21475369008) (lf 21475369008)) (node (lf 1071984270166999206) (lf 1044916484390305812) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424597)) (node (node (lf 120409073885339) (lf 136353133035596) (lf 120409073885339) (lf 120409073885339)) (node (lf 128106595131529) (lf 1130514567077117972) (lf 128106595131529) (lf 128106595131529)) (lf 7449944145) (lf 1105931)) (node (node (lf 1035923583015338118) (lf 1116998268757737524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 134701986136112) (lf 16040845519) (lf 16040845519)) (lf 2056427) (lf 1116994970222805003))) (node (node (node (lf 581639) (lf 1008916274136809496) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 1116998268758032448) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 936823494653034504) (lf 6510338139) (lf 6510338139)) (lf 3375405)) (node (node (lf 1712273) (lf 128654404042796) (lf 1712273) (lf 1712273)) (node (lf 17248559281) (lf 1130500272620437512) (lf 17248559281) (lf 17248559281)) (node (lf 15638249672) (lf 7674701303260138422298) (lf 15638249672) (lf 15638249672)) (lf 3490145)) (node (node (lf 14832345243) (lf 128658296356966) (lf 14832345243) (lf 14832345243)) (node (lf 129206509461699) (lf 1130525562327777302) (lf 129206509461699) (lf 129206509461699)) (lf 811091) (lf 954848888546885643)) (node (node (lf 128655344124066) (lf 1053965465221333044) (lf 128655344124066) (lf 128655344124066)) (node (lf 1728595) (lf 134705745166440) (lf 1728595) (lf 1728595)) (lf 1810621) (lf 1053954470104891403))) (node (node (node (lf 614411) (lf 1117021358502264856) (lf 614411) (lf 614411)) (node (lf 16644571321) (lf 954875277900152908) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490641) (lf 7453151215494289850380) (lf 141302345490641) (lf 141302345490641)) (lf 3391803)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 1130534357481406472) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023324234498250) (lf 882809992917844030) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441009)) (node (node (lf 15033958556) (lf 8633941012189639344172) (lf 15033958556) (lf 15033958556)) (node (lf 12249124497688531386380) (lf 1103478676735262756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1859763) (lf 819211)) (node (node (lf 7449485359) (lf 918834386253217846) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 1130534361507938372) (lf 14295916693) (lf 14295916693)) (lf 3260675) (lf 10469212184))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637976) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 1728663) (lf 134705744511046) (lf 1728663) (lf 1728663)) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 119857237147676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 172627285393434) (lf 9150566957436944203852) (lf 172627285393434) (lf 172627285393434)) (node (lf 7181475939) (lf 6051225687487578062860) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 29139004465157) (lf 116560715481146) (lf 29139004465157) (lf 29139004465157)) (node (lf 954875284611965122) (lf 1103472078054785036) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7315742765) (lf 936856486981271620) (lf 7315742765) (lf 7315742765)) (lf 3391859)) (node (node (lf 1351843) (lf 918828888695078956) (lf 1351843) (lf 1351843)) (node (lf 130305886871749) (lf 134701180829732) (lf 130305886871749) (lf 130305886871749)) (lf 958565) (lf 819749693805658123))) (node (node (node (lf 1335443) (lf 94561490010136) (lf 1335443) (lf 1335443)) (node (lf 105564995944592) (lf 7822338323837052616762) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558297154224275530) (lf 1130534363923857512) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326223)) (node (node (lf 385035) (lf 837755299309240348) (lf 385035) (lf 385035)) (node (lf 4228341815) (lf 9150621005030519259220) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 8781559983183671934988) (lf 61029942616135) (lf 61029942616135)) (lf 3457353)) (node (node (lf 153933305790484) (lf 119860189937736) (lf 153933305790484) (lf 153933305790484)) (node (lf 57729259986953) (lf 1103472078591655956) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960551) (lf 8560199085085080240196) (lf 7449960551) (lf 7449960551)) (lf 3441021)) (node (node (lf 94569074278532) (lf 9150638997438796218412) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 1103492970520854566) (lf 5302214727) (lf 5302214727)) (lf 2023607) (lf 918834384642424843))) (node (node (node (lf 13221568645) (lf 864793387331960856) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461588500) (lf 918839883811356736) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305051) (lf 101164197134344) (lf 15101305051) (lf 15101305051)) (lf 3473693)) (node (node (lf 5435957261) (lf 1053928081826021404) (lf 5435957261) (lf 5435957261)) (node (lf 12953575609) (lf 1103458883646619656) (lf 12953575609) (lf 12953575609)) (node (lf 7047274597) (lf 101165136658454) (lf 7047274597) (lf 7047274597)) (lf 3391835)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (lf 7047094321) (lf 119852807421963)) (node (node (lf 15772016813) (lf 112156897542196) (lf 15772016813) (lf 15772016813)) (node (lf 6510223437) (lf 1130525564072607792) (lf 6510223437) (lf 6510223437)) (lf 2056429) (lf 105559827677195))) (node (node (node (lf 9739988966106397196292) (lf 112156897542168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321423) (lf 8560226073697495678984) (lf 15101321423) (lf 15101321423)) (lf 3522861)) (node (node (lf 1812127763) (lf 13422362676) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 1130511267736879112) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 8781587012478017601562) (lf 61030076801099) (lf 61030076801099)) (lf 3424613)) (node (node (lf 2080595991) (lf 981879282806980652) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576194228418) (lf 138001058578458) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2007267) (lf 1105972)) (node (node (lf 1351139265060642852) (lf 1117021358502264884) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (lf 210014640652350) (lf 1117009263874179083)))) (node (node (node (node (lf 548875) (lf 426008) (lf 548875) (lf 548875)) (node (lf 1564847) (lf 9150566945342316298294) (lf 1564847) (lf 1564847)) (node (lf 1843413) (lf 1130517869235929162) (lf 1843413) (lf 1843413)) (lf 3227913)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953559227) (lf 1053954470105088076) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 8191048000041778364428) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 85771907383428) (lf 128655343566906) (lf 85771907383428) (lf 85771907383428)) (node (lf 954875284611965060) (lf 1130500272888872972) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693645) (lf 114361557975110) (lf 7315693645) (lf 7315693645)) (lf 3375481)) (node (node (lf 12013854883) (lf 954857685714108460) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1130525563267301412) (lf 114912724033677) (lf 114912724033677)) (lf 2007253) (lf 1008900880973791243))) (node (node (node (lf 1089541) (lf 94564711235608) (lf 1089541) (lf 1089541)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 666607516339306504) (lf 122610379350171) (lf 122610379350171)) (lf 3293463)) (node (node (lf 647215) (lf 9150449837458353291292) (lf 647215) (lf 647215)) (node (lf 105565935583414) (lf 1117012562409193562) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407277777123) (lf 855785094202769428) (lf 131407277777123) (lf 131407277777123)) (lf 3391821)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729796874249) (lf 134702523645972) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877742) (lf 1044949469739221062) (lf 131407344877742) (lf 131407344877742)) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 954865381221548084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 1130525563401519142) (lf 7449731143) (lf 7449731143)) (lf 206716307161204) (lf 1053942375476805643))) (node (node (node (lf 11074183301) (lf 954868679756480536) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 954868680830386240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1044936277747367944) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (node (lf 17248559295) (lf 1130485978969063432) (lf 17248559295) (lf 17248559295)) (node (lf 8121032805) (lf 7453223280784909303834) (lf 8121032805) (lf 8121032805)) (lf 3539291)) (node (node (lf 1279038238836817932) (lf 136354072559706) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99740291179273090748661770) (lf 1130500273559961622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657384043480219696) (lf 10469212171)) (node (node (lf 12550791331) (lf 1008922871206674484) (lf 12550791331) (lf 12550791331)) (node (lf 123709085556937) (lf 134703329247300) (lf 123709085556937) (lf 123709085556937)) (lf 2105581) (lf 981894675969933323))) (node (node (node (lf 79174032212100) (lf 1008926169741606936) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653868811560468630) (lf 1008916274405441608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 6051198665889813790732) (lf 193520556818512) (lf 193520556818512)) (lf 3391797)) (node (node (lf 14161191059) (lf 819252) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 1130514566271811592) (lf 14161633475) (lf 14161633475)) (node (lf 1630362445917470794) (lf 8560226089090658467876) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3391851)) (node (node (lf 6375596055) (lf 819749696892747820) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 909811794976522266) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 12885426187)) (node (node (lf 11879686285) (lf 9150422830154240180278) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 1103509464806129726) (lf 14698569923) (lf 14698569923)) (lf 17248821441) (lf 123152013983755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 1053942375477182518) (lf 16040583343) (lf 16040583343)) (node (lf 2040033) (lf 1130534361910591562) (lf 2040033) (lf 2040033)) (lf 3195149)) (node (node (lf 112711552966797) (lf 837755296490618908) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559197) (lf 8265123246295321624660) (lf 12953559197) (lf 12953559197)) (node (lf 1053968771877191842) (lf 7674638245168773726220) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3162439)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (node (lf 12027736546106405347334) (lf 137998105100300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906726061) (lf 936859785516154954) (lf 15906726061) (lf 15906726061)) (lf 3473785)) (node (node (lf 1351717) (lf 8634058105779951190060) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1103478676869480486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147447) (lf 102258474123275))) (node (node (node (lf 4630585349) (lf 105557411659800) (lf 4630585349) (lf 4630585349)) (node (lf 12282388643) (lf 981886980059775034) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 828747002958528520) (lf 122610245066907) (lf 122610245066907)) (lf 3522841)) (node (node (lf 1695889) (lf 8043735265026314502172) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 1053965465221365856) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 8560145015501272629268) (lf 135805726941351) (lf 135805726941351)) (lf 3178833)) (node (node (lf 85232590957989897410068490) (lf 123158993305676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128107132035269) (lf 1103489670777962516) (lf 128107132035269) (lf 128107132035269)) (lf 1076488969238724782) (lf 3473791)) (node (node (lf 127005875298467) (lf 981890277923356724) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 134702523875376) (lf 16040730831) (lf 16040730831)) (lf 17249018041) (lf 981886979388424203))) (node (node (node (lf 73735) (lf 1116998268757737496) (lf 73735) (lf 73735)) (node (lf 105015777091735) (lf 9150566950839874437184) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 11879456905) (lf 119858310889516) (lf 11879456905) (lf 11879456905)) (node (lf 12953526449) (lf 1103473177297993736) (lf 12953526449) (lf 12953526449)) (node (lf 136904835915977) (lf 101165405093914) (lf 136904835915977) (lf 136904835915977)) (lf 3408225)) (node (node (lf 156132597465100) (lf 15435874404) (lf 156132597465100) (lf 156132597465100)) (node (lf 120410282221763) (lf 1130514567211335702) (lf 120410282221763) (lf 120410282221763)) (lf 974947) (lf 864776894657298443)) (node (node (lf 128654538801314) (lf 119853479051316) (lf 128654538801314) (lf 128654538801314)) (node (lf 1008921229322190992) (lf 134704134553680) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007261) (lf 981896874993221643))) (node (node (node (lf 109960827576452) (lf 123152013983768) (lf 109960827576452) (lf 109960827576452)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212113) (lf 7010429357724455305228) (lf 123710025212113) (lf 123710025212113)) (lf 3359031)) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 1103509461182251016) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040943843) (lf 1044926379994955814) (lf 16040943843) (lf 16040943843)) (lf 3539307)) (node (node (lf 15101075601) (lf 9150422824656682041388) (lf 15101075601) (lf 15101075601)) (node (lf 44535388872717) (lf 1130534358689366042) (lf 44535388872717) (lf 44535388872717)) (lf 2056403) (lf 14630469643)) (node (node (lf 1433647) (lf 900819987743703094) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 1130525565414785092) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195139) (lf 136348502524004)))) (node (node (node (node (lf 1597573) (lf 15033171992) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 8043645209526441345082) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950537) (lf 1130534362313244752) (lf 16711950537) (lf 16711950537)) (lf 3211535)) (node (node (lf 918828892453732493) (lf 1116978477548339228) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362592315) (lf 9150593983432754987092) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 1071957875780075532) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 128655746220096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729259987013) (lf 1130525561656688652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960551) (lf 1071984267011932264) (lf 7449960551) (lf 7449960551)) (lf 3219847)) (node (node (lf 94569074278532) (lf 9150593961442522431532) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (lf 2040055) (lf 116553870114827))) (node (node (node (lf 4630814725) (lf 981884780365135896) (lf 4630814725) (lf 4630814725)) (node (lf 837769598262853778) (lf 8634112156672061128762) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 8559982879317617229832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326235)) (node (node (lf 113261375783046) (lf 981870487385358364) (lf 113261375783046) (lf 113261375783046)) (node (lf 106115691421881) (lf 1053968763756265572) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108013067185963174) (lf 8560226080294565445652) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3473749)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638077641) (lf 1103503964429336596) (lf 15638077641) (lf 15638077641)) (lf 7449944113) (lf 1105944)) (node (node (lf 1035927981061849222) (lf 1008916274136809524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978771065200842) (lf 138000521019440) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056411) (lf 918839882200645643))) (node (node (node (lf 1122439) (lf 109957874253848) (lf 1122439) (lf 1122439)) (node (lf 100617327796375) (lf 9150639008433912496192) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338079) (lf 1044909887320539144) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 14027202705) (lf 136350985551916) (lf 14027202705) (lf 14027202705)) (node (lf 9445602264933595545776) (lf 134702523547656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093896) (lf 7674728324857902694426) (lf 136355080093896) (lf 136355080093896)) (lf 3514795)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 1103509462121775126) (lf 129207314800843) (lf 129207314800843)) (lf 811059) (lf 981870486713761803)) (node (node (lf 1417261) (lf 1117015860944044084) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (lf 9445858999802391134396) (lf 981901273039798283))) (node (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 8634031101774372962380) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 7674512144379207122956) (lf 15101321425) (lf 15101321425)) (lf 3440955)) (node (node (lf 29139004465171) (lf 12214632502) (lf 29139004465171) (lf 29139004465171)) (node (lf 55531042086981) (lf 1103463281961631756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 104465953243198) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 15033958544) (lf 9150449846254446313516) (lf 15033958544) (lf 15033958544)) (node (lf 12249124496039062568972) (lf 1130500274499485732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1728691) (lf 15435874315)) (node (node (lf 4228243495) (lf 9150503894947532996662) (lf 4228243495) (lf 4228243495)) (node (lf 14832804037) (lf 138002265882694) (lf 14832804037) (lf 14832804037)) (lf 3318163) (lf 774704900767711256))))) (node (node (node (node (node (lf 548869) (lf 85768618082328) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 1826967) (lf 134706147213382) (lf 1826967) (lf 1826967)) (lf 3383707)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819341499) (lf 1008918473428697164) (lf 12819341499) (lf 12819341499)) (node (lf 6778806339) (lf 7010456379322219577356) (lf 6778806339) (lf 6778806339)) (lf 3350935)) (node (node (lf 46732801187861) (lf 119859250413626) (lf 46732801187861) (lf 46732801187861)) (node (lf 918844288368394372) (lf 1130493675819008012) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893029) (lf 999906881764573252) (lf 893029) (lf 893029)) (lf 3424627)) (node (node (lf 12013838499) (lf 8633995055385167888428) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 137999715713060) (lf 112713566560397) (lf 112713566560397)) (lf 958549) (lf 837764092583575563))) (node (node (node (lf 1597587) (lf 864785690750451736) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 918836585276473402) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 5460866824533992112136) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 385031) (lf 9150422815860589019164) (lf 385031) (lf 385031)) (node (lf 96111964126363120197550110) (lf 9150639019429028773972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 8560226075896518934540) (lf 61029942616103) (lf 61029942616103)) (lf 3195211)) (node (node (lf 153933305774088) (lf 123158724870216) (lf 153933305774088) (lf 153933305774088)) (node (lf 57729796874309) (lf 1130494775867523092) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411994831) (lf 8191291225207982391364) (lf 131407411994831) (lf 131407411994831)) (lf 3473789)) (node (node (lf 11544076420) (lf 1008906378532012084) (lf 11544076420) (lf 11544076420)) (node (lf 6375989323) (lf 1130514568285077542) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 954863182198259723))) (node (node (node (lf 10000375941) (lf 954865381221548056) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 8633995066380284166208) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 909828288926007304) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 3288473609) (lf 8634112140179386712092) (lf 3288473609) (lf 3288473609)) (node (lf 141300197744825) (lf 1130480481410842632) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731273498697) (lf 936849887629803542) (lf 57731273498697) (lf 57731273498697)) (lf 3440987)) (node (node (lf 119859250946194) (lf 123159932829786) (lf 119859250946194) (lf 119859250946194)) (node (lf 50032947060803) (lf 1130488178931875862) (lf 50032947060803) (lf 50032947060803)) (lf 1657385143260479568) (lf 123154362794008)) (node (node (lf 12550774947) (lf 1053954470104891444) (lf 12550774947) (lf 12550774947)) (node (lf 6510223433) (lf 1103509463866605616) (lf 6510223433) (lf 6510223433)) (lf 2056413) (lf 1053947873035026443))) (node (node (node (lf 79791760533807327459983364) (lf 981901273039798296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653869361651925142) (lf 8265123239698251857992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 8560289124092278980616) (lf 14967070927) (lf 14967070927)) (lf 3178801)) (node (node (lf 10134659219) (lf 14227767348) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 134699301781512) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535475786) (lf 828759099465662500) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457381)) (node (node (lf 4228112411) (lf 94564711301164) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173398221003) (lf 1130507970409906202) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2007251) (lf 425995)) (node (node (lf 1351139265060642828) (lf 7379535399074901999670) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1794259) (lf 1103496270666399806) (lf 1794259) (lf 1794259)) (lf 210014640521278) (lf 1008926169741606923)))) (node (node (node (node (lf 286739) (lf 12214255640) (lf 286739) (lf 286739)) (node (lf 1958063) (lf 1008906378800791606) (lf 1958063) (lf 1958063)) (node (lf 1745097) (lf 1130525565817438282) (lf 1745097) (lf 1745097)) (lf 3293449)) (node (node (lf 95118293049477) (lf 774704901304713244) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107373) (lf 1117004865827799116) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (lf 3506497)) (node (node (lf 116558702747794) (lf 136351925076026) (lf 116558702747794) (lf 116558702747794)) (node (lf 12027628456416746422278) (lf 134702523580428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 122058139484230) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 15235080355) (lf 8634031084182186917932) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 1103509463061299236) (lf 130306155323533) (lf 130306155323533)) (lf 2023543) (lf 94564711235595))) (node (node (node (lf 872488965) (lf 1053936877918584856) (lf 872488965) (lf 872488965)) (node (lf 3557187603) (lf 8043735281518988918842) (lf 3557187603) (lf 3557187603)) (node (lf 121510733439131) (lf 7674512142180183867400) (lf 121510733439131) (lf 121510733439131)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 900805694092541980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105565935583406) (lf 8634112174264247173210) (lf 105565935583406) (lf 105565935583406)) (node (lf 128108608643239) (lf 882806691967041556) (lf 128108608643239) (lf 128108608643239)) (lf 3440973)) (node (node (lf 50029859659795) (lf 136352864600136) (lf 50029859659795) (lf 50029859659795)) (node (lf 12101532530700077023300) (lf 138001058529300) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1076488969238724782) (lf 8560226109981379395658) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 981886979388424244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 1103509463195516966) (lf 7449862223) (lf 7449862223)) (lf 16712130793) (lf 864793387331960843))) (node (node (node (lf 13221666949) (lf 981890277923356696) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 9150539929242110165056) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 1071957875511640072) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 1187981) (lf 105564659515436) (lf 1187981) (lf 1187981)) (node (lf 106115557171377) (lf 1130488177992351752) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258185) (lf 7453232287984164061210) (lf 7047258185) (lf 7047258185)) (lf 3293535)) (node (node (lf 156132597514260) (lf 15033204832) (lf 156132597514260) (lf 156132597514260)) (node (lf 99740291233317385788735498) (lf 138001058545686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974965) (lf 774704900767711243)) (node (node (lf 15772115119) (lf 116554944118836) (lf 15772115119) (lf 15772115119)) (node (lf 1008921229322191048) (lf 16443179078) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2105565) (lf 109957874253835))) (node (node (node (lf 900799099506311300) (lf 119853479051288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136902151184567) (lf 9150593976835685220424) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623114846) (lf 6124985642184786214924) (lf 23623114846) (lf 23623114846)) (lf 3424565)) (node (node (lf 10403111059) (lf 15435874356) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 1103496267042521096) (lf 15235375299) (lf 15235375299)) (node (lf 16040960235) (lf 101166210400294) (lf 16040960235) (lf 16040960235)) (lf 3441003)) (node (node (lf 6375858207) (lf 8633895976193365557292) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 1130514567479771162) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 13422878792)) (node (node (lf 11611185293) (lf 8043645207327418089526) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 1130534361105285182) (lf 14698569875) (lf 14698569875)) (lf 141303889002688) (lf 1053965465221333003)))) (node (node (node (node (lf 1106053) (lf 13690830872) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 1116992771199893558) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 1130525566220091472) (lf 2040009) (lf 2040009)) (lf 3244301)) (node (node (lf 774704907479523460) (lf 864776894657495068) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992669) (lf 981901273710936148) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 855785093665898508) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 84022336846697872777953286) (lf 119859653066816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736546106338197510) (lf 1130514566540247052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 999913478834339920) (lf 15906480301) (lf 15906480301)) (lf 3506553)) (node (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 1130500274633703462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974951) (lf 105557411659787))) (node (node (node (lf 1409392645) (lf 119852807651352) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 8486484160886587736122) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 7231817306008113594376) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 1433735) (lf 954848889621086236) (lf 1433735) (lf 1433735)) (node (lf 175926223028272) (lf 1117015860944076896) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365787996386) (lf 7674728321559367811092) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3375445)) (node (node (lf 102814874558611) (lf 13691027532) (lf 102814874558611) (lf 102814874558611)) (node (lf 15638012101) (lf 134700107087892) (lf 15638012101) (lf 15638012101)) (lf 7449976937) (lf 3506559)) (node (node (lf 127005875364007) (lf 105559827677236) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1130507971886301232) (lf 14966972619) (lf 14966972619)) (lf 16712016057) (lf 102261292744715))) (node (node (node (lf 188423) (lf 918844280247222296) (lf 188423) (lf 188423)) (node (lf 101717107859607) (lf 8634085138372831739968) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 8191237149027105013768) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (node (lf 141300197695665) (lf 1130494775062216712) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093896) (lf 909828290133966874) (lf 136355080093896) (lf 136355080093896)) (lf 3440993)) (node (node (lf 10537361557) (lf 15704342628) (lf 10537361557) (lf 10537361557)) (node (lf 129207314784459) (lf 1103496267982045206) (lf 129207314784459) (lf 129207314784459)) (lf 974931) (lf 900805692213133323)) (node (node (lf 128655344124076) (lf 1117012562409111604) (lf 128655344124076) (lf 128655344124076)) (node (lf 1008921229322158224) (lf 138002669437008) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007229) (lf 1008918473160097803))) (node (node (node (lf 106507) (lf 1053965465221333016) (lf 106507) (lf 106507)) (node (lf 16644513974) (lf 9150639012831959007304) (lf 16644513974) (lf 16644513974)) (node (lf 15101321425) (lf 7231790286609372577804) (lf 15101321425) (lf 15101321425)) (lf 3424567)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 1130531058946473992) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 12886179984) (lf 7822284272944942678060) (lf 12886179984) (lf 12886179984)) (node (lf 12249124497688531386436) (lf 1103473179177041956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056371) (lf 15033171979)) (node (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 1103509465208782916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227907) (lf 136347495727115)))) (node (node (node (node (lf 1204359) (lf 819224) (lf 1204359) (lf 1204359)) (node (lf 106114751766673) (lf 9150449853951027707962) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475966664) (lf 1103509466953613406) (lf 136354475966664) (lf 136354475966664)) (lf 3244303)) (node (node (lf 918828892453707908) (lf 8043600157037493141532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592311) (lf 1035944469373681748) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076771388835266596) (lf 7453340366678639755276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663)) (node (node (lf 12282159251) (lf 136352327729216) (lf 12282159251) (lf 12282159251)) (node (lf 40136939708425) (lf 1103509461450686476) (lf 40136939708425) (lf 40136939708425)) (node (lf 909419) (lf 936856480001867844) (lf 909419) (lf 909419)) (lf 3375485)) (node (node (lf 11544076450) (lf 1053936877919043628) (lf 11544076450) (lf 11544076450)) (node (lf 5436465223) (lf 1130511269750145062) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 119852807651339))) (node (node (node (lf 9463472261) (lf 100062269456408) (lf 9463472261) (lf 9463472261)) (node (lf 1387172460461703204) (lf 8043681241621995257920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029609626) (lf 828759097586614280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375389)) (node (node (lf 1187857) (lf 9150566931048665137180) (lf 1187857) (lf 1187857)) (node (lf 106115691421873) (lf 1117019159478976612) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365787996326) (lf 7453178242589612261398) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490133)) (node (node (lf 102265051635858) (lf 123159530176596) (lf 102265051635858) (lf 102265051635858)) (node (lf 14027399305) (lf 1103509461987557396) (lf 14027399305) (lf 14027399305)) (lf 7449747505) (lf 105557411430411)) (node (node (lf 1035927981531652230) (lf 109957874253876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1130514568956166192) (lf 1712209) (lf 1712209)) (lf 2056379) (lf 954868679756480523))) (node (node (node (lf 1237127) (lf 1117002666804314136) (lf 1237127) (lf 1237127)) (node (lf 105015642742935) (lf 918844281857867848) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 7674755336560062316552) (lf 6376087631) (lf 6376087631)) (lf 3440941)) (node (node (lf 1204243) (lf 12214255668) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 138001058430984) (lf 1597507) (lf 1597507)) (node (lf 136355080093896) (lf 8560172040397571784730) (lf 136355080093896) (lf 136355080093896)) (lf 3539297)) (node (node (lf 10537312397) (lf 136355146301546) (lf 10537312397) (lf 10537312397)) (node (lf 129207314768067) (lf 1130534358420930582) (lf 129207314768067) (lf 129207314768067)) (lf 679987) (lf 1008892084880637963)) (node (node (lf 26941055082509) (lf 128649974808628) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 138004682702958) (lf 1745107) (lf 1745107)) (lf 7986733119) (lf 1008922871206674443))) (node (node (node (lf 42334217805837) (lf 10469408796) (lf 42334217805837) (lf 42334217805837)) (node (lf 172627486793778) (lf 9150539935839179931724) (lf 172627486793778) (lf 172627486793778)) (node (lf 1843409) (lf 8191020978444014092300) (lf 1843409) (lf 1843409)) (lf 3473723)) (node (node (lf 29139004497941) (lf 128655075131446) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289283) (lf 1130484879725854732) (lf 117111747289283) (lf 117111747289283)) (node (lf 893035) (lf 936853188446388286) (lf 893035) (lf 893035)) (lf 3482023)) (node (node (lf 1335331) (lf 900814490185564204) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531337228) (lf 134702523777060) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 9224480056518695862450) (lf 16644104312)) (node (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 134704133701702) (lf 14832803989) (lf 14832803989)) (lf 3350935) (lf 837755296490422296))))))
set_option maxRecDepth 524288 in
private def p24223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7415c8e650d15050e2d6814316ce0b145b241438b5a16f42dd894b0b7e050c0b9895108b611bc22d86d50db61c8c36e86c50e6e36cc21345ad8cf204542dd85bf121a15dc2b58299054a23fc133826f12be16b447847118e261c422d6c5bb0b7e243411585910b0616b438787230cf60a12311c623015d19e62dd867911e1236e5b38dd516a119e62dd85bf121a16f44a58589045619e45a7824111b637546e8882116ce03fc14e888b123a05cc4a8845b080e2dca46dc5bb0b7e243411585890cf22d3c120823f032a17242e28b471c022c044108103128639d416a8b4d03e6077c46d4e75882209ea33ccb4f0b7616fc486822b0cd61cbc33c8281053a247473388ff0ce61a4c38c858904de257c2c885ac969f2d3c739cdd516c91ae639186b89ccb1c8c33d8e649ce3162411582409ccb16ec2df8e651219383e6ae8e0e9cdf2dd42f08b729cdb08ac11f4e6b8b7616fc0ec80251b1905162de85bf028939a62de85bf005e00c45888b33028b03a40ae81449ccf08c415282809ccb0a0411588f09cc716ec10a8e61876a14c272fc58304560a0433c872f0e1a16aa6afcd5f159d39761dd85309cb70ed405e4e59877611a272bc5bf04aa0aca72ac2151ca716ec2984dd980be37624adc51f12b5380e10685bf0b76075c0ed81dd02fe380a728c70b0ca5393e09181169c9b031c0618ac68c1b1c2c3064e3f80b238fa725c0570231384e02b8e129c93032c0574e478e5e19e2722c0db08fe05f2721c0c70186382c7128ac69c8301040374e3f8062019271ec5bf0aee15ac6f38269056538ee5d384ab17f938e638e86149a9b2d842558b6a8e0715842e08d4d0e0538de30385e69c2b38543294e358c361c6c3094a3d8b7e16ec28f8a3c8be700bc2fe8069035a182400985f30d2a0c42712c3b11c4938361d483ad17f917fe34f80af0bfe18922fec64f0cae17cc2fe86090d3a3832719c61f015d17e6057861b0c3e17cc2fc86090d32383670680689c6302bc188861f1c5f1c2c34c4e2d8cae1b4434e4e2b80b2016c5d14e2982fe076a713c4ab1c4538962de85bb1bbd388e17283169c4300940ed4e1f80b216fc2dd81ab02fe387610681da9bef37dc6e94e1b80ca000c08b4e19876202f270bc70b0c513856385861e9c2702bc30f85f90c520472708c53f15e119a62fe866896b314fc5ac4e0f8a7e2dc2706c0070621382e06580c715e1381e1088e069c131c6c31346f78422018412981b88c771bdc31d4e078b7e16ec0c581da9c0b091c15a8d7e97bf08346f38bde9c0707dc02c85bf015e373430f82b50bf20ab43298247035537866f0864e9c0305646f44dff809237f60c181a29aff086c6bf81aa9bf71c6c3274df98e3a18da6fbc5c90b8a16fc2dd81f3041a37c26fac1f31be306140ed447b86da16f41c3838318122fec60e805b073e0b8418d8df118420edc234846b08f537ce38d86949be30e7c02d81691bdf02bc30f85f90d320c3a6f6c5bf040e37ae16482ae9bd316fc2de81429b9315dc2b5805f00c209a46e44de78b7e0b141574de5819a01b2073c0e7024118ae31586f70ca9378e08b80650c4e378638d86089ba716fc2dd8dd29bbf0e0c1b34ddd8bfa195a6edc7310e461bb26ecc2550241375e32b80af0bfa188a6eac5bf0b7a373a6e9c20d03ad069e6ae8c20833f067c00d81a69ba316fc12a82c5055911e623c84689b9f03bc0a34dcd843602bc333871b0c35372e1d58c089b9316fc05b82b29b8f02cc15946fd88020442301c6030df937162c885e51b87350c2d4472d8bca181e39686070e3f1c7c2e04dc181a601b26c6c5bf0b7a051a0c7c3c709a636320c6c18d031e15fa302c3f50d7e16b430287169b7f022c1cc4dbd825a053a6ddc70d0c0e1cb42c885e69b731c3c336c7230cd936de1578db5816605f2337c5c108e219bc3904db38aae179a6d8c6db0c0a36be34782b89b5b061c0154dab8c0e1cb46d4c5990bcd19d6344872f0ce9369e2368da58d7219be39186d48c0319bc15c86010d19368e12081898b8206243374da18b0616b2383c7070ac1367e32186bb8e261aea319c6050c65068602681a09b3b1b2c36e86809b371adc361c72f0d8536662df828b047207526cbc6431b2b1c4c3374d93804a009c24a4d91841607526c7c51308920d5c1c84d8d8b52362e23683d98e221c4c36b43cf879e02d41ec4d89851606146c3c20d03a93616073810c9b0713142668a909b03043401281a29aff193c38d86669afb0a4c2ee4d7b816a05e2037c05d01a601ba6bcc69b1aef1bdc3154d75817200aa6b9c5c10dca06263898724830f061c0c4857e9ae30eec05e4d6f889e0e526b6c45b08e135ae0698d6980ba01b26b3c0d300ba0ce4037497d92fa0a3c50f4d6588fa358e1d983d68677017419d80709ac30b54111447b861e0f2434a871b0d6911d623d84750bb9357e576842315e535661738d589abb11f46adc3b308d135661c08d5787620d8a6aac5c1056e1c84391868a9aa7115c14b85dc9aa3115c2ee4d4f8b821b0c6a6c72f0e3d352e0c581d29a93160c2d5849d0e1e1b8e39186e29a8f170433086ff0e4d35162f28d438e1a3506397872c9a7f03dc0a04d3d8b0616542d643e587c60f940154d3b84620a6c13f4d398316082c0e043778a120dda69bc2190a1607922d4c5830b5134d61e183c71515) (q (ReplayFast.packedGroup 6 0xd1c07180bb08d20c3c19186fd88ee2eaa071c61d0e3a17d430d871b0c1201e402a85bb0b7e076c00d802502fe06145bc8033002a01a4071831f164e1bf45cf434785ca0154057861f0e161a64750412b80f2015405785bb0b7e080c7468e2703ae076c0ee817f02560d1c5fe4b0781b202f21a3c61d0e3a17d430d871b0c2601e402a8b87162a00cc1a3412b80f20154057861d0e3a17d430d871b0c262c1c019847b174e2c24172812a88f7015423d4b078c3a1c742fa861b0e36184c03c805517122c1c172802f025704ac0404e91825e3a442de8c151d9e0e747644ecf9cfe0a6474d816700f20154057861f0e161a646048ec58b7a0b9476283231d93357460e4ec580aa0c3a70dc61f0e16194c73f8bb305323a6c02a85bb0b7e386c101818103b606ac0108025048e09240908b5e9d2316ec1dd8e911d83084c2984e9197ea3a4c7488ebd9d7a2ff41ce8eb318013af61d2839f1d663032749c1f903fa2e5a748c3bb02ce01e402a85bb015e187c38586990ca63a4c7488ead80aa16ec2df8ba3041e076c0bf81ac9d270eec02a85bb181e0b9418b8e91894614d61078534981f3acc7564bf587762c762dd8e908c9f03941248e1288f712ac6eb412f825e11ec6108b1d18060eb403c8e7f175a07fc2558c0f0c9e2fac0b38bf4981f11ec58e80c71d9e080c5e24bf597ea17e46014bf58b7a300c18f832317ea356460b4b1d88f6303c06380c1178a2c74713c2031d25303e097847b1842303c7138beb0c9f01542dd85bf1cfe08346e98bad03b60acc15781dd03fe05fc12382b50356193c38d866704363af2713ce7f08f62eb40978c2100aa389c60144e589ca1c0a713c3a900f2059c10080af0c3e1c2c34c8e269d4312ac18b43479d9a02041a3812b82560052712cded17d12f865f182af05862f425ccc5bf17362e6415748c78b7a16ec1d880dd1d820daa23dce7f025e11ec5f78ea11b9605a403c85bd0b76231c05d81f5041a080c1b58be317362edc17384ab018e3b145f048c7825e11ec5f78ea10b7e3b3c4638e9b03f607fc1578b9717330b0c5cc48c78b7a16ec2df81db00520da41b6836b0762075c0ee856b0ae613046e5816900f20154057861b0e36184c7668ec9012a16ec28f8521147a04b44634bef97be2fba23dcea108f602ec0fa82031da6031c0648b0d1c4a2f0a769c12f0b7616f4750836b05ce372c0b4807900aa02bc30d871b0c121784768c05518122fec01a831f00d111ee7508ecf1cfe11ea767c5bb0b7e02fc06380c10192076c01080bd07622f0c7498b1a88f704bc14c8e9b1d42372c0b4807900aa02bc30d871b0c26178423d4ecd805e0212764cb1b16122c541918ec3895617e223dc0790b7a16ec2df81d703b60774014818506d22e4c1b6847b006602145904ea19d4204bc2118c15041a17845f24ea1825e108c60a8dcb02d201e475080c701822efc7498b169d7f14fc5df4ea180aa16ec2df8e7f03b62e9c0bf81ff1c76375a097ceb7041e3b0c0974bd3818e0e94750412f841e04ba2f8c39d00aa0b942f84b8d80aa17c61918310825f2f4c6078c1718060b941918ec917d616fc60b80c900f201542dd8e7f03b62eb40bf8185171a00cc03486090e3617c400a812f1d7d3b265e98c0306460e74064807902ce3b22765c4a30a593b2602a85bb0b7e39fc0ed8bad030a07f47558b8c961b031c0608b0c9d8f031c1d584a91d41183630680ae9d8b0c7c2fc4bd3841e16ec2988ec5084615ac2ba83b917a6102a762c5bb1cc23b1275cc5bb0b7e076c01085c90b8a16ec2df81d703b602f40c28eb89d8b108c0b480791d6e30341d08ead17f93b0e1da8e529d83008c05e4ebf982e0e7403c8e031d7b37b45e24bd397ca08545e94e57819e02f25e9ce5717a53aee75b8bfc9d7303440f94eb78b7e16ec10781db005216f41dc836a9d6b083c05e4ead80aa16ec2df8c0d1cfe083c0648eac9d670ed4758c5bb1d5f083c2984ead83b60c8c5d3818503fa2e24755c0af0066183630f860d00d13aa623f83d69d4f2c847128c1c8c4b18940574ea58bc2303a751cc090bc2300a750c3250bf301542fc4e9f8bfe0c52706ce0d18120e9460a4e9d8c3602ba74dce9b03fe08045cd4e9b976607f45f74dd79bae06b250ec5b704e91c1639187050ac127a614f89e893df16f42df89ef054a287274cc0550066019270dce8d1725378e2b5857508150516017803116120514593462d80aa18b436886570356003c0028de28c5b0154307862d1c35372e1d78dca9c2b38540d849e98b7a16fc14e89e89be316fc10382b296fb16ec2df8df116f93a360c28e8c9d2f06140d14e958d0e1a7a749c5bb0b7e07b40eb4e91841214c26c2c15f1b0938d671a80ae833b01240f7818503393a3e6e882ba9d1b16ec2df81eb03b11bde0c186f69d17183430b4e898b7e3a1e10382ae968f160c5a34e858b9217142dd85bf1d0707cc740c20303b539fe2dd85bf1b6519ee391867a9cfb01340d14dfd809a37f273dc2d504cd39e616a82649cef036411146198d0e1862732cded16c535ae0218d6a9ba31c443464db38316082c0ed4b65840a06e22d5c5ab16a3170438787230e412d3e02e80411b81039e02f80e68c0b160c1ee860487b30f642374b478b2216aa362c0250032068a33cc7310b5b1c8c36241438b7e16ec4868143123a) (ReplayFast.packedGroup 6 0x3a8a35ac39b16390f261e481310d6a059c03c8055163a3a6c057861f0e161a6455786fd1d9d2abe2de8e9108d11ad609585bd0ae615ac2dd83b307762fec76e8b9f17550f261e48b1d162a059c03c805507922c7474d86b5015d28de06e8a3c8d6b04ac2de85730ad616ec2608ea31c361a7e2558aae87930f2474d8ea30ae615ac2608b1502ce01e402a80af0c3e1c2c32980bb025616f42dd85bf0d3e12ac51b82a51c5206ca34fc16700f2015470d80ae879302ec0b3813100f201541dc83b5181a2eac60082e503fa02bc30f870b0d320c5c2dd8eca82631ad434f8b9b026204ac1e48b1d17de2f8c5fec5bd0ae615ac2dd8b9f89561304557c51f155d0f26095807907760edc5f18bef17ca12ac17283c90be12c2638e86a68d3f1a7c35ac39b073e0e8c58e8c088d3f04c434f8b1d1d361ad251ec20301791ad658e807902ce0154057861f0e161a6416f8ed317450b7e02a832305bd1a7e0b3813100f201541dd83b71d3602bc30f870b0d321a7c5d18b9f174d1a7e03c816700aa02bc30e871d0d4e186c38d8613076e02ec09585bb0b7e1a7c1918a3d17f91a7e03c816700aa02bc30e871d0d4e186c38d860907760edc0958b0917fa1ad434f834a961301e40b38055015e3b0c70d413182622f8c5848131163a3a8a5f0c055015e186c38d860900d200146eb4b8981b205e2584c13117c604c402a812b16123a8a58acbad0bc22eca584c167073602ec03c85bb0b7e0ee45fe8ba303fa02bc30d861d0e361c7430986a7147b1ad41a580071c4e075c58a81dd01091ad61b98e2716291a7e02a800700d104c603c8055073e0c8c0988b1d1d361ad45f581690d3d1ad60988b1d1d360c8c1cf807900aa059c34fc0af0c3e1c2c34c82de8c6f389c58442df861e0c5416f82e51b9238ec60a413186460e7c03c805502622fac5cd81690c6e2fbc74d84ab1d3d18de05d839f025601e42dd83b917ca0b941e486199d9617c21e4c6970e3a1a9c1a583730267389c5884131873e0efc03c805502ce04c474d83bd015e187c38586990c3a1c7431b861b0e361ad40b380b506460e7c095807900aa16f42dd830f05be00441b4813306da05241e4846b02f104c61dc816701760c8c1cf807900aa16ec2df812f015e07f460782e51c4e075c1878b0903ba1a7c1b986191d9904be02a861f0e161a64187816700f20b94607412b825e2e2409580c701922e1c6f68ed8825704ac09885bd1d4204ba1b0ce5517dd04ae0988b8902562fbc1b08ded17c10d860988b8917c504ae5c4812b026239545f14131825e2e241b081311c0e2e1a4adc007061d04c61b0895b02562e24097807900aa16f47128bef075a1bf451486990e16187c05781311aba15ac2b984c1175612ac51e4b878b7a2e1a712c36102562e2409785bd1ca608545c3cd5d17d10d864ad812b17120d847608ee317dd0d86191839f12b616f4097812b08d211ac5c4807900aa3ac45f78a29170e04c40578ebf06c12e1e2b5857309822e1a4adc12b12b6036476d495b971204bc4ad85bd1aba389237ec3ad0b7a11a402a86fd05be0b946e48e3b1d920c526e4c5bd0b760daa5cccdc901791bf61d685bd08d2015418b84ab0df9256e5c4812b163a2fbc4ad84ab1bda2e6a4adc055025604bc2de846908d62e2458e8bef06462e641b083ad0ad615cc260807912b628f21b0c3ad0b7a16ec30d861f0e361c2c35a869907920c3c18a836d05be0d8471d4b9986462e240958b1d17de0eb42b58573098201e402a82e5061e1a64385861f1dbe256e09880af03ea07fc5cc412b971204bc1dd8bef02563b744ad8be18a7e2ef24adc0bb0b7e2e245f0812b971204bc1dd8bef076615cc2b585bb02562fa47038bab098212ac4ad4ee39c0e3b8629f8bb69dbf148451e4ebf8c3e1c2c34c8b9f864601545cf4ea7815e187c385869906462e7e172830e825739fc09783bb02562e245f783b7073615cc2b584c1145604c45c3ca3d095614fc5cb4a2b94522e1c75f4a2983f607fc5cb412b9cfe2e2409783bb17de0edc1d985730ad613040958ea71452389c5c48ded162128a62e385c500fa0dcc1ca85bb0b7e28ac2928a2882570e6c03c8131025a3b7c5cf8e27171204bc1dd8bef076e0e6c0958b089dbf2e2409783bb17de0edc1cd8ba7025707fc0954b9f805e0b941b980830c2e1c2c34c8b9e9dbb0ecc6004b89825e16f45c484789db7018410280bc9db316f46ae8bc2963716f46ae8b1a9daf389c5904b899712032406080c7025e0ecc76acbc31637389c58d4ed38c9e101c5a94ecf8b7a3a82760c5bb1d81193e0b380790c9d3b26191847718193a9e71d8a3c8ddb1bb439187310bc53a4623b8c1c97f70ecc1dd8c1c973f01547674b8982ce04bc03c85bd0b7616fc5c483b706ce0dac1b6802905ce2e7c75b81db03b2080c0ee8bfb1d9230225fdc3ad073e2fec7538ed1006a3a2c0424b9f8b7a0edc2dd836b05ce0b7c014829900aa16fc73f8eb703b63a6c10180af0c36187c38d870b0c121a647688ec900aa0c3c18b831f09562e7a5c4c12f0b7a3a445c483a3075235746064b899cfe2e22767c323061d2e26748820102ce04bc0958b89025e3b265de85bd0a7e3a866ae8c009713080403c816700aa02bc30f870b0ca61a645c38ba71c7606b40098316970f01e402a80af0c3e1c2c34c85bd05ca))) (q (ReplayFast.packedGroup 6 0x50e03d8055015e187c38586530c361c6c30981dd01c6050c6e6851d13d2375c0d88349000a06041248085169207bc580447980aa2d345958a29172d0d1e73f812b05be3a6c1a385bd0b7e051c012862d08f20b7c0958e9b13de0d1a316c5bb0b7e02ec0ed43479c1a038c2de8b7516c62dbc5b083471c1e04ca1a3c07b01c62d8c06383468bff2d4c2ff8b388c332e9c5aa8b3b0bff0924091862c8be7038c2de8479026511ee7008b0c85bf3ac409583bb13de038c1dd8133076a18641cd805516c62dbc5b88b6b03f201ec753412b8256080c34a412b85be16f423c856b025615d42ff86b485bf39fc07185f305be02ec2de85bb0b7e11ec31b42df8176038c2de85bb0b7e0ecc16f8b7088f715ac2f980bb01c615d423d88c712b511ee071813302563a6c05d85bd0b7616fc16f839b0176038c2dd85bf16ea2d845b7807b1c4e076c581817f018211ea2f9c5f30176199a557c05516be2d145148bb29457038c5b545f3817604ac2de85bb0b7e0b7c2f94a298492393a4f7cdd51bc517ce73f80e316ea080419180c907362d8425585f28dfb0edc35a45f381c6015471385f316051ad60718e6e8257038c2de85bf04121a7c30c812b16ce2fa40a3801f160e038c46d8b670b7a16fc0a380e91666048c734805507360ee45f28be305ca1ad2095c5bb041214c434f80e30ad615d41dd86fd0256256e2ff8b708dfb082433345ff9baa102a095ce7f077208242ff82090b7a16ec2df82df01c60eec099839b0d3e186410485bb16c207f409546b58646300403346a79be6182234fc3b516391a5607185bd0b7616fc16f8b668ccf038c2de85bb0b7e18de16f8b6a8bff038c2de85bb0b7e2dbc16fce21028d04ce0b5816f16b637545b9412b9d96015403d85ff0be1038e09580e3017e031c064813305be2f0c4ad8215076a379c5cc42df9bda04ce07180c701920b7c0998ed90d2904ce07180c1026639fc07180c10c6e032458d82df1dae04ac16f85730ad6130458a8ea285bf199c1da8b1d01c6031c06482de8d3337e434b466781c6186606480c1018e3b52097c9e913dd038e07185bd0c32372c09781a7075a357460141a78b7a069a097c0e31b9604bc60e8c17075a3b3a30cc0e307930e6c75842df9786083c75c40e38256038c16f8bdf0b7a16ec28f894a85bf0b7c09780e3042a398c2df82b3048e0abc15a80550b7639fc6e981db175607740bf81f71afd038e73f80e317c6038c5d180e3025e2de403c805514523a6c16f812b026214846044131815e186c38d86670b7616fc1e48dd7048e05fc4f481d903ba086a071c56b145215cc260812b0b7a16ec07186b51735038e095812f14522df45bc807900aa3a6c057861f0e161a640988bb301c61bf42f08bac81c702ec1d880e305ca2e9a098c12b026204bc5148b7d16f23a6c30c8eb9016615ac2b984c1025616f42dd869f025604bc5be807900aa02bc30e871d0d4e186c38d860905be16f45578ed1184235647638c15184a0b9419a8a2a8c3304bc5148b791d360b7c2dd85bf0176076c30c81d696fb15ac2b984c10b7a16ec5d5869f18392de60b38b87173d28a67598a2894570d2c1b683d294530b7c09785bb0b7e2eac5f481fd041e076c0eb81670c3305fc0ee8a2885bf04c409582df0c32256e5de8e07172e2ff45e4461985be0a6409781311786146c1da836085bf04c45de8131176e059c03c805505be2f2410080af0c3e1c2c34c812f1cfe2f245e1869507661bf216fc131025e3acc5e1412f825e0e8c1cf839d1d763022097c61905be04bc4ad4a2980f20154057861f0e16194c0958dcd0356091c4f4495b8a7e302230cc131025e2ef216fc12f0b7e0b7c10a82b30c32094c5e8461982622ef472a807907762e8c60181691c050b7e73f812f1d6201e402a85bb01760eec5cf8ba317c607f4057861f0e16194c7658eac825f04c409585bd0ae615ac2dd8619025e381c5ef84c10a7e1a7c5cb412f9cfe04c430c812f00f2015474d82df015e059c7708bee85bf187c385869905bd1a565db8bc90bc22f1230cc12f1d610ef6057861b0c3e1c6c38586090d32256c034412f9cfe0c8c098812f0c320ef40b38bef0a7e2edc02a8b97170212ac2fe43bd826204bc1de86199d3628a45ef43bd8b8a172409885bb017616fc1df812f03ae076c0c281f3005201e402a80af0c36187c38d870b0c121a6430c8695077a28ac7628c148d2b16f42dd8369070e14fc7684619972e2df45e4818108f504be05d813100aa16fc1dd812f015205a45cf8bad178a0abc15982b5048e02ec2dd85bf03b6075c0bf81dd1afd04be2df80bb025e0ee4191813100f201542dd81db030a2fec5df81f7174e2de401980690c121c6c34a8618977f02ec0988055177e2df4172803300d23006304871b0d2a0c3a5fdc5bb017616fc15782b503ae077402a80af0c3e1c2c3298dcd170302ec2df82b3048e387c5cb412f877202ec191813100f201542dd85bf03b606140978b9b176e2e040fb8eaa825f0c8c098807900aa3a4c09780ae826339fc0984b9f82ce05a45f54b158b7a16ec34f43c99c2a02ba098cded079204ac0988b1d17c62fbc5fe8b9a826304c41e48be9173604ac2de85730ad616ec1da8be309821ad634f8bee879304c41e4839b0d6a2c7476785bd073611a41d68e908d6b1ad46e58c21075a) (q (ReplayFast.packedGroup 6 0x47602b811c8237015c08d411780ae045a1a5c07b06950dde1e283768487162412142418b120902122c58904890fe62c383f887ef161c1fb43f58b0e0fd211fc589047d0d3e03d834e87e7161c1f944a18b0a128224dc585093512762c2849c8d671c4c38346a38e261a8a33bc7130ced1ac638986e48c5b1c8c31646ad8e461ab232ec7230cb9190639186408bef1c2c2fb464d8e161932349c71b1d391a4634986908d071a4c34146738d2619ca332c6930cc9192634986488c6b1a4c31a46a98dba1b6a352c6dd0d951a7e36e86be8d2b1b7435946478dba191a343c6ff0de1199e37f86b08cc31bfc35246578dfe1b9a329c72f0dd517d638e85f48c971c7432545c18e56170231bc7290b8118b639085c08c531c9c2e045fb8e4a17022b0c7090ac100562fd80148bef17dc00a45f58bea0052313c06116c918862c48e6c8c3f036c6b241b980c206e20e0c061038106f603081bc837701840dd41bf80c206fa145c5bf051510f62de843c887f16f421f44418b7a110221dc5bd087501ce02e80728807163420144fb8b7613ea038c05d00e116e62c585b8888716f4221461d808a359a30dc0611a7118660418afa8c2b020c578461381062ba22ffc08315c917ce0418ada8b93020c56b457581062b4a23dc083159511e60418ace88d7020c57b4461830e069222fc49100550f262f785dc86c305f420a8278868f1bfc330412180be04820ecc45f1c25050e23483e7088104ce6f68036815f1a1c354406d80ee030c0ef8039010100de0a1806d010616f42df8147003e00646e08aed15c201ec6f48157029238046ea80830b7a2b6c5668e4d158e2b2c0fc805702d600dc0ec80810c2a1c7430e8133015e2bc41d38d5d15e507660ee8e6a82ff009c185414380da16f42df8147004a16ec2df8e808263020c56f412f80c2095c090406d9cfe01b2095c06100863702051c08305aa2b7a036c0a3010601b456740a38146020c0368ae0815301740218070814702a409885bd025e3574051808300da2bea051c361028601740518d6b01a601742e485c50b7616fc095414381063842097c131025e3a9460a412f828604c40548083025e1784579806d81a601742dd85bf1ad60f24036412f9d26059c0418afb1766308406980591b96108c0978d6b048e2e4c0c0817d035611ac32b86d10d9e11820a1c0a902620d1c0bf8119028505fe2e485c50b7616fc0bf80b70166050c6b5812b83e604ac0ec41438106050a1a3c361056a3a4c0b3807901062bec610805d1ad6372c1a380a316410d1e5c980c303be0d1a1b0c0830b7616fc56d80d31ad60d841e4c01b007e3a140ec4361810635a456d4347976601646e6417f8b9217142dd85bf1bea075a098c5c50b9202a42dd820f0b7e075c0ed818503e6033c010801b1d26059c03c83c9017a0ed41dd8e2b02fe379410785bb01062b5c6af8e0b1d9604c20bfc0831bca2b6a0a2c621015d04ce1ce8e48823300fc02e8de4815302a40418119159d02a6054808315c2046606a85bf0b76080c09981da815301e40b380a91c1a38ac2df85bb0406076c01081d703ba389c746814505be05fc08c42df81ba069e1d980bc828b02a42df85bb0406076c0a2817f81aa04ca0a2c08315f6050e2f08af2815316fc2dd820303b6020c58e80b5015204cc56740a9963a02d42df85bb0406076c04180a902662b82054c07901521a7c2dd82030b7e075c0ee81db1c4e3a347158b1d1d7a02d40998119810604645764133804204ae00d806c8233020c56b8af115a62b1c0fe803906e60314071ce35010902a60548b6717ea04ca054cbf5173d01d60228074814700fc6f240839cfe020c2de85bb0b7e028c0a380251c39028e08c812b014602a404180e300aa16ec2df8b6116c6374c10681db03ba0abc159817f1c0904ae04181431c0e04aa0a1c145010504ae09585bd0b7616fc0d38147004e0dac05d8142834f04ac08c808301c615cc2b58b6116d62d8c75b8bdf09820eb4255877d1c0505160a28ded08f504ae73f80830aee15ac09581451baa11ec7448df1058609a20a2c0c70106038c732412b8256020c10681439baa38f4041412b8232020c14c80e316c62dbc5b0812b07360ea41b0412b81c62dbc03d8e030105046604180e30aee15ac2df8207055e0acc1618e7304d1020e07185bd0b7616fc0a18b67028e009c0418be506d602ec34a40838286020c73f8b9a810701ec071814311b62d9c2de85bf028e03a459981231bd20524095847b1cd238fc305871d0c2a04640b68beb170e3804588837301050466095814301c6236c5b385bd0b7e051c0748b33024611ec71f86090e36189c06f80550231050e73f814301c6051409983b70be505160958e930b7a038c2df8145177a2dac5d180c71baa051c07485fe828b04ac0a185bb0b7a15ac2df8575028a37540a3802706d60edc20541459d263adc071805516ea2d8c5b08d4d075a031c37e8dc905ce2da418f8be10bfa002c0d641439cfe0d1c16f812b01c616f45158dd5028605ac0998b4d16be35745ac414382560b7c1a38e9b145616f42df814701d211ec6ea861905be3a6c0958347145637542bb856b04da050c1d383a9073a069c60e41439cd601ec2de85bf028e03a406f847b1baa0154057861b0c3e1c6c38586090c522abc23c8143028a2d2c593812300c9) (ReplayFast.packedGroup 6 0x7c00b87730222040c65c832519793b4e3b7805d0046005c62d8c65063a31542088308996b040c618476984de1da439e85b7003e005c0918249082204441628cb4816f02dc05882229da3112c2ee4ecf9c5639c2766c013062d02e605c80b107ad0d061a080729d9713dc27c84b69d9307dc37245fd8bfa06b2763c1db03aa3b161198ec3851e0a2a760c1811d7f07fc0d648b7807e22da75ec0b502f910d621a81469d7706340dc4d518522354275cc42302691b9e0b286e69d670fa4177857e9d63006c0864ead809e10041854eab82d6047245bc0cd00e1226e34386c89073194c33548079072226c4038103116d226e07f810710d120e641c889b0202273a753c5bf051a1772752c3df1d4716942bf4ea1899a2d1a6bec5ed1af92ff617d8bfd07ee156c2af849f1cbe09025fec6bd0d82195c3398bfc9d3f15741214e3b890a126a2abc5570ab238ea39bc4ff08b61cdc2ad85570dda139a39bc45b09fe1cdc74d4e9d86ae0e5a5f5cd950d622fac1204e9b88b6109274cc51d0912139a0bfc01902fd3a4e14f82b88c43162431046fb8d621bea748c59b1d1b17ac2dc4e898bf63a166ca823e9d0336242374e738d3e0fca737c11102c5158634f85609ccb39947384e6d88ae0e52735c70f0cda39c2734c2411ccb19cc38c8da09cc7127472fc6570ce1395611480ff0481394e11482409c9f03ec0b14c0198021702310c1890c413936242849c9c93040c1208e3f9c5638f61ee83f49c770fd471ac2411c5719cc3604e2987c21102713c6290c06151a712c6290cae126a711c68709d12cee1d28b3a9c432df4274454b8c52180c2a54e1f8a1218da70dc22b1b45385622d84269c230f9c22047338d661cca707c3dd17672ecc2fd4e0d97ea0fca705c20b1c0f062c0dd4e05928224c417c892283c71624336862d03c60912701c1911bf3064c2bf4df1830606ea6f6c3a905ca12ac18b4de78b2e17926f2c485093d378e2a48dd78c061c526eac0db019e31f26e9c39f06462ccc18a4dcb809a04426e0ce8b0101362635486369b03083405e4d7f81ea051a6bcc051034535c6028802a9acf12342d1857e9acb02d405985309abf0a2410682aa8e6f1a9439b86c90d0e147c27382258aaa178a110c225016608826accd950d19353647984cd11d934e66a085e29943120c24e4c9588de1aa439b4c258bd61772610c5910c09044e074813e821f044c00c810e983b147c2f24c178c821b5260ac5070e3d303e34384ea981b08341584c0981a20f52601c3c708e53006324815297fb090c2ae849e861b16243144305860a00741864bfb845219cc11f4bf58d3e18da5f7c45b08dd2da62808b6897d7157424d4be98a0e160c31644eb89fe13aa5f2c3e108050a0e14e828297c714245b24be18276058a5efc5a508152f4e2d28266849b08a414f824c97a318a434384ec96030d5c5804bc98cfa365473844eb8a3e13aa5e2c44906ae10ea5dfc44b177d2f0e32986aa977f04ec21e442988b610a25dec07900f62d641ee8bb78d8e2ece35d83f4975b16446d04bab841a0aba5d3c3c50a120dea5cdcb9b04812e8e0858402973715646d04b99877e11b25cbc13b17270f9c21e4b8d851e17725c3cdd10571079e10c81e69703041c0a94b7d8d0e18a25bcc6a508552dce32485c0850b1c7c1158e4705092dc6115828496cb01ec03b8b6496d301ec5ad4b6796a236825b2c3c506f52d8e03c807702a12d7e3888da096b712142764b5987ba10aa5aac20d05120aca5a9c6670c892d3602c869d1c5e3774719800b03592d2e2248440969338e434b4b45819203040638c9496770b941928b3986222cce3538068834f036c0d34b2b80ae0e9c6bc811c964f00d4063832b00d12c8624584fa963b32942558ca0963700fc04c4b1581de0482588c46707ce10ea586c0ef027d2c0e28b839686770354022833a822f05ac124811696030f9c2228463087503160748157027d00ee062803b06ea021257dc5b50bb92bde19f807295e700cc034445f8926117a578c4950afd2bb622a85dc95d33a541874ae58592081c56f42d385b60b4c2ee4ae183023a646f081aa95bf037411142cf859e177256dc05106152b5e00c8d6895a7017c05e4acf88a61772566c2e1061d2b2e1dd872e842b08546b84ac7891612f2557c401061128ae11f866d0d160ada514c187034500567258d77002927be2db84e0858f0b1c13d49e9858e17724adce470e3d236e0148306918f001c187472f842a14ca135c16501ca09aa395c27d05551ca6200830c8e4f010c6b4472585c20c42391c5070c591c8628985dc8e3b35cc24f471b81a20e3404d41a5804a0692389c5c10e171a4415c470985d60ba42bf4707842a0ac237fc6070bc51bf6354846c8de3036c1e846eb8caa35dc08e426b9c2e0472131c2630ae209aa373c0e5023907660b781d881c701dc07146e580b2375a36ec5951cbd1b6e03d8bd28bfb016c2fe464f83fa193a1d3c3a71c451b460268d808d9f16fc6c446cb873e2e3235fc0771d991ad60418d5e80d30154034406580aa0192035c05500d5019e02a8066893f161424f41ab80b206aa042c077010904d603c81348627016c189431180b60c42040c07701010d3603d834c861f016c187431780b60c5a18ac05b062906be02c81ae836701640d941ad80b206b20d8c0590361)))) (q (q (ReplayFast.packedGroup 6 0x3dd61dc80bc9ee70a3411982a905153dc67b8850f0a1a261a7b8c99f0a222a327b7c5050a0626127b6cd4703d13dae0838f3a9ed30a7c3894f3b8aae3cea79ac29f1e693d9e17784949ecb0a6415b4f6387de04f421e4ea59d4a0fda7b0c58916cd2fd65fa83f89ebf16fc1198d668e171c2c39c4f5d890a14047adcd7309393d662d0857e971b16fc5c64f5785aa35a40984f5587620f5a457c12d115d12fe25f8da08a73178c29c846c97470dac1d8839896bf114c1818ba28cfb19f42c88b5e9ea70a4c6124f518b0616144f04b43853e2d0a7a7c025004e076c05d836a96e304a45b84eb98a0e3ae27a6c027003a04427a5c10304813d162c88f449e93162c2f485dc9e8f15e425b4e8f9d1e36827a2c1030c092d6e2808b5a9e87166414f85e49e830bbc1b54e1b8b4213025e8c5891c35226e1dc820f1e811f7e3ef85510aa613b444d842a8fbf1c7c5e886c30fbd3d060ed802906d53cfe1338f3d81de050279dcda11d6b1c3c33686b91d693ce62af83f49e6f036c1eb4f358c02394a799cd9504893cc617680270b1616fc2ce840b1d6608cc0904f2f8242102a25fc4bf0e1d3cb61ee8e9a9e570fac2bf4d9b87ba2d646cd83f29e5303bc2054f2787d6047c5ef4f25823e3c8e1f580f89e4335045b54f1f803a068a78dc21f03e530962c58c248a8711cc2a182ba9dab01441cc4d3d9daa34f26dcc229020e36e469e4f0789d6147c34387350bc92d0e5c38d3c967b36541204b31967a2cc42f08b429bcf14846f34eb9899a2d42402c103020e20125bec4eb09fe2df26a4c5911a91088e10182229c570fe471582449d6f1614750c5011d413ad61fa8ea58abe0902750c48517a130062c3810718013a762c88b6696a32d445a34e8d81a601ca6e9c0c91ba52cae0b68b2a9bcb14046f24a73877e29ca042c03901092e5e1928e8c8e6f147c39b4b7582d23ae25b7c4491d391f662c68ea4840f081c58343a780b60e9a1cec44b0fb10b8e1ce82e28ee7115c3b94b6b853e36a25b0c44b172d1afe06086be8cb701e403d8b6f16d639fc5b08eb716ea15cc2b5865a9a9712bc7834b658416352a3f6c36706ca0f8417384028fcb12ac01147df8ab610aa3ecc13b087d1f3e03c8b708f970eec75a465b895613043be44199b2e090204ec0cf01390df6324815086f71d9c3ec858909fa01ec03b87cf0c523c6c2c484fd0c521f2c32d840d0fb20f0c27e807b00ee199c1be841906f616242fd87110fbd0dee17e837a8fbf1f8475087e48f9f1f6427e874b96ca199c18646af832e07a21bdc07b00ee104c3e783c305ee0dec35786bb07f2040c3a5465b8fb2176427e807b00ee1fbc28a878d0fda065c0f4865f0cb6198c6ca86c30d2a0df417982fd0fbe3c7c20180fb04893c7e03c807b07b60f8421587e68f9701ec3e584ea9e3b060c0dc47cb89fa16245be4419883a10643e782fd0f953c6e333837a8fb33c6c2c484fd0fb2144c3f98b7d00f613aa78dcf1b0ec6145c3b84f1b89fa01dc0cb81e90cca16242e04f198466099278bc18303793c562bd84bc9e27031c0114361858a0d822fec2e1062514be1dc820f09ee14ba011c0230bf9379617e8de49e2313fc284850715193c3e285898e9637133c58d44cb899e132c2698abe94e70c8c779492b8a42147c53946cf925e132449541eb83d61b3a786c9291637134c4ac492185fa0bec4904065805e019221ac0f7086903360668b1a9b870f8421e4dc18afe1c241b7c48f00550d2e2c88dc30bc50b8e171836f069536460c58d9080cb03046e080649e1703dc21c81468683034c1a04f0981de3762296c5a1096d14ae29580bb0a593c1e2b685650ae615e40c68f05840a06ea04bc04b012d3c0e286849a9d7f12ac75f464d8c2e19340cd4f0188a6100a04cc15901313bfe1ee83f29a87178c6a18da09d9306047644d899b1211ca77ec43702813bee2b3856308153be61238d5e9def05b47254eeb88aa3baa77ac21905753bce7798329065634b2779cd1f065a3482778c32b17e13bbe28385c09ddb114c775c3df08053a361908e8c9baf375c2a342d78b42102a042c1df01090b3e16b82ce9dd306040d54ee78ce60912772c57d0ae2102a771c5a91b7336e41204e5f8a1e065c12284a19cbe12826ddcdbb168d3b8609d823305153b563878ed38cda394a746c31d18a939ae2428501093912fe3368244897712fc2b684ba9a030c7c6824cf58b22178a59cc35709f51dce28b809507311dbe162817c8ecb39ac5a34747999231123a0c6011ce1005e00b80b9816205f2011c013000a2ce200bc0170172105c3a38740802f10443b28cf5082e008c00b83090b6e1dbc02e87730ef20bec6214cf581721d942db8023002e105c184876f19930c8c1948d00996b18246f9830e8ecb105c3b247698b3e09bc74647658bd602e402e801f002e1dbc515876906460c843b28411022232d43b947698ed2017400f80170eca10440888773020630b23b4c06100be0cb467a8769199128ae2ce85b88e8f0f1c3a3473d845228aa380ce5f047d1bf637e870081731cf420b80b88dd71bac0d940b98822007c00b80b91da63b540888cb29dab017c02e8c490246331a769c5b71da63b543b74edf8b2e3b7a69ccd390da53b7e23686d31a8214842f14edd856e3b6e34887389db319b41204ed79b2a1b5a76ac7650e7a) (q (ReplayFast.packedGroup 6 0x23aa237c50120250e2628084cf05f61ba211dc291004a3f4204dc2430b160a442df813b089616745b083e71bf211642338143044e08cc11d8345201217ac753809b0712058c07d8b5b0dde1a1c6ca873504823fa44d3424384863e0c237866f13be285443c8229108210445558e49154121067c18a1513be08a42c585eb12ee1674148813b08962d841f38df91d4e119c220823b01360e240b180fb1b4519be23782431f0617ac2c5897b0cde104447685890c5a1cc4420845b07e23fa45004841941221bc8018a968cdf162c12185eb12f611bc2ce8f83052204ec2258b6107ce37e4753845908ce1104113823b068a026c1c4816301f6368c337446f848617ac2c5846f132a261c4bb85851f0617ec6ca86bb1296210420889b890833f7c42049b994063df44c7499f84523d2a4cac8f1130f140480c446f848616742f5858b052204ec2258b6107ce3a9c22c8467088237e427e8345044e08ec04d838902c603ec6d1846e92f713f46a88f6e92ef13f46a88f709297282c7be89948cdf277c4d484eb1bb63fa2237c8f116b61bcc354846e81370d9400e84110135152e64a85e6834b01340d24243a012090c7e1854b0cde252c4bb8dd712ad25de22d8a8d138a1624112c62d0e3e1cc4329851f044a13a24a5cfc313262aac54189d50b123f92337ca59148a29447e28589136d152e2c282431f8640244bb854b08b640644a58987078a19ba4a5c5850b821994429862d0daa271c1e28d6c8a97402412189771f8623544a585850a3e152c1e2893292ef3f0c4bb845b0b0a4064523866e92ef294c4da9007099e105c51f496f878a36221f8c51f104d090e1f88fb5201225bc12189df133e16244bb4243a0123ed41f8896f12f6147c12189670b12209c726840f1319090e7da897b0a3e086441384110486273a4bdc99313aa0864121496f94b2294428f882708222932413c45b0b0e18b4710873104490fc62c284571f6a0fc4413845b12f6406c316871f0e621b0c5b5896f046610444dc898e92f70fc42c2897784323ed47de496b890a147c2744827a012209c46a4961820617ec6d186bb1e71209e1f88fb52012209a429c1971a6d209e809819711d10fc62c284572012214c413897912f62584242841112ee040c1f88e3d12d61adc11986c313733fcc7eb48538b0a3ed48048a4b202e406c4dc88530206383a80dcfb52033161424287058a3e38821f8c3dd07e2116c2cc8fe90e6216b43828e15044e04a47eb501788222452525c585109e26d40cb8411149640560818ee6a02716142e086651a6d4046316900f8d163bd27dac4ff1f694036179849e9a7334e4237500b832e01f232fc48509d107a60cb865f03d1402609d858b052216741f38df91b3308cc6da8d989bf316fc6fc8d869c9b40244bf4701832e1c047265009878e3622711c629090a388a803c58912f23e1c5284d599ab209027ebc2911fae361a802c1971d1121064178f7d108138a622a813b1c51400e0818fdca0030d2417e8eff0d7a1a1c5ad4fff8b0a3d726f2c5871ae637927fec01b004a026a715c1031c55291e1e28a469a8b35146d04ffb81b605f27fcc21912293fde1db83669feb0ec41b34ff3825238522a5c2190a95109e36184269fe31b1c35d8efe9fdf012c0b1409b8222026a606cc0d05153f5e00d80251fad3fb646b821912313fae0818da29fd3147c2cc85e29fcf166428f86fe9b330ac46cc4fe584320f1428f854a9fc70edc1b24fe188b20e721dfc3bf08b211b27efc1031c793f761148da29fb7199c35e4d8b9b16368204dc163019e026a7e0c2a91f813f6628f85469c2b0f7470a4f0f89fe3c3a7ebc1111f9d073601081cd01793f5606d8dbe9f9f0a447e74b518b062d427e9c23905153f4609b8d86847308e411d802a9b4716246d14fcf82c6033c0be4fcd843226925d1cba3072d3f2e178802a9f930b9c1b24fc78b2239a27e2c3491d35375e1a487368a4b375c5a34489891214942744fb989fe3ee27e1c4ff1ee13f062d28f189f7f0d245be4edd9e860a7c76e4e9b8e3e1b0c31486871d36156c2764f33825210aa32fcf330cbd393e28f84e70aaa1792121c5891f7901f62c485fb0c5236541a3824303d201f47274f618b2a3d827dec62d1f771a2c15d4fb98a1626927dbc1df04893ed62858507133d1cf610c81970e793ece22d8e3696e716245b94f9f8b7e3e7a7d8c19711ad3ebe07f8f349f5b265c7be8a0c9d3f365474f4fab941a0a7c52a4fa9832e2fea7d3c5a3091e15fa7d2c19711b93e8e18183989b0f361c1454b3d8b062cf25b3c58316cd3e860cb88d49db303ec76c43d987b236827cfc2330fb1106611480ff0832054a7cec04f060d3e6e2c18e9c967b3d842fd85591679398e73182449b5f191c6d74f99888e0f847cbc051009a100a5fdc58917f53e5614f8d549f27162c2df82330b3e15fa7c8c217057539ce287862c8dd338ec73986e8919f065c4674dbf88ae36fa7c7cd731c753e3608183f49aa316fc6a84f8b87ba38327c4c1031e753e1e0cb8f5c9f0b158c2b284b69c6b38d41fc4f8384660aa42cf826f1b2209927c0c59f04de0992706c5871c1939be0458e6e9eff3564122409f8a4a278a024c049013d3df60cb8f7b845208fa773cee70b813a6631486871d313de61468c249eef065c1224f6f8a023dba5fdcbfb0b81) (ReplayFast.packedGroup 6 0x12824f2c3e71d452786173802a93bf372401b49db85da0d8a300c601047d274e10881ba849b166412649cd853a0ae2374c44b07de04e43748fe308811ba622586e9087a0d9409c8d74938f042409b8fce937b12ac4ae49718066374a3f6c5a3132215fa033c7ed12e100c60188066937309a4079857e855f02cc157486d90da345a4d5c321065a31124d3c5a51e55264611a89908e37012c38d44098812268e202857e93370f9c3744995876a0f424c8c2370055263e2c88d4492f716446a1497784f604c24b8ca1f054a27c24b5c139088121b668d85e119fd214e22c834a9087025473648278b4a15f413242858b120a123fac23d0e11044602781108fdb0a7c14e89ec8e7b167c39e40eb81d603b42bf473d846e0992381c45716051ba6225843a8cdf0fa4178466b8b6e3412272c29d1bcd12861f7843c8913161c5ac85091a9d11be0cb8e6288a3128411f43f182761102010c02107b3103403e43cd868a13b21c9c9a3032e278a11dc12315c100862c78021047601f40b9807d079a25dc119858507260f641f883dd0c6e1a7c1fa810310aa3da442143f194aa265c5068fab0e790f664f283d912d10e4e4bb899113a23ea450240218b0a01f40108393079a0fc42288a9315660bf477f86bb1f8617ea228c02107260fc403e83cd1f861144800893a88a3265c3378a8487e300841c9807d154e29fc1e68a9b0b0a3efa1e6c46316c10e4e03e8451052216fc28c8f48804308ec010809b82e601f2010c9770b0a01f4010894507e22974559862d0e3e3e2c34586c305e60bec53b83cd07263f3404d439388a204a45ac834502b20e4a1f8c8dd07b3147c335423b882a01f204dc2911eca0a2a03ec46f00fa2ad44cc850501363e6c55b407d88de01f404d8225158101f603e82258b223ed45b341cd8b22116c1ec407d88de026c4d089e10b1214140e6857d044e08cc50b807d155a116c7f3407d88de026c03e8455052204ec5df83f10882119c3988ed90e05073611d846f013626844f085890a0a0734556845b044908ee237809b134227842c4850514b608ec1198a170b320a7c4c78fb3155908ee237809b14b626844f085890a0a01f42c687f50b7e08ec2728aad08b63f143168629151e1cc4343848916d60f7c55f86e9142d1cce7fb8f2e8e0711542018163070e1fb2377c5a10afe0dbe246836e8dd32d7c7af8fa7005513962c6829107c204ec6fc85a509c9179e17f840288df11bc2c7c5851d71027e28785851d39008611d829102760f9c5b0844b0516361c220846700360084014809e8313143c0c444e5852204ec606446f813625dc03e845507be23cc46e81898b0a065c2fd86b11b2a091411f80fb0aba4034201407d813601f455b89a115462b042828587031215f41138233142e1664316873107e22ab41ee8e9b09ca209a1f8ca1715822efc22c8fe8831301f404d8ab715462b044d0850503120fc4556418984761fd4148813b08960a2c6c3801b00522d841f384670882027e6c08e6f06c901f604d807d133a27740cb8abb090a25dc2c28f5d0e3e130c329848915723644274851b097501f604d897708de161404f807d12d2269424281890afa08cc4b8858f132e0f7435986e88b1f026c2c789a48313026c14881cd132e0f7422d85e7025238540c486c68d6708a42cc86b28bcf3dcc1458971053208a42cc87331b510736148813b1b0e2d842338171039901f6237807d0466089c2be809b12ee1614802809b12ee16144f289ab090a16642f389d707ba1acc374c6ef12d5179e04d89e50b1f12144bb886d177d01f604f846f013625dc2c2829100fa163c559845b0c5a1c7c39886c31c2a04a47b9828b14320a646d4458f813625dc80c407d92ee04ec7b9858f13ca28640cb807c8b1f0a4409d828b0532112c4bb8585090a163c316900b1d421cc42ac83451fc2179a2c7c2910276361c2258ffd02763dcc4d58171039a0d44436839c813f11bc04d89770b0a25ec04f8969132e17ec0c4c6bb1fbe20c204fc97b013611bc4bb85850b8219cc04f822704661ba40c485850e3e1b0c70a812907ba17043398291090a163c38184570b32402c4d5409f8136257c2c2809b12ee11bc38f86530d861704339897b052212244ca809f0b1e2a144e48a91104e38547c385a30a3604a46c884c30972064c6c3409f813611bc4bb897b0b0a1c7c36185c10cca027c0948e1513ae214c52a409f813625ec14889771b0e364404f49958b0a3f14337cde5032e275a2c7c189200219ba04fc4850b0a1c7c329829109d2146c14582990326122422b899508b638dc2c785592016130404f49959c362ac24bdc97b131f04ec1488d9892f704ec2258fd692ef143c28089a49297116c6d586b690db1164436407d889604ec114829100f921b628f8fe91bb613a2237c09b154e11bc80c48418af614b2374c9e51efa28620c4c50f0b0a275c0c48fac8cdf27247be89fc8cd7143c2c28e2288df143c280898e884f109c335424382e202f204dc243129e090c04d89db08de3e0c508899b032e143c11485851d1111be121809b14ae266c4ed8389832e143c809409b8136090c2378f830822235c280866f0712065c28085850bf63e1c74284cf0452105c4f94389939a0f741c48417137919be20b89d310da299c54a819702062ff2237c24311ae090c48c846f032e))) (q (q (ReplayFast.packedGroup 6 0x940ed81f5003e029c0138019004a2bfc57e823907d606ec0f5c4b30969029e63781fd18ea07dc63880a7003e081a053cc6f03ee31c40fe8c7503ea37ac0ff8c83077231ec63c82e5077631fc00f8a3718fa07dc63881fd18ea02b405380a501be009c00c827d04720a241438c6b08462dd431c863d1c5e02bc1a782e309c631dc0f58c6d030217dc0198c2706763f9c7f24a3783fe320c1da8a36911f05b40b4816f18d231ac4478c749cb7082472d406b8cb237ec74a86090622001c035412f825e31ca805c0c92015406618d8acca02f380c0ed501387020f4a806c0c720170d0461350099bda31d2803c3ad18f13aa619e8ea8a00b003418b84a31c153ede12381b89ac303243064af781b231c2569c0d915a50d061a08c8115ee35ac63e8c6d18f235847db41b382d6015c12486eb1c66384c728800f03651bae004800b0dd54006634825f18e937866f080689ffb04846344ff382da05a46348b1518d5392e6f98ded0c3631e425184b1062a0c9464046f798e61bdc636462b89c6076a008c0110026392c31581ac9fe30c8c23b8c7c836337840d84a3783ee28dc6384d718e1235c27f4c54519013f9e18d8c77008a0c640374fe5862212a46404fe18a7e31c27ebc0d31baa309c7dd8fd180663efa7e6c0bb1cee3f2616a8c729f8b00640374d6185c23eec1cf830f007a3a543088fbb1f7e309c6b08fc38a8a31c27dfc0c900d135866398fbf0412034c6b04fbf8a76320a7ddc3230636309c7dbc61d18ed3ec612b8c729e13376c6f6c25318e52c160098ebe9573032c0ff83230c0d258e1c08dec920b0e0463b488f9e1231ca383cc7306c30484077888f18d631c40b38c75058a0d843838dd5112314fc641488f962a31ac0b38c7501b20d82414cbc91571209614e890486eb2e2c5c1837516091ff63fe88251122040c447482581fe04044b147fd90521ff408388249f5b040c4e24aeb95c62bac769c04b0b1a0b9c7694fab901a206408387fa97632ec425384a9180d2ec65d884a517413ea613d8bd284e7162c1398bda9f4f00441874bb787ba2edc2124fa381ea04fa467c8e3119e246a7c7c3230636316203ac0d500e93e1e06a80729f070f7c7ac4d558b0635527b8c3c508e538ee0838da296df2dbc31b4b3d81fe2cf2396c5910e592dae71d8b6a9aa7145c6a94f6f824632b2526c22b14993bce26183251de53c562b88f148d330b941d28316874f0e9c34c8b74811b0234147851703e6071c06e8fa300553d9614781c7005604f47e94c1d899e30727afc22f01fa090255fc29d157e27327a5caf51e9630627aec0d301513d4622c8bc49e970c8c6024e1b9bb6386a79cc0c9018e2f0208dc0e1023506be0c081ae9e5f1a9c18a455d9f62253a11fc55d047d3cb62c584d89e57162c2704f1b82763dca789c6a71a893c0e0c08edb83ee06b276cc6a700d53b4e1c3830a9d73120c7124ea381b207ca750c5011f1d29fe2ca8a7e9d3b13345314e9b9172040c44e4e89898a2a92742c58b099139ce2d1826c9cdf114c6c34aed8b1a0a5c576466b8cd634a246dc01b11b5295e1dd8a56873b0d5c1ce4e6387760edc59049df87ce276a163c5b5058d121e2c685bd088e177217ac45b19e909fe4ef82e7006d08c6152823104fd066e0ef8013000e194471c864b010a066c283848705ea3892727c45508052a361078a8c8fcb07f40d84607875a1f92060c0c100d1179610781da89cf13fc2f2868709ce393c2a886068bcb1cd4314854f0bc9393617c8f029c773b6c7494e2d8b0e18b2264c4c912b213144ae495592b23e9447944c9899a13244aa464d8072077c3268084837f06fc0dd82590319388e1c585189c2b380c0e94df985ca0e94188497f8a16141c4bf4ded87623f226f2c0191bc90a0611882809bcb009c18347f58052009c3fa4af781ae2bda6edc18b041606e26ebc0d302f9370e00686e580261b925a5c357169536ae08083f89b3f123425e42ef8af210f422082ef1fc536661db83629b0f16ec2898c24983b0f0c17c85470df63c0a558cc1d05322ac26bac6870cbd302602889e087070e0c6044d6d83ee3c4a6acc1cf038601f2306c0550c19353e10580bc9a8b0e94172830e8327075c0e9819309f50b0616682c10bb904760b6811c9a8713dc7574abf957e1a2a69bc4471b853256063806897fb3b4c3984bf584563f1a5c3cd97029d2dbe323814e96b70a441454ae189ee0d9255fc67b157308ac1404ab5863e34a2559c57b0ada09a2558c21705b91c0e04a870287e3112c1f8465f8a02197a44dc4f711352a9e2808e3a810b030c0424aa38a262dba41cc4451071128622584a0952b16247a841e3895637b471681b083c32a540f081e31f752a5631685fb0d1636547db82ba952716147394a918b0e2fd210ec21f043a02f2020c04100e12a3606d8e5a950b36f46cb8e7094ff2e1c2d44a778456299e07f8e6894bb0f740808a5b87ea367c6de4a5784122c1a526cd591399292e27f85091525291e22d8da8947f022478d4a1f808a01ba50cc11f04d115be2b7857101f109ae13586389423112c50844b5896a15fa50bc3dd07ed284658880bc9417168c25e49c788aa271c01540ed81da058a502c02b026e3f4a501cff11e5920e62318b9289d320e427449fd845627c24f9c5a11e5527c614e828093db09ec13244a18272) (ReplayFast.packedGroup 6 0x14540f9405781ba396a00fcc7901f231ac00f83ab074a0e7c63f8c7b18fa10dc6ae401f803e03dc63f80f3028a320c1dd80bd1baa31e406f8c6f1f76007c0a28c8301ee31fc52b8c710682309c6b684a301e231a4053805701e6047417183bd02d62b2c63a414581e603dc63f814518e203c463480df18de04740538c79095608220a2cc7901be31bc07b8c7f01e6007c1a081a7184e2ae463e40f381be31bc63c80f118d2029c079820f190612ac0d9820c81e7403407940df8416051463c80f118d2037c0128341184e0c8c0fa84a3062a1a6c6bb81b9048e3aac804414581ee31fc00f81a718f9047600f80bf201602f41d98c7c81ef00940bb8c6f037a08447db817718de06f410880f118d205b463c80f918d603dc07a80a701be009457f8afd023a18bc74a81451c2601ec0068c7b062e0a242518db3038213e4130857e828b00940a241bd82ee31bc01281bd037e40346388205028b051425181ba837f06fc63c80df01e231a40de811d0c5e3a540bb8c6f02da03e463580f5014e0094709800d062e082c2518bd3038106fe63c80df01e231a40de811d0c5e3a540bb8c6f02da029c0df90051c2506fe07c8c6b01ee2bfc57e900d18e208140df84a3028906f60bb8c6f048e03c422c80f918d603dc01282d7037905de0788c6902ee09241558c7482ef0a1c6388c7902ee320c255820301e231a40b680a701be05143758e1285570a1c6388203048e12d46394209836631d463982c31ced05de1438c7101e231a40b680f918d6029c06f82090bee0b8c7098247049231d416480d9055604dc0bb42e381f231ac013802500f60b8c63d43a789560802143d00d01e231a40b68c7901f231ac0538027004a080425584a919063204143807b18f6083c171c3b909ee076c09e836a850f03c463480a702da31cc06f8e13048e092463a82c5143908065a68dc3062d03e61008c71050e007c80682e3017a31e407c833b873e375207cc0f918ea0a1c00f80f10252009c00c833b048e0acc11c8f22867701e40788c6902ca0804638900d09e903e610080f918e108061008c83003e08242fb8b0705c7080464180f118d2059403c8c7900ae029c1cd83b9076a189463d8c7d1d2a0b947dd830e81f30a1c80680f918de03c4634864f18f2007c19d428782d2080607c8c6f01e231a4100828718e240341718249041b083463a42878406080663c80f918de12ac0788c6901be007c1008287017e402c8068145017a31f4638824907660ec463a8c7318fe31ec161872b074d0a1e63c83ad01f231bc25580f118d2059403c8057014e188c3128ddd1d2a0a1a171c63918f1080663c83ad01f231bc25580f118d2059403c80a701be091c709814598f203c463480df003e02fc80580bd18fa0ecc1d88c7f165631ea07cc02501f205148068f0518e1051609480f9028a0094171862a828b31e40788025075a320c1098201038103e601280f9042237b40dc40f981e204a42b7802501f2402c8068c7d18e2189c1028adf046e39ea07cc0f9190212c40a28c79190618e61d6862b81e231a403c816509eb037c0538e12828b091c6ed40f9825231e4078801f098603e4109814506770e6c1cf8638828b03c409484c301f2084c2fb8c6902ca01e402b80a7028a35dc19d86e681f315bc42084b70af203e225ac2c305610d3e1a7806886c332541a7c00503550cee0128fb685c7091c0de4201846e3c8a0b3c249035503c60b380f102d3083c64140f182ce03c4079c20318e103c663c816918de40341718c2718e603bc63580f101e6029c0128257040206f2171c16701662b5a0b4d00d080e31fc1d7816900b203bc6358079014e12d2143cecd1d7d05a60778c6b02d207562038c7e82cf007c0b380bd1baa07546418ad31fc107560b38533050e13dc63d84a303aa31e2143c1670a61075600f8167017a02fc1718c6f014e0e941a08dd51f76008c613416783aa059c63a900b18fa0d0461380c715ca31c20eac16718ea0754639825506c107561cd82e318de01640778c6b00f2029c00c81450c4638cc312863b1bba38bc05781d519060a1c1d88c7918fa12ac582839b016a0c44365833a850f03bc6358079014e0e6c1718c6f00b2051431d8625015e07546418e331c5e02d406f8019004a31ec14381db04fa2dd463f83b318f231f425582e50be20c4419dcc27063201c2143cc7b19060e6c03c80a700b218940578e331c5e138c143842318fe0ecc63c8c7d09560b9418883c306990a1e1cd834f05ca31e20eac39b01be00941dd83b918f231fc63d842316ea0b94143416785c631bc02c80ef18d601e407880a7004a0a640b3833b0bee07541cd83bb0772189463c8c7f18f602bc21182e50c560d3a0eac33b01de0a6407980f1004a2bfc57e863d03aa13d47ac463d8a660cea31ccdd5017917de00f80bf201602f41da8c7c8677007c64185f7017e402c05e8c7d07660cea315c4e303a917de64180ef18d6059c1718c6f00b201e40539007096b38cc7178c7909561b9418b433b8bc231fa0eac1db1d860752171cfb105c50a1e1a7827d0c55080657e8aff03d6320c1d684a300f216842bf84af19020c9438385f883eb00940dd40a7814e07d48048237050e2bfc57e8201190613d44d341f5814e07d4171c02503710a1e05381f5004a06e4053828719060804804428783ea)) (q (ReplayFast.packedGroup 6 0x145c5c6419b8b0a131c241850d1ae639320cccdd1139901b628f8521158500e60c0805903be00e403b8651033638e432585f500da02140cc822f0a1203f46d143a794220d7405e43a58b1616744ef857e83b7122c24781da86d713ec107c20f0a650d862008214869f013c557426781b205f2108c04f0e5106f61338269042206f21a0c4591a6d0cee284896e862f161c5d9424b8cea092a18ac5131aa10c4e2ca85830b550c3e1f38bc485af162431485c10cae19cc16b42e38a1e065c371866d05af08fc24e42c38c5a0abe34589cc8557162480a42878b122582130c51f0dd9096608584011f9509260a284951b263ac2106c22b08a105b61db816c8417082c1068936842b013c7a68308841b381410582f71251082e4908e048413147c32f420581a636020e0c31f038107d60fa839f196908060898e1083ab03a40a041b988b634e20d6c4cb0d9d06ae2898b3881df3dcc15480ef0353382c136418b86063c020c1c48d096d05b6173836a82d33644739416782022eca0a2c027003a0432097c12f116a03fc4e5412f8202040c44c411d80c2084c7ba40f78762377a079c3b7017903c66638cb30246312205fc58b0b3e17ac3b48f8104ce0b746a589a28173141c26284830a8e1bec24d40b78452299a058c51100fe3db2057c1d1005502b601583e505fe393a055c5130a2e01f202fc45501220c0c1cb401f8a2e210a007c57b0ada0992005c04b13c100261a980078a262c82001c0070006036463881f918ea07ec64181f718de02b41a08c270012392c3044009800603646388c79000e07e463a81f718de3f5c37b4007800e31e419d8002800f001c6378f090011001e00386090016196474a8341184e000c6ea8c790646231c0fa400b80063754003860900160364638800918e60b140d58247143a3fa2005c341184e00140fa8c78800f00241a08c27000e31a463982c5000602fc02a8dfb00161a4c0b28c6b05120aba005c079001631ac77c81aa8013000c05f8341184e01540038c6918ea05ac0048e331ca2385c00f8c6f0492059c0078eaa801300240038c6918ea007c63782490ed5007e6ed800998ea017c63780ab016e31dc00f818b00f631ec00180b1181231b40048247000e31a405786091c123aaa057c0af000502de0018af70006375405b8df30172382a05bc341184e18245938c81041a382a055c00718d205ac00180bf0682309c02a86930c1202dc055802318ed02e663c84a302ed02de6ea80028157001c634816b0682309c02a8003017e1a4c30480b1003e2bfc57e8c73049e09640558c6d015f3f5c63c40ab830635c202fc003000e31a40d48c7502d602fc00f85a50c9e09b4635857d0466051c1a08c270006375400380bf18f22f7c1918205086e03ca003c00301b231e463880af18de07dc00386091be637ec05580b700be06b40098312816f001c3048df3015631c40578c6f03ee37ec00f8c7d073e0c3c00980f7035502ae0038609015e31bc1a08c27064631f402f8407015631fa003c01f024231c40578c6f048e07540fb8341184e000c1d58dd51f7607d41b0800715d21962057c01f025d02ae1d58df300060d04613831506463752001c00318f1008e01a83291f7d000e01180ab0005008e00f80b9048e3ff400180b9023a31d41a08c27016e02bc63781f7028a31f402f900d004605b463f8c731fe21dba05cc14518fa0d0461380b7201a02bc63781f700be06e40788c8300460c7c63b8c8103c631ec1d8820880bf12ac0b440038006017c10083a5075631ec05c8c7e8403051463e80b7015e31bc0fb900d04020e9c0b4c4a901e2320a05cc14518fa0ecc1a08c271c3202e418c831f1fe224141e840b9816e02bc63781f70682309c806860702d1000e0a28c7d016e02bc63781f70682309c8068c6918e6082c2518261190603c419281b9075631fc23e800318ea085416280b8800709243f286551bf635dc3048eab00063252130c0b7015e31bc0fb900d04c1082e05b80af18de07dc806820b190609861d683a68417051463e80b7015e31bc0fb8341184e03c425486db0a5e31ea0a2c0b7015e31bc0fb8341184e403455c814506460e7c64180230946083c05e805f18d2082c39d8204841705ac63a816d159631fa102c055077904760b58204815f082c05740f9830635e2057c06104c231f470c8c7b18f2098463e8061015e31fc1d98d4e815f098463e80b70682309c00f811d06320c940788c8301f207ec17283a500f640341a08c2700aa38cc717831703f6403403d8341184e015431280af08fe14741e7836d069904761d2807b04c231f403080b7201a0d04613828701e2320c0fd811d0bf2183425180331be231b207cc0f902da3ff2143c0b70682309c05e83b5190612940fd888f0db5098605b821704c23f0c6404261816e381c106c4b1112102de05b8c7081bf0f4c06f83d70a2e35f2104c33520250816123870718d102de7e68fc9016e28f20fac3231f7d07067898068835f06bc0dfc0331bc106f60c681ba83730c9401141b3808a35a20bbc39f06361c920a2cc7918de07dc02d900b073614fc64183b9077631ec63f807b05ca3eec6f7801f02da31a41a08c271a8a1a7474a8ddd0c2203dc1a7411d9fe603e60b6816f200103de123812081e701ec63d40f19902036c1da8ea881bf0f4c22783d6814f) (ReplayFast.packedGroup 6 0xa6c481891313ea26fc1528b470dba36ec38b812908b21aa469b817314d22fbc536429b92260a6a375c12d0dd51f2e3e589c113ee29c453285072006217a3e5c7cb14c63a7448947cb8f96133448987cb8f9627d44df82a5123e26fc3b2810310b9247e7b08537131d1f2e51089e70f96141c18949138a0e2d42482c51f1ae9211e22b8846915f22bc53445298a4e14a405e48c79e7a09b2370c5851c49197e37086530cbd22e61ef86ee915b14242838a5e9157051c0b148439ef6065442147f58fea0c1a421cf910fc90a6e5108a7114820a6c4fa47cb9086288a00bc0170f951cae00b872a85cf005c1734239802e08e21d3c017074d096600b825881e7005c079436f802e0dba377c0170ddd002e00b800a9153005c6b84057802e015a056c0170159090e00b8242914f005c7b247ed802e1fb2046c0170119228e00b8a8c843b005c10e4897802e284244ac017138d224600b89e0911f005c4c8486b802e3702103c017040d215600b8e56834f005c0d342df802e0b7a05ec017017900ae00b802a87cb005c1f2484f832e3dfc77a484d85fa215a3a0c0ff0e81212e28b8f52908f0a5c04a870302c60d147994845852a115c6c34843899a288241dc507050920e66958d250846337a41bc017052204ec714835f1fa5050e1dd8142859b0b342f7477f85222f82057c017060e2d2c09e80ae8ef315fc22fc01708bd1896224872085db14542ee42e99b6211ca076c1c708ae025407682e905da2c0a076c01705221894015828901d9088e00b8bbf038e1caa06cc0d90445005e00b84150ef1005e00b87798efe163c3bc483582063992419c2c504d920262238be490030a4477047ff9bf6182464a4661845219823f2c297012a145c0f94111880204423b7c483098a126a3b5c04f1fdd192e3258c65156a34b2325ca730c9631721b9c3730d7d15762ae88ea87530ea458d892e8e8f01dc03d8c88886710cc1db89da89cf147c273405b85c2016a39dcab715821cdc556405b80b60eb4718472b87de0fb4015472991ba086448f447788ee0f3a392cf6f18811c8e2c481071dcd1c2e1dc8ae08e0f0c8c6b643bf9b1e0efc5e247018b1a2b3a11cc2ad0472303206ec0dd07ad0e463858de6812f0e5404b83908ddb025428b8ba28d9f1b3c547851113411b3e287850d1311092e12582b88d97161439146b78b0a3a82359cd9d085119f66d28bee8cc316547714635878a1532231c40f021d018e149829700c605ea213c4ff16a10a6e14d8a7e884b37445a343a9899a3c32151c2a30a1a244a151c50914890a862c88ee283b304b42138e70825f04bc4338107106d04fe09680ff08c5018e09f8297051e1054206866100c6076415088bf04ea22e437488a68543066436588a283b31b3c44e40638cc210542068413027e0a5c147806303b220cc0cc883a83b3076415089b10dda26ba150ca5d0332275a0ecc9d1033226b2031c67d01fe29343598faf05420a8c0318a330f6628bc2c88da11f8e3a3c387870d0e2e157c11786410b5a35043198155024a030c0ec8e1319ea0ea4212406385460a847d780ff149a3cec2ab87bb144628e471e86b70d82350431a8673024e04947af806303b2384c2f183a9176d1ace07f87010df60ae451c868b0d7238f233ec70704ea041c359867d025a219a383c70710d62fd442347079e7621cc4258e3d045604b435b8e4713e11c0607f86fb14662a1454d46fb85721a2c346866d0e222e6a37bc4d316a11ba67678e3c8cc3103420a813f05260a5c330828f03ba1ba44da89b3137620d4376c10118411ba633086e914aa293c4be8a5d10a91ba633085910dd2213c426884507ba041c52d46e981fe399479d8a1a8cc322ac45488ad112e3d14400413f827e19847cd46cf83322252231cb871ce104fe14b86e9051e1b3c206841310722c34231829307ce2f7c09f42758dda3a6c08080ff13a104fe08782ad04ea019c656813f0ddb21ac4048107107504fe6568b0d1986048c09f8fc51881156614e871f1c6e391c2ac89f08dd7256c73346e9882a1b3a0b3c0ff02ce157c6d146e784563faa372c5870b12239a36dc507126d1b3e14b829302f51986149866108c60a5c0bd46af89b616e233ec67d13f9198614b828f0bb61abc284829307ce10ec3678507100e13fc33046cf86ae141c5138a45100e29344e2419983322eb2365cf3b0d671acc45181030ffd1ace08380ff108d1abe14982970d3b10340bd469b8a0e13fc43c46938a0e219233ac4f90afd198651d8a59149a23c232ac5710ad215dc2be90168ca304fc220464f854a36a228ec3c707862a0218ac3150a3903be11b80ee8c970c847c7463d8b1a3e0a0f2c50503c917e601285f88c770a5451f4205865a3f4202ec05d040918e61cf9018830716840c145e788a6179a060c02f018118be2d08d9e87070ec41c1462b8772350a030c0611a9d189e0ab81d48c4b0a445024623846e26e20f1c1ff03c517e600c86e88bef141438045f58b121aca2d5c50f0d5d07a628781e8870f16f44f240cf8b0616244eb4099819e0262173c04d1b590b2e02582e7070e0c1a15fc2bf059617722b7c7471a19151e2c185fa8a3b01f427bc5171aa113d62908e268997198436c44c784263c7225ac53f0575127626a8e9088a306dc72e43d38b0e383a1e8cde30b51059e2c38166877b))))) (q (q (q (ReplayFast.packedGroup 6 0xe62176c5bb05d92b5e7ff88f095a70aa478c4a7388ae024476a408b891614a429640098a52002200bc5131ade13ec045801694d329a427d4a5f9d1603020a1c3f10af2050a527c5fb1d3e293a4e2c0cb018e31221f8c35707e121d628984fb1ab229ca0a1c5bb08ae0d5c0d5839d0276050a429c0291e3d20de22a813b106e042c3b58808815f0f8c1f08809031602ba24cc1ab178a146c4294245820e091424c8ea490d3122c3f6486593b221d44608e55141d218628389c490bb219443482f710b92136430884c91ef3cec47b49c58a12271235ac44b14bd04ce2de8d5d006e04cc6fb8e010d6909660848258811b114c04649378b7a24da383c39f0e0d04be0a4812e8ffb1ff42878806959f1b6c7cd4a7b9f1229ea550cf8915412b0e15b8b50957326147cd4ab5899a2362558c29504ee0b72557c8070ffa2a4c3874aa5852a296a54ec11f037928fe22a8019021622aa3e5ca3f0f951cb61548e1c8b07160c396493992a20f1449c453b878e14ea54dc1070aae3ad42d446358a1218d206ac0d503e52a36284850b13052a0667e8cff0646310204bc3b5012d231e4638ec28ef316ec3bc482f89fe20ba4abc4ff12ad29fe446893b00fe23721a4ca8f155a0d245604a7386a602f232fc65f1cd529c60c38af08db7142436d4a6d8a16141c46c4a65953a0bf454546ed88ae1bb238ec4cf11fd079629e81e4893f141c532420184023f8c089843c8907161438e43f78c6e18a434f8657093e156c24183f71549218e46d87090929215e431885694d30eec1b54a658a162662531c50d0b8127962c28eb8934336cc4f2487b8a3e21ea42cc50b0a0e2682426c859109a2172416c50b0a0e20b2530c399072f3d541cb4a5f8e5610f252ec13b08960fb41af844094b716f47684a119a6a284252bc5090a0e2a3a349c5090d251c862dd872085e31ccc1784a4f8b0a3d6a522c0e7056611a42054a4186ba2c4244bc77f0f950d661ac8896930b142c2848507130928fe2be840a947b07cc28a901683c734cc67b8d2f03c634b2392c725198526fe2e385bd0b8a16ec01b827f137d28862708a209477135c37e4a378a5624ac68e4a278b420dbc2604a21875211aa399c733004e0da24cfc99f12bd28762118c6093e716ec24587cb93e61f2c0154a1b8b76122c31e4935878e0f0c49a4a1194c20f14537492f88aa115c182485b96a224ba42bc857078a216a431c3c70786218a1acc359017928160918cc493fb014418344a98dfa0a6a253c453072d129625284a70952344a252ccef094a33ca4fac3cf0c950c26027830893a70c142b7482f8a1620ba4dfc39906cd05e605981788c9726fc32549ab8c2a17fc18d8612921b24344d5832d064e310a4d5cc4d0652342237ec9ab13a515be2b786fd1a0231224e9cc4d1a320c8c688499f92760d244a646fd99920c6c62142b381760aca2a6c6fd0a9909a64e98268923b35ec79b490d9a3231241958d0491ff161c314865705f6126c2ad8e0c9117359c1b787ec8e07217c2c18b470e221c0c2fd48479c7a210e77f80fb108d109e3488e9287b3109c47f842710420f64213885f0b2a16a4387866d11e2395444543d9923a217c2ca85a90e1e19ec336842711e2267c42183d91285210e69d890c87b30f64213884311e1255e28389569087247442f85950b521c3c33687190d22210c7888b50923b109c48e49f181b21f92457c33d09c1109e42f842686273ed418948358ee6224400f477f8ada20d23b7c571115d18962de86248e8f141c3b745f988961dfa2f3c0270bf10fee03c874687c70f8c2f3425987f609620f0c58903c102fe13780be83eb0c8c0fa41c1806a070205bc595016d181e2868c1c83ff07fc30347038a0e13fc50a43cd879a1c0a4f4c83f01fe22824f3c01d0126013c5d149e58bca12ea430c2fb05f22182377c5bd0ddd05b601b816d08151be628f86f90e622ac42a4484785e6211a42fc85f099a0adc47e485f899a169c6a6885f1ec127867fc88d293bf2a847b588c493b71a9c6fc48f7856e23da4e5c1071c69271e1148e3a8dbb169c36e47018a2e1c0245cc58d117126fe7798b9718a20c9c62d49ab935631241928d0c93770f7c22384411f462582377c3e70ddd26e62ca8229020639a24d9c0b301760f5215ec2bd13d126b60db8530934f036c1ea49a3823e09b2281c50306923a624c8c107062d263e286862c92fb0f7c2054805900a24fa4b7cfa111d105a611982a900fa3dcc79e816892c316342de83e10afd0f962c683e50fd924de21d85d50afd24867568342923f011c0f948af8afa097420548358af2102a29dc59108b6362a15bc4cd056d104e11982a91e7e3dca15bc5a70752104c15b894e85eb06d450542b78b4e0adc1d4890b1a9a207c2c88835081e250215bc8af056e0aa440089490b22116c4bd853b1b150ade457891b0b222eb415b8e8f0e1a0a6429e8d4110020bd44a442b7975a1c64348898f0a7a0ada457c889115e169c6a6891f0a16217c0e588d8923f2cf440f48af9112169c6a6890b04561644533881e90bf13fc4ab46dd87521b723e5c3e90ddd1b765a3870f17d224a229bc08f060d0d062a085371db90a6e14d892e85030a946a08e471b52116414081291a6d0a6e1d4829b0f96217c2c789f5137e0a9436e8dbb02520d04457485f8b1e288214dc3a90f96) (q (ReplayFast.packedGroup 6 0x10c44b3843107e6218221cc3dd108d0fce21884ff0a0e23c44e78591175a1c3c38b86b90d520fcc403860507ea0fe44ea83db05e62c041df89d887e72eb438785ad0d72164414b8095087227540e581411546146c179897b0d620fca21cc60507ba210a218c4990a0e10e42668431095603ec40382a7975a1c3c33d82a6899b13340e58498899b13fc2838aa10d3512ae69e88f70ec91266283850b105a3e244c642a788ae0a5c04a82a6887314242838a7b0d2510c64248f89146110be2278f48884b13f452d4061884a10ac0308912884b10ac03082210e76067c13d8ce7119e109415d442d889e2b3a030c42b099a246c2668060885708840cf872912aa09ec67342d785ae2b5a1f2c2891c390e561dd80bc87273bac20f4387808e3612093c631024d0d16745803a8683161460a41ab96822cfc2ee4141812a2a8c13e83570b7a06ac0e485790af615942b681c5028222a451e42a796e2058a146c72b12d600aa13ec13907de2d2a0a1c14300f907f644188e701fe20620eac51f09fe38820a0c457003e0b7c21d40f38b9a0a5c0448ea281df16641528fb280d703fc5018e5480c30adc47e829f0682355429e858280270a7c47a4005875a12ac0358ebf0026001476c8310801301f4003c009056e0a3400380ef039602fc26c819f159e01845c78ceb05b21c82030c5a501de002456780bf000e1364030828d0e42382c16c8ad280c3002456782b70466001c70582a9048e158c5f68baf04da07f403086851ca23ba2030c2b705522fb42b285670a26073c7b9827d056a091c153816f0932307c79e8a6902e203ca004c007039602fc00484c909b2067c4aa8b8e801308cc0038e0b1ee60aa405f85bb0b4a09b40308f3d001213c43ec842a80130a340038e0b1f8203bc2dd800880c30a3411980071c163f0407785bb070e13c4004c2d90bb9001e07781cf039602fc00480070ba6163459085270a5205c41c94007828200241ca80ef051a2b3c00387210a4e168c16c8ad3082605c40304141846616ec24585a30282172c2bf80bf039607543ec885907b626420eac0090b9a2c840bac1710a51050624585a301de050426181751d4e13bc25b4175817e072c00481411a9a05d40cf8f73072a174c59085290c4e1634592817104e905d67d2895882830aa47b98009072a122c2d181d1046602fc2dd81751e7a05040ea8d3f04da0064013857f07ca174c13a8b2109622cfa0bac173017e122c11985bb0fb220c2004c39501de073c7b982a9051a02fc2dd84f30c5605d41a285dd0b1a02f431380f300122b3c216842b82e620c21a2c345072a122c2d18f73025208cc0e580bf0b76172c2bf83db085e10c415b8b470e1e16b42158b510c7a142c3fe89651e76262a218c48b0b7618f413a8439086210aa21cc99713ae22fc439850b01fe2dcc0a744318d9a19240a7888c885f08cc2dd848b0bda05d431580bf10ea1f642f68acf106105d627983950916168c077823303963dcc2dd81750b9615fc0b88d3e82eb02d43158f7305520a3405f85dd02e210bc0ba8468885f075421682b7085a16345a38aaf166110b62c6827516610e5624585a304663dcc15480bf0b763c6c4b0813d072a0d5c3158efd087215fc5678275021e2cc21cac3e70b4608cc24589611e3603bc0e781cb017e16ec21d857f0ba62c847318393821e174c4518855072a2b3c13a8a7f000503be7b9823301de10b421784310726168c2458936872717540e580ef1e36111c222828d0b9e189405f8acf04ea0e4c4ac40ef9ee6056c077483192a625644a288f31062208a077cf730baa050469f8019004e21a42d280ee933f2b3c4cf45058cda1ae428242458d7219b41228e2c937b148453a45058482157c7c644e98a0a13a4738473b8e76246a2b8c5710afa15bc128840a911733c468689bd1a351ade0fb8ee88c2f185c71781770946136201cc18100723b6a314c05100963a0a23ac5bf1115075e03e81d687e316345af8868879b311c625842318690e7628085850d6e18a417986870799005e0a182910b7a144c1ab83f1073a159c2bc8475002d2cae2c48ee681bb018c06e81f2962338246f983ab1f4e3bda1b1ceb306c52c3675e8f368a670ed42994b0787761302357c4170d5d1cee10c88d886930d2439d4b059016086440943e987d219bc20583b7876e11a2581c0d903e52bfe42a81f2953b16944478a9d00552bf622d8da71c792bde2de844910952b965f78da51c79195e2d2865695230ed41b5499191e622344c8894494cb08dc792465188920d5c3284a198b1223b24c7c585131d280e6cb815493c72e2416e467d8cfa3f7a482c773003e0bcc1a28a029063141c08185850c5a0c3418b8a910daa0f6c1ee82f305fa253449d83bf120a257a303c4850a3e181a2adce0d0ab61b8205fc5bf017d1ac61ed8f50872f0e5c1e744f5902e0bf440c44c595ca202a1fbc89301fe20c21c9c5850a0e17ec35883f7072613143a38a6513c613d232bc23714310fde28385850cae0fdc74482fd1b05025e05a8353012e064a05fc23305520a3405f4af19d660da2527c45502161dac727489596be225238ec5070e39278e1e2893a8caf161431486571942293c4f14ae98a262f141ab8a6895cb065c4064a4f8b0a293a445c23311152b8628f88f090d316ec4344adf83b636cc50540d781ae) (ReplayFast.packedGroup 6 0x2b3c20680630a2a07cc2dd858d010e0ffc2ee4087879e173c28a85bb0bde28441d482cf09c23462029c6dd027d002e0a2823301aa03cc1ef818b003a103428a80630822002c02980510086100c20785cf010e0e9c35b40878af608cc27d851b010e04fc15b846508b23b9412d817a810f0f3c2b789ef0c95014e28a81450af6035400e83df0316002c0e28411046603cc2068acf00a6021c066804b081e04fc1d384fb132a16942b78251072a102a1d3cd991aae15c2029c0d50a2a018c0f983a707fa103c7c38052874f0f7c06a818b028a08cc0798acf0016104420680630b1a103c201813f008a05ec28a81f30b760b3c1e784e10df9002e0a2841104660354079840d046e08d42bd85150b4a018c22389bb1012121c5208f99001607cc10e85ee81e714542dd806315da023c51f8f9901e607141d340d5828a08d411b8515005612442bd889109f6103c1f1840d0822124a038c8b701aa01c2249cacf152a146c52b8a110752389a248c14500c610342d283df1012100c72785cf092205ec205825b84b609444f14491846e08d4015857b080e16941f44465869604fa173c235034505160a2840d05ce118e22a817a85cf10440a282bf881a018c2c6819b8bde0bb20a2c5bb0fb212442498a1b0b4a0f7c2c681450032047c7058833153905162078411028a10342dd87d90926286c1ef819b03463d74028818b09ba09a61e781bd8c96004a0cdc411028a103450d85a500c60f7c2c687790316145426e81ad159e25740d481f3011e1d9449d819b12b106a65678a11079e0b5468c41458b761f6450d85150b4a16340d48145081a0ffc0de82cf057e382c13241bd8922124c015810b02f5051603183df0b1a1de40858144827f29ac01089c1144604fc45841a9943610442c683df07fe09a408f85150b4a06a42dd82bd0379051628a85bb028a0b9c48f810c869f125c494413d88c611a411b811f0b4a09b41a78a65027a36ca231c4651af509a608f8237004a16941348fa8869f118c013834e881310245e946f7965a2cbc2ee46eb8c2e00ea360c4ff20051a4608c872703e519ce3628dca87170e2c1e745f580ce2a02287c585143114361f0880905961102281c36f160d120e17d8e2a847f17042418673047d140654a8a8f155a140c56044f5968a032c0618c2887bb0a5c176439d84de04c20fec1fd0202040c43f402181de207c01084cf082e004a010c81f0042205c2c2839d081a0cec40e439d903e008440b850d103213d42ad40ef81de207a010c0211026203440f839d0712202a1cec0211026207c2c285070e260a7440881cb1042076624281d480431b04411880d103e1614010880b098a143c2e0867303b23df440741d9901a02fc1ce40218d82208c2f580210ff6203440f858505262bdc40d81d91042140424285c10bf619cc1ee880f017e204473884111f550f76406881f0b0a1bac2fa881107ba16fc380881883b31b044118af710360a4c28b80210ff6207c2dd8e6f085e20647d5881d07ba116c0ec880f0a0e1a420ecc80d017e076440846c18b1e207a010c81f00422114077c58f10450086406881f1042140407784c500420e76310881081df03bc0b9881c81df207c4108485073a145c40f88210a02115c2c284c310be208c3b48af70ac2203c40d80ef10211ac620e80128d23271c406467d8b9a2c0a2c1ce3f1ca5123e148883685eb123c17a45618b7e3de22a5c5a10f95109627f86f883cf142c0f34169800e05a2152c0ff029d078628586f6802720543428415054a2444009854b05321a140f0829d120620044928411124e239433e8922854b004c47281e10d0a162c2f58295102a02fc2088903124608ac7248103124a10946d1401391ea004c2c188d08027004c48888f50a961a142f58691102a2394114858903c21664152890312521044105892302061ac44928561090a072c49646b196c2119c0e182428ac30f742b08a168d230784342858b09ee0a944814583902a142c47286852006160a009c0130a972054342854b0b071044491454b8e522394358892703c2040c34889250896160c22c85570a951a4647281030d0a1ba47ef89030d8202fc34882b91221160e472858303c11ca647286b1124e078447a87fd0e52248c081873b124a112c2c1cb611726160c48147fd91ca23d43948923020611644728bfd1b511cee4a58fde8d63105434241e18d621cec47a88e50eca2444440881501fe293448182330b122dbc09487651222220407f8a4d120616243898b73053205540f08ec311a11d963428415110223943948923020e1a14493881515ca24940b3897f15ee22b239dc8e51102205407f82290d62368a35bc88111ca065439486b712451ca620886848d6f1c8c358c50712511a1649483a90a0e216a318c0330ffe1ada2d6c2b7168d10e635c85ad0871189e4e1850d15862772312c5c10d060a0a302c5890a1618da2c1c12910511496154852487270e4c0bd40d788fe2c32039c8b700e6287c06b45798b6e32ca2b6caf5180a0c7c5fb426984f609a213ac2750b1e201a294c0ff1185149e1b68ace82bb2a8c1f0880902ba2d2a1dec44f0779149611988c689e7237c465819711f913c64aa8b7e898b131440f44cd92aa33aa255c1c70055126609482991d8910c627f851f0a49057602380e902ba04321f9c5070a16))) (q (q (ReplayFast.packedGroup 6 0x9e41ef8e4f0292103c0ee830700e2011464b872500ca3102014c41107b209e4206801d07c63af46da86f100de0ac401485f5053500a658a840d08220f7c72782f304f20f641f18a4b02b236d41588ebd0de226fc00e82eb0052163409d84690a96186c29a895d094a2794280404f88aa104415f404d87be393c2078307039603ca023c4e1008709dc68c4039830a07ca005c40f0b1a0f7c2d2800b010e00e40218411008e06b426e8f5d08d5011e4298a70808700e420885a507be013c023840d00a201347cc80430316393c0bd8525079e13843258052808f0f7c2c680470b4a28a401c404f87be021c2c680471ace00e4059845313fa0f7c2d2800b0072011c043858d0fb212bc059845308aa111c368844d025612040ca8411016a0f3c78883a90c9624a40298d49009e104a05ac44d08c502ce023858d0b4a00e41ef818701533e5c0d140478072104400585a507be15cc2e3804701ba02a46fe8402808f00e41ef85c71eba04c40238dfd04a609fc20140478072002c2088047005215cc2df85a50bca1302023c3df016602a42068046815316f42b985a5016a02a409880dd04a6095c0b640dd89c212f2059c5c70ae616941ef840d0806011c05a8041026237f44f784bc808f16f42d28dc908d23c9c4be8f5d03c500e62078411010e002c1ef858d008e10340a280391dda100c40485c70b4a2bc456783cf075228444cf8d2e809f07ac12b83a91422037201cc145009e011c2068411010e002c1ef858d143e00e40598acf14421f640f583a9142203741e782571a3103763bf8477197a31946658d33024621ea059c04f007206d40598a1f00c6021c023840d0822002c1ef858d08a6145c0c583e30056047c07480dd04a60b2c04a8037027a225a074c08700161cb45e94039809e05140598a1f094610440438047152a10342d283df0b1a18bc01c8453031603a4098865710d503a628b85a514420af44d1886a81bb07cc51082ce80732b3c183804b079e0ea450881a919ee33b467c8039194d02ce0a2804f0822021c023840d07be163405984fd0b8a176428b87d91ace100c1c58481060e0bcc022827b075234645088b470e1e1b8c37e849b125102ce2088047081a0e4c206846300c6013c043841107be163405981f3116e012c06e85c31ace0c1c3f2869c81bb25dc2ee40b380c60514027840d0822002c2c683c9040616fc56f40718a6e393a027c41109ba011c043800b0b4a0f7c2c6804f07c601c405987d880e3011c20881ad00e1013e023840d0822002c0d683cf00e2013c495852b1a6603565678a1080e3018c1ef85c50b8e11ac201804500e1013e043800b0b4a16343ec8863010e1f64023800b0b4a018c1ef858d0806192c2ec8071003a02ca023c411010e002c2d283df0b1a011c2e285170fb2013c0c680dd09ae125438480d481bb013c04380470b8a1f6428b83df0b1a359c2578f9d01ab10347208268809f011c28b85c5010e002c1ef858d009e359c7ce840d079e051425d8d65008206f2027c0470822145c26b8e41002610341b089f4808f03a400d800b00c6011c74181f3042e070c027840d01aa10442d2897d07fe116416f8399159e284452580dd07521532074c0630822021c00585a507be1634206810d0fb204fc0bc818d0056125407481b707fe17741668ec682f303542d2808704da04343ec8ab300c616341ff82c70bb904fe043810d0fb20354031858d091a0ffc2ee817915661694043813e82f3043404387d9091a382a086c06300e2104451040d588020354206811f00c604340238b8903e503560a2840d023e018c085840700e205e40e281e315da0e1c06a81f283c704c46ec8036838b018c038840d010e002c2d2858d038a025407b8af1135615d42ff834f08d5071608f800b0b4a018c1ef858d03e607147cf8475038e3d9a0e2c203202e04c416a826682f3042c22a811f010e002c2d283df0b1a16f44b086ef0876380c7b341458822138209fce0b058e09b2059ce030929021e0058233046a021c0a2840f027e012c059413f801608cc11a8087028a04fc2958411081e135c0d6840d003a15dc2d2824700c60f7c2c681790bb23e5c1e78e0b02fa28f4009893501760d940f1417d8352099a0bcc00b046608d40438145081e018c31480b2828b018c1ef85170126062c0268e82827f103c005841109c23c5442084510edd037655d8a8b14de181c55b40b3810e1034005823308222a54788801d044e0f7c059840301f6042c1008acf14220d246c48da30c4d02ce119845501650336270890c810f103404340c5835a135c51b408788222a542bb8063010e1c045678953067624ea043c40d111e08cc0058087016705e432a40878aee173c2e6858d01660b0420880870466002c20780c507c603346d98262819b08dc11a823304ba0f3c2f28acf144e284444540c5810e16342e785cd0aee02cc11a840f058208dc119857b001616941ef80c5202e36cc05d82631e6e20d42038b9306ce0962059c233001605f40598654810f0b6473a400b828a002c04382e68017021c0a28237001608d4066802b021a16ec28a8aed06b610340e2806301aa07cc04480bc81ab0b6c13340cd801610040438145046a08dc2bd866f0055021e0058515009e0134023840d010e103c22984a707320d4c06e40878822103c005804d008e) (ReplayFast.packedGroup 6 0x9446498c9b0a7e3272032c06517c5022604a807900f6022404580b90f861f5c3f389090a120a0c31286810aa62de205cc07900f601dc06686ab174e03743de408b8112025403c807b01161f9c0e580c50fdd022e0e5807b01721f5439b87da8113056422580df021a0224047809500f203a4080811f01162eac66d408b80f201ec1e383c50f921ec4141867f0d061a1c39c84eb1bce1f6c3be84d50115047e04a811f078a048614e87b0823f0a5c2c5807900f633840f881ed0c56296c6688ce50a7a33642d98ce2821b0e0c708410180f21ef43d7850901e70a143cb40e98896072c11185e705de116425583ed1f2603a43de80530f8d03a603d80e90fb61e942cc829f1e0d03a65f180530d563c843d640df8896056404780950b1601ec3e187d70a12037c07481cb04460bbc3f784330a3e13ac7c986870f561cd47a140e98896037c3e1865b00f201ec48482830cfe1a0c343873909d613943f7877d06be122c0e486b50e5611643f6864f0f55037e3e1807900f62db4220843f07de0fb422c84ab0ab2242206ec7b10faa1acc14140cd80f2391c06687c105061ed2066c6c300f201ec21440c589d61bcc3528b59015102e605c80530fd502e603c807b08521b243338be2816702cc05ac07900f601dc5d386ab1c8e014c3dc82830f8d02ce03c807b0f7a1f6c27587370dea1f54341813b05061ec2056cf4f028d021e64385e1191d01c603b81e70a16351a035c34703cd013e6f4865a809b013420a8780809b0134027878100d6021c03884110e8501c6043807100f601e421485eb0b1601e403d80770d921b3433386490d060a943e784110eb61ecc18a8ba70fa5021e03c807b16b22ef43648687010e20340808751015a1e6c42288f116d21e82056c07b00f2366c17b84170f31021e03d807916b21b1c35d8fdf004101ae2f5858b00ee1e7c3a28411082e1f743e6837b0206021c3da80bf0f5202b403587d51aa21d72056c07b00ee02ca043cbc90f9d013e02687f10fce1044475893f0e92040c5de404d809e008402680bf0bd6162c03c8077010e0dec2b08aa5089202b420b80b5020205343218d950d7636ac1fa855f04821e6417b879a816b01ec03b87510eae1d6408180b387820bdc1fc8fdb06f102b603c807711d61eac20c875e810f013405f85eb0b16104403b879d0f4e0dec0358aa50eb501362f5858b009a021c05684110f6502b63ca807900ee30041bd8aa50ea5021e28585090f0e2bdc3d8404d8bd6162c03c8077010e0dec552804d11d61d4420b880d0f3204046018c1702a5013603c80770f9e19fc34086670c8e2e043af8be3050a142c0264087810e02a6208893e810f01c43e7867f0cce2f8c20887cf1c8e01e43e9828506822bdc285878e80e310443ce4067981e19fa032c6951c3d014e03d8077174e2f0c275404f8f461624029879100ca1704332804e80cb142c3c840538b1201ec0298b7d0ff1014e03c81cb0f760a1428387f6809f01dc2d587f6809b1d6457b874e808f169c0304045995633040918c3e805316246c44027881a05ec00ec01d08aa018c013840f005216840b1809507be393c2068411001601c46f2850d024225f472c84e1030500a6208800b04ee115401383df081e00740318163012a00a4727861d081a10441e78a3b018900a622a8063081a10442c682ed0bde0f7c0138e4f081e1154031801d02c602542c682ed0c3a1034208800b05b20f3c0e584df0951009e0138401081a115420781cb0052145c7ea80468053009c08483df00c6007452784ab0822103c206804514220f3c013840100c600741ef8a4f1c82042407d800b0052013429584df00da06b4699404d8b420dbc1784029809a09e42b78028809b05c40e18358808b103c20683cf0016103c2088e410802163c0278928804f10042078e41004e1044005858d008a0ab46e382b301be014a022c401081a103c7208411001601140268517079e014e14d804f84ee0332026c027003a018c1ef8a4f0212013c1b7804c809f002c208840f0536103c2068455080205c402383cf1c82104426f864a809b002c1ef858d0b4218f4701823c808f02541cb8772808b10042068063081e115472080fb0822002c2c6819b04f20f640338cfb188200a418f8cfc8053290c4fb8f351381009e00583df081a10042de85730ad616ec2df8a45006e1ccc37680e707d100760ab83df1c9e00a41f1801d004e103c206800b162a163402285a112fa36343fa813b08d202ec75d8502808b103c206802907c60f3c1ef8e4f05e6104400581ad008a24d4023404592521b744de8a1101722572014c40f07be393c0268307001600a4022804d009e0f7c727841100c6006c07986290b9a2d54558404f8822103420784e1075206a2026c02907be1154208840f0b1a145c5af806f009a2884169404d87be2d7c74b87e4808b00a422a806307be16342df8137008a145c5af8095015a0b4c01c4045809a103c1ef8071081a1044207804509c20ea40be404588aa018c1ef804503e600e40544045882200a420783df1c9e002c2e688db07ca2ac2014c411081a002c58a840f04f2013c1ec8029008a04ec0298ebd1b6a1bc46af8469142214c44364053881a018c1ef8517012a22541338038808b002c1ec8411081a018c03380450a2e02541338db51be9011600582ad0822)) (q (ReplayFast.packedGroup 6 0x40c282404d8a16404201fc1a51b9500960f284e88033115c28985bb06ae057413e83e100be0bfc22f8ae91172064414640178872241436a8b98801b272444e807f12d10006000858f0ef500060268001002e1cfc00680ff0f2d0036000807900ee054c02680170f2e191c026800d002e18143c44017811600343b1400180021d44000804d0eaa162400680710e9d003600b800d0f02006401280a90fce01e403d807716b21b343248b8111d500960068775004a1e042f480190b1601e403d803f009e018c176844d09121f82027c07900ee0df4043403f80a61b3432480630a2a1e04000804f00f201dc217803f17021e6a029c07900f62d64031803f8a2a1e042f4858b0002013c176842f089a1f4a012c00d00f201ec01286f30d4a00fc02984ff0fbd014e006807b1d6e1fa2012c00d00f60094275803f80f201ec3f58b59081a1f8a012c07b0d8613ac1a087f28033000403d80250d921a1c00c84eb0ec1006600c80258f020034000875d00f201ec5ac84110eb500663528681039600fa00bc00d000201e403d80190eba10a43668683007e005c0e58760802f000400680170eb9006603c807b16c618fc36184290c92003403587e8802f01ec39b400d8f02162c000804d001a019c00b844903960d5c1f38e11178a194420880f508b2009400c87bf13e6161c3be87c50a42165c28386fe802f019c02680530f7a2f8c2848667002d021e2c28a6280cf01e40338b630c7e391c1418649001a01ac0e587b680d716147774067801a072c0008753007e19ec15740538f0210543bb400d801a000403d80530ec2019c01f405380f201ec0298b630c8a18fc3438e4709d60a0c3dc4053809a01e43d787c709fe03ca01fc001009a01e43a982830ea900363c08001009e0a3c006803f00a61fbc222837b1e91014e000807b09d61bd43248b630e9900fe03584ff00a600fc3ac406b8ec21f6c5b18b5317c500fe03d8b630c8a19243438088801b013403d800d0f8e13fc2758687002f0c343cb400d87ce005c00684590f021124000804f051e145c7a4800100f601ac13084ea801b1e042248001009e0a3c28b8f491ec610ec01f8017001a01ae3b087ef16c618fc32486471a821b7c34785e3096a11c200bc54f0aaa0754000876116c6192400b403f800201ec01f85df09ce1d846d78b62807f112421d8f630f020004027828f0a2e3d2400687610fde2d8c32486df007e300c3e8403f881e1f8c2c380178b82141c3f9400d86aa1e042248001009e0a3c28b8f4900f613fc2758f070ca60a64453800d0dca1c7a006c0930a2e112420d8f990606023453040018f02013420a8777010e02cc00b80010eea003403c807b0f0a02b43c9400d853e01e403d84290cf2291a000c58b015608cc2df800d010e01f427c80010512102400080ab0b1616fc1bd8291007d0036055800106f60a442df858b00f601dc0068c99007f056c57d400d82b2000603580ab0466091c05080a500f201ec5ad800119520fec66b825304aa067408c8ccf197e333411d8c38800301ac05582330b3e005c14885bf0b1600040b184571d7a0d8a000c0b90b1602ac11985bf0b3e3acc00b808700fa0744015803f0122012c6ab80b5001a000403c8c3519aa07d466c40b980d602ac09b8a6480d7021c07d806a816b162c7598d570b6e105c0de4065820624fa00bc0ab010e01f400b80b300ca200414c87630ece1dc42c485110e2501ae03b87630ece07a43bd40658156021c03e8017016602d4032893f0f1a1eac2c38a8d04323e52032c06b0f061e2c2c48064816b04ec52e829107c2123c527823880d701ec03b806b0a16079c3318695174e0c343cd406b80ee01aa059c087015601f43c487c301661f0400b87bd0a221d2c3cb40b38f86021c3c4879700f201ec056c6050d4a10a2055c08700f21db40458787157e1e0a045d00f00ee19740f3408989da15442e04087811602ac044808707f6373c059859d08160fac0a340878b3a02ac045889b0b162eac0438d7f1e1602b42dd8674810f02cc044807900ee021c64640b3811602ac04483b70b3a162c03d8077162e0fec0a38d7f086a00942bf846900ee01ec05d83bb03b602cc3be40ab8116022405c80b5076e022404580b9052e02d422b80ab018a058c0e589e701da033460680e71dc903367c98ebd1e8103160e381370112022c05c82970b160c5405580c5106a29cc33e40c5816a0e040e58f310dd902d6055807b00ee39b41fd81cb038e070c1f28e61193e32946ad80b48173022c05c80c503963cc41b440c583963fda05ccebd011201dc03d83fb0512327c0e5808b00ee01ec7578469194a02d62f08ca281672c740dd8c908117022404581cb1d7a104409d83fb038602d42fc813b07f60dec7a68fe3016502d62fc80ab06a20d5420880b3034e02f46df8417061102ce2258297027617e4250843d1b9615f40f982071d85022e208808b01121b940598517052e0d5c0a088a31cd902ce05980790fe61ee441d88f0816701ec5be408b8822022403c8077020203140458bab190e04841fd807900ee02d41e2835d134e322a045c4110202031405980b90115031603c87d7121224fc28482830b0e256a05cc4370112112c2c583dd00f601dc2da8c988117266c1af844b1482022409c85bd00ee072438584f9074a099c7fd823d1dca) (ReplayFast.packedGroup 6 0x142b285630b1612dc270831900da016c03a8bf9006a01ee0bb8e950c22325203ac53f007d016e00f8f390b16306c5f981fb00b62f5413b825304ae2f9c0b58b5680db007c2eb85d301f207cc769806d1716302c01989db192901b629f8b91182600cc64a80558d4e17c201fc01f000a00c45e38bbb178200fc5bd801f15b200cc0028bc117760c8c00980c909460cdc5dc8b3302ed00fe00f858b01f237fc0cf8bb9161607743754031803e00c456c800517820cb400984c309462eec1a1832d003e03e45bd8205073e3cba018c4c309460014018854517fe0c94009834301f2007c79c85d70b16174c5c580331676302c7698b1903e6077c55a8954806300142a28aee800b001400f85d70ba600fc03a83b5042600c40f980d1017900c601f806d00aa00c426185650ac615a42b38d9116ca3b2c49b847f1bb6162c0b4806080eb00c426185650ac6162c03a406d8062130c2b285630b1601b403ac4b7099101b601f8213034d01567428030807f00c426185650ac603a2018c005003e00c402a831906660cf401e8bf715ea2f1c6028c950c1237cc2fe8acd09460eac1d68c1f1596308a018c03115ea0cf479540318062128c00f85650ac600fc02a831906660cf425e8c051f0a2fdc5e3821305c2031c57986091be60c441d581a7183d01562c5858d08fe107a01fc0050b1622bc5c7403188fe00fc0028031079e26cc18c85331e5a01b2018c005003e175c2c585d300aa07cc1c683830062021401f852b000a162c18c84d900db007c57a8bc7171e2fb460f8c23018e00cc0fc816f075e01ea02ac0550aca162c2e9806d06d60e0403a80858026135c2b640758aca01542e9806d06d60e0c1b68005003e0c647968af5178e2e3c58f8a5f010901b601f858b0a5613645f68c230bc2307a02ac36d007e001400f858b07360f2c00984d700da2bd45e38b8f17da307c01780c303be01540fc816f01c500fe1d98005003e00fc01e8f2d17ee2bd45e38b8f018e036c30f847d07aa0c641b680690c1638e40428b1f070630440e08c04807b0364571803d15a100fe2c5803f066a135a01fc005003e2bd45e38b8f018e00cc30f81a708fa0c644d9806906da0e343058b1f1c720212002c0e7000900c62b285d3152213ea002c005098603742b28563007e00c403a84bd1bfa03d459140759d0a0012018c0dd000a00fc03a84c3063215942b1803101da2b2201fc4c30aca158c2c5858d099209d47c284bd01e60ed40db824304f500c601f810100622cd2080c4c30aca158c076cdfd01d312f4742403f8b1609dc08a858b056e208c091803f003e162c59b8b29164e18246f985fd0946132201fc2b7098615942b185690b1637f425e826d12ba2ec41da872e8063048c010400580ea0c6406e85d50bae172c2e980e901da2fdc01a8031035600145ae803f01eb095c6ed403f803e2f1c0638c050aca158c25e8baf03fe308c1da820e8063007c5e380c70b1a00fc08781dd029232543058e39010207bc58f4005803e2f1c0638123006218247048005048e046a002cc0501e6001478b8bae800b048c00f8bc7018e00c43048b11183e38240708005022e308c5658bec81e715942b18f85098e12f2076c33d00e903a603a833d15e901d60098f2b00e9037606e8bcd01cf014400f85d70b1a174c0cf885303460c2c1c6803881bb065400f858b033e2ed456e803501ba2f6c27084d90632128c5e78c950c1237cc2fe40df83ee06c464a40dd803e2ed40ee858b0b1a2c9c6a6860b0a8238e406e82b712b2251417e872312761afc4468095161d037600f8bb50a82162c6a6858b0c42037442f858f0396242a06ecbfb1201036601a8033170501b6036871b00eb15b403a8ef115cd01d618e832515c501b658f8b13064a2b1202bc58b1275007e06c85630ad201d400f8e790592036200fc07501b215a402b807504be095c036801f09622f745e585e1080e2f6202bc2d505922f4a00fc0d905aa01b403a80d90baa15942eb85cb0b1616342e98bdb056e037410f8d4d07522514296882302061bdc0878f4d023a015c00f8b4f124103762c5819f09e101d606280dd00da15942b1858b04ee01d477d8ddb160d01d603a85d50bae2c5407381ed02c5037610e80d880eb17542eb85cb0b1616342e9810f01b901b62c584d90b16132403682d517b501b62c584c904e601d421585630ad201b470581cb1d0e27b2036c58b0a5601b461140758b1e01d4742858d168e1c3c54f83f31c5901d62c584c900ea18ac2908c2280eb164c2b285d301be080c271821706d6304427d839b0a3614cc60c8c0505ca01d42d486970e2a2c24301834d06e2152203acc051832351431c83191e9601d45fb40df90be14ac611852110be14ac611858f0a3e2af206ec2750ded03367a58012818b162c0cf858d04ee2dfc4aa84f3098a163c4a089b911d902e66e588aa802f116c00b40b585a23092059c0c303be086a056ce551dae300a055c9df11e102a6365850b1319029628584ff12e5028649a8012813f14a44754093833e1332048c9eb1caa2292046cda30abe0c5a045c51f153102262d381e10d090056487890b013e2332000c0010029016e000805a810f00046b0407b8002183203cc0011d9101de0008e1280e300046e640678b46282c4d684b680bf25bc2414053952e22f408382a0809f)))) (q (q (ReplayFast.packedGroup 6 0x2f1409488c5054a21e2019c58f100e014c5d6870f0e2e19b435c86a900660fe41fa8e3d05e60f6c00083bf10be0142029c58f141e23046dc893e80a316441f383c7031e10c422c8bc5015500fe01685a7003a107a016c173007e217c01a802d00a2198407f802080a300fc381402d90be163c4508b470e1e2b3c33d85ed005a08c4452403f800a17b4149842d05d900d62c788ec8067273c7298a008023167c2dc4001807e00d4000836d00660144009841100220f041e7894905f2133c182866a802300d401984110042000402880530026281c475893f0452040c17b8e348003015402b803300022114010805f0a0e014400984cf0021017e02989d514122aac3608a9680b715bc009405780a2004c02a8a790e3a2a0a02ac4110065014e4a480010066014401f805300aa00fc2c2800102e624cc19d894680ab115c4258e8d0739014e283819f12de014c01f800102e600cc01f826f00a2004c1e7851d19d1014e4b78033007e1da42618001108a0b5a028c417006500fe48b88e9129200fc77a8a930d1500fe4a4803f00020074010893d0a0e0a1a01fc993004200cc20b84110026017c4c54035882a00ce019894c80630f0c009400180020082011c2fb002500060198023000200c435840238046033c45f8a5513ae03fc7d78a4d141a28e455680350a0e00ee389849916dd00c60118031004e00ec01f8035955a00d40118a5511d203fc4278996807f00d447480ff0b22163c01f84bf0df63a3c6d080b714ee299c3878717045a08bc29386410c660494326816b00a2052a018c0350076008c0978031136a275c2c88da10e1e1c5c0cc8b430c8218cc0a7812502ca0394028c26b026900c601d8031129900f627f808c806300d42c88bad14ee1c3c38a803109a209141718a2f1316072c54c808b1ae900c601a80b700620adc54d8a96806b00ec44c88bf007a00d479d88b4807b1034000403b882a0002008c8ff127900060118917002200044d789cd00761a2a008c001110a004451a829d0e8221ba008c5890a0e0b0c4834001928e221401e802311d2245c1148599053e3ebc79a8e9316d60e441258601020a03f4346868908ba01640c086771a8209347a180010a46004201ec8f9110a008c01e88e90b1201444bc80230396294c0ec8a5080a323a401e88d50b1208cc0e589490a0e0d0403587130ca6192414c8ec302520a941048870807b008c01e89b5009a16144ea403d807a142c2c4862d0d163bd401fc02314a100f60118389122d00b600283bc8047008c4a6802d056e00f411982a91ee6001c79e85a504da364400583f316a100f601e8023129a00b42d6870f056e2b0c365850b146a264c005822b00a500f6011894d005a16b4387803b8d962752011c021082e10444748013127a008c02786d5180500d607f8103116900b6019802d129900ce2c789488063227c7b589fe805b105420b8013082200b447588bb140e24fc11489cb05f62aa2016c411005a23a444284170026300c05686d5009e27fa016c411082e004c406880310ce20f411489cb05f621ba011c415128d007e2458e1a800b00146b58023005a001400f85d50bae162c2e9833f067204640f9839912aa0dd402b402d800a034c00f85d50bae174c0118691023206cc55c833f0731008e74680058ba600cc0ce85d5000a06140d18051073200b40cf81dd006a00c400f858b0db600f427a802315de2b14571854500762bd430b8ae68047174c2ea8399094616342c0802317522fcc0fb820b063201a406f860f0cd23da410d40238946008c5ce870717e1008e25180230c12182c6f98e3902ee00ec589403d803e2f0456c8b0b17720d140114033803e00f45bd8ad9006600145e080350946374c5dd403d8b1600c401a84a3000a007c2eb85d3007e01545778ad50a8a3c0c57a865909c200f474a831903e62b9c6fc817715d5015601a858b006200fc2518005003e175c2e98f3900aa2ea42a28baf09c200f418c81f317422bcc3048df30be205dc5d28ed31739015601a858b007e00cc2518f031bf6182464a8b1b00d900fe2518031000a2b445bb8055171500f601a84a30b16138418c803d098600c4002801f14da00fc56c8b7b172a3ce40d78af312aa165430483d11bf63b0201fc4c3094614fc01f8ad116ee01563838b84807f032c2c589551b8a0d2c0fc83a102de01e456a8033010d00f60188005003e2bbc5d48bc117163ce40df8f02806b00c4002801f0b1613642648af5178e30645d78f3903ee14fc61180cd063214bc6088035171e18c457982470c1e09cc33482b5043607740624035833e06740ee8b1f01823a2c1b940319c1600fc018800500aa00c40368035007e001402d803c80db00142c5831909c23d2a02dc19f0946016c2588c19180a25c45c7405b8b16018415a819f0946016c29f8b910066374c603405b98362ffc5c581fb00663254304860f1be619a46fc80b318163b4c58c403d8b1600d40cf803f0062128c002806d0962138401e831900b62ffa036cf4b0686004a01ec03d094615942b1858b096e138418c853f180e01ec5fc4035807e00c4002803500ab2bd42588af90a7e2bba01ac03f0062001401a8bff180a12c429f8c06806b00fc01884a3000a007c2eb85d3006a12c460c8f4b00260d0c07c81f3171e3b4c0198c9500aa304201ac03f0946) (q (ReplayFast.packedGroup 6 0x3f540af8396808700742078513081a3cdc05d81d6806b104400e80608067009c207840d079d009e0138411081e1382013c4110006010a00acce31a62108c697400d985e32f40a18cb88017317c2118c62800f3414624814d1a19000e208800307be001c2e385a500a5000e00384530016037c54a8455001a065402481a1081e03bc22a800b08a6113431b80030d520364019809e801b001c229800b01be115454a80eb002a04a431b80270c8e03bc0a8814f01fe003200ac00708a6002c22a809d002900ce0768472804f11540058453004d005600384530016037c22a80eb002a009e0598027019d005600580e70029009e0688197004d005600384530016037c22a80eb023a176c00a80b901b6009e06a816c802b037c54a80eb002a009c119828b1ee60a6405880d2804f033407780ff00fe365c7bb401581be04b464286210019001e20880350066002c0b9840f012600cc20783df000e032c005810b01f6169403780150262009c07383a909c233aa00ac2d900e20052019c00b0196001c20680eb07be00cc0c480ae806703ec05c80cf01862a145e880dd01be00cc062812502260452003c40d00120f7c04780cb01f6103c04c8249000e05ea04cc00b01c608cc0758a1b0146039c1d480988197104406540d5881e03da065c40d0016038c07585a507be103c20180f905e6035405c80cb027603940c180c3041a03a435086d502ba3dc404180f316be0f8c447803f09021b82074c6e3131e1d1c55380f301d2028c1f183f081cb02e4072847317d61b5a06ac0af07be062407540098012048a049c0d5075205da00fc277012500260c280fd001209dc07e801f09921364049401f81fa061403e800902ea007a0c2c0fd02e601820c1c0fd016d05de27083cf01ce067c676412380c203f60e580fd01d502f608d8001024602f20aac1771a29026624284e30cbe02642378ae080ff36f403f8154818b04940b2407f818601fc0624181909a21720bec40d02e6105413a40d981b203fc068417998ce287461e41779a2e108c66c416f8c26054c30a400380062cac006416d8b0a08fa0b4c14b1a31023e2d2808e82cb046c02c4013865e004a0aec3310025056618d801282a70c84009414d863e004a0a5c3230025051e1948012828b0cb40094143864a004a0a0c327002504fe18e8012827b0cac009413b878e004a09cc42108d104de2108366826b10840a34001887a0002097c441000104ae2218000824b0d5c000412388ce0002090c13b0001047e2258000823b111c000411b87ce000208cc5bd0001045e27f8fd88067144c01941159c2211a2086c5070ab504162ce86ae8203141c075408988b2022207ec987014503e6267801281ef0be400940f591d624242ae862081e703640cb80da81db0f0400940d38e26034a055c9d30025006600c80aa81d700644ac401580320052049c0190125027e00c809e801b006400640e980322572073c01912a9039600c83f681c7006442c40df80321b3a06ec0191f71036e00c898881b300644e440d380322922068c0191165033e00c8892819b00644d840cb80322672064c0191425031600c8a2c818700644ba40c18032243a05cc01912d102de00c88dc8167006444e40af803223ca056c0191289028e00c895e8133006428f89a4812b1284000408f8b7e08cc01f408988b6023a01ac00b00c100665d687110a8e00644ab81cb14d900662c78035121600644a08f6b1e763e6c44480fb159e0a9c53640198b1e0064207800b0112236200cc58f081e0062047c30f000101c614a845700f5016621d80008073081c57f403785ee004a00dc0390b8a0a5400d81f3023200e42e28295003639fc0f9808f0fca07742f981310b9201640fb85bd0b760ad41628099006e11e41b38ff71c862e7c1cd80708037171401c863b052a16ec2df80951d06006c7ab40958232028a01ccd6b026216f42dd8295058a00dc16a8095002600e407b82cb135500e616a8295006e171c2de85c50b7616fc01c8f4f1cfa22aa04ac5bd0b7617cc04a8ff506ce18541dc853f0c3102562e385bd0b7616fc20780951e9e02e2055ca3317a22742031c09500c6145c01c81f314e61b1441a40a99a0e340c2118cd2812f30dc2118c52812307f47d540738a2e01ca045c10315f900160028408810f00141ee4085800a3aca03dc0050e4101e6002831480eb001427b406d800a22a2035c00503d501a60028e1480bf00146a94057800a188a02ac00501d5014e0028e0280a300143844047800a177201fc0050afd00961278f14802b0054479895912be23742428e710ce20d1c1158197004a17da016c4490001009e0028f9708c100660138019008d009e00c8027003200b44d48019005a2d0c4db402d805a3e245008b43122900b65d68719107e109c4284019806a00b400c8591007e20b45b3403f975a1c3c7cd804f0151006620680130b1e00b400c8001039a07844cc40198b1e00d4009840d175a1c5c35480191a7a300c5074019959e03ec206858f175a1c3c01680350032050c05789e910be0c4a00cc035005a163c336803f0032089201fc03f0e1a2eb201fc03f050227a201fc091004100ce05d8096805b2b3c01f858f005a00d40098bad00661c3c3368864806714ec000858f175a1c3c32085910066114c1f084d3078e063c2188459087a) (ReplayFast.packedGroup 6 0x24bc0018059008e0e1405540c7805e0316048801c814300b404d82331e3212cc0024079812202ec017801d000e018405b80790141030e048802f0186028c00e40c38122136a013c0270255030636a854281570f3c055402d812200b205ec073033e157405e8ce6805b023c06088eb11f608a4010894f000600b2060c091027602ec00340b9833e131405c8ce680ff127c07a407180060046048800d042a02440038065001a3904008807f00e1004662a8d290286347a004c0110011004e0098db4817f004c4f040bd80263fb205dc01301ad02e60098b04816f004c6db40b580262c32059c01304cd02c600982a2815f004c4f840ad8026233a054c73d001102960098fce8147004c722409b8b3e002204cc59d0011025e2cd80088127004c52c408b80262452041c013136d020626a800880e7004c110406980262462032c5b7001101862d88008808316d4004400d8122002402084c31972003409f861d196d013600982708093004c75e401f8026007a021c41d001101062bc8cbc8063004c471400780420244003803101e20d8402d40078012004c20a8db5000600d42ce8031189202445eb8405000e010c2d8830500f2017c0344035802605ea018c08f005f004c6eb402d927e008c49f88eb00ca38d200dc01b128100a609d82e88037004c48a85850682141c02686530e26234c41281cb003308244a14015802624540e588248027002420b80130006023c49f89410a0e006c04e401380260274081802080270024009826f0032142c283801512da002427e80130b6e02742c18985005a024a00ac009002616dc00a84fd1ea6027427f85090a0e00a42c1802d0db500a6004801304de0274014802d0dd228540e589ea80530024009826f13f50066046809c8027002400985eb0209004e004849d013a00642838013003704ec0144013801200bc00c85071d22130c24e8013013a000c08780210036008c0b38caf1cbe21f444380730609006e0048003082a24fa00cc009003210544a740198012127409d809d002622240018941020e006c00c402f82fa004c04e80031009006e23f8013123900660878cb2802700240018173029202742f5801b00f2024451584c3006a006409d8bef08b61b5436b86d90d52025c35686b90d46180c3028117002600bc0458180805f00240a4800302e6006c2f58079012228ac26180350032116c04b8bef0daa1ab435c86d70d461b64301809d0d52181409d811700261b4c6a080bf052a00c431a80f7042e0b7414c8da91401004e09d80031dfe026400980310a1218d41bf8377018e00bc0408b490d3100c64c081cb14f90066004801b02e6000c04880350bd628ac26180bf00f20a5404e893f00823bfc00c869f0d7200c430289f91306166421281cb151101060048173000624fc2f58091003601e40118037150d00660048173000624fc00d80350bd628ac261809d1dfe1af434f86030c0a045c00c882b039621da00cc009012217ac0b9801b00f2006400180651a0a0844659403582e200d404d811f0242070c05e4035823e04840e780bc80370024001809d0b1200d4020806101060cec51288450036029402440838012000c0b980350082018404e85890676020c422801b1e1e105c0544083800624c2020c0350106028c0048173013a16240208d888107002404e8589108a006c41780499b12105c09d403582e624240b980350041010620b8856806b002404e8003127e16242f58103009201047388083006a365427e85fa80c3002404e85eb02060124572808d01060182054c003013a1624373893f02763622051c0090d26211434d4041813a000c03286e9127d00660048417001205c40b982950bd628ac1e78d6307ae16bc22b807907620594051801902c622dc1c7813318490066004817302e2358c2f58a2b0b5e0f3c03c83d708ae0ec40b280a30036211414a8041026630947118018814704d41f58f28811f1054004401b801217ac00d805e80e7113c0048003021e212c039808e813f30ac0a58cb0813b23b400484170006239c011810d0012105c07c88ec813311b4265815c812f04ec76f406580ca23aa049c009002a02d2048c417001100560048417023216ec746846b002a184c09f85ff12c604ca047c003012211ea03fc13d027e316a037c06f028a05040a98c5080df01bc62c815918b901c6696814d18c900560b7846a80170054038807f011e04f40058c3a811f348c2118cdc80ff05140a0809680e301c40a2814118ad01c6631813d1a4d00560bc8839028e0052037c1470296348200cc0190151007600e8c45008700740218d1080c313f401a405392a227340e589088093040c027812680870514686401f82ae05ea00cc3cd029a007a004c003015e002402480ac8013002407e8101011a0062004c009020202b402180c08093040c07740438dce03ba01ac295023e011a019c14b140a32c2013c155079a052c00fcd0f19aa108c685401d803a050c0a98c48803b05a46264001825e3f8c0004009801202dc00e80af0a162cac0cb80ea803b09d4001c411081e0ea42068411003e0074057802701d6103c00180ef0a0e04ec04f8fdd0191007e208840f0006138400f4027881a103c013891d0066009c208840f003a002401a8043009205cc1c08f3701760ed40c940498086114c207840d1dda))) (q (q (ReplayFast.packedGroup 5 0x1e00180070116002c046804f0aae1b54398803d0a0e14e404980890161002e03480078006023c003893f009e1a2c046850b007a014c46b400780060024003801a80131a3c3548473012204ea003c287009e0302002c00500ca028c04780070016024401a811f08ae11540194007811e004c0058007003a00d414882f503a5001e002801d011e01240208007008e16ec2b98066800f0014047802f003a025c2e280070c5e093c02883430011001e047802f000e13f4006800b0042000c287862d0d16009c15c8825139a0a1c470400d8016023c01a8097158e01f2003c00b011e00d4003807d091613bc2964007803a06d427e808f006a002c003802b00061b9403f8e8108b2116c04a400780060014005801d04ae13f404786e5000e01fc740845917be025c7a34007800a0104047800b003a007c00686e5049e171427e8049096601ac1ed806700f6008c70682f30686001a011c08b017e3ef2006c4fd001a0f6c3728024801b001412785c5012e00fc006848b06860c0428c401f800a093c129808f001600d407d801f00e22d6c0118111068601ba012c62d062e1a2c04580bf0575008e00282570b8a13f404b810900aa1b9403f8e8108b21dfa005c0050082023c01a802500ea01240098097009a002c07d8161003e01c40438ec51e2214c412984b90902143c3828938801700140478035004a013414b804100ea012400980370bb2115408f815b00463b140e58039026e01744298adb001500de002808f006a009402080490026021c05285310242008c002804d00ce12ec12b877e804b000c002808f009200d402080b7004a1dcc13f805e801702440054025800a023c02680b7006a0a5c0248097016600dc13f817f004a0bd4028806d0056012c05389a0806f02447468008801b003401b8153028a30b201bcc31029632ea019c6e5130a00cc22d8e80806724fc7c5800707a500b633980ae804f00c404580ad0555008e0248138803b0134002400f84322322004c00500ca06f2002c08f0009001e0c08023006e3eb2002c03500f200bc06180090122001c05d802d0262003c12e8005095e0072002c0050059003e016809b001e1302003c091017602cc003803310ae018c0134033812200bc03c80090176001c059802d048e016c1b0809f008a1c9401989c503f2313c61983a301c205ac03b402780e602e2004c0a3018600b400380270ba20a5c0048081027602f2013c079005e00b404d805700b2098c13288270152101c11a809100b6009c497876b11210166061802f0962031202bc0c3005a00bc09880790142026c0638061010212b4258805704c6209c02d8135080e) (ReplayFast.packedGroup 2 0x165c43f81b90001002e04880070062001c470829d000e023c01488ea8013001c004808312ce142c10c800301061b947de40098006001c0058507008623ac013800f00120aea005c08f0006001c475813b016a0042003c08f000d000608f800b039616fc08d8121025e0214000400b8006005c090802d0149)) (q (ReplayFast.packedGroup 1 0x160018001013a040c2c480230a16141c4c64001811e002c00481cb0006001c475800b003a08cc04c8005001223c457084ff0dca239c01888ef0076) (ReplayFast.packedGroup 0 0x108001013a040c2c480050006022c4a0850706821c4c32980150031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24223 : (runProg 6 (evenMask 217) (s24223,get4 s24223 0) p24223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h79 h80 h84 h85 h90 h99 h107 h108 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4738 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1149 7),(R Z5467 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),(R Z6636 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3333⟩,⟨⟨Z268,(R (R Z4909 u20 20) u84 84),Z268,Z268⟩,⟨(R (R Z1470 u30 30) u61 61),Z5725,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6899,Z2507,Z2507⟩,Z3595⟩,⟨⟨Z453,(R (R Z5100 u20 20) u84 84),Z453,Z453⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨(R u62 Z2777 62),(R (R Z7741 u28 28) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3831⟩,⟨⟨(R u1 Z814 1),Z5258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z6368,Z1951,Z1951⟩,Z2965,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5526 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u7 Z302 7),(R Z4960 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u63 Z1562 63),(R Z5775 u114 114),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2586,(R Z7016 u99 99),Z2586,Z2586⟩,Z3653⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5127 u20 20) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1824,Z6100,Z1824,Z1824⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7801 u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3874⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5301 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1986 7),(R Z6422 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4809 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5592 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2346,(R Z6839 u28 28),Z2346,Z2346⟩,Z3452⟩,⟨⟨(R u7 Z335 7),(R Z5036 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u80 Z1635 80),(R Z5858 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2665 u99 99),(R Z7238 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3715⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5151 u20 20) u84 84) u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u108 Z1864 108),Z6164,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u56 Z2891 56),(R Z4002 u76 76)⟩,⟨⟨Z969,(R Z5361 u90 90),Z969,Z969⟩,⟨Z2041,Z6514,Z2041,Z2041⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1385,Z5661,Z1385,Z1385⟩,⟨(R Z2423 u43 43),Z6872,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3531⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5996,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7383,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3775⟩,⟨⟨(R u80 Z691 80),(R Z5195 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1918,Z6244,Z1918,Z1918⟩,(R (R u57 Z2948 57) u61 61),Z4107⟩,⟨⟨Z1092,(R (R Z5406 u90 90) u114 114),Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z6572,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z3231 63),(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4749 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1165 71),(R Z5482 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6652 u99 99),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3351⟩,⟨⟨Z287,(R (R (R Z4915 u20 20) u84 84) u114 114),Z287,Z287⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩,⟨⟨Z473,(R (R Z5108 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1762 u114 114),Z6052,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7746 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3840⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,Z6380,Z1960,Z1960⟩,(R u62 (R u57 Z2972 57) 62),Z4203⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4774 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z5537,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6726,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u7 Z314 7),Z4981,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1580,(R Z5817 u114 114),Z1580,Z1580⟩,⟨Z2623,Z7062,Z2623,Z2623⟩,Z3670⟩,⟨⟨Z599,(R (R (R Z5132 u20 20) u84 84) u114 114),Z599,Z599⟩,⟨Z1831,Z6126,Z1831,Z1831⟩,⟨Z2864,Z7810,Z2864,Z2864⟩,Z3878⟩,⟨⟨Z917,(R (R Z5321 u90 90) u114 114),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6430,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u44 44) u64 64),Z4339⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4820 u76 76) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z6843 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1640 80),Z5958,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u56 Z2671 56),(R Z7276 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3738⟩,⟨⟨Z652,(R (R (R Z5166 u20 20) u84 84) u114 114),Z652,Z652⟩,⟨Z1879,Z6180,Z1879,Z1879⟩,(R (R u56 Z2900 56) u64 64),(R Z4023 u76 76)⟩,⟨⟨(R u85 Z1056 85),(R Z5371 u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2052,Z6532,Z2052,Z2052⟩,(R u126 Z3199 126),Z4471⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4862 u76 76) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1391,(R Z5681 u114 114),Z1391,Z1391⟩,⟨(R (R Z2451 u79 79) u127 127),Z6884,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3550⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R Z6004 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z7526 u28 28),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,Z3782⟩,⟨⟨(R u7 Z720 7),(R Z5206 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u69 69),Z6264,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2953 121),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u21 21) u30 30),Z5423,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6584,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3302 126),(R Z4627 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),Z5490,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6666,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3359⟩,⟨⟨Z291,Z4927,Z291,Z291⟩,⟨(R u126 Z1536 126),Z5745,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2550 121),Z6965,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5115 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u62 Z2792 62),(R (R Z7752 u28 28) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3860⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5275,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1971,Z6398,Z1971,Z1971⟩,(R u63 (R u57 Z3019 57) 63),Z4247⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4782 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1248 57),(R Z5545 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,Z3433⟩,⟨⟨(R u71 Z319 71),Z5000,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5830,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2646,(R (R Z7130 u28 28) u99 99),Z2646,Z2646⟩,Z3675⟩,⟨⟨Z615,(R (R Z5138 u20 20) u84 84),Z615,Z615⟩,⟨(R Z1844 u44 44),Z6134,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7846,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3882⟩,⟨⟨(R Z942 u20 20),(R Z5338 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),Z6446,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u108 Z3114 108),Z4379⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4832 u76 76) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,(R Z5626 u114 114),Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R Z6856 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩,⟨⟨(R u71 Z364 71),(R (R Z5061 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u80 Z1644 80),Z5974,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2680,Z7348,Z2680,Z2680⟩,Z3756⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5174 u20 20) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1899,Z6200,Z1899,Z1899⟩,(R u57 Z2935 57),(R Z4059 u90 90)⟩,⟨⟨(R u85 Z1067 85),(R Z5380 u90 90),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z2078,(R (R Z6544 u28 28) u99 99),Z2078,Z2078⟩,(R u126 Z3203 126),Z4499⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4879 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5696 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6890,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1706 u99 99),Z6012,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u85 Z2752 85),(R Z7592 u28 28),(R u85 Z2752 85),(R u85 Z2752 85)⟩,Z3806⟩,⟨⟨(R u80 Z798 80),Z5220,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1927,Z6276,Z1927,Z1927⟩,(R u121 Z2957 121),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u85 Z1112 85),Z5441,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2136,(R Z6602 u99 99),Z2136,Z2136⟩,Z3317,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1197 56),Z5504,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 Z2280 108),Z6682,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3380⟩,⟨⟨(R Z295 u69 69),(R Z4944 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1553,Z5764,Z1553,Z1553⟩,⟨Z2579,(R Z6995 u28 28),Z2579,Z2579⟩,Z3645⟩,⟨⟨(R Z515 u43 43),(R (R Z5120 u20 20) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z7761 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3864⟩,⟨⟨(R Z885 u20 20),(R Z5292 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1976,(R Z6412 u28 28),Z1976,Z1976⟩,(R u63 (R u57 Z3031 57) 63),(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1279 121),Z5564,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u71 Z329 71),Z5019,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5845,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7153 u99 99),Z2661,Z2661⟩,Z3708⟩,⟨⟨Z632,(R (R Z5144 u20 20) u84 84),Z632,Z632⟩,⟨(R u108 Z1859 108),(R Z6144 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u56 Z2881 56),Z3886⟩,⟨⟨(R Z964 u84 84),(R Z5348 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z6502,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3119,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1376,(R Z5639 u114 114),Z1376,Z1376⟩,⟨Z2401,Z6861,Z2401,Z2401⟩,Z3506⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 Z1651 80),Z5986,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7357 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3761⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1908,Z6216,Z1908,Z1908⟩,(R u57 Z2941 57),Z4079⟩,⟨⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5397 u90 90) u114 114),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z2082 u120 120),(R Z6558 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3207 126),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4890 u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5709,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z6894 u99 99),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3589⟩,⟨⟨Z436,(R (R Z5094 u20 20) u84 84),Z436,Z436⟩,⟨Z1724,Z6026,Z1724,Z1724⟩,⟨(R u85 Z2764 85),Z7725,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3827⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5239,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R Z1946 u46 46),Z6352,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2961 121),(R (R (R Z4166 u20 20) u84 84) u114 114)⟩,⟨⟨(R u7 Z1137 7),Z5457,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6626,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3322,Z4715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4743 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5469,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2187,(R Z6644 u99 99),Z2187,Z2187⟩,Z3335⟩,⟨⟨Z269,(R (R Z4911 u20 20) u84 84),Z269,Z269⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z5726 u114 114),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨Z456,(R (R Z5103 u20 20) u84 84),Z456,Z456⟩,⟨Z1756,Z6040,Z1756,Z1756⟩,⟨(R u62 Z2780 62),(R Z7742 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,(R u62 (R u57 Z2966 57) 62),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5530,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,Z6710,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u7 Z304 7),Z4969,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u63 Z1563 63),(R Z5777 u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,Z7024,Z2613,Z2613⟩,Z3654⟩,⟨⟨Z548,(R (R Z5128 u20 20) u84 84),Z548,Z548⟩,⟨Z1825,Z6102,Z1825,Z1825⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7803,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3875⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5305,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1987 7),(R Z6424 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4811 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1312 u28 28),Z5596,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2347,(R Z6840 u28 28),Z2347,Z2347⟩,Z3454⟩,⟨⟨(R u7 Z337 7),Z5040,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1637,Z5864,Z1637,Z1637⟩,⟨Z2666,(R Z7248 u28 28),Z2666,Z2666⟩,Z3733⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5153 u20 20) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1867 u99 99),Z6166,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u56 Z2894 56),(R Z4011 u76 76)⟩,⟨⟨(R u85 Z1051 85),(R Z5366 u90 90),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u56 Z2042 56),Z6516,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3195 126),Z4443⟩⟩,⟨⟨⟨Z159,(R Z4852 u76 76),Z159,Z159⟩,⟨Z1388,(R Z5666 u114 114),Z1388,Z1388⟩,⟨(R u107 Z2428 107),Z6875,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3533⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z7390,Z2719,Z2719⟩,Z3776⟩,⟨⟨Z703,(R Z5198 u90 90),Z703,Z703⟩,⟨(R Z1919 u69 69),Z6252,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2949 121),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z1095,(R Z5410 u90 90),Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z6576 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5484,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6654,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3352⟩,⟨⟨Z288,(R (R Z4917 u20 20) u84 84),Z288,Z288⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨(R u121 Z2544 121),Z6927,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨Z484,(R (R (R Z5109 u20 20) u84 84) u114 114),Z484,Z484⟩,⟨(R Z1763 u114 114),Z6058,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7748 u28 28) u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3854⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5269,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,(R u126 (R u121 Z2992 121) 126),Z4211⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4777 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1242 57),Z5538,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u7 Z315 7),Z4983,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1600 u79 79),(R Z5824 u114 114),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2632,(R Z7118 u28 28),Z2632,Z2632⟩,Z3671⟩,⟨⟨Z606,(R (R Z5133 u20 20) u84 84),Z606,Z606⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R (R Z2872 u120 120) u127 127),Z7815,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3879⟩,⟨⟨(R Z938 u20 20),(R Z5325 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z6432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3093 u28 28) u64 64),Z4343⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4824 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),Z5609,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6845 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R u7 Z344 7),(R (R Z5058 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1641,Z5960,Z1641,Z1641⟩,⟨(R u56 Z2672 56),Z7285,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3739⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5168 u20 20) u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4027 u76 76) u114 114)⟩,⟨⟨(R u85 Z1058 85),(R Z5374 u90 90),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2057,(R Z6534 u28 28),Z2057,Z2057⟩,(R u126 Z3200 126),Z4475⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4866 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1392,Z5685,Z1392,Z1392⟩,⟨Z2454,Z6885,Z2454,Z2454⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),Z6006,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u21 21) u61 61),(R Z7529 u28 28),(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),Z5209,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1923 u69 69),(R Z6268 u99 99),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2954 121),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u85 Z1103 85),(R Z5425 u114 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6592,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3303 126),Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6670,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3372⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨(R u126 Z1541 126),Z5748,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),(R Z6982 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5116 u20 20) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1789 u43 43),(R Z6074 u99 99),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2806 126),(R (R Z7753 u28 28) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3861⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5286 u114 114),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1972,Z6400,Z1972,Z1972⟩,(R u57 Z3020 57),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4785 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1274 121),Z5549,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R Z6754 u28 28),Z2332,Z2332⟩,Z3437⟩,⟨⟨(R u71 Z321 71),Z5010,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5833,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2652,(R Z7132 u28 28),Z2652,Z2652⟩,Z3677⟩,⟨⟨Z621,(R (R Z5140 u20 20) u84 84),Z621,Z621⟩,⟨(R u108 Z1855 108),Z6136,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7848,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3883⟩,⟨⟨Z943,(R Z5342 u90 90),Z943,Z943⟩,⟨(R u71 Z2012 71),Z6448,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3115,Z4383⟩⟩,⟨⟨⟨Z87,(R Z4834 u76 76),Z87,Z87⟩,⟨Z1372,Z5628,Z1372,Z1372⟩,⟨(R u126 Z2391 126),Z6857,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5063 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u80 Z1646 80),Z5976,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u56 Z2683 56),(R Z7354 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3758⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5176 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1900,(R Z6208 u99 99),Z1900,Z1900⟩,(R u57 Z2936 57),Z4067⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),(R Z5390 u90 90),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z2079 u120 120),(R Z6548 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3204 126),Z4515⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4881 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5698,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6891 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u85 Z2755 85),(R Z7596 u28 28),(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z3808⟩,⟨⟨(R u80 Z800 80),Z5231,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1928,Z6284,Z1928,Z1928⟩,(R u121 Z2958 121),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z1128,Z5447,Z1128,Z1128⟩,⟨(R (R Z2157 u44 44) u46 46),Z6610,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3318,(R Z4679 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1203 u20 20),Z5511,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2282 108),Z6686,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3382⟩,⟨⟨(R Z296 u69 69),(R (R Z4946 u90 90) u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1554,Z5766,Z1554,Z1554⟩,⟨Z2581,(R Z6996 u28 28),Z2581,Z2581⟩,Z3647⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5121 u20 20) u84 84) u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1819,Z6084,Z1819,Z1819⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩,Z3866⟩,⟨⟨(R Z887 u20 20),Z5294,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,(R u121 Z3046 121),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4797 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1280 121),(R Z5573 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z6774,Z2342,Z2342⟩,Z3446⟩,⟨⟨(R u71 Z332 71),Z5029,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5848,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u99 99),(R Z7156 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3710⟩,⟨⟨Z635,(R (R Z5146 u20 20) u84 84),Z635,Z635⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,(R u56 Z2884 56),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5350 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6506 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3155 121) 126),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1379,(R Z5641 u114 114),Z1379,Z1379⟩,⟨(R u63 Z2404 63),(R Z6864 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3527⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5069 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 Z1652 80),Z5988,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7365,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3762⟩,⟨⟨(R u80 Z682 80),(R (R Z5183 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1909,Z6224,Z1909,Z1909⟩,(R u57 Z2945 57),Z4083⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),(R Z5399 u90 90),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2083,(R Z6562 u28 28),Z2083,Z2083⟩,(R u126 Z3209 126),Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4899 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5711 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2488,Z6895,Z2488,Z2488⟩,Z3591⟩,⟨⟨Z440,(R (R Z5095 u20 20) u84 84),Z440,Z440⟩,⟨Z1726,Z6028,Z1726,Z1726⟩,⟨Z2766,(R Z7733 u28 28),Z2766,Z2766⟩,Z3828⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z5243,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2962 121),(R (R (R Z4167 u20 20) u84 84) u114 114)⟩,⟨⟨(R u7 Z1139 7),(R Z5458 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2166 108),Z6628,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3323,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4744 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6646 u99 99),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3337⟩,⟨⟨Z270,(R (R Z4913 u20 20) u84 84),Z270,Z270⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5730,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6918,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨Z457,(R (R Z5105 u20 20) u84 84),Z457,Z457⟩,⟨(R Z1759 u114 114),Z6046,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u62 Z2781 62),(R Z7743 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5262 u114 114),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1956,(R Z6374 u99 99),Z1956,Z1956⟩,(R u62 (R u57 Z2970 57) 62),Z4195⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4768 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5532,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6712,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R u7 Z309 7),(R Z4973 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u63 Z1566 63),Z5781,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2619,Z7026,Z2619,Z2619⟩,Z3656⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5130 u20 20) u84 84),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨(R u63 Z2836 63),Z7806,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3876⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5308,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1990 7),Z6426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u107 Z3060 107) 121),Z4327⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4813 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5602 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩,⟨⟨(R u7 Z338 7),(R Z5043 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1638 80),Z5954,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u56 Z2667 56),(R (R Z7250 u28 28) u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3735⟩,⟨⟨(R Z650 u69 69),(R (R Z5155 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,(R u56 Z2897 56),(R Z4019 u76 76)⟩,⟨⟨(R u85 Z1053 85),(R (R Z5367 u90 90) u114 114),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u56 Z2044 56),Z6524,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3197 126),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4853 u76 76) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨(R u107 Z2432 107),Z6876,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z6000,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,Z7391,Z2731,Z2731⟩,Z3778⟩,⟨⟨(R u7 Z716 7),(R Z5200 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u69 69),(R Z6256 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2951 121),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1098 u21 21) u30 30),(R Z5413 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5486,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6656,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3353⟩,⟨⟨Z289,(R (R Z4919 u20 20) u84 84),Z289,Z289⟩,⟨(R u126 Z1530 126),(R Z5739 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6929,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5111 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1764 u114 114),Z6060,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2789 62),(R (R Z7749 u28 28) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5271 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6392,Z1963,Z1963⟩,(R u126 (R u121 Z2997 121) 126),Z4227⟩⟩,⟨⟨⟨Z35,(R (R Z4778 u76 76) u114 114),Z35,Z35⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,(R Z6741 u99 99),Z2325,Z2325⟩,Z3428⟩,⟨⟨(R u7 Z316 7),Z4989,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5826 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2640,(R Z7128 u28 28),Z2640,Z2640⟩,Z3672⟩,⟨⟨Z609,(R (R Z5134 u20 20) u84 84),Z609,Z609⟩,⟨Z1837,(R Z6130 u28 28),Z1837,Z1837⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7825 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3880⟩,⟨⟨(R Z940 u20 20),(R Z5330 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),Z6440,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4355⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4828 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1364 u28 28),(R Z5611 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6846 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨(R u71 Z361 71),(R (R Z5059 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u80 Z1642 80),Z5964,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2677 56),Z7314,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3741⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z5170 u20 20) u84 84),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1894,Z6192,Z1894,Z1894⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u85 Z1060 85),(R Z5375 u90 90),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2067,(R Z6538 u28 28),Z2067,Z2067⟩,(R u126 Z3201 126),Z4483⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4876 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1393,(R Z5687 u114 114),Z1393,Z1393⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6887,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),Z6008,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u21 21) u61 61),Z7559,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,Z3803⟩,⟨⟨(R u7 Z723 7),(R Z5216 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z6269,Z1924,Z1924⟩,(R u121 Z2955 121),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u85 Z1105 85),Z5429,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u121 Z2126 121),Z6594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3306 126),(R Z4651 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),(R Z5495 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6672,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3373⟩,⟨⟨Z293,(R Z4938 u90 90),Z293,Z293⟩,⟨(R u126 Z1542 126),Z5761,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u114 114),Z6987,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3642⟩,⟨⟨Z493,(R (R Z5117 u20 20) u84 84),Z493,Z493⟩,⟨(R Z1790 u43 43),(R Z6076 u99 99),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2807 126),(R Z7754 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3862⟩,⟨⟨Z864,Z5288,Z864,Z864⟩,⟨Z1974,Z6406,Z1974,Z1974⟩,(R u57 Z3022 57),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4786 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R Z5560 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6769 u28 28),Z2334,Z2334⟩,Z3439⟩,⟨⟨(R u71 Z322 71),Z5013,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z5839 u114 114),Z1606,Z1606⟩,⟨Z2657,Z7143,Z2657,Z2657⟩,Z3689⟩,⟨⟨Z625,(R (R Z5141 u20 20) u84 84),Z625,Z625⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,(R Z2877 u127 127),Z3884⟩,⟨⟨Z958,(R Z5344 u90 90),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z6494 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u108 Z3116 108),Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1373,Z5630,Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6858,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R (R Z5065 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u80 Z1649 80),Z5978,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2700,(R (R Z7355 u28 28) u99 99),Z2700,Z2700⟩,Z3759⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1902,Z6212,Z1902,Z1902⟩,(R u57 Z2939 57),Z4071⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5391 u90 90) u114 114),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z2080 u120 120),(R Z6550 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3205 126),Z4523⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4883 u76 76) u114 114),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5700,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2482,Z6892,Z2482,Z2482⟩,Z3572⟩,⟨⟨(R u65 Z430 65),(R (R Z5090 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,Z6022,Z1718,Z1718⟩,⟨(R u85 Z2758 85),(R Z7616 u99 99),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3809⟩,⟨⟨(R u80 Z804 80),Z5233,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1937,Z6292,Z1937,Z1937⟩,(R u121 Z2959 121),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z5448 u114 114),Z1129,Z1129⟩,⟨(R (R Z2159 u44 44) u46 46),Z6620,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3319,(R Z4686 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,Z5513,Z1210,Z1210⟩,⟨(R u108 Z2285 108),Z6688,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3384⟩,⟨⟨(R Z297 u69 69),(R Z4950 u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u63 Z1557 63),Z5772,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2582,(R Z7000 u28 28),Z2582,Z2582⟩,Z3649⟩,⟨⟨(R Z519 u43 43),(R (R Z5123 u20 20) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u56 Z2826 56),(R Z7768 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3868⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5296,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4805 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1282 u90 90),Z5577,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,Z6777,Z2344,Z2344⟩,Z3449⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5030 u114 114),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1633,(R Z5853 u114 114),Z1633,Z1633⟩,⟨(R Z2663 u99 99),Z7165,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3712⟩,⟨⟨Z644,(R (R Z5149 u20 20) u84 84),Z644,Z644⟩,⟨(R u108 Z1861 108),Z6158,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u56 Z2885 56),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5356 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u99 99),(R Z6508 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 (R u121 Z3156 121) 126),Z4427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4843 u76 76) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨(R u63 Z2411 63),(R Z6867 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3528⟩,⟨⟨(R u71 Z370 71),(R (R Z5071 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1654,(R Z5990 u28 28),Z1654,Z1654⟩,⟨(R (R Z2716 u84 84) u114 114),Z7372,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3763⟩,⟨⟨Z683,(R (R Z5185 u20 20) u84 84),Z683,Z683⟩,⟨Z1911,Z6226,Z1911,Z1911⟩,(R u57 Z2946 57),Z4091⟩,⟨⟨Z1076,(R Z5401 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3210 126),Z4559⟩⟩,⟨⟨⟨Z247,(R (R Z4904 u20 20) u84 84),Z247,Z247⟩,⟨Z1447,Z5713,Z1447,Z1447⟩,⟨(R u80 Z2489 80),Z6896,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3593⟩,⟨⟨Z446,(R (R (R Z5096 u20 20) u84 84) u114 114),Z446,Z446⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨Z2772,(R (R Z7734 u28 28) u99 99),Z2772,Z2772⟩,Z3829⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5245,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R Z1949 u46 46),Z6360,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2963 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z5462,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2173 108),(R Z6632 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3326,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4745 u76 76) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6650 u99 99),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3341⟩,⟨⟨Z285,(R (R Z4914 u20 20) u84 84),Z285,Z285⟩,⟨(R u85 Z1475 85),(R Z5732 u114 114),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2515 57),Z6923,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩,⟨⟨Z459,(R (R Z5107 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1761 u114 114),Z6048,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7745 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),Z5264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R Z6376 u99 99),Z1957,Z1957⟩,(R u62 (R u57 Z2971 57) 62),Z4199⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4771 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5536 u114 114),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z6713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u7 Z312 7),Z4977,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1574,Z5784,Z1574,Z1574⟩,⟨Z2620,Z7029,Z2620,Z2620⟩,Z3663⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5131 u20 20) u84 84),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1830,Z6120,Z1830,Z1830⟩,⟨Z2863,Z7809,Z2863,Z2863⟩,Z3877⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5320 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),Z6428,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,Z4331⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4816 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,Z5604,Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6842 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨(R u7 Z340 7),Z5047,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1639,Z5956,Z1639,Z1639⟩,⟨Z2669,(R Z7252 u28 28),Z2669,Z2669⟩,Z3737⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5165 u20 20) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1876,Z6172,Z1876,Z1876⟩,(R (R u56 Z2899 56) u64 64),(R Z4022 u76 76)⟩,⟨⟨(R u85 Z1054 85),(R Z5369 u90 90),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u56 Z2047 56),Z6526,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3198 126),Z4455⟩⟩,⟨⟨⟨Z163,(R Z4860 u76 76),Z163,Z163⟩,⟨Z1390,Z5680,Z1390,Z1390⟩,⟨(R u107 Z2438 107),Z6881,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z6002 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2740 u61 61),(R Z7512 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R (R Z5202 u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u69 69),Z6260,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2952 121),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1100 u21 21) u30 30),Z5419,(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6582,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5488 u114 114),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6664,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3357⟩,⟨⟨Z290,(R Z4921 u90 90),Z290,Z290⟩,⟨(R u126 Z1535 126),(R Z5741 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5113 u20 20) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1787 u43 43),(R Z6062 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2790 62),(R (R Z7751 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),Z5273,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,Z3018,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4780 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1245 57),Z5543,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2328,Z6743,Z2328,Z2328⟩,Z3430⟩,⟨⟨(R u7 Z317 7),(R Z4996 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5828,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2643,(R Z7129 u28 28),Z2643,Z2643⟩,Z3674⟩,⟨⟨Z612,(R (R Z5136 u20 20) u84 84),Z612,Z612⟩,⟨(R Z1839 u44 44),(R Z6132 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2874 u120 120),Z7835,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3881⟩,⟨⟨(R Z941 u20 20),(R Z5332 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z6442,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u108 Z3105 108),Z4371⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4830 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,Z5615,Z1369,Z1369⟩,⟨(R u126 Z2388 126),(R Z6847 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5060 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1643,Z5968,Z1643,Z1643⟩,⟨(R u56 Z2678 56),Z7326,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3755⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1897,(R Z6196 u28 28),Z1897,Z1897⟩,(R u57 Z2933 57),Z4055⟩,⟨⟨(R u85 Z1064 85),(R (R Z5376 u90 90) u114 114),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z2077 u120 120),(R (R Z6542 u28 28) u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3202 126),(R Z4491 u114 114)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4877 u76 76) u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6888,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),Z6010,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u85 Z2749 85),(R (R Z7590 u28 28) u99 99),(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),Z5218,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z6272,Z1925,Z1925⟩,(R u121 Z2956 121),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u85 Z1108 85),Z5435,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u121 Z2128 121),Z6600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3315 u120 120) u127 127),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R Z5497 u114 114),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6680,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3375⟩,⟨⟨(R Z294 u69 69),(R Z4939 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1546 126),(R Z5762 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,(R Z6992 u28 28),Z2576,Z2576⟩,Z3644⟩,⟨⟨Z514,(R (R Z5119 u20 20) u84 84),Z514,Z514⟩,⟨(R Z1791 u43 43),Z6080,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2818 126),(R Z7760 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3863⟩,⟨⟨Z882,Z5290,Z882,Z882⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,(R u63 (R u57 Z3029 57) 63),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4791 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),Z5561,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6771,Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u71 Z328 71),(R Z5015 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5841 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u99 99),Z7147,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3707⟩,⟨⟨Z631,(R (R (R Z5142 u20 20) u84 84) u114 114),Z631,Z631⟩,⟨(R u108 Z1858 108),(R Z6142 u99 99),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u56 Z2879 56),Z3885⟩,⟨⟨Z961,(R (R Z5346 u90 90) u114 114),Z961,Z961⟩,⟨(R u71 Z2018 71),Z6500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u108 Z3117 108),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4838 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1375,Z5634,Z1375,Z1375⟩,⟨(R u126 Z2394 126),Z6860,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩,⟨⟨(R u71 Z367 71),(R (R Z5066 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1650,Z5980,Z1650,Z1650⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7356 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3760⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1905,Z6214,Z1905,Z1905⟩,(R u57 Z2940 57),Z4075⟩,⟨⟨(R u85 (R Z1073 u69 69) 85),(R Z5395 u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2081 u120 120),(R Z6552 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3206 126),Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4885 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5703,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2485 108),Z6893,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3575⟩,⟨⟨(R u65 Z431 65),(R (R Z5092 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨(R u85 Z2761 85),Z7625,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3823⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z5237,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R Z1945 u46 46),Z6350,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2960 121),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),Z6622,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3321,(R Z4687 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1222,Z5519,Z1222,Z1222⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6702,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3385⟩,⟨⟨(R Z298 u69 69),Z4958,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u63 Z1560 63),(R Z5774 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2585,Z7003,Z2585,Z2585⟩,Z3651⟩,⟨⟨(R u107 Z535 107),(R (R Z5125 u20 20) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1822,Z6094,Z1822,Z1822⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7798 u99 99),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3873⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5299 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),Z6420,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4807 u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5590,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2345,(R Z6829 u28 28),Z2345,Z2345⟩,Z3451⟩,⟨⟨Z334,Z5034,Z334,Z334⟩,⟨Z1634,(R Z5855 u114 114),Z1634,Z1634⟩,⟨(R Z2664 u99 99),Z7182,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3713⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5150 u20 20) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u108 Z1862 108),Z6162,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u56 Z2888 56),(R Z3999 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R Z5357 u90 90) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,(R u126 (R u121 Z3157 121) 126),Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4847 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1384,(R Z5657 u114 114),Z1384,Z1384⟩,⟨(R u63 Z2415 63),Z6869,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3530⟩,⟨⟨Z387,(R (R (R Z5073 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨Z1659,(R Z5992 u28 28),Z1659,Z1659⟩,⟨(R (R Z2717 u84 84) u120 120),Z7375,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3764⟩,⟨⟨(R u80 Z689 80),(R (R Z5188 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1914,Z6232,Z1914,Z1914⟩,(R u57 Z2947 57),Z4095⟩,⟨⟨Z1088,(R (R Z5404 u90 90) u114 114),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u63 Z3230 63),Z4563⟩⟩,⟨⟨⟨Z267,(R (R (R Z4905 u20 20) u84 84) u90 90),Z267,Z267⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5715,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6898,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3594⟩,⟨⟨Z452,(R (R Z5098 u20 20) u84 84),Z452,Z452⟩,⟨Z1743,Z6032,Z1743,Z1743⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7736 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3830⟩,⟨⟨Z811,(R Z5252 u114 114),Z811,Z811⟩,⟨(R Z1950 u46 46),(R Z6362 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2964 121),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),(R Z6634 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3328,(R Z4737 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24223 ok24223)
