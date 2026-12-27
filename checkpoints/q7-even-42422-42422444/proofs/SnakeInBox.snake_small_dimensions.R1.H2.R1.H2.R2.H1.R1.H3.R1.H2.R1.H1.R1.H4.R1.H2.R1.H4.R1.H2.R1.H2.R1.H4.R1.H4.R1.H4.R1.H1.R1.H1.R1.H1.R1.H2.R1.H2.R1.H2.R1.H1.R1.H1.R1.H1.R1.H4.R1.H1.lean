import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 1103463281961631756) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 828753600967917590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526599)) (node (node (lf 900799099506311300) (lf 1053954470104891403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58826892337187) (lf 134704134553680) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 101165807894560) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 1044926382142177288) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 127555698245674) (lf 6107586627) (lf 6107586627)) (lf 3227913)) (node (node (lf 50031738724379) (lf 128658162139236) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 747674509863337996) (lf 1564735) (lf 1564735)) (lf 14832804045) (lf 3473729))) (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 10805821584) (lf 134702523662358) (lf 10805821584) (lf 10805821584)) (node (lf 48933166964805) (lf 828750302701420570) (lf 48933166964805) (lf 48933166964805)) (lf 136355080093896)) (node (node (lf 81000833945388945089052676) (lf 12214255640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1103512764549021776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 1044926384021225508) (lf 130305886871693) (lf 130305886871693)) (lf 2040053)) (node (node (lf 1812111379) (lf 8043735273822407524396) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1044942874816839688) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 909834889216999492) (lf 121510330671253) (lf 121510330671253)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 8486403096093294919738) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 6124994653782087483412) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6376005665) (lf 3162443))) (node (node (node (lf 4630585349) (lf 126452897726488) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 134701180977188) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 7453277323980437848090) (lf 128107132035269) (lf 128107132035269)) (lf 1071986469458690218)) (node (node (lf 139275) (lf 136347495432216) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 6493920521460625080328) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 7674728330355460833316) (lf 5302214727) (lf 5302214727)) (lf 2105589)) (node (node (lf 10182981044251920580612) (lf 125356808634426) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855785096552530086) (lf 828743704692031500) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8120901717) (lf 891820484265033796) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 103914386186381) (lf 9150539933640156676168) (lf 103914386186381) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 6272631656766815633428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007363) (lf 3473755))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427555) (lf 134702523875376) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385855918090) (lf 7453232291282698944544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040943847)) (node (node (lf 1695883) (lf 10469507100) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 828750301493461000) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 909828290939273254) (lf 1712209) (lf 1712209)) (lf 17181819070)) (node (node (lf 12282159251) (lf 128656283091016) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 7305604284502109274124) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12765570287405265141786) (lf 3326251)) (node (node (lf 2214846487) (lf 1103472077786349576) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 7674728321559367811092) (lf 125907840311491) (lf 125907840311491)) (lf 130307497435301) (lf 3506533)))) (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 134702523580428) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 7231916392896497319958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071984270166999238)) (node (node (lf 1138699) (lf 1053967664244621323) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1103496270666399806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 7674737335355692335136) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 679987)) (node (node (lf 10805715085) (lf 116559775957036) (lf 10805715085) (lf 10805715085)) (node (lf 11879694508) (lf 7674638242969750470664) (lf 11879694508) (lf 11879694508)) (node (lf 14295916691) (lf 936849889374634032) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 136355146301546) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 1044928581433901068) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1826911) (lf 3178821))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 134705744920602) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 6272640667264605274138) (lf 48933166964745) (lf 48933166964745)) (lf 1630363545429098570)) (node (node (lf 95118293082253) (lf 13690830872) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 134706148212846) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1044928583044513828) (lf 121509793800333) (lf 121509793800333)) (lf 8121147447)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7674755336560062316552) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 108863999901766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)) (node (node (lf 18143888236557) (lf 1117004865827602496) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 6272586620770541846548) (lf 4765294659) (lf 4765294659)) (lf 193520355377184) (lf 3375437))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 101166210785318) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 7674737332057157451802) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906726117)) (node (node (lf 385035) (lf 1053952271081603096) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 5903633718300100444168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1044949473765752868) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 954848892909928580) (lf 13690830912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 7453151215494289850380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 1044949475913236548) (lf 8120901705) (lf 8120901705)) (lf 3244321)) (node (node (lf 103914654638221) (lf 9150566955237920948296) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 6494001592850987663380) (lf 55530505183301) (lf 55530505183301)) (lf 8634112179769926238370) (lf 3318163))) (node (node (node (lf 581639) (lf 15301959780) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 909823889604427824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 765699903489130528) (lf 120410282221763) (lf 120410282221763)) (lf 16040911023)) (node (node (lf 1433759) (lf 119857237147676) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 7674566185375712411656) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 127555698212902) (lf 5436448785) (lf 5436448785)) (lf 3162371)) (node (node (lf 13745439023113) (lf 126457528238156) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 8781343810401557757964) (lf 105015911276699) (lf 105015911276699)) (lf 122610245066955) (lf 3457325)) (node (node (lf 4228112411) (lf 1103478674856214536) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 8191291198819703324692) (lf 112713432342661) (lf 112713432342661)) (lf 9003074083391570215076) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 4362346525) (lf 1103512759985618956) (lf 4362346525) (lf 4362346525)) (node (lf 13490512067) (lf 936849887629803542) (lf 13490512067) (lf 13490512067)) (lf 136904835916005)) (node (node (lf 614411) (lf 954848888546885656) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1103512763743715396) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 8191291205416773091360) (lf 114912724082885) (lf 114912724082885)) (lf 2007219)) (node (node (lf 11879456905) (lf 128654404042796) (lf 11879456905) (lf 11879456905)) (node (lf 11879678096) (lf 891813890416492552) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 7305793455477668479024) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 102814874558611) (lf 9150539923744552026166) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 882806691430170636) (lf 12819325103) (lf 12819325103)) (lf 1827035) (lf 3342661))) (node (node (node (lf 1335443) (lf 1105944) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 101165808132128) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 6494019610548032061466) (lf 48933703852041) (lf 48933703852041)) (lf 131407546245323)) (node (node (lf 112710479093893) (lf 15435874328) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 7231754255613330292744) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 7453277329477995986980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 206716307161204)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1071984263790706696) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 114361558040656) (lf 14161600663) (lf 14161600663)) (lf 3424537)) (node (node (lf 1279039888305635340) (lf 8043699260418551283784) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 6272613642368306118676) (lf 13624713411) (lf 13624713411)) (lf 7181475939) (lf 3391829))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1103492970520854566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747592) (lf 828752502127362080) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906676909)) (node (node (lf 81605370723245044590002182) (lf 1035944469373550616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 828744803935240200) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 828759099599880230) (lf 14966989007) (lf 14966989007)) (lf 1941693)) (node (node (lf 116558702747780) (lf 15435874368) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 1044916486805815308) (lf 16644513974) (lf 16644513974)) (node (lf 12691900403601361141784) (lf 936857580050448454) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3309863)) (node (node (lf 6936696433977169445004) (lf 9150620998433449492552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55530505150469) (lf 7674611227969055965204) (lf 55530505150469) (lf 55530505150469)) (lf 13134604253569890156580) (lf 3440993))) (node (node (node (lf 1630343) (lf 16643981319) (lf 1630343) (lf 1630343)) (node (lf 3288653861) (lf 134701986283568) (lf 3288653861) (lf 3288653861)) (node (lf 129207314800843) (lf 7674638256163890004000) (lf 129207314800843) (lf 129207314800843)) (lf 24696963120)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 7305649318299359805448) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199944) (lf 936839987864404006) (lf 114912791199944) (lf 114912791199944)) (lf 3260675)) (node (node (lf 48929945346057) (lf 125358553464916) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295844221082) (lf 6493974566855176880140) (lf 855787295844221082) (lf 855787295844221082)) (lf 999920078253867210) (lf 3473723)) (node (node (lf 6375858207) (lf 1103490769484300296) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 828750302432985110) (lf 125908377247941) (lf 125908377247941)) (lf 61029808136231) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 134702523645972) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503843527) (lf 127553415872534) (lf 15503843527) (lf 15503843527)) (lf 1117020816129425608)) (node (node (lf 1663115) (lf 94562295316504) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 936859781019861066) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849541) (lf 828753601907441700) (lf 121509793849541) (lf 121509793849541)) (lf 134155586912434)) (node (node (lf 14027202705) (lf 1026915279751872556) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 7305793433487435923464) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 1044949474571059248) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3326223)) (node (node (lf 120409073868947) (lf 7527172404258653405242) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 7674737324360576057356) (lf 860289795624386718) (lf 860289795624386718)) (lf 1827023) (lf 3260743))) (node (node (node (lf 1089541) (lf 109960491499544) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 134702523777060) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 7453250302382673575962) (lf 110514274869385) (lf 110514274869385)) (lf 131407411962027)) (node (node (lf 7526974222789667537028) (lf 1026920777309929496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 5682263782215928414216) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 909828290805055524) (lf 5436465227) (lf 5436465227)) (lf 140754200461544)) (node (node (lf 1220629) (lf 12482773050) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 6051198665889813790732) (lf 105015642841255) (lf 105015642841255)) (node (lf 14094483606) (lf 130854232637528) (lf 14094483606) (lf 14094483606)) (lf 3277083)) (node (node (lf 121506840682651) (lf 8043735289215570313288) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 7674566191972782178324) (lf 14161600707) (lf 14161600707)) (lf 15772459235) (lf 3277145))) (node (node (node (lf 11074117765) (lf 524299) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 792727000757698602) (lf 6912598055) (lf 6912598055)) (node (lf 50032947060803) (lf 738678305724858400) (lf 50032947060803) (lf 50032947060803)) (lf 7449960527)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 7453178234893030866952) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1044931881713664038) (lf 16040714443) (lf 16040714443)) (lf 17248936127)) (node (node (lf 10256632912558071889926) (lf 116561655005256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 6493929530858903093260) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 1071971067906162768) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195179)) (node (node (lf 8117414155484147122316) (lf 9150639028225121796196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342723) (lf 855785094202769428) (lf 112713432342723) (lf 112713432342723)) (lf 125909316706469) (lf 3375461))) (node (node (node (lf 4899086345) (lf 954873077803057159) (lf 4899086345) (lf 4899086345)) (node (lf 162730942447652) (lf 134703329247300) (lf 162730942447652) (lf 162730942447652)) (node (lf 8634058124478226456714) (lf 882806692772347936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 958563)) (node (node (lf 5435957261) (lf 1116978477548437532) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 828753600028393480) (lf 16040583343) (lf 16040583343)) (node (lf 114912791167120) (lf 7453277332776530870314) (lf 114912791167120) (lf 114912791167120)) (lf 3482023)) (node (node (lf 48930482233353) (lf 125358956118106) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107373) (lf 720652912099065868) (lf 12685107373) (lf 12685107373)) (lf 999919527894007962) (lf 3350935)) (node (node (lf 14966595743) (lf 1103503963624030216) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 6272631657866327261206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108608643239) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 747674511809495052) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 7674593214670058078230) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143526567)) (node (node (lf 900799099506311300) (lf 1053958868151468043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 16443179096) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 127555698163744) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 5436088337) (lf 11543248940) (lf 5436088337) (lf 5436088337)) (node (lf 532529) (lf 828759097586614280) (lf 532529) (lf 532529)) (node (lf 1745107) (lf 1044942877098541098) (lf 1745107) (lf 1745107)) (lf 3260681)) (node (node (lf 50031738740763) (lf 136354743648356) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 828755799320117260) (lf 35738356244535) (lf 35738356244535)) (lf 14832803997) (lf 3506497))) (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 10805805200) (lf 1103496267982045206) (lf 10805805200) (lf 10805805200)) (node (lf 40136939708425) (lf 7674566195271317061658) (lf 40136939708425) (lf 40136939708425)) (lf 136355080077512)) (node (node (lf 81000834017446539126980612) (lf 12482723864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 16443572312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301381) (lf 6494019616045590200356) (lf 121510062301381) (lf 121510062301381)) (lf 2007269)) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 7674737322161552801800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 936856486981271620) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326229)) (node (node (lf 8043618172539877081226) (lf 8633977048683239768122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 828744804740546580) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 5973352481) (lf 3195211))) (node (node (node (lf 1409392645) (lf 128649974185995) (lf 1409392645) (lf 1409392645)) (node (lf 6778363941) (lf 134705745002532) (lf 6778363941) (lf 6778363941)) (node (lf 114912455598217) (lf 936849887898239002) (lf 114912455598217) (lf 114912455598217)) (lf 1071986469458493610)) (node (node (lf 253969) (lf 918844280247222296) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 828743704423596040) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7674737337554715590692) (lf 6375989323) (lf 6375989323)) (lf 2105581)) (node (node (lf 117108525670547) (lf 126456320278586) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552530070) (lf 7010429357724455305228) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5973385241) (lf 1044943978355015748) (lf 5973385241) (lf 5973385241)) (lf 3490077)) (node (node (lf 121506572230797) (lf 8412697192288196706376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 6493992585651732906004) (lf 1613893) (lf 1613893)) (lf 15504007331) (lf 3490139))) (node (node (node (lf 73735) (lf 14227767307) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1103486374122078256) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 7674593220167616217120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943823)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 7231844327605877866504) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 936849888703545382) (lf 5436448841) (lf 5436448841)) (lf 17181687998)) (node (node (lf 12282224791) (lf 136352864600136) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559979) (lf 7453178237092054122508) (lf 105016045559979) (lf 105016045559979)) (lf 122610379350219) (lf 3375405)) (node (node (lf 4228128799) (lf 1103473177297993736) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 7674737328758622568468) (lf 125908377182403) (lf 125908377182403)) (lf 9003074085041039229124) (lf 3539301)))) (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 4362346527) (lf 1103490769752735756) (lf 4362346527) (lf 4362346527)) (node (lf 12027736542807803314182) (lf 7305703369191469744150) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1071984270166999206)) (node (node (lf 106507) (lf 1117021359777448042) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1103490773510832196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 891800693055733792) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13651122103079349665842)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 792708307113869320) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 101166881636400) (lf 1794259) (lf 1794259)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 7822320307239519846454) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 828759097855049740) (lf 105015911309487) (lf 105015911309487)) (lf 6376087631) (lf 3195205))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1103472079396962336) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 828753601236353050) (lf 48933703852101) (lf 48933703852101)) (lf 1630363545429098538)) (node (node (lf 112710479126669) (lf 14227767320) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 5460866824533992112136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 828759099465662500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798647)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 936823495189987336) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653250196) (lf 127556637884486) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277079)) (node (node (lf 15944730714125) (lf 1117012562409111616) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 828747003763834900) (lf 5033730115) (lf 5033730115)) (lf 193519952724000) (lf 3440973))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642914) (lf 134702523793446) (lf 125355869642914) (lf 125355869642914)) (node (lf 936859236700815496) (lf 1044949473094664218) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726093)) (node (node (lf 647179) (lf 1117004865827602456) (lf 647179) (lf 647179)) (node (lf 8707709976289488486540) (lf 6051207670890045292552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 8781587017975575740452) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 116558702747794) (lf 14227767360) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515702) (lf 7674512144379207122956) (lf 1515702) (lf 1515702)) (node (lf 5973286937) (lf 127556502880324) (lf 5973286937) (lf 5973286937)) (lf 3277089)) (node (node (lf 121506840682637) (lf 8486529204579442917448) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 828753600833699860) (lf 55531042054213) (lf 55531042054213)) (lf 1876069) (lf 3342687))) (node (node (node (lf 1122439) (lf 15435874315) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 1103492971191943216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 828759099197227040) (lf 129206375243971) (lf 129206375243971)) (lf 1076488969238724782)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 720650713075810312) (lf 12819243183) (lf 12819243183)) (node (lf 663625) (lf 1071957877524906022) (lf 663625) (lf 663625)) (lf 3195139)) (node (node (lf 48929945346069) (lf 128656551526476) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 6051252709085342334988) (lf 105015911211163) (lf 105015911211163)) (lf 122610245066907) (lf 3522861)) (node (node (lf 6375596059) (lf 134702523547656) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1044949472692011028) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041038983332) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 4362346521) (lf 1103472078591655956) (lf 4362346521) (lf 4362346521)) (node (lf 13893181639) (lf 101165136805910) (lf 13893181639) (lf 13893181639)) (lf 128108608659657)) (node (node (lf 1155211) (lf 1053928081825431576) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1103496271203270726) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 1044949473497317408) (lf 121510062301387) (lf 121510062301387)) (lf 1859795)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 936849886690279432) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 882802289893998640) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 120407060603027) (lf 8486529194683838267446) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 909828289194442764) (lf 12819325087) (lf 12819325087)) (lf 14967070879) (lf 3162439))) (node (node (node (lf 1597587) (lf 1138712) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 134702523744288) (lf 15235063971) (lf 15235063971)) (node (lf 12101424440460528091144) (lf 828755800259641370) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 131407546245291)) (node (node (lf 112711552835717) (lf 15704342552) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 7453115184498247565320) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 7674638258362913259556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264583256)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 5534689831825006821388) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 999913478834339920) (lf 14966907031) (lf 14966907031)) (lf 3162395)) (node (node (lf 88521223397525) (lf 8412634141893413404744) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 828750302298767380) (lf 14161584323) (lf 14161584323)) (lf 7181492323) (lf 3424597))) (node (node (node (lf 11074084997) (lf 1116978478823964700) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 1103496269055787046) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476249731208) (lf 7010501426313609642016) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906480301)) (node (node (lf 1187979) (lf 1117009263874179096) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 675614716802023432) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7305703377987562766374) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 1237015) (lf 15704342592) (lf 1237015) (lf 1237015)) (node (lf 2031801) (lf 8781316788803793485836) (lf 2031801) (lf 2031801)) (node (lf 1794139) (lf 1044949476047454278) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 8117288054694580748428) (lf 9150639012831959007304) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926090784102505085681668) (lf 828759098391920660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1603345245796859940) (lf 3473761))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 2617548809) (lf 134705745100848) (lf 2617548809) (lf 2617548809)) (node (lf 129207314768067) (lf 792721501253402656) (lf 129207314768067) (lf 129207314768067)) (lf 202317522141232)) (node (node (lf 1140957193) (lf 9150404801462079504412) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 7674584199774221926408) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 8191291208715307974694) (lf 941365585509941392) (lf 941365585509941392)) (lf 3318163)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844155546) (lf 828750301761896460) (lf 855787295844155546) (lf 855787295844155546)) (lf 999920078253867162) (lf 3522875)) (node (node (lf 10805829787) (lf 1103492968507588616) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 7674566193072293806102) (lf 117111747289221) (lf 117111747289221)) (lf 13208400242012121219110) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 88521290514576) (lf 134705744871444) (lf 88521290514576) (lf 88521290514576)) (node (lf 8486430125394151096454) (lf 6051252716781923729434) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136355080093924)) (node (node (lf 1155085) (lf 900814488306286616) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 134705745313866) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 7305658340891777351716) (lf 130305886871749) (lf 130305886871749)) (lf 991349)) (node (node (lf 7674638256168252833928) (lf 1116987273641459756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 7453367386077380771848) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 1071984266475061296) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 7822320309438543102010) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 909804096448970764) (lf 35738356162593) (lf 35738356162593)) (lf 1826975) (lf 3293511))) (node (node (node (lf 872488965) (lf 112155286503435) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 1103489671851704356) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 7674611231267590848538) (lf 128107132035271) (lf 128107132035271)) (lf 131407411765419)) (node (node (lf 7527046280383705464964) (lf 1035927976698888216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 5903624711100845686792) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 101166076330020) (lf 5436465223) (lf 5436465223)) (lf 140754200461496)) (node (node (lf 46731190542357) (lf 109963645616186) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 6124985642184786214924) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899789974) (lf 130857454469230) (lf 14899789974) (lf 14899789974)) (lf 3293467)) (node (node (lf 86322065875085) (lf 8412670170690432434248) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 720657310145576980) (lf 15235342531) (lf 15235342531)) (lf 15369789635) (lf 3359067))) (node (node (node (lf 13221601413) (lf 1138752) (lf 13221601413) (lf 13221601413)) (node (lf 6912663591) (lf 1103478677137915946) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 6494001599448057430048) (lf 58829979623499) (lf 58829979623499)) (lf 7449960495)) (node (node (lf 1695889) (lf 774704902110019612) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 6051252706886319079432) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 855785095410728998) (lf 14966972615) (lf 14966972615)) (lf 17248805055)) (node (node (lf 10256632915856673923078) (lf 119860189937736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371814629418) (lf 6125012663782550487052) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558297154224275482) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 1103458883646619656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853827) (lf 936849887495585812) (lf 117111478853827) (lf 117111478853827)) (lf 130307766132933) (lf 3391845))) (node (node (node (lf 4899151881) (lf 954873077803057163) (lf 4899151881) (lf 4899151881)) (node (lf 162730942447624) (lf 134703463465030) (lf 162730942447624) (lf 162730942447624)) (node (lf 8634058123378647646346) (lf 891813892027105312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958547)) (node (node (lf 2214731785) (lf 8412616103305648078876) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7305658325498614562824) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 792726998811541546) (lf 114912656949392) (lf 114912656949392)) (lf 3383707)) (node (node (lf 10330573015638421454868) (lf 126458467762266) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685107357) (lf 738667310608580620) (lf 12685107357) (lf 12685107357)) (lf 14832853205) (lf 3375425)) (node (node (lf 10671579287) (lf 134705744773128) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 6493992586751244533782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407277777095) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1103473177566429196) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 747680007421476886) (lf 1630279) (lf 1630279)) (lf 127008828350631)) (node (node (lf 109960357789828) (lf 1026940568519524363) (lf 109960357789828) (lf 109960357789828)) (node (lf 58827831894059) (lf 16443572408) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 855771896036704288) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (node (lf 4362477585) (lf 7231916385199915925512) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 882806693846089776) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244511) (lf 7453250294686092181516) (lf 35738356244511) (lf 35738356244511)) (lf 14832738461) (lf 3522881))) (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 720660610626617370) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 720660608680460314) (lf 48933703852103) (lf 48933703852103)) (lf 1925227)) (node (node (lf 81000834017453136196747268) (lf 524312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 134706147213400) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 7010528450110397169700) (lf 114912724033677) (lf 114912724033677)) (lf 2007253)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 891787498916200456) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 127556503666756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162391)) (node (node (lf 1286173) (lf 9150485882748046737466) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 675621313871790100) (lf 175926222913568) (lf 175926222913568)) (lf 193520355442768) (lf 3244363))) (node (node (node (lf 2483134469) (lf 128652189450264) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 1103512761596231716) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 127555698114586) (lf 128106595131529) (lf 128106595131529)) (lf 1062978719843958954)) (node (node (lf 647185) (lf 954873077803057176) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 7674512142180183867400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8781541981979301953572) (lf 7449731147) (lf 7449731147)) (lf 2105565)) (node (node (lf 117108525670533) (lf 136351925076026) (lf 117108525670533) (lf 117108525670533)) (node (lf 828762948696850582) (lf 7231790286609372577804) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426865737) (lf 1044946177378304068) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 88521223348365) (lf 8486484168583169130568) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505150531) (lf 828752501322055700) (lf 55530505150531) (lf 55530505150531)) (lf 15772442819) (lf 3539291))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 1103489672657010736) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 747685504979615776) (lf 120410416455883) (lf 120410416455883)) (lf 16040943791)) (node (node (lf 1433735) (lf 112160655638556) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 7305631303900850290696) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 101166210547750) (lf 5436448841) (lf 5436448841)) (lf 15973728446)) (node (node (lf 819742003734659206) (lf 116561923440716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559963) (lf 7674539165976971395084) (lf 105016045559963) (lf 105016045559963)) (lf 122610379350171) (lf 3391789)) (node (node (lf 6375612447) (lf 1103475376321282056) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 7674755343157132083220) (lf 117111747322053) (lf 117111747322053)) (lf 9003074085041039229092) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 936825696159399948) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106405347334) (lf 7674638250666331865110) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1044962122311188646)) (node (node (lf 221195) (lf 774704900767711256) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1103496271069052996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 7674755349754201849888) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007267)) (node (node (lf 14026940557) (lf 125355869110316) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1044931879700398088) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 999900284157935664) (lf 1728707) (lf 1728707)) (lf 3326221)) (node (node (lf 102815008792731) (lf 9150485880549023481910) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 792710506137124876) (lf 105015911309471) (lf 105015911309471)) (lf 1576312102422429726) (lf 3227973))) (node (node (node (lf 1335435) (lf 85771235328007) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 792721503199559712) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 7453232287984164061210) (lf 44535120437257) (lf 44535120437257)) (lf 1630363545428901930)) (node (node (lf 112711552868493) (lf 14630469656) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 5682227753418909384712) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 7010555471708161441828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2039929)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 1044949471886704648) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 936859785516154954) (lf 14967005383) (lf 14967005383)) (lf 3293463)) (node (node (lf 18143888187405) (lf 1117021358502264896) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7674539170375017906196) (lf 5033746499) (lf 5033746499)) (lf 1859683) (lf 3457357))) (node (node (node (lf 4630814725) (lf 85766202163211) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1103489671985922086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 6125057710773940551712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726061)) (node (node (lf 385031) (lf 981901273039798296) (lf 385031) (lf 385031)) (node (lf 8707709974640019669132) (lf 6124994647185017716744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1071984265669754916) (lf 14027448523) (lf 14027448523)) (lf 2007229)) (node (node (lf 116558232961156) (lf 14630469696) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 666609716570521612) (lf 16644513974) (lf 16644513974)) (node (lf 8120901657) (lf 1044957172494745668) (lf 8120901657) (lf 8120901657)) (lf 3227943)) (node (node (lf 103914386137229) (lf 8634103157169387765832) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 7674593213570546450452) (lf 55531042086981) (lf 55531042086981)) (lf 1603345245797105732) (lf 3375457))) (node (node (node (lf 1237127) (lf 15436177510) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 1103496269726875696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314784459) (lf 7231916398394055458848) (lf 129207314784459) (lf 129207314784459)) (lf 7449747505)) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 6493992579054663139336) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 882796792335859750) (lf 114912858317001) (lf 114912858317001)) (lf 3227907)) (node (node (lf 18143619768329) (lf 136353133035596) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 6125039685380314759180) (lf 102816351084699) (lf 102816351084699)) (lf 122610245001371) (lf 3359035)) (node (node (lf 4228112407) (lf 1103486371437723656) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 6051252714582900473878) (lf 117111478853765) (lf 117111478853765)) (lf 1892455) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 4362346513) (lf 1103473178103300116) (lf 4362346513) (lf 4362346513)) (node (lf 15503794375) (lf 127555698081814) (lf 15503794375) (lf 15503794375)) (lf 136904835915977)) (node (node (lf 1269899) (lf 1116978477548142616) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 134705745281094) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 127554086961184) (lf 130306155323595) (lf 130306155323595)) (lf 1859763)) (node (node (lf 11879587985) (lf 9150404810258172526636) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 101164197281800) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 891809489148756016) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 120409073885339) (lf 9150611981338590085174) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 936849886958714892) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 3211591))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1103473179177041956) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 7231889373497756303386) (lf 114912455614661) (lf 114912455614661)) (lf 130307900137643)) (node (node (lf 112711552966797) (lf 16643981336) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 7674476113383164837896) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 792723700276658212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716307144792)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 5682263784414951669772) (lf 105015777091735) (lf 105015777091735)) (node (lf 14899888326) (lf 127557308973136) (lf 14899888326) (lf 14899888326)) (lf 3195163)) (node (node (lf 88521223397517) (lf 8486421118188385828936) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 7010483405318030360596) (lf 15235326147) (lf 15235326147)) (lf 7181459523) (lf 3473749))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 134701315194918) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7453223284083444187168) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 1187975) (lf 1117012562409111576) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 5903651732698609958920) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7674638259462424887334) (lf 13893198023) (lf 13893198023)) (lf 1153055660864929980)) (node (node (lf 84022336846697872777953286) (lf 16643981376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 6051207673089068548108) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 127556637098054) (lf 52232909840411) (lf 52232909840411)) (lf 3424553)) (node (node (lf 8117414157133615939732) (lf 9150611993433217990732) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681079912863791333380) (lf 7674638249566820237332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474425541) (lf 3490145))) (node (node (node (lf 4899020805) (lf 16644137080) (lf 4899020805) (lf 4899020805)) (node (lf 3288653833) (lf 1103512762401538096) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 1044931881311010848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317522141232)) (node (node (lf 2214731789) (lf 9150422815860589019164) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 738665111585325064) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1044949473899970598) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 48930482233365) (lf 128657088397396) (lf 48930482233365) (lf 48930482233365)) (node (lf 846779546229620890) (lf 7453205258689818394636) (lf 846779546229620890) (lf 846779546229620890)) (lf 999920078253801626) (lf 3277119)) (node (node (lf 10805829783) (lf 1103496267042521096) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 720658409657204758) (lf 125907840311429) (lf 125907840311429)) (lf 131407277777123) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 10805821596) (lf 1103472078725873686) (lf 10805821596) (lf 10805821596)) (node (lf 1646665) (lf 6125039693076896153626) (lf 1646665) (lf 1646665)) (lf 128108541542600)) (node (node (lf 42334217805837) (lf 954857684640038936) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 114357061746768) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 7674593222366639472676) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 1204243) (lf 7822320301741961707564) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 7674728314962298044424) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 127556101013566) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195157)) (node (node (lf 8043492070650799079562) (lf 8043681238323460374586) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 5682272796012252938260) (lf 175926223028272) (lf 175926223028272)) (lf 6376071249) (lf 3342663))) (node (node (node (lf 1409359877) (lf 116557292929048) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 1103490771363348516) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 765696604954247194) (lf 114912455614601) (lf 114912455614601)) (lf 129207851638955)) (node (node (lf 7527046286980976582794) (lf 1053942375476805656) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 6051198663690790535176) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 127555698196516) (lf 6376005711) (lf 6376005711)) (lf 136905574121656)) (node (node (lf 10182728842672787832836) (lf 116560715481146) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 6272559594774731063308) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885166742) (lf 1044942878440718398) (lf 122059885166742) (lf 122059885166742)) (lf 3375389)) (node (node (lf 103914386186389) (lf 8486457146985404858440) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 1044923084412551188) (lf 14161633475) (lf 14161633475)) (lf 15369789603) (lf 3391835))) (node (node (node (lf 11074183301) (lf 13422362635) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 936842188833816618) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 828753601639006240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449927727)) (node (node (lf 1302667) (lf 100066027552796) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 6125039683181291503624) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 882806693175001126) (lf 16040714439) (lf 16040714439)) (lf 16040845503)) (node (node (lf 10256632915856606773254) (lf 125357748158536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 6272586616372495335436) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1558297154224209946) (lf 3260715)) (node (node (lf 1302559) (lf 1103463281693196296) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 101165002588180) (lf 125907571876035) (lf 125907571876035)) (lf 130307766132901) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 1026930672914726919) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 162730942431240) (lf 134703731900490) (lf 162730942431240) (lf 162730942431240)) (node (lf 8634058124478159274122) (lf 909828290536620064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958515)) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 7674593206973476683784) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1044931881982099498) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1044925282898968588) (lf 12684992669) (lf 12684992669)) (lf 14832853197) (lf 3408193)) (node (node (lf 12819095707) (lf 1103512759717183496) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 7674584207470803320854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407277777063) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 1103478675124649996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 6494019608349008805910) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407143297191)) (node (node (lf 109960827576454) (lf 1053962166686400523) (lf 109960827576454) (lf 109960827576454)) (node (lf 58827831861283) (lf 134706147819630) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 1044942876427452448) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 9731940489) (lf 112161729380396) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 7305703361494888349704) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 909828291610361904) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 136354877866086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 765688908372852748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 995415378645057692) (lf 3547567))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 909811794976522266) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 7453223280784909303834) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459)) (node (node (lf 112709673787525) (lf 13422362648) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695749628042) (lf 134705745477726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301325) (lf 765702102512386084) (lf 121510062301325) (lf 121510062301325)) (lf 8121147495)) (node (node (lf 10403094675) (lf 12214337590) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1044943974328483848) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098995421161226388) (lf 936857586492899398) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211543)) (node (node (lf 18143888236565) (lf 954873077803057216) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 5903651739295679725588) (lf 1597507) (lf 1597507)) (lf 193520355442720) (lf 3342667))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1103478676869480486) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 1044942876024799258) (lf 128107132035209) (lf 128107132035209)) (lf 1071985919098699946)) (node (node (lf 253963) (lf 1035937872303685656) (lf 253963) (lf 253963)) (node (lf 8707709976289488486564) (lf 666607517547266056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 936838888352776228) (lf 6375989319) (lf 6375989319)) (lf 2105533)) (node (node (lf 85771907383428) (lf 13422362688) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096552431766) (lf 7305577262904345001996) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426865689) (lf 936856480538820676) (lf 66526426865689) (lf 66526426865689)) (lf 3178785)) (node (node (lf 103914654638229) (lf 8634058121173113978952) (lf 103914654638229) (lf 103914654638229)) (node (lf 46734412161093) (lf 7674584206371291693076) (lf 46734412161093) (lf 46734412161093)) (lf 15772442787) (lf 3277151))) (node (node (node (lf 319495) (lf 15301640203) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 1103490772168654896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 8191102054232423186464) (lf 129206509478091) (lf 129206509478091)) (lf 16040911055)) (node (node (lf 1695879) (lf 116558702215196) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 7453205256490795139080) (lf 11879702699) (lf 11879702699)) (node (lf 663629) (lf 999900283486847014) (lf 663629) (lf 663629)) (lf 2105593)) (node (node (lf 18143619768341) (lf 119860458373196) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 693631314334793740) (lf 105015911276715) (lf 105015911276715)) (lf 121510733373595) (lf 3440941)) (node (node (lf 2080595991) (lf 792708309060026376) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 936830092259754004) (lf 125907840344261) (lf 125907840344261)) (lf 9003056068993060733092) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 2214830105) (lf 134705744805900) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 792716003695263766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1071983720075411622)) (node (node (lf 352267) (lf 10469212184) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 134705745264708) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 936836689329520672) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007251)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (node (lf 11879694480) (lf 882806691161735176) (lf 11879694480) (lf 11879694480)) (node (lf 1728659) (lf 127555698294832) (lf 1728659) (lf 1728659)) (lf 3162383)) (node (node (lf 120407194837147) (lf 9150503894947532996662) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 1044931879968833548) (lf 12819325111) (lf 12819325111)) (lf 14967070927) (lf 3260741))) (node (node (node (lf 1597579) (lf 196615) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1103478676466827296) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 747682206444732442) (lf 48933166948361) (lf 48933166948361)) (lf 1630361895557480490)) (node (node (lf 95118293049477) (lf 15301640216) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 5903588682303826657288) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 7305703376888051138596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1693419988264583256)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 127552476348424) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 127556906319946) (lf 14967005335) (lf 14967005335)) (lf 3326231)) (node (node (lf 1279039888305635348) (lf 7822338331533634011208) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 693635712381304852) (lf 13356277955) (lf 13356277955)) (lf 6913040483) (lf 3490125))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 1103490771497566246) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044945627757707400) (lf 6493992592248802672672) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906676941)) (node (node (lf 647215) (lf 1026937269984591896) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 6493929528659879837704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 828755801064947750) (lf 14027448519) (lf 14027448519)) (lf 1941725)) (node (node (lf 954848892909928580) (lf 15301640256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 8191020978444014092300) (lf 16644513974) (lf 16644513974)) (node (lf 66526426767385) (lf 1071984267817238596) (lf 66526426767385) (lf 66526426767385)) (lf 3260711)) (node (node (lf 121506572181645) (lf 9150611991234194735176) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128261) (lf 6494019607249497178132) (lf 46734412128261) (lf 46734412128261)) (lf 1603345245797105700) (lf 3408225))) (node (node (node (lf 1368199) (lf 15704342539) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 96764875702320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 7305703374689027883040) (lf 129206509461699) (lf 129206509461699)) (lf 24696963152)) (node (node (lf 7600842271574581133446) (lf 128653330300956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 828752500516749320) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 7674737338654227218470) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 48930482233367) (lf 119860995244116) (lf 48930482233367) (lf 48930482233367)) (node (lf 855787295844221098) (lf 6272613637970259607564) (lf 855787295844221098) (lf 855787295844221098)) (lf 120410684874907) (lf 3391803)) (node (node (lf 6375596055) (lf 1103489669972656136) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 6125039690877872898070) (lf 125907571875973) (lf 125907571875973)) (lf 65428391780423) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 1103478675661520916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503777987) (lf 936831191771381782) (lf 15503777987) (lf 15503777987)) (lf 136904835899593)) (node (node (lf 1400971) (lf 11543085080) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 1103512763877933126) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 1071984265401319456) (lf 114912724082829) (lf 114912724082829)) (lf 1728691)) (node (node (lf 14027071633) (lf 954857684640202796) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 127555697967112) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 936845485422542896) (lf 48933972254741) (lf 48933972254741)) (lf 3293455)) (node (node (lf 120407194820755) (lf 1116994970222854202) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292319) (lf 127555697999884) (lf 12819292319) (lf 12819292319)) (lf 14967070879) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 109960223064088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 1103478676735262756) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147973) (lf 7305676349792728727578) (lf 128106595147973) (lf 128106595147973)) (lf 131407411962059)) (node (node (lf 6346382602072256233604) (lf 900819985864507416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 5534689829625983565832) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 1044931881579446308) (lf 1695823) (lf 1695823)) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 5903624713299868942348) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899888278) (lf 15570763864) (lf 14899888278) (lf 14899888278)) (lf 3244315)) (node (node (lf 103914654638235) (lf 9150503904843137646664) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 7231844334202947633172) (lf 13624729795) (lf 13624729795)) (lf 15504023779) (lf 3490133))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 10000375941) (lf 10000375941)) (node (lf 6912532515) (lf 134705745018918) (lf 6912532515) (lf 6912532515)) (node (lf 50033081294923) (lf 7674584212968361459744) (lf 50033081294923) (lf 50033081294923)) (lf 7449960551)) (node (node (lf 1302673) (lf 1117021358502264856) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 6272586614173472079880) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 792724799788285990) (lf 14966972619) (lf 14966972619)) (lf 17248936159)) (node (node (lf 10256524826167014998022) (lf 112163608428616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 6272568601973985820684) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 127557308186704) (lf 50033349713947) (lf 50033349713947)) (lf 3162411)) (node (node (lf 8117414157133615939724) (lf 9150612001129799385178) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115941660810297348) (lf 792714904183635988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108474425509) (lf 3514795))) (node (node (node (lf 1677860873) (lf 109960223064128) (lf 1677860873) (lf 1677860873)) (node (lf 3288637449) (lf 134702926594110) (lf 3288637449) (lf 3288637449)) (node (lf 8634004080183119200394) (lf 855785095008075808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 24696717360)) (node (node (lf 3288473613) (lf 900805692213428252) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1044925282630533128) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 828759099868315690) (lf 114912791199888) (lf 114912791199888)) (lf 3416479)) (node (node (lf 48929945329673) (lf 136353669906516) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 7674566187574735667212) (lf 855786745484361882) (lf 855786745484361882)) (lf 990912328639266970) (lf 3309887)) (node (node (lf 12819112095) (lf 134699301928968) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1044923084546768918) (lf 125908377182341) (lf 125908377182341)) (lf 128108608643271) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 88521290514576) (lf 1103478675795738646) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 6272613645666841002010) (lf 44535120453701) (lf 44535120453701)) (lf 1117020816129425608)) (node (node (lf 80999653353768227677749252) (lf 1116987273641295896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 134705745363024) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 747687704002871332) (lf 121509793849485) (lf 121509793849485)) (lf 958549)) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 882780299661443080) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 891820490707484740) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 8043618172539944263818) (lf 8412616119798322495546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 5903633724897170210836) (lf 175926223028256) (lf 175926223028256)) (lf 6376071201) (lf 3408201))) (node (node (node (lf 2483101701) (lf 119852807421963) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1103496268921569316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 8191120065332397817882) (lf 128106595147913) (lf 128106595147913)) (lf 1071986469458690250)) (node (node (lf 7527046286980775231620) (lf 1035930175722176536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 6124985639985762959368) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7674701308757696561188) (lf 7449747535) (lf 7449747535)) (lf 3113076)) (node (node (lf 83418980732527781374738436) (lf 119859250413626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 6493920523659648335884) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 7674737355146901635140) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 121506572230805) (lf 8634031099575349706824) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 6125057704176870785044) (lf 15235375299) (lf 15235375299)) (lf 15772475619) (lf 3440987))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360931) (lf 101166881873968) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 7231871362397781671968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246)) (node (node (lf 1433739) (lf 102265050841116) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 6493974564656153624584) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 891813892429758502) (lf 16040845519) (lf 16040845519)) (lf 17181819102)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814563866) (lf 828747003226963980) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1558295504352788506) (lf 3309867)) (node (node (lf 2214846491) (lf 1103469878763061256) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 127555698065428) (lf 117111747289283) (lf 117111747289283)) (lf 128108474179749) (lf 3457381))) (node (node (node (lf 79174032212100) (lf 1026930672914726923) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 114361558278224) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 936849888300892192) (lf 1679437) (lf 1679437)) (lf 974947)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (node (lf 401453) (lf 747672310840082440) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 101166478983210) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 50029725442067) (lf 126459138850916) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916332482716) (lf 828753600296828940) (lf 103916332482716) (lf 103916332482716)) (lf 14832853149) (lf 3440961)) (node (node (lf 14966579355) (lf 666609718516678668) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 738672808166719510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608413863) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p30558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ae04a8d6a833b02540ce419b812a066a0d0c0950341389e0898e269abf01bc6af4ec785f238fa762c64f0da937e60368df89d8707d4706c06d1c193b062e280368ed3200c3b44ebf821208620e9c06d03ea05920e8c1d30da6074274ec06d03ea3a726fcc04f1bf13926027810704451ce6046818b051a392439c47778f921dda3d3c7790f4d3af60298dc48e6720643994ebb859a3ae6085830e9d6f02540ff8ea09d6b049c01b4eb380de07d419b81649d6307d40774eaf806a1002756c22d049d3aae116824c9d53105429c47598eb20a326bbc0971aed1c5603580530105155e2ab868a81a31c540684ea780a63672752c43f01053a8e08c84cf01dd3a8608c8e9f89a203ba719ce3301453a760b2801f1bf13a6e176830e8e431fd43904e998736085a74bc3ad1c291e5e04786ee8e270344389880b0f2e39ca74ac7930df93a4e03180910dea39d2748c8070f0e1e141d24e8f8e6a1e52746c47f09e93a2e08c8e869d131e543d1c81b0f453a1e04b82e701dd11e604c84789d0b045410d470f81a21c3c389881910161bf43cb807d0012101a23ec09908f93a0e03782e901dd39f60f4808d1cf93a0606d8e7f81da0c2a73ec12306521bba73dc03b014539e606d830e9ceb12e403183ad1ce939de0318e75884e1022739c063084e103238cc71901a1055e031816d02ad39c606b80e9061539be31384629c9705b47254e6d8e1e0342735c06302da056a3bac7f50ee939a606b8e6781d20c3a709c01901a2384c375475f8f921d7a3c6c80b0f19399611782ca9cc7049471e479d8ef21e72730c7770f921cea719ce3301a1397e02c82bf1cbb08bc12447118e22034272dc10b060d39661168e1c9caf018c079809f00fa3956380870a85130d5c1444e0180de3802729c08f051139460fe83489c9f0bf41d24e4d822a391a3b7c8210edd392e03180fb03c2085c0aa87290e9139263fa875c9c8f0ba41874e45901e1dfa721c6b1103f1afc4068821103d390606b80e300fd38061748e008f7b20843de476d86060e7237dc6fb0ed9203e408880e8e2f1c5c06847b190421ec238ec71d10361bfa71fc4d301dd380e06b80dd1c0538f60368201066a05923acc0d11c261d623abc8190ead38ee11585f104b91d36405874c8e03202c3804e3980ca055a6bdc16d042d1bbe03286ee901320ac3b6408180a20202384c81b0e111a2e34586bf1af62022703c68b1c0e1f6271bc81b0eb138d60ef81a901a20284719c70f10321c1a718c04f00a2076237ac79d01a21bd438c4e2f8e260342716c0d108121c4c715c80b0f2d1d463a887c90f3538a61d6840e9c4f014c6cd407f80a201fa712c0991c4713340774e219c42034270fce1f01a11ca640587289c431ca440587129c3f1c546da81548ddf034438986ef0e520572392c8190e4938460328e109c0b034470286fc9c3b0bd4037833304cd386e3fa87389c33079c0aa4e1785ea0d1239ac81b0e691e4e40c87929c2b034438986ef0f2e101a709c81b0e21067e04a819e9c23048c707c0d10e261bbc39481569c1b04940b2472b8e561fd43a74e0b8e4a206437e4e0990361c72703c82b1011094e04b82529b4f02646d346f38de61d423f6c8210fd9094e17882a28497092c01082528347025409681a29c0b20643874e0380ae02da700c22d04cd021603580849bff01bc17a822d04d1200633886f98df220026fec2eb1b2137ee01180350491362e02a8d8a903b207435f4df9821e01fa6fbc095034537d620285389be71a941f285810a451aee35286ba9be308dc11c86989bdf1a8430a86b89bdb083c2d34deb815612d26f4c6a70d5d379e0c081ae8ef736a401b46fb8df61dec1cf4de58b4a1ec441087ce9bc70e7c3ddc77d0def1bdc40f86be8e831d043d9c8110f651cf63dd882b0e79378609986989bbf01741264ddd90561eea6edc37106e60c7c1504dd9806200cc2e44dd7847a0bcc1504dd585e20a7a6e9c2ef054137462c0864f07e212aa374c3d300321e2440c86e89b9f1abc2d284fb901e20443e844f189e2036c27d4dcd803e00cc1fd4dcb846208bc1ba4dc986e20dd404b822f05e20a826e3c5330a5a04da6e2c06b022201fa6e1c129028d363e1db8d8e9b83026426a83b708f936fe09281469b7b051c018824e9b770de41ba4db9884a2c9a040c06b021e0202000c009000a000425d8425080e055c6dbc7991b6b1fd43954db3883636c62fb86989b5f038407380369b5b1a742e98dab8d7e1f7440888229b5308c411986989b4f135c23e4da5821e368e0fa82189b43137c0774d9f8d2614da6cec10f044701ac03f4149824a052210ec22301ae08726cdc06b088e020a6ccc6a10d75365e26884f89b2b03a410f4d9380d61114041430d822a0c326c8c115061d363e04c84d508e936360fc82189b1302641d88d889b1701ac08984430101362624884cd08e9361e35f839d103e20843be4d858b0a0df436a4d838b0a1b526c0c45b1aff15646bec6bf0f7635ee415881c9af318cc6bbc2f3054535d611a829e9ae7116c31647db90421f6a6b8c2b31adf1afc3b48803104935b622d855e9ad704d40ce4d698d26183430482f704cd359e34d85490d691ace34d86a90d6535962838509006d358e18086769ac30c4c1c1835a9abf08d4177826e9abb0c041594d5b84b609e2357c69b0d5d) (ReplayFast.packedGroup 6 0x3fc63db88249fdf15ec28285249fdb1ec43ed85cd0d0a14627f5c5050a513fa61f885289fcf20743f5862c9fcb0fac7f1c5030a4d3f8641187f10c5d3f7e28185249fbb0fc42f44fdb852e36ea7ecc5b90c7d3f5e2be846d0ae13f4e2bf8fd29fab0f0c2914fd3832a15ca7e8c5bd006d3f3e3d9851a9f9b0f9c25a4fcb901a1aba7e4c3030ced3f1e10985aa9f8b05142944fc38b7a16ec01b4fc18d361bda7dfc5050ae13ef60ca8fbb8a1615ca7dcc6550dbd3916722839e9f6f0c0415b4fb585f21b8a7d9c7f110453ec61c0839e9f5f0a5c3204fad8e8a1afa7d5c5910dc53ea614b836e9f4b39b47d24fa7845e0a827d2c09101163e7a7ccc091011e3e627d1c80f0fdd3e8640f86ae9f3f139c2454f9d811a022c7cdc21103613e662d8862e9f2f13fc2af4f95812213143d04f93812604240774f91803e09227c7c57d0aed3e3602d80b887130d5c1c44f8b80ba093a7c4c117043d3e1e38487949f0b01944108db702b93e0e0d6809e870f0b5c1cd83869f031a8c1274f7f8b7e18fa7bec2d707361c5c3bb83869ef703dc242804701453de6020842308123a5674a807c9eef3ddc68a842f1a213dde21184291a253dd602780b89ee704b40e9458f8b1e3dc628585709edf07ec096819a9edb194c2594f6b8ad635aa7b4c1111b2701546c94f6783f605927b2c0f9008e121c0514f0f8c923c3a7b1c11906153b062e38ec09ec3180434c4f5f81d23d12733c1151cce3cf27aec5c90d313d6e07482209eb3160c36a4f5787760ee434c4759811e0b741ab87589eab0bac7a24f539d460fea7a8c30f062203b405a84f69e9f133c20d4f4d829a160c0eb4f4b8a06148a7a4c2eb06193d1e704813c9e8b04641874f43886e106a7a0c06d040203ba79fc2eb1d713cf608a82209e7701f479cce5501413cde0fa82209e6b080c0b24f338c961912798c6630dbd3cbe0888e7a9e5b38f400f82229e5716e42f14f2984020bac19a83989e4f0bb41854eb180da3ac2792c2df1c5d3c8e10283989e43160436a4f1f86ae0b743998757030e004c146418786ae07a40c34f1d85d60c3a78dc2eb040a3a8278cc2051b413c5e2df86449e2b140c6f94f138752101a763c20100da3b1a788c33b0d31368617c8da09e1f16e43224f0d8e3e1c2a785c73303113c2608782209e0f121c0504f0582ea2e6a6cdc1131b353c0e2c085249e031bf477fc72505913bf601a824e9df736a412740199c7236d400c4ef9899e13ca253c10d039e129c05c4ef78a2e04fa77acdcb04913bce08482209de307dc1104eef9b520942776c4dd075e106a775c05304453ba61cc82f90dbd3b9e1d484089dcb19341634ee384023832164c1e7024638e2162c2c90da20b12770c1c504313b7e12482330c893b761d7843707fd3b6e32586d49db337742ac4ed782561a6276ac35507313b4e2ef824a9da3043425280ba9d9f0ebc1ff4ebf8c9a0b2a752c7291c713a8e1da83b30d313a4e3738d989cfb043c73dc051044539de41287d50b4939be2448e6d8f5e20923a7c74f1b6a057270cc16d1c31395e0e28ebe9c771ca40ae47518ea2102271ac12302b938ce0458e329c5303d471a4db380e236ca6dec4c11d250a2604782889b730244737482b89961632414c2e11cf9209e0348e3a9043130c714481b8116395a40cc05d1b7920460388ea4901701c4751415783c2055a401c4bb1ced1fe60458e7a8fef017412447f5886236e203ec06300f9174634e85d0830f02340c340a38116028a052c08b01490a2e047828a831302340c4418b811a062a205c069081510260348408813f022c04f445f8122117a203c069080d103e034840e881b01a4206425d80ce09720aec06502b90566032815882b701940ad415580ca055222ec09108b9118604884608143022c05047e789ce122228ec69f0a39146e34f851a851b023c14644638122118a358c69b0d611ad634d86b48a331a7c28c45d38d3a174a2e6c69d0b99173e34e85ce80ff01b403f47dd90221f9a3aac8110ea91cc640887308faf20443ee476590421d9239fc8210e7d1bb640586ec8e3f202c38f47a1903239b23c3c8190f411e163c387848ee71e1c3b9476b8f0e1daa3a2c7870e891f563eb87d48f871f5c3e147b78fae1eda3d7c7d70f5d1d0e3eb87428fe3200c3f847e990061fa23d6c8030f591f7e40187de8fd720ac3f547e590561f923bcc7790ff11f2e3bc87ca8f231de43c847c98f921fda3e3c7f50f8d1ee63fa87b88e971fd43a546eb90361baa3c5c81b0f151afe41486be904b209c35f4823904a1afa378c8230d7d006637880188ddb1bb400c46eb8dd60062766c35703d20b741c34e198246019470c4ecb80ba051a6ebc0971bad374e04b8dd29bab025c6ea4dc380ba370a764c1171b2d11d604c8474817f024c05f40bb812602ea2f2c6a30bc9099e037826688ef026423b447b813211ea137c06f04dd09ae037826a84d301bc134426d80de09b2153c097054d0a7e04b829e8543025c15042a3812e0a8a6bac0971ae90a9604b82a48d731a8435c45258d4a14926bcc0971af1106e038841a82cb01b40b2408780d6021a05cc093017102de04980b6817b024c05e45e38d46178a2f5c6a30bd5179e35185e68bd31a8c2f4452b8d4a14aa293c6a50a4d148e35285228a531a94294408380d6020a35ec6a10d79)) (q (ReplayFast.packedGroup 6 0x79c7084aad955a2aec55581a915712ab65568aaf03562b52556c1ad034e2ab2786c0a11e1a04fa68fcb11180b109c2168d1e977b1bf43c9840697433e1c05048618ca21b5241bc34b1d2520c65de8ba110c2448c41880e301aa0884072801b004e30141398275226a093c30b8837061e31ca5decba110c2039407180d500de01ac00d802715fe1b9c35c822115d620dc30b830f17792e862758ba090c320c42a1912f10c144de3be913386060e92898c30322571eec1d24f7987523de2669c7030f72154264dcc9b04ee334a64acdab20113066138827316152e865d0883097ef0c0c34e8ff8977b2c2c127827115e92e8607180d5044201b4035802500362e8460c8bf7177a05bc0ba9131156d2ef65fb806d00d6009400d8ae9159244ac0b5913117792fde036817102f22fcc8958bf6983344cc60c8c8f2256325260cc06d02da305c8958c18a26701ac595912b165d2e8607180d504420394035801b004e093c5d09133226a09cc59582711e8a2c2a89ac06d00d62ffc57a816d18b144ce07180d504422e8400d8027049e0394036806b004a44cc897814d061e44d455e816b159544d613a8177178544ce07280d500da01ac012801b04e609c4897814d061e2b3c0b58ac09743006c0128c0522622e82602c06f00da01ac57f8c0502da3192898d12f029944ae07380d522552e86037806d00d644c45668177174144c6037806b02e205ac55f512f80e201b4896c5030a7144ae30b84f8a2531e2c1e95127962a05bc568512582ce2b42805d00b02da05cc5d1500b976605a45f8474f8e9e0972586c271161921de1be900a906f20dc1098876a2471b9c35c512181ca0354187511f8afe1b5288ec06f00da0e3c18c8348a2371b9c35d511980f62b8288bc27504e632aa88ac6510bd5444e2db860ca223088c0108266a21f1c0c3cc8427080e002403e438783c60e1a886ce0b02b5442e1bc8370a2130ea42108406a20f03cc26185550756121422e87a50f4e1e3438683d50486028a882c14d028e440e2c18522a203013c86d50ff804600a401780351aca149a87ec4b9090211741e990fb8f1a1e9287ccdaf083543de26e841aa1eb16fc32350f38bfe416a878c49d21df0ec423a50ed85b203dc717456b8ad637da875cdf104cd360e1bd8d82a1d315540c54e3583ce38d2873c50d077e1a62872c021028d438e2b68d8ea1c30b6c12e50df80be11441fe50dd83da0572232c57d08ca163a86dc107010543661fb805d0bd1391672286b4a1af1a6486ac4d90c6e0efc23b47f190461fc431447c18fe21f02869c8af11d604ec4b850d180de09a401680ee8e7b1cf40d850cf8a061a62866c0510109432e30e86b8a19316c42e650c78a1615c47fd853ca18b07dc81150c38a7e0f2c7f650c18ffa19da85fc1d703aa015c05d50bd88da12ca854c5b7215139b62dc82910c81123e41187ad091d1f9e73687e6a177195c2d98628a1730df432980b5059542de1ee83ef006d3c5e04c80971e2d42d657c8cdd0846337a859cccf19c2189c67550b18b6e42be20a860ca15b1a6c40f50ab9a022e5c1568d0ea153184c2f150a787021b82345c5af0d3a1a2a2bac099012a15fc2ba50a585b61e82851d0250b4d42861e685cca13f1edc28c509d8b0a12c25d5cbb3175606a45a04fa18d3615047d0509b8a063aa222cc45708b2384a84cc543212f13fc28d5095813202542bd90949e9b024c015801d012a3d340e850958a0a15da849c01d005a0922848c0dd00560592847c30f058917d62fa8698a11b1384845c8230df219ba844c69d10032004411508790461f7c2e650858596420e06f80d3061d42062db8698a0ff0074016824e9f673ecc315507d90461be4339506981320254834507b8b62173a359c8150d6541e627c84b09cab00ec03e8e550ff141de1c18de296cb06b40d38b64a0eb037c069830aa0e71be44114fcf9f9e1bc2838cff10a3141be34d8fa0a0db1aa48354b7983562de2835c69b1c8541a628585910af1419e177823504d141967058154a0c70ba482d506180b602ea82fc4db1b65417611d823d0d31416e1168268a0b3046427b4f43875e3d0a82bc4c5075a17c420750558be21032829c47708fa15f47dd505182160af405d504f83fa0dac0cd504d822a412e0fb80eea0930454823c1f901dd4116173830aa08708bc14f504189fe156a81fc5b10ba140f681180ef012a0dd281dc81f0d6540e61808d86a06f1be44094e959d2a101a81acb4d02e22cca819c6470c9611d2818c34b1b3140be26e86dea05b045c0848b4aa05701740a650298c4e117a813c2eb073140963ea88249def012c77b5023812e0bc407750218c96190238ec42f0a2e1c7403e501f82660da480ec5911bed048e08f812316691c7638e813ea03704cc6fb50198efa0e7a707c0651c1d405e03085df049d40560308036a027170434c501185a608a4155828aa01f03b406d82690042020a7fdc4d51ff538860f08e2102b540360fe836b05e20e62188c36b1ba90c2618880d90611402e2c280b503b540262d785ce82a3049c0cd414b82a2007c0a550078d3a2092802c6170d71400e29186930bc50d7e35f877306bd400628285229fff1a7c4114ffd821a13da7fdc3b70835100e3eb87ee87f30fe401184029ff3208c7fbc6f90ced3fd608680ba9fe7016c24e83b107f5) (ReplayFast.packedGroup 6 0x11f27e2c58107e63f1291dc7d7219148e634d869d130548de27585aaa46b1b9c3715233a28217aa918c0eb02c948be17382a6a17703a407590baa45b044c041522b8a82473a914c03300460532913c4ef01dd48860149220a44b143401b52238fd61fea910c0e708f9487e1c786e4a43b16dc3074cb189b20bcc85d462f996219e433d862f1fc31f042af4cb1903a3f846ee8cb0a43735f47cb50bb854e00d423e4fa38d4e3e8c85d521987ce42a290bc1fb242b04b40ce5213822e13e2908c4d9241f439c23e520d8d0a3f82905c5af210d48262759024a40f1fb4686c7fd0cdd31ae6848c6b0b423432902c1650a79480e01b83212403143c34c51ff8a1e058429e51fd8a1e04da8fdc061049d1f366ee87cca3f3008c12751f7882a46c28fac7bb074113ee2d584fb0d6947ce11785e8a3e3039401b51ef87ce17a28f6c4ef23d70fa425a51e987ea479e12385e8a3cb1a6c34f8976a3c707cc07751e187ea12d2710c0651c41477e1818ff8a3bb0b9c18751db8d3a47428ecc4eb1ff1475e109888ea3ab08d417782a6a3a707cc10f51d18b623f828e7c81f0d69473629f854112c5472e2a085431169441e01f91068eb307a43ac414180960502887c0ff221d43f61d590fca1db022c87651c9840a407a7c2c1ef1f090e2616e83889b7b03fc6de51bf8d2a46fa8b1c4e122c536860498da0a32319348c851bd822a3cda8abc04522ad43a60f590e8a17b15f485e51a98d4a433a82ac4c920a93c1e07c8f06a09b0bac8264f8380863e0a144c2dd051136e62628db8905707c4415482785be209a410c0691041206e01d881a8c6315ec318519f846e46f28c7c0612351457e25c919ea14f07fc8be50098086457a7c3c5851f0d3f9e1768d909cdb19347364fbd8afe3ef27b3c12d1ecd3e260fc8f889e5b04447964811822220423fcc0f30ff13f662f8886a9f3319247ec456b83fe15aa7b5c5f9231d375e0ff8f6a894f015c2534d758c72375a6b7c6e70dc133e61778d7499631a142af486f832a217e2b9885d8d2e0dd23f9c4df0fdf0bcc07747a989ce16923b3c6c30dbd18c60ca91a68c5b184435c4561845a099a15bcd6f056d122e18c8340856b0ad4245885f0ca61582245c6310c5a219c15a80910116122c3d487eb1f3221bc32685608c6318b4433863109ce217a318c2b50cda1a74048808f0c963f9c437462d856a19442b0c2ff10a90ad6361856110e618b4437864d0c92192c15a885510ce217c3b382430fae40242e987f310d518b6318862d10d518c631887ed0ffa195c338462d8c621fbc3eb856110e61b0c31688550ca2194c433885f0b6217343f9c3c91bde2172318cf9910ce19443168854856b022c047864d0c922154433824305691586361808d012218c44378cb10fde1fcc3f6880f0f861ff435886710d02195436f85910b1215844324cb18122022c0478f990c5e219c33f86510d6221544068765056d18b6361808b011e216415b862d0ed21e04853839c8c630244047864d0c920c2442a88670496090c6518635196118b6048808b011e19548e48855056e1d8c3f5862d10de18cc318830919f14726328864d10ce21bc7cc87ed0ffa19c28e3c24320114716174826c8283145c0a051c38062007c127470f8e1e000c0088e94a38300c41bb836f1be20dec285819ca37f0dc41bb83791bad46f6197826aa37708b41354fa39f461aba8dcc5b90c921792819d0330c8140de33b90370d6946de34b8344a36b1bf403e440b8752102a8d9c4d905e618ec33550e1845643828d8c50b0b2214d28d7c5911f7546b602e814ea07f34bc69d86271a012de61e6903e96cf2d9c5bc8c24a2c7109c8b14dc98b6e18226aac111061d2e061ba82bb1b911fd65c08b2d0fea2cba5c0cb811aa915ae09a856a9b4301ac0838da0a1b7013c22390da9eeb041c7ba51ab8da61b3c14a82cca3530aec2ef824d845e09328d3c5050ae546960ff8150a3471a6475191a18b8600da8cfc3ab090211728cec5fb21ed374e11a8dd2a2c304d42b78df69937326c13a91609caf07d472b519b825a38f28ccc64b0b8a11ac31f519791b2090c475519580460ec48825193824a0cc40b25191852e0b1a8c7c68d0d2646366f8918b85d209a28c4c42b090e011c25d83a922121e543c5854307a5461e1d484bb1eca1c2c7158406a2f315048bc51858b0a076a8c1c5810a5146060da80b8a2ff13fc28c5025a04a16aa8bec56d033945de0f09176a2f709242f44b67835a069c5b351799062211a8bbc1011c1d45d61d285ab22e71f543c151718d2e0d228b7c1e122db047c71c516b83de38e28b4c4911b12459e7f783faa2cb160c29551639a8610b46a941c983921b528b0c273195d457e0d680f5014145762c18fde9e1b010c07a8f0ca2b71a4c29451598b0214aa8abc2b1014545563c2839ca2a701c403686930a7945461bd819ca29f1a5c29e514d884e34c28a5c4311a4d2e0621484271aad2ca661781a917012ad65948485156945260ca831906e1451e2c08f4a9aab354c2188d54a28b1e647158db51c5e003471c51438b6e1792586c6930a712c065868b00a283188c31085b70bd138a60468e28a27f16bc2e6513d8b023f7a89dc273178d44e62118d229e1b06b4786513586d20c8a7f4c5030b023fa27c3c653016a12d237ac6f5081d38461d6845c9573))) (q (q (ReplayFast.packedGroup 6 0xc046c3930187024bfe9488d6e8f6b13fc34f86e709ce1ed498092ff200a2412980c6e7200a251a97fd2e31b024bf632a858925154bee08b822101d613da97cc21325ef495c35f52f589ae11e2979c2ff0ce14bc62868698a5df38243ca52e786022002971c30120f94b7e6ee855a9bcb0f1c271853f1bca45fa95ac7bf0f6645fa490c589070248d2466c8cd0b4a0c04490529580b607626b6c45b1ada157434285890c52195494551df89ce477a8ecc3c720e13e8e85b85e29afb0c04338493587de179a3fdc6e706f60c641c792b525323fc46b78d7522a51f963f287fa9267142c34c485d89ae11da28cc0e701cb039496491e50a3221744b347e990261fa42f9485d92164a544a64519a5921464072896d23ca255494a89128a33039496491e50a324b2449a92db23b235f41bd845b0a8213fc7cb855902fa162494d8fa310ba40ec49951d98a8240ec8ec892aa5b725944849295129542be2db90ae926b4b244ba85412076476449a52b185ee099a955c41508a148ae36185eaa41b16dc2f351d986f61a8c94d817d104a497c3e183c32082162495592b0a15f10543044de98b121b8a42ed2e30c26105430685351ba62172359c5b70c2642ba2d2c2130749146607292c9239a16944b6896312ee25f44c484ff08b614622d2c0e5259216948e691e51bd21acc721d03b125d1ace8f28e430d6640ec49446b389fe0f1c28c917f08b61edc35989349c8740ec4954de9a592169496d47b589fe116c29f8519878e138c28c84890f5a1ed2246c45b091212342ce82af241a156240fc6a91c85169607292c9239a479418c837b25364a640be91d90b121694840897d103e37a2840cd7d208116964b2895912de16944ba4de992ce256c1e38de920e242044bd51d99fe2487c36182f323b147ce0ea81d9021202ea8ecd1f3054245ee010803507f5454e2978698a10313f46354fbd8d0241c2635c6a32101039607280e78b223ef2072c64f01ce0f9c8bd92a106f61614974923f012602ac072929922a617a41848ef5069a0924973818d036a009c1c886db01de13b48ec8c6b12a9476632780e707ce1614950917b25d248fc04980e522a617a4124802701560dec77a818d25ce0e4407784ed0db606d494c92c90d3648ac1a6830918d6252a8a9c37b0d2a16f41b792c50db6454a073c0e70d3e4b7c4aa896312260c048ec52dfa5da039e073837b25364b7a90ec3e10bd1039e1bd864f0b0a41e40ca92e901ce0f8490e83c325924b7c97791cd24be25f2977c19506f6193c2c2907925d2039c1f0921d25be4bb62a0869f239d4b7e964897725b747344a58959125a13ac18186a925b548761a992de81cf0654327858501ce0654974864f243a178c2f585bd049148760ca92e9031a0dec2c292a10c9e18848a0824925ce00d418f822d07221b6491f921d0156106481e52eb9b8214d28f0c5850c9e02c48f052e98b0a193c01180b107ea48fa973ce5d04920c7c1b752e58a7e2632971c6950b7a49fa8e6d1cd12c614fc4bb51cda39a15244ac52e186023fe283cc0930132034c0709078a5bf0e3c245806f1ba64b76961836ea5b71abc96ccff71025488604a802d24fd0a6608b8dea81cf0354073922109f212aa072d1f301ca0a64962517b806a008c2dd917aa5af139c27589568b4b116c27185a4a5ab11e4969c4d709b24a2a3e6c5b30cae18aa2d2c5a50f9a1572968c4e70cdd4b3e34d91cea59b0dc41b9809725854b2e04a809706e54b2695183f707c60dec9638503251e44bc96252c781a603741108f4ca58b0dec9618037032249fa961c31f064200da960c5bd047d4afe11081d6a463370423c92310a794af62758d629de7075477981d8a47f48fc25952bb8966043427c52b985ce0a82318c5910c614ade17986e0a56b0c641c7928306914ace36186e0a5630c6490f838f255f0dbc6ba8698a5571a5c90f838f06de0bcc95552ad903a37746b652ab8d2e1b8c1b786c323e54aa61d88476a51f1a8c94752a79e2a13e292cc54b24b14a9630886bca547160c7a552198c9e4862950c6a30c9e360a94fcda904914a760be855ea5370c641c78370a5330c641c7836ea52f1df41d2529586024a4e2738ff8a523195433851a3806e0c7c8d1528f863e16f434c50018af64002946c3b108f54a2e37386dea513140c29a528782723f7a942c5c30d314a0e6e9836ea4f71a4c93d528187e612d293fc37506e20bc4150527d89c6169293dc2630c1d49e634a836ea4ef0c648d4527580be0ff2939c293059949c62bd850524df018402e8528a4db1a8418c8698a3e747cc150526b86320dda84fd0c90fc3427c3f05269877a14d26f5c5851bd536ae6d590c8a4cf1f243cd51f38b7a47ca932c69f1af9498e3eb877ea4c301841ff525f89fe41c292ec3930dc50d968d783650dc5496e35389329fa317ac2f283f51fa149661099024a4af1e1472750718d3e41c292ac4150a69494e34e8e42a3a31a9c3584b79879a1a7c41286f123a21ebc3eb848d055e2de2437c57f06f621ba928c0590171493e1088de2a49b3dd4167524b899a11da7f8c38f0dc514767f8851ca4930c648095247876e135423b52458b62173e6d585ce8fe316c43f852438b02124426685230a0e141423e5241899a13e2635c30318d548fe23e84cd09693ad604c85230a4a0ec475a523d8066) (ReplayFast.packedGroup 6 0x19a437052d986064b64358538b8606361a9c4c05f07f54e1e08b8e3e8e830c041d0451b89fe04ec28d87411bcd4e16176904882d32f7458a816918254e0e02a8084a703016c02f81d0a6ff33e4307537da6be0c2a5c6c09501262e329bdc093013212ca9bccffb1e9e12aa9bbc1610a724d5429b537582c20d129b9d34324014c0604a809301a6037498053718d2e0d0a9b7c10701754db62dd83e30bc5163e2bf858ea3e3037c8f8536b8a92153441c49918e6a1bfa2c7d31b0aee163c0ff80ee9317262c4c853698b7a09142f24f5b81b23d6a9b3c1f31bed4d960ed81d7024e40aa966c03703224b3295fcb15197609cc672512585060aca805d00b15c244945614e6f87c6141c2944cfb812a025c1ba4ca78d8e076a5fac4e31cdd2e3606980dd257d2e1e04c8bf496f72dec67d8b8d055e32d25bdcb7b05560ac45c34b7b96f60ab4653536386a60d029b0d3431265217e0c9885ea6bf0b9c17686409e0f011c7834a698d2a08c4534534f83fa37da7c8c0311f212fd61d88036974b11d426b853a95a715049a74ac795a62eec563816d17492b4e9ae8ad302e62fd29aec16702d22baa9adc2f1054d4d269a48912a6b3189c1455357877a11d24c5c5491315398617a8268830f04840c38e6107114d5626d841aa6a715fc289819326a621742bb53538afe4c6c2b98477032636ba4c6c18f0ae5262e4c5854113194d469a18698a65700f403e5117823e07847074aefa6562bbc88b8c98a69f15244cd534d82621a6267fcd0b19760aac67f534b866214e29a4c945050626229a1c31b26853b4602d8ed0a68f14fc491534581d6106a99cc50b26354cae99c932aa6870c7401b534189a213ca99fc2f704d14cf62a0854d11894c7698e8ef2a677138c2d5533984ee09c457c5337962e343c99ac27519d14cce85b93318a1e0c7434c532f8b06359401b81430a494cb605a909ca5cb1a5c1a04991a5ca2642995ccd1222e2c0a994c3231d451c3e034870ea64f017c0a64ed782523b5a992c0db01d608827e6c5851f994c760fc81d49edb16147b6531b8afe15c21e0c50d07814c0611081d0840f058c10352c58d3204bc29c491d84561d6244dc4e51ff1217e28985728a9f058c29e402986fa16e432682970c8200a40ca857f10be1b741b940298b72193414b86410c8a136496284750762178c48e80291b1e02641be86650cc2153c05482cb1aaa416441b889aa5bf0c0c4aa52c58b72193414b8645013219041be80b50b0a47a485c846b059a0bb4122830f01aa045401b819103ad247614b837d2531226e22586208a9f19940778393031a0dca2a2c54f0a8a151c44d454f923a153c44e4495892a1b5295bc5391e6a14d2918c5b10c512de61e68b78a4434b7c40e515d86f60e4c0c6837096f30f2c4db48cd879a0f2c4d847e387224adc1b7448d8b061492072c37b16f21f8c072848d119a4b1c18c8321063e1a5c34d915d207624c25bcc7e316f2233434d848d01ca24c481d91a18a9a22ba466c0e5091a23323fdd2f5246112363fd848d06f61f8c9638321063e1a5c76c915d8b0615242a6912f0a4a148c453814507b600da3e0c6290f82157288ec6990f5f17048d0463187be14a22e8c6890ab512363fd911d0a9a225c45985b10ff644742a685490c621a743f185830a06229c29188251e2a0f0c3d787c30de222a43eb848d0ba1447676c87fa8c6318c43f18b79a23a46a428185830d4a0dec910929922ba08f40a285231d464b12318c7e30ff618c4456854d16f11fee3fd869d26013ee62c48fb8a603244c4aa92f911694b8e1c787daa507018477747e3a50603943f192ed12e14a0e3f180e5119b1fec4c147e38fc623342a08ed98d3a473a721c6950c112de634e8e42919b1fec48987fb0fc64a0c971898916f20c0434e86f70efa0dec4b683a50b0a1a7441287c30de21ecc37b87fd09fe082476c851b027223346b150078f86401a971c7fb12a94a0e3fd80e712f923360ea85a111993b6610488250f8613fc2cf85a320821564971817d0c4e4c740eb48cd82fa410240fc5990dbd1f8e073837b0fc64a0c4a5869d103e4a6c94c817d04fe20743f588cd0caa4c6c4ba48cd8d3a20943e186f7101a1df437285891db2233240fc92d0d3a207a941c38112124c944a54ed98ab61a0435847e38ff625da3ecced90fb11f6e18c928309150e763f187db0f0a1ff4980839ca64b1a7481c53238162461235ec34b0d792de622d8b78a643150c2d3502589ce409292bd257100d4c7e18085a4a63b026c98c531b8b6218aa98cc301056d4c5e109912aa62b084c8ba4e919d2219da989c3011ac61ed41ce52ff8dee0e043fe92fe9a1b430c68653118b661aac32b85f384b617ca987c6e71ade4c3626f86e2a44f0084018814c89db13b4913530b882619aa95ad2b520814c262719259a4b222ca983c69d1b55122622d8488a60b043c04347fb8dce1a843fd9030a48b1a7492252db879a427a964c1d503ae39fe02b814c95330bdc8754a698bc6018412440e581ce039228cc6172245039628c92a10dce03923dac6f90f01146696485190f6a25ac488897512a6139c180869f1ff11ed696a87b512de252c48489650602116c27392db153229a482c81191cfd1ed6373869f0f6a259c485894d09ce4b8c32b862d12f51ed634f87b51292241c981c6f70ffa)) (q (ReplayFast.packedGroup 6 0x8c20d54ab838a52aaa57c061080139560798e54a95b1a841a98a08a957015c0a7544980b61a8c3529448a953017c0a7544987625122a53c6a106a628624eec9f727ce2772a52c6a1069a27aaa51c3530685528670784af293f0054203549d997a33a41398b16a93736ec0fe836ea93304cc0cd54978a2e10844625495884e107c590549380aa020a2b1c111010d126624c856327f55246010803507fd523e1088de6a91b10d42f1537b89ce16aa5d7c64f26f506be4128743035d2d9e5b38baea6f716041f8937aa9171a6c89554898126025c75f548787d63d2aa42c2af055a2f0a3f8c69d0fe1520e3298d84a1eb026404b90f4a9030904162547f849e0b12a3ec211225551ee327907907ce4deaa3cc31919f551de04b8095063236eaa3ac5612285503e04b8095071e49aa747c79d281d20864108e8f21d150ae2df942a8af3142c2bc4fd18c9e3f42a39c03500660c8aa38c64f0bc550de2db9436a2b716041f8915b1fb94a0605683790ca60b34167829302324a0401b546f812e026478751e78ca20fdc8f35191852e0de48c8946d859a51ae08580b8a8d316f41228fdca4870fc47c392431ed90e8e37385890dc60e042cf83a2a8cf164436f54658d461a945328edd14cd518e4fd9463153d5186a308976a8c7109c54a5461879a25b2a2fc0ff01fa29b2a2ec11f02b1516e299844a9dfb018477e83fea8b31a8c350861aa8ab10ec31153e7a7ce5152a2bc6a106a627aa9f3c17702ea05ac3508353144228cc9f389eaa8ab1a8435291cb1155514e24b810d099a13d2a28c5890a69513e0b185369c0f381c2e6544d8e124022a25c7930f11512624e8400a88f12947c64ba181f24ee42418ba0a88b07b48b65443822a0b3a9d8c0ff1d2923462a688d091fb22542a188fc9fc3012c9d84d738f82116c6b986851fc11f0622d87c08c17182c30784150c455106326943f8b7e19022f9c6ab0be548562c89214a87b16fca1dc6610c8150e6352837d1eb150de9f1860ea86b0ef42b4847ca8673b5c01b5431848235727e5cfed1f9550be34c860f067337c419c542d8caa422aa15c6610c1150a6367852286730bd419c8266a84f015c05f5417a82e3f7aa12c6510bc9508e373862ca70b16041f88522a6e74dcc01b4cd989be4e12665c661251533162cd86e2994319843054b018a164d5a57bcca116022bda650cca104ea09cc65b4ca1994209dc66c4cc39996331425f8cc2999712ec2648ccaa8431b3c36881d6804f00d4016802700420dec96e541f845a3e2aa0ec6a50af61b52a0dc6cf0da60b2a9e8c58327a143ee1d5845f21f60f529b7c04f26dd50662818fdf0a4636fe02f8dbe8fb313fc2d883cd0b9a116c3ec541780be148aa08c64d052e0dcc1b786950266429c32251278d3e22aa5b9d411224e2dcaa0ac64f0bd5504e2c18528a82306b45b9540f83c6040c38c530da61a19aaa06c2f3054d502e65e8d0f04e233a2a04c69f0ded2ebe5a68baf03522eea5b9cb73034e2d7a893c1ab1841304e1218982926324c412188fe97ff449c0bc816d18252b3e567817902da303a567d409159d2b2e565817917fd50260b78b0a95972bd40b78acaa80f37c413454058062051aa01c03b013d500676b8146a7ff36a47c553fda0ba0a7a9fdc4d721dd4fe62a9819ca7ef41746ea53f5875a130420453f3807601f29f8c0d701d613d2954c4cd25514fae00f93ea86270c4c1ae53ef83fe066a9f6c08f011a2d725ccc4bf09922e629f5c03307f94ca601a803326511c363c8870ca7d3014c12782490ca2178a9f3c10f1e6d4f962db86110bc94f8e11a82ef04cd39060928e4102c94f8677981f503a94f7e0288dbea7bb01440a653db8a0614da7b5cf6b20c617a29d7c649275d3e3e2368f8ea7b30bdc13653d78af646ba757c0611d5e09429eac6930ae615dc1df885ca7a7135c23a49238d2e14da44ec54d0a82227244fc9230a86227a9e8cd650a454f3e2878538a40f481c31452eb9b4e4baa9e6c061170d3ff624b8ffca673164499c53cb8be234aa9e4c29b051e0392711c1f3012a045c71141c9839607229e3c65306114f16296905ca78706ec0ce53c18bfe3d0a4c8c03d0242069c07d8189132201f29dfc1ef22d94ef62639108a77712ec8844e9f822601ac1028e9ea77313041d684069e7710bc2428f3aa76f0a8c14f823d0c7d4ed609690a68e3b00f438e53b383de05729d8c3a90842145c1e953af8b7219028d3c57b234d34362758d0c9bd337a42d34bff82da2ffa9d6c3811bd14eae381807ca75316fc7d753a786f60dc29d2c4231a914e8e3b7835ca743142c2c8853ca73f01bc036939d8d2a0d127d4c3791f514e6e353906aa4f33ebc14b92789f5f19347d7539986921a5c29c539787d642a29cac607267d443e25d910e871307a41c4516f82ce45ba7b6c0b51ed947a632991e8996318ec6584fdd8c9e3f726d0c2051b4146461bc9190a2af03dc8ab50bd8c9642f27c1c0f51f053ed63738fb490bf15fc42f53698ca24da28cac3bd2329116604884589d4b05ac75251c1821a087a8a2c31f2381387e0328e1e9efb078c7be4f51821a3d42257c065228912b625786cf09593a56216804100f9055e0b6910f084e36d40ab8015000a3a529c9c08d15714e46029877a8a3b1a7c28e538f8d3a1bda7dacfb50dbd4e3602880828cd3) (ReplayFast.packedGroup 6 0x53ee313865ea6b30b7c9ac47598eb2391e7238b3a8eb317b425d94eb00d200442f88b5309be0bb433586dd0c4a2d0c8908e8701de2cf404a822b0eb22cd280fc113010d366e80f802316a2366c41394f7166d407e9aa901f2727537c59d501f89b614cc599852d26aa17b40088a0129f62d2ca8f94eb16a217ec6d98b5305c64e4c3a78b35203e2d0aa8fd4fb169612fc5a9919d16a1545e37990e083eb10c45a641dd9d2a2d12008cb4d2a3e2d2c00884bd169e07e42d18b368023547c5a5801116860814091cb4f0b3a2d32008d51f169653aca918123166e0044a938b328023004459d951f169653ac170874e8247547c5a594eb00222cec0ee882703ea07cc0fb8aab16662cd40918b43011a0b8419495171c3d53ae07f810329d554a64138b36aa4717b4a918b472a522aaca709523168e03ac06b841b2a57008c0415529aa52004412c8b3aaa5317b4a918b4701d654a45a28f4316a154a6a8b951f1696004459d806703ba3a5437e825b0e4a1e84046800d166a05540fd8b32aa47548c599951f169607d459b9527840616845a75525883e3c4aa91cb4d2a3e2d2c25d80111676548c59b882703e607dc5558b35168603fc4145523aa3e168c5a5551f96a2547c555844701ae021aa90c2751675547e0088b3b01d209d47a28b3eaa3b41741535505892213d2a76c10101fa53ae59b88271555536ea688b42a22317fc13444af9666057e4138e21166d004606b80e9095e0044888815f29d512be0af8b3301ae03a4a8b8aab04460084a6a826682bf12bc0af8aab2a2e0042257c0d701d2099c01084af0446545c55544af81d2099c01a8011095e53e45a844af81d209b4a828b4701d2099c01080d70022020c9f18b3d011e08e413681dd16a6132416f8609083a209c59b84471696040ca50415f82be17b44138b3716a217f42ff8b53168e12bc710c16f169912be06b8d93168a0c944138b3729b613241d48103083e12bc2048b430f3207f41028db502464ecc5a7415f81ae03a413480210445038e2648b52802303a4555801120b63882008cb511556018c0ee80d701d217b42fe85ff16a62d1c2648011166608040fd81f516862cd459b82e5011a03ec7bc8711168a38dc071826727c6089459e828905520bfc1858b3e81c7038c06e8a0104c653b419e815f202a2ce2008cb510bfa2d4c2ff8b4709922aac0088aab01ae03a4133822d167209dca69c30f167d00465a38b530bda0774192815b0e5e1e74206840f00f2004400a8e1f05ca0b7ca698b42aa37541413455198f8e1e62a8bcb4d206a05e40fa8b369c432ce413b8e69167d12be0ee82e5099212bc710808f00222cf420785ed20cd545615d830aaa270c9413354d3a9a62cf2a88c2d705ca2cfc5a9811909a63a0a739c5ed1ce55366174906304da53b459c4fe789720eac22f482796a254445a394d91676209c5a98ea71fce2ce2a88c43f2609543e7ab841a9fcf09c47f38b3eaa1b0d5c0c5474f83da0194194800f1c5e1bbc3a6801304b9003e006800f0e9d542e16882e905d62cec5a1822b065209743958e34aa132d4c06c84bf0992132c5a58b47169e10546cb4e6b96660cfc5a14e0b9c1639aa7b9c1ef03d607945998b351ee62cdaa83d4d11abe54162fe8b50aa072d2ca80c43b16a153fe3028698a9fb189415354fba9f6111c5a854fb8226020c0298b3904e2158c59f54f9887e17fc807841aa9ef53a45a554f580d6044407754f386aa06940cd54f183c60b5c3d054ef811e0b747174e8b85aa0b6c59f8e8b167953b61398b41066e2cea80acea3202953ae5a0833716653a763368e9ca9d3168c5a654e78cda2cfaa72c10f04ee2aaaa71c4bf16a5538621f8b50a9bf17fc5a84e9f898e3a7c5a754d9904e2d4c17b85fd04d200846ce48278caa5364599882729be2cfa413cf69168a13245a691090f361bcc75e8b391c9a2cec17185f1044e09741948826a9bf043c043844729bb19b45a554d9821e5364a6dcb4b088e021aa6ccb53021e07d4a5f8b3f1b3a0074a6c80ed1b2153660358e831d0e2cec3a88b3ca9af10945a654d5866e2d02a1ac4d72869534e9f194d186662d02a67c3ad07562d1c5a294cd8872524aa65c325167a403459a54c99c4e2d42a63c27104ea2d4459c8aab0cda389c5a552a989224aa274fc4c109762d245a580991d3d53162b68dc0a9870dec8c254c184ee2ce2796ce2b08193bc6555842916993a3e7968b3703a604b47478b35167e07ac0f48b4f16863bc436e902d297f19b45a94f2d83be3d9c59a4e9d8dba2d4a747cf67166a077c0f48b99966e209e6fe8b428ea32d442b1841d1ed22d1421f8447168e2e642f883a90ea23da45a28111011e0b8c03385f1104e13241d483251d3a2cdc5a08f2d1686021c20e844708123a3c5a554bd8be20ea4264840ea9770d8c1be8dd4a67b10dc8ce4d4786fa02a40ed4b1fa67a2c7c2138d46a67b107c2118b2a9757152499e48919122150444a4b7396e62eaaa5cc52d1be12fc66408ae102e22fc25cfc17102ee05e45cf4d7b81f635eaa4dc37929352d565aa82af05562d625aacb55055a2fea44fc89d113d52de9a18342995b225c46c813b121126362bf898c895716142554ca5994a2f942428b4a994b121c2408b48994732b465182d7194932b616982dd195952d64f7944913e552ce3518eaca963)))) (q (q (q (ReplayFast.packedGroup 6 0x17c43a88aab00ee22fa2abc0d108c62cfc09682eb025e19546e386e4898704b459a80d108c62cfc1758b4305ce2cf41ab82e9167608ac18380ed019a04740198e370e6a0a340c586250c4e154c23e8b4888c7531c59d8b41025e04c4018833729b609aa1c4d4e108350cae1388b390cda53245a54327883a36cc5a8430781a203b40968b35004a00ac0ef81e9166e2d0c413904d05ea2aaca908b3e81a300ac0128011060e03bc078832716862e0459d8067025a2cd40468131025e03340198a0116a203445a38db3083a10dc21d843f168a2d2c5558b4d008209d459f904d166e077c9d9859d0dfa2d3c3d086dd29c50346015802500220c1c07780f1064e2d0c5c08b3b00ce04b459a808d019a0474019832b16a617c4a6384c9167e53d4826811915562cdc5a581df1682034438b8dbd1e52386c3e48b4906aa062c2a9865f0c4a11f2195c033025a04bc09883070056009400880ef14022e0459d8b510bea130c07883271686019c59a808d019a1a6436e8b4f03d603443e3832b169218dca99432b83d615542c64307864e2d0c5c08b3b00ce04b459a808d025e033401580db096e0e241958557168e0c1c5a98ec709be13642318b4a860f531c59f8b411e5236ec183455797022cec1c4832b167a08ac25b80db064e2d0c033812d166a0234066811d09b6135426e8b4f16922d4c0f585550c4e1c6439c87a706aa36e4a678aab04ea2d047948b3e88c72d3c5a481eb29ae3a5a1c4c32716862e0459d94eb10562d2c5a994c71eaa2cfa195c32716860cac5a083351d1d0cae25b80db17022cec033812d166a023406680d10e32386c3d3832b16a6531ca69432b896e047401884dd09be13645a38b4f1692155487483ad29f90c9e5c08b3b00ce04b459a808d025e033408e8031070207a43ae882b1ec2386c19384b709ba137c26c8719168e2d3c5a487a70aaa43a41d6835720aa118a193c75d026204bc50095291ec2386c3ae882b025a2cd40f4838117022cec098812f023a00cc01884c32a6a0c9c5a490532a36369c59e85532a190c9e019875d105604b459a81e917022cec097813109863d843ba8e1b0702047401889ff14022474a8d8b3d06ae0e2434c818b06560c9c2d68556923b019c50086250d3218e448e55358eba20ac0968b3517022cec019812f0262130c7b08e1b070204740188a01169e54d45a490e906ae2cf4a96951aaa6b2cd4829953388fa11dca5ec57d0ae5414e03386250c76247648e8b3c89872804a5e8b4f09862d248298698a97b28042998b47297a13045a44f618eba20ac0968b3503d22e0459d8067011a04c409780cd006603447b08b4f2a6612ec2998b46aa6700cc09781310eba04b459a81e9011a03345c08b3b00ce20ac068802b004a004425b80ef1ec22d3c5a58ea1022654c659f951984ea2aaaa5ec66b20af18dc34c4f61940212f42638b471ec2540c87b482b804a00ac00880f129d603bc2698b4a8ebb04b459a8b8116760094015801116a61d7407894eb01de2d2c26784d1099a2d1c5a78b490aaa20aa82ac6252a362cf2415d0572a3220aa3aecb53025a2cd40f48b811676019c04680cd0eba54bc0688e2f0f8e38aca988b47297a41545a2841d27063bc2a98c12d166a00cc012802b002214cc5a78b4d105616742a9855516962d247a784ed1b1d1d765a9812d166a07a41c08b811676019c0468131025e033408e80330062280434c85bf2a362cf411583570eba0a343138b492a5e034470d818b0aa6369c372552f825e04b426584c9169e371c5a3475d811a033408e875d1c6e386c388818b099213142a98b471b822d22a8dc2a722160a825c0d4d5170153f6231835529f9536e50086991d1717e45a84b818062099a066c0cd05a200c413380cd17022d4c17294da9703033416880312a350d8e301869885c7442c6e98376819b0b44019801f004a00ac0088b3b05c20b5416d8b43167e2cf406694f515563a2c961836b06c60b8c5c08273167154a62fa8b5085c72cec16d8b3d1d1600cc0158025003e0b8c5a98031140218e49014e8b9676004416882e116860b6c59e82e316a600c450082a70c724cc41cc40cd96760b8c5a984d9169213745a383ad09be2d3c0128e8b16960b6c59e82d5167e0b845a180cd01920b4408e80310cc60a8415382bb06aa0dac59c8b35044e43a439b86ed007e2aac2d095289d170b8c5a9801109a63a2aa96c6390d31414e26c863720a5549e0f88e8f066a2d0aa91ca012972048a93dc31b24f64a12a60c4bf099213145a58b47169202644054e0b967e0bdc5a885fd20b65302397c1ed02da1cbc7058803a9d607d60fa807c8e5f07b403294eb00060024002803f02aa2ce4397872920c61e742f68803168e181c5a984bf05ca38baa8fcb4303c62cdc08a8b4303c62e6459b534d863a4d3271fc2ed1c7d39361d484c9084217b4204879d0e0a01049d98b371c9a2cec73994d9a98e2cfa726c0410752132421085ed08121e743828e2b00d2393459f80fd04ee01f459c90351cb20cdc5a193e31d1e53bc59e4e4d884201049d98e4d166d4ece07d817900f939ce08c8b9980220882389c71303e207945cc4713884e53ac264806905be023c06887191b6a1e7473987130be22cec8e2832529b22ccca4f93b28e27023c16f84c900d253ac3894e7380d253ac38c879d1ce5) (ReplayFast.packedGroup 6 0x5362062c0ed03ba2cec0af8b4f000e2d1c03b8b33023a030ca7594ed16962cfc06282ed05ce05745a98b3d0e5a17c4a8b426f83ba2cec03b8b33019a047417c82f316862cf40f683290f2d07760ee80d1166a04d409994da83bb07741748b3f29da01dc59982f5168607b41778b3d011e0c1a0eec0d1166a04d4019801f004a00ac0188a0104ce09a4745935083330094015801101e253ac07784d1169504c60688b35006600c40478091167a2d2426c863b054e066423e40d181a207745a98077166602340038b47019a0094015801105da20ac09880ef29ea045408c8aab166e2d2c0b684bb157104c60ee8b5300ee2ccc0f3808d000e2d1c03280cd096e1364269871916922d2c3ce813081a307745a980771666079c0468007168e01940668b3f29da0a2438c879d01a213642698b49169604c61d694d7080d034659f94ed00ee2ccc0f380cd011a019414487190f961c4471b8131167609bc1948b43064a03440ee8b530dba2d3c1938b3d02622cec11580771666079c0668033002216342a98555169211f43128ed505190c9e03b8b3303ba2d4c59f826f02622cec1948b430dba2d3ca7681e7019a023403282890e321f2c019858d0aa615545a4863b08f90a2603b8b3302622cec1378329168607745a98007168e131c36e8b4e84df2cfc06881311676001c5a3826f16860a2474f951885132cfca76832684df0344a768131167601dc5998829000e2d1c012802b002212dc25d80ef1696044ca8c40d1a9da07745a98131167601dc59981e7000e2d1c08e803301da0be41798b43167a0ca41ab80d1064e062c26085531692199423e41dd82622cec03b8b3303ba09bc59f94ed06560a245558329095e2d0a137c1dd000e2d1c0988b3b0be201dc59982e72a162cf20eec007168e04c459d85f100ee2ccc08e802500560044137838901e253ac0ee80ef16960ca426884cd16862d3c5a48ed510410e260988b3b29b201dc599813116760a241948b43000e2d1c26481e7019a023403287190f3a1c5c3e487110e6a09bc2f8811d006600441cc83550cbe062c31285531aaa2aac1878f4501b62d2c23e8e7516910a260038389168d09be0038b47099204c459d85f100ee2ccc0f3808d019a047419286ef03bb001c5a3807716660474012802b002203c4a7580ef169613442668b4f1f0a2d22098c03103ba04c4a76918b167d04c60be81dd026200c414483268263001c5a38077006213245a982f7026209ba0eec03103ba0bd4a68826683bb0774a7594ed16962cfc1748f4483bb17b45a18b510bf217f40ee8007168e2d4c1c4c4c9064f01dc599808d03ce047406686ee83bb001c5a38b53099201dc59981e7011a0194066811d006600c41928463167e53b413393e30e221c640768b3d0e6a1e741ab818b0aa640cc23e8b49075a103a007c4cf1695001e1c48b3b064e2aac03b8b33000e0ca45a184af16a2003c2fb8007064a00cc00f8025005600c40088a0103b912be1758275167d0e26a6f800e864f003c20a832700ee366c2878536864f01dc25741dda4060e62062c07716660094015801103b9003e019800f08360314a8141dd9e3604645a18e8306522cea062c00f00ee2ccc012802b02be2d3c06281e103da2cdc5a1904d1d3a2cfa062c03300ee0774555903529d62ccc08e8e39018a36d425f870316a63a545a2933d16a10776019800f0711057e287807702b3162429b40c58066003c20d841d00ee2ccc066811d018a38e47078db500064eaa062c0772069003e03b8b33019a047425b84db09aa133c5a78b49169607bc04894eb1c1e2ccc0af90351555001e03b8b33019a047400384b709b613542678b4f16922d2c0f7809129d61bba003c01f018a001c5a5800f245a2aaa007c00f167e00cc062841b04ea4e4a007c007169600cc062841b004a00ac00883270232202c71f9508800f00cc062841b0bda01dc59980cd29d6003c5a78b4d0e562aac2ab8159206a10c459f872d1b6a07743798703167601f4003825c8e57209c6cd816f166d155e03b81591b6a40d438184c32a41003ea758033018a106c2f6850f00ee2ccc066811d140207bc25e86ef011a003c59a8b3b026653fa062c0770aae36d438194e11556031459d81dd167e54045a59035098753b474a8b4527822d420eec03100220c9c17484c2818b538455585571b6a1c0c13a81dd167e031419341dd80ee2d4421d8437206a07745a5455780ee2ccc2ab81e1166e209c555815980ee2ccc08e903502b1155e03b8b33023a0572193c07716660194066811d00660c9c17482eb05ce2cec5a18b3d03da023c71d8e2f29d62d2ca80841b0bda437439590e0864f01dc59980cd023a00cc012802b0022280407794f501e204545558b3702da07840aa8e1f1b6a02340018703166a01f40998135064d130ea608b530c0e09a2231c2e90062544a183c0cd023a00c43778289864a09aa098c31d23f9034639d87770ebe08ac194828905fa3b3203bc0d100ee2d4c17b8b3b003e03641768b3f04ea088c5554077860e03440968b35011a04c409780cd1402118c59f82e705d22cf459d84c300ee1d445558b510aae36c45a345579676019c264871129d603ec5a58e73166d01de26180d108c62cfc1748b3b00ce04b459a82eb16860b9c59e8357025e0ddc183808d019a54bc3888557168e)) (q (ReplayFast.packedGroup 6 0x18c5a181ed02622cfc08c811516962cdc0b6800716760ca41398b5104ba2ce2003c131167e001c5a18155864e2aac7008b39007e003c0688b33022a2cdc0b68119169607b4078806327c62cf4a778701100504c60038327155609dc13a8131167208b459d4131801e03641938aab04ea099c59d40079686003c06a83271556001c1308b3b0776023c0488b3d169208d40988b45279a2ce40aa826f9696046413b8b3e82ab001c0478b3d046a02445a4800f01aa4f3459c832709c20bbc59f811b29ca003a098c3bb001a000c19280d1166607b400780f1064e2aac0988b3f023204545a58b37085a05b4832807c82630eec0468b35011e2cf4006832501a22ccc0f6800f064e2aac0038011026240b459b816d07360554725872d034a1ddc137413196a204c483343bb864a034459981ed001e03c406c83271556018c3d08e2f0e8e38ac394840f05de0eec59f8b4504ee2d4459c90f320b62d1c2f68306881f034459981ed001e03c41938aab00c6001c0088b4b205a046459b8b3f1c320e6c7be8b3529e635ea1ddc327001e03540698007140213841778b3f02362d04197838929ca2ce21c4c22d20290bbe0078327155604542ab4261864a03445998b4303da003c07880db064e2aac031826104e609d459c8b51167e04645a5825d85121e847178e1f0dfa1d3400280131d2a01f412e8b45084e17b47a18b468513003c08c8b4b01a22ccc07883271556023c0068b3d02aa463c6da8b450e063a52130c3271556034481a41dd85760c22068c00f01a2057608a8b37023253da068c32715562cfca908007002253540b2400f801e034459d83272a31048e2b2819c81a3003c06882f716a6537406882f716a6003c1938aab024609dc59c8b51168210ec2208b47169a2d14726815c82472d445008123168e17fc7a783bb25e2467c5a04123864e2aac09180d105ee2d4c0078277167205745a0412381a20bdc5a9800f04c20c9c555827716722d0480b8b451c9a2d32068c06f001e53b41938aab00c600440918b4b1c4a2d2404881dd168e13041d6827701a22ce45a08b5320b639642b0833705b217b45a18b3303da1bd20eec123169601bc00884cf01de00bc5a885ff08763d3a091cb51001e048c098c5fd297d048e0ee8b47001e0bec00894e704d20bbc868400f967e04c43778b4b001e2cec1748288801f1bbc5a58b3f026201c40088389001e12fc25c8b5316920bb404c80ee801f2cfc0078e9b16a5003e59f800f081e2cf416d86ef169653ac1938aab00c61c5c0478e2f0e9a43841c4813100e2004438c8b49013203bc1758b4306522ccc29981228e332cfc007840f167a0b6c3778b4b29d60c9c55580630e2e023c38c877929f51c5e59f8f1d2a3d0e262078b3d04560b6c1938aab16821bbc5a594eb167e04c403180ed096e136c26a84dd169e2d245a983892a4e07bc5994389811e1c5c3af8388881f0c9c5558273081d1bbe59f8b510262133c21d84f88263391c5a8872f0dde2d1c1938aab0e722d2439d8b4508462d1c5a886ef0e5e1ce45a4873b168a0ea40688b530992003c1938aab00c610247158f5517320c3c5a18b3705ce03ec098473b8882541239ccb470e5e03445a984c9001e0eb439c84090f2a38dc187830905ce0aa459e822b26b11ce61938ef08e5f2d1c5a584bb064e2aac21394eb0dde003c031872f167a0c3c1758b432a3e3cb4a77472f80221cae8908e868b1b4f8c70082cc8aaf066459b400f801e2cec74d8b530be22d1c2ab858d16961c4e26784f88b1b47745a88e9b16a6003c59d85f1168e17b42ab8ffb16920c9c5558b3d0b1a2d147a186ef81da0c3a2c6c62709c21314020842d194a43ec2e5861c8aaf2d4421d8b4d169600442d18221166d003e174800f1e8a2d2a007c5ed20ce2cf40088e9b16a60ba4868800f168e0c9c55587130eb22d3a007c2e90512003a261c055044512be0298e5c864f0c9c5a844638106403ca58440f967e2ce4173951487130c2c154935884df09bc0cd4327864e2d2c1c3c447203d0cae02a844501090c9e41394e9166d0c1e25d841f1dcd0bbe5a984d91692137c5a794d7075a024403494eb096e08d459e82d31c2a3dcc0f781f11cd50a265a881ddaa4644420adc01109b6056c17481dd21a1056e26d8a01167e14cca5c8b33206a130c37e872504d609a419282f502b607b45a1426f86aa0e1a0eed1c5022a2cdc08c8b4b03332d04192833706662ccc3978b4282bb132416c94ed03322cf4047815d169a10a472c91bb16860cdc599903503da52820ccd06702b9057e2dc85e882632cf40f194ee81a3195427089ff211503361d7933c818b046471f4077955601dc0629121167d01de066801100ee0bb475040cd800e00b400e802f01322d245a884c1168e17ec21d90f8818b01bca90407795562cfc13a8e0b1675001e5008033000e2d1c0688b35026604d403b84b70992131c2608b53169e2d242b6905708f901de1378b5303ba2cec0af8b4f004a00ac03b8b37104e3364a984077818a09bc5a9813102be2d3c0cc80771666033408e81e11c42383a137c15f169e03140cc80d1166a001c5a380771666007c012826f167e3adc5a58289166e055c6e28aaa851303141378d91167d09be0ee815da98e2cea062c1dd1676001c5a3807716660334062826f16a617c43a78b4305d6) (ReplayFast.packedGroup 6 0x40ba743c1330341376e9658dda971316fc5c44d9b9692366a4c8c1df13213a0e1bc94109ce707e41104d8580623612735c64f1f9938462608e109cb312047f34b8f82322e3a726c4bb2a49392e08c8f268c6316043184ca18b7e3282723c0f327e538fe2668ffc9c7705ac9df4803838a200a405c1b3101538863248f2a9c37022c9f641a383f6068a70cc10d288d3856035939097eb1a7c5fa4e0b883e461a700c11f1d49371e1bd92cc8b1f142c2c74dc5876e49a26ddc2352289361600f9352830f07a40c34d4182d64d722cbc59724b934fe18d9284814f029c8f643b9875e0ee429447ef8c7e191426e87ee9a4f092c127822f2835347e0848f8c97ef10d477c4bf1821246023bdc05d0ef52c8e1569402963f016c1d8849d07f92c762669504824707fc09381bf02452c662b68da6953b0bcc31d8fa6881f103c58f8429084a108458e440f881e2a74217842b16452a7669f84311631103e2078d409313347c6934985828a050c3d7498185ea09b24bac3cd0a823f2a48fc69b0a8213fc412925f0f86247c2ac496b9f7a3e82459c7d3131222cc976897492c31a9c8374911842245d2459c9111165254e2c8857b2362491c7df49118fa626244a982130a9a1ad440a87d526f625ac78a923712c123be1da86ba8fa71b9c477896b09ce1f4c4a9891112c240145fb8980922325ac2738953083a13c454e930891df23bc4b08d8513021a744a984eb24b123be4778d8513021a744a986b90c2a2614181882324163fe43ef83c309c22fc47c389109b3736540724d85a00a2584477864f0d4213ac6c2895312220c043e98ff9061229ba65bc13b177523be4a988ef04221f4c35c830322ea0e94275878112c21be430b89810d3a4a4465b47d38fa622ca6cac6531b0533f634e8b448fa7152c4b0854312ea3c544b584e70a06254c10986e719fa16242d483031fee1f4a6bdc5cb0c3533f66f786df1f6a4c2c29a4cb78dbe16248514ca9a38e498c7274ca79bae14e2652c213264108fe131823e98b706049104c078b6e3f725ffd365059d1cb634f872c97f3105494448618d4621825f8c615238e2612207c40f1aa12e8e11985d71f152e662be864f08d20f842594b8f89a613e2238c58f08e203bc4c6c59313192e263308f7f0c8e193467c4b818d3a1a7c4dd4b558b02148a59acb3516aa2d5a5bec539024a4ada5a9c29d047d2d461a1834505ea501a5a7c5db0c392d2e34f8fce876b140c7ef852300be0ff41da83af0a6a14e410191932351248634f91f51242428a48bc917169624225a6cdf1267d2d2e2a188990d3e2d125a4c64b1b052d1e1c086e4968b3fe437b85a3252d057e324815e922f245c2a18b40968716442858fd68fbb1ffc2f9c7dd0be52d061818898922f0c0c48b470d808e0f4c38680a082af12ec0ab499182e6264259fc7170b9237648724b3d8bfa4f6259dc3e7282917463b787bd0ba20d7239cc4d70e712ce60cd81a103fe15c2008c4c500212c6e58e848316352cde02f922907fd2cd604d8b5517f20ac46034b3385ea3c8a592c0d91b292b7e018803522f63f441ff4ad192ba255c1e68958957323b44b9813b11612aae25a857d08fa12b2257c2bb095d280677486e293ff363c2258935899a11d248fc4811ced2476090871c83ab075c02b81d491a3017402c81d8917f034c06e821e90570a0c3e6482982564892413cfad1bcd2086093819c9017049c0f9819c900704243e5c05701711f2632282cd09b243c23e3c035053e0a9417991988f2f171c0fa47798ef21e5c56f827318b51e5e13b827115b91de66278adb04ea31323bbc36b0ad51dd602980848ebf3f0c2f3475d8c9a0a5c1bc82cc8eb325e448591c712f51d461f991828e9f16dc30989348e9b1b1425a473b86fa075239cc3b108f91cbe8a8836e8e5b04ec7e747198b36153a38bc0330046051a37ac4e7123d1bbe266849708f115962a088d08aaf026426b904681a303445c78b7d05562e2225fc1ff1bed05a60b484bf174605dc56844bf82e205ac561440f963e10b459243bb8b7e16e430c43898b8a4bc2194c06f07110c9e08c8d9685df2ffc5f842898a064e12137c6510bd1099e32a93ae84c30c0c8aa425d8c9a0a5c32241f588da3cca06ac0d50532045c9e684b083bb043405b419986f61a947ac415d8d3e42020adc6532659055634a834082630be482540e3824e4f0a068c0d119fa0abc65b40d185620ab465440cf8d8a329a03bc4971fea008c9254011875640a2007c64b1efd001e1b5904f062237dc2bf8d46800b00141938aab000e2cec16a82db04e62cfc59e81dd1671001e0038b37000a033c00780d3064e2aac00880d116860b5ca888b3f169606640aa4007800a003c08a8b3f05ae2d0c1698b3d05b22d4c16a950716750016002815d001d0016002800716760c9ca984007801e0c9c5558007167209bc03b8b47064e2aac25e84bf169e2d4c303815a80ef0c9c25d84c9098e2d2c5a98077169d001e116800f01b209a45a890f30bfa038c5a34005800a2cec00380d196820ccc1a54005800e0344599800f01e20c9c555806304ea09cc59f8b511672046408a8b4b166e05b40f081f50f421bf409880051c1d07d60688b33001e045459b81e1064e2aac0b6808f011a532c1444131801e03c419381f51555001e0688b33001e03c406d83271556))) (q (q (ReplayFast.packedGroup 6 0x34e43368d0a8ac3014c11180d920b6158411686050bfa180c9f44605944a118c3024a2580a6088c06c905b045a2894127460580a6088c06c905b0ac208b430293e89a1b0fac1274561888a014c116824f0ac2014c2e0c0d3044515862e082f70ac208b402994b300d642dc99f86032661170602994b3045a01ac68685c104d2037c12785d92665343611691bb0872014c12785d90c1117066b4843900a6372468686091d561b3c32986930b8214942004d699ad2379c095831d045a014c11180d91bd2416a6f3c0530446014c116806b01a6379a6f4cc6b049d35a621c822d00d646ec7208d691d51379e85b824e9a1b34340298eac9a1b372421c90a899fb3d14076867c8e63185c3984cd9a35a52a42f44c8184ba13647d74b9d80b2093a0b6c16d02e62e72632c64d0b8e0a543204c2f82e23192397c72f06ed28963098dc888c710fca7c85ff006a118c06c82688fe7025c3f9494181ae03ac27c49398d4a3c82494cef11b3d164e03580512865065e0cb85931f7524862858536904f5214002479f840205923b7c6e119b21b8a39fc3091a110b4e04782d31c5d19f608c84f88ba7384474493b88ba30a5c9d745718b12360228ec3950cd1146e9c286931fb9101607b8e0e86270834899417b862615c41be83790da61b1c0bd851d080a252c4a688e112722294107851a880b1b1c369837906fa0c4c0bd851d0ae210142e8451d8a3a1ae228dc5430a350e861d088a70a7e22aa202c6d30d8e0c0c33e84050ba519f6181893d04220e94a04877c880b0c0c10683a50efa1cfc9c784048a3b140c7ef8f4b1d4a147438b843726a91016202900512f2434ca474405841a3be44ad89590a8610122e9c8a3115a08441d2877d0e7e523c09c8fdf224e51f22e8c17b0d8e1ae4181837d111e05ec18986d30d8e174447385031e963a9421b88de8ba3084c2a189208a3b140c28e43a18a96150c4ac417b8ae20df40bd83790da60e844a288f112fa06044aa82110ba21f3c2d484eb09ce258c4b68f1502ba25da2e8c94511e225f40c0895504221cfc3de8de7208204e47ef897687431624363817b0ae225f4371838106fa23c44aa821120320de44a2837d11e206043b7835d0cfa1bda189c17b0ae20de43638e45062625544be8945042206042e885890dc60e0496f91f5074219f49d1877c8ba305ec1898379128a39142b8897d03022554108837d0ba6174480c46fb83fe067a2e9c94512fa06044aa82110da61b1c1c08cc5033e05744bb821d144a4a1c413451da83214da189ce4506f21b1c18989390a3a1ae43088941060633f228ec939042237bc640893a880b256445382110a350c4e7aa8e4503021b1c6f7857106fa0de436986cd080a251c1088313125237a410e88a70ba6150c35c89590a063f7c7a5851d1d49174e0c08c24880b3d54722857106fa0de436384050ba618b44a745d386f20df42b88e450d8e3d542028ec70d7218442a588ae880b1b4c37d84050d3a0c0c219d2ff2715101634e853f09d6252c37b86f11ff2140c7a58ea50f3e1f5c1e184050ba609dc21946fb8d8e06043698ec70df6252c1e592b50b121b7c32a8d0c8df71a742818f4b1d4a1ae4a0c8ecd078617fc74384eb1b5a30bc1388ff886270e0c37d83129eab15c44a68e450ae222b410886c71bde256c77cc54b19013916363837d02f623844788def11c6223c2a5821319030c0c27591748a3b017c77c84190a39237e1d78e8b08351f4627386768eff026ca40473187ce3882357c3af26a913ee092853682f732042b888df0d360de40bd88a3115a2294108882682f732041bc86c71c8a24e4109854d02f61dfc3e8839f275a37b20bdc3791c8a153449c82130ae224fc46f880f0e621ecc357817b213213ec3538153127a426c4a14e45990215c446f854d041e3d54722894c9eab083c34d88269e9f150484b4c8186fa32042a6888e99030df447086ad043a320274bc6611efd32064478213190137a60d0813500663a5a46fcde911be252c45582130a9a39126f4c37d0d5a472c7a788a51bd2223a7a7c6ad06fa472c09d88e10426391274bce87033e485c07581ff0a9e07f474b841a9e5b4d0c01b85c72351237e09c88de9e5708448994f298c26450a65dccbb1a1609c46724f278c4246e2722c6b5102a1f543638e45275a169a6f4c6c704221ad4722881507021f546f445ab81f216aa640c3531901237e3698fde89f70de41be88df1276084427584fa9e3b0c0ca454ab782de2ada6f3c97d1bce23c277cd331028d3bc69aa8b0c9dd34da47d14ee78876523276ecd8f26ae14e217ac53926e20bd48db4e1781be4d0c70b4ed580c2177c76e4e179c2e52da766c503235217dc29c45ab890612e4719451d8bee3d0a271c8b511e204ec4bb431387060c4a247d4090f9e1a7c1e384e30a7e14742d581ad091d3ade34a8b508ae30df41bc85711d6d30a66188c2904ea2b5a763c30309d62442475c8eb0422253a74bc6cd29fe0d222b8c50b0da61b34363859128ce46bc3718e97072a15c426c8f6f0c6e3b1c29e4eb786f21b4c36385911d6e46ba74ec50b0b223a72763c6010cd53ade37181fd14013a96a0c853885bb0b8416e8cce9d3f0df436691e7280123de10988f69d3b3eec7b785369d2f142c2c891af0dc61a640fe94989d2b1a4434b951c9d1f15244944e8b8b32) (ReplayFast.packedGroup 6 0x2412143c95b0dce2e0414384ff18b6162494592350caa0e0484589470b42378a143c6a12906238a142c653016a0b320c1c963170247348e7415992ae05645c08285030626e4466835883070a140ac833906be2e041df835d134e0d7443c887b08b6207441187f123b637743f586f90caa19641438d6d2516060c0c285890ab214043f387d107a20c1437682d2877f05643e98338850b056419c835f170226ec4e689c308b613fc43f887d0dce207441192ad1b0220243f587ad0df2060c0c28589251619543438629050e0a142da87e70b163e7c3e883cf01ee384a1afc9a3133e266c4ce835d879a116c3ec92fd08050ce619c89b725da26ba19cc15917020ce44dc899b10f626fc43c89bb134e116c40e8dab23b61fc46ee8809078a0f4414382850caa19641af83bf255a15743448589168e0d721dfc183030a384a1afc4e9060a3fe21accdab138d0ce65c0815906720d6441186f10fbe203c1e690c92142274c33f86b086b327344e789c308b613fc95688230de220940be81810f5a1ecc3ea88fb0a823d3c9bd8f9f0272082404d81d08673268c4cf899d134a13fc56992da82b30ce40ac8f610d42332c2df856b03fe406c34c4159877e283c4de83390c320fe427a81a3079a05f40ac856b026a35346fb936727e2321c2d08d4882b3354c4e2815902b90ce619c868f06b21b9c1af85471996198474b8a2908ae2c6c32693c51ba9151e7b0835986b20efe311942b1942363c5c4435993960d644de435fa6ae38b47984359867213f44d883cd1aa641c44e88547118d0ce61ac86cf06be0efc2df8e971b1e0ce21dfcf6106bf0d6436586c50d9e0d7c2df86611d2e1b846c7942e86bf272c4de861907f20d7c22a8d8f0bde0f341df45ef9702270c27f94511afd0d7e30c83f909ea0f341af8d5313890d7e1e68c471a8a15541af43bf89e2139c6a4435f879a354c48f89d086b30d646c7835f0dce4b4c23a83bf21960ce635086990cc2183c19c8d6e86bf0d646c7835f136e26bc7d086a70bde26d21afc3591b1e0d7c2f7c62328550d7e1ac89bd08aa2e044d883cd0fcd0d661af84571ec20d7c22b89cb08ae0fe41ac89c088af16fc330864686b32e0430c89b1137a189427f83cd1a063f5c6238d4508ae26841ab83591a7a1b743238d4f0b5a171416f8e0726aa350c2f7865f27e926864d289a10d4e25d24e5c9b7273626d227ac9cf2736272a1afc35f09ea1a843738d6f20ba19943198fcf053d13d61af8a29141e0d7c27a8a298cc24acc74b44f5936213d44de465fa4ce197a507c9b7135e3fdc4da49c1938626e44e288cd1aa526f64e0939b137926c64dd8ffd139d0d7e1af86a127ee193474b895712ba256427ac3cd1aa6257a1afcfd305e20e0413f8b8106be13d414f823b1452283c4d84a29a50a1b2474b4a0f85e20a7c2e3823b0c32283c31f86c90d31283e36e952d14522a6c2aa8aa689eb2e041c0835f02f613d24d8c9c3137227144ccc3cd1aa50d7e4d8899903020d7a27ac64d07f22de4346863f0cc2198c30c8a9b151e12142408a0f153e043427a4b798c9a2e0436a86db0db218fc7bf83bb16f2270c4dc8feb13892de627883f91fae2de4801899b0302139c6255003879a3ff64e58ff78a8225827e9c2f11fa61b2432693fc9fd723349054fd79a9a35142aa8c469fa70bc41fc8fd3053e4edc11d86dd0cc254b43508fd69fa70a547e986a10dce1b54a5d88e29fa70fe47e9868d0c7e1b743308fd78c322a6c5148aa7151e15544e188cd13713f4e7e786d91efe258c8e6896112bd3f3e0bd86d49cb74d7c72d4fcd86f6447a7e5c6210bc92de64e08b79139d3efe76086989f7b15ec84a93d51d83006c76049218b2224827d6c66127513e8e1c886650dc11ed672787b51af9099e13f82669f0b164491a4f7d8c9a1b52437c01b10de3f4c14986048d0f1b8c36f83810caa0d6c343862a8ecf16fc33087670c813dce9b381da9ec318748914f5986664f8a7aac3df16a92f2640181c5028e052c0958df2822b04548ee4b1b8b7e19349bf864695632c6c5584bc387520f4a567c27113c52b3657e8af304e22c22560c64d0c81211e5e48ac104e62f0a420c57b1fd520c63bc8acf02f205bc56582711599006e00d883106a520f632b8d7c906b0dec8a441698aa611d2038c651287101be32b88b280db0f0c800406b86fa02d432982ce804b030c03e401b80360094897883c804b006c749807100de01b44239179004a41bc35486a7106a21041a3939f0dba183a012c69f1eaa40ec41a401b80da01ac012801b225e05340b44f5580e201bc03691b70a791fa62d787e89e4316fc77cc6610c1d2bfe13b8afe9de31a5c302829d06e93b3602f92949c871b647d74d538d3a482a593cb27165a4e946a94a998d2a1a5c3068a991c853b1e31f864505e64ff2593d163292a2c9a3f2c61707d61ae436186c5200519c698887e50ce13ab630b922b20093aae351928f24053a962de822d0bc9100e864840324613a268c285850da212d25bbcb77035606a45dc4b77800a069c5bb4e8782f60b1a722c09523c539060e880e51bed15862b0877496c7022c0488b629c5b15a426b93569bd31cbc6fb4de786f20dba6e4c539161a1a5c69c4d699aca14a2512c3a9144934e69789372944b01a42648e2c87af145c02583d68c0b144c28880368c07)) (q (ReplayFast.packedGroup 6 0x1f749684e6f8c2e2cea643c87b190d269e8ad8baf07e216043278e6f247e01644d39469016e036c086847d1ba140b680987af10f940a6035828505ce5472234cd4f235e11a40c98036973712042438b9a9e5b41b479692cea047025c049908485a7425c8bf813905a5407e04b809305993d863098f60a0330364a8d48bda2023da416748bb87e2210245cc64f2282505245bd2cf116e41b42a688bc916f4b3c8368f2d20da406496788b920d61a9c45d8549116e0fac7b948b9a0da406496788b920d61a9c45d8549116e3dcc1e19306a033153496750158a8222aa807c241180d40162db91a8a00701ac08a82849ffb0b3491782ce9fbb456c7ee8ff7828a050c43d4feda2b63f740a28143175e21ea7f5cf870e5a056a4e5c2431205166e2cd89ca9e772c9422b4377aa360dda722c21123ad316e0798f3a90df16dc62d45758aea21ba19cc54106712c8e0798b22923f00b448f415781f6055a2f7ce450bdd3f5e30990ae9a9b147c6a64e73822e39ca6c2c0331b0939162dd8e4496c702345b146318a0e18c24b5c54112d51f263e4864081ab02ac06a480f81a6203a7e9c0332329001e0fe80069e77011c79d4bf5878e2fd2238c50b08e1247e010891e923b05dc48e4fd1820253c27e7c64d23211c760bb871c8fb34b2c3ec4fc3804602cc02f923e9f43105428192b69f271a64751851f27113aae01984171d5513d61c9839109e93dce20a850316fa3f8a7b8c72b06dd0b4e1e182d29ec342c495890ae9e9f160ca434f318b122fe2796c5411259264e0c880368403080437146a98d521a9c4c94a998d222a6278dc0ef1e82166c29b4f198d52496a778c5831dd310542818b7d1fbd3ad65db850b10be4812755c50d256d332e66582c69d43386416743138d4a0c4a722c3e128e1389608587ca9c474ebc7878e178cc611d26a1d0671a85312e62591129c0f016402e81da9bdb080c1a44de3806e21ec9784dc79536371c3704dc98a5e0d226e3c2f7069136ae97482489adb16442bd90c69ad3143c9bb4b8987c62e226b2c3f128e1353e2c88f709a9b04ac9934d458bce17ac3499428930b19444c24d4384d20ba41634d3d81b203b427b4b898b6e0fdc5c44ab3824a049c5594d39a6ee051a691c6a30b724cc2690c269267e39b2681c2112675332e92882ca990f197c8d44a698d2a29a42f24c5b8b7624a262ccdd91dad312e2b0844e988f0f6c3434bed8a0614f25dbc50b13192e4e9db8642972306049564b8787da2e1c2294b898d4a06bc43e4b8780a2149a5c0c39501dd2de686f844c871b015c167438b87160e340774b4786820d141c58f40968b05ec16645b5a82e16d258dc2c7173a0b2a0d0c1270341268e0b089a2906b0e3c41a460d84c6183256fc65f13412b4e1bc927895a3143447d435f8b0a0d7a565c37d137702d42c281d68a1326ec05a850885a716141694ab5a0ba0a92559c2e306912ac690b8348954f1a74843473d8e7a157a54dd30d0dc12576325893882b305644a343138a0623ea0acc15912ba238c9c7877d0626229a514d2af0dc1283e181947c93a3139c84549cf8cc21b924e6cd2b172e34d47058d248433036c07582189397166407745098b063fbc29285091381271e56589c718b205c45f649c795962b6a4e1c9c3138e120c2408b90938f34842438b92938b2ac455a8481090e2aca4e1cb951a5a121469149c19ee607624ddc5831fde149429585090a0e0ff44dd805b1ee526fe9a78cc51bed05664a3895d0d3a229c109815925ee24120acc15913721b9c352948311df160c47749bda6520ff24ddcecd07f926e64b192cf0a9a229a4dacd7704a61b92142c37d050926ce75d82c693633d9c9f049af8c462a8a00dc01b1de1269e00d8d688fe7006c3f949a5803639124d1c01b1b91181600d86049343006c69c499f80363aaa4cec01b1e591dee00d877a8edf006c3b7499b8036385a3f7c01b0fdd261600d8ee892eb006c4c24471803611c23afc01b0ebd155e00d8556923f006c56f4829803620a23d7c01b0f5d23ee00d911c919b006c71248c78036405243fc01b2799031600d80c48263006c098487d80364d4243dc01b1f85203e00d92808fd7006c90147e180364f423ecc01b25b91f4e00d93868fa3006c6e3458f8036163a396c01b170d1a2600d93608d0f006c997465f80364d0a276c01b09d9191e00d92c28c53006c8d145ef80363f422dac01b1d69162e00d90b68abb006c862454780364122280c01b204513d600d903c89d3006c826445780363e4a1e7c01b1e310e8e00d8f1a86bb006c75040ef803603ba01bc01b006d06be00d8d6483070e8c2d4415992b2251c0ac821d0296238c4538b81104a1f543db820d027606bc0be81830a8642646f6872d12b6162427e94bc83070fe45688bb682b3060c35081590dce366c1e78b8106ba255c1ac8b450602245a1aec1830d4205643738d9b079e039c35c861d1f5a255c4ad835d11650f3e35081590dce366c5c083ce88073b047d743d18c0214f20acc947170205640c1938b07023e121e7d1df13650f163fe83bf86061f421afc01b016a21dc7c38f6d1c4607621acc3cd1fda1f3c3fe87a925fa4b4219cc3cd12ea19fc34087e10b990c16153940d05e21b82169c37d016a3db40ec845525390a1e325943a82b325640c18159170224ec14389472606) (ReplayFast.packedGroup 6 0x3f3c7938e9d003e008c42083b30d2a434c7ed43b384ba320423a42ab940241aa132c969079a25ca00dc3c902b1001e6a282ab211e16dc137801b0d46001c8f38416800f35142db82ab04de1944794801b0d46227413286511e5216dc137917b1b9a1984a1d8e971cda0ec47f9938902f6001c1678e7921dd001e330946702f6142c2c886c5059e273c2b9830f022a001a132c17b22f63ff402d83b307f641c416383af01520c3c74d82650c1d22766a285b7055609bc3288f29284a006c351831906f23d4c7c9805b059a0b3c1478115061e035c94d8933071e0c646358d6b019e43942fe8828855735141559141003616dc57d9277259e4dac281898a8557351475e8f290da21b0c30991b900361ab41848353197a343c97190951a020aac44e92ce9ca30dec94c4d459a8a39447a790fa9a8b3af400d86ad0c424b3c75b8d449d7b1ab48e692ce9d6f4dac65d4e8f82c22d424d9c9b31a85394634d86f720d61df435389511e5623b264dc0571ca12beea37815f1a462e22578cc9b15f62bc26bbc6931fee504a69cc6931d6d32ee28183e326ee2e261fb83e3190d262e2db898b1a9527062c1801f028a27021d9d17b07f60ecc1d7924923aa5034307498b8b6e1a8c5c4823b047d105e1f1865f219d08fe18d823e854b2b4401b8697082e14f211dc2531ba60a946bb8ab5047649ec298834888e7140c7ef94170e2e34e2100d1530685006e836820100364b3c7a78e8e803722dc0af801b0402262c324837d0b724444a3791b90d46450c35684729317006c8dc86ad069a34a488e84739a523be200dc15f237241b410086ad003632ec3568ebd1315006e2bf85b902be51bc351837b032a11cc766864700353be677c8620a287162c21b91209d7b10dc8d84cbb8b72057c3518ebd197545061f591398c264832490c111059d1d9e32882ce84031ab445b876704020d340af91b90c920f9c0bd88bd1a520fc48e692be8f930de414b87c8840322dc0af87671e4e080445b815f2372248421b87670b7251bc3519097052a162c890c50f2589437636982ce924322dc0af87671e4e080445b815f0ece2484793cfcf00b61d7275ed1b902be11141a68d29257d32ee8bd8dcd064624ca490d1b90d5a188432485b912411d9e45b8f27237234a465d86a31d7a142c2c890dd139e0d9c3b34cbb916e44847938c0723720c2469486ad069a184c8a08cbaa2433c9c45b91b91a523be62dc91211df13c9e89c8f26a28341b44c55139916e46e4356834d1a524472897c5b90d46433a793c6ad1e4e22da4d9d06704be26ca890c5fb1b1e3e62885c29320e1394683887cb01b20a9a558cab1221505467b78e5102a144768dc815f088a0c245775113a1ce3db2593cb27089a05622b7cf450ade056a888c2950f9143ee87d92ce961b17dc58650fba7361592414d2e510520d22879ce7d08a1423e04b809301a6037c84750e981d20e5c54d4ebd8cc24eba46ad46f21a1232e7248ebd0595116e46a845b1195439606781d106d61b8286fcffb21ee190a1e8c69307a21b92590cb2102b143166b592170a6d2bee64d8afb04e22c1a4ecc3032189275e4ea89d708b6276286ec5bf0cc232846d8860ea1a7526c0ce49ab935226b422d89aa8247442c09186e29ebb36a47ae47678ece4fdc4e750d18cca198c0774eb5a672164475a50c988b6481a490c66112423a5c6c7860e9123153444850c78b7e1984490860aa18b0bfc48d49218cc24f8ca208920a16f090c2e749a789da12b245dc8bb134d42c6324826b1a523a92857c6571f65428e87384b2840f03bc2cd8397040d42867da866aa1371a4c2e283fd0a51425e71183b11e1d385e70b86449d6b491c75a50959aee094c37050698c82190c2e284749053143c2978e3d0dc513ee01b882909f53a767e780570eb92f064138bc08f8f3b043e3803688d341a42344a018cfe173a490c5bf0cc233e43b3864116664aca100c5911d3a24843628201140142162bd8e9c8037065400d869893a7084c46049c986ea41bc41048c19182083c47c49b793a626dc22d89c8a0df0dbc0fe837498f73fec776863e98f341bc44a4577a48212ca288cae118f631e2239c1950afe14442398576a10317143e3c7c720ad41c6a3682c6a06b13ac81a506f8422230263dc42318f541969aa89228b9f1a742e7481f8cc6207a82bc46b1e6541567ab8538a0a711ac7875049a09214da157c2af0de941366e092b700664baa3fdc7fb006611ea825cdb116f935262df8ad1a4022b4401b4b2f9ff643dc7cc4abf8b7e46a255ecabd04e22afa590cb2f164210bc2158b2c96432c842188d488d0b10b434245458a8a4d1a824c0eb1c19355e01983fe9a97148c36785e8965f352c6ab842d165d40d627389b6962b40d458a4d29a7c62cf49d74c1998322be266bc5810965327e672817118012c56694914d1629306666f842719c52bfe179829e95eb2bfc60c8af504ea32d257fccd715fe327a823c05f07fd41061fc840ea07b32645bf82af199d33be6778afd084a2bea677c429086233ba81dc4cf0cf9349601e803b00092c3e69a8b17085a34924c4c989161e44e45895035a06a2c4c2128b10a06b10a48a5503387e213c2602cb171a6a109c6954b0f980a107c587502f85da19aa624ce6106891a162118c4887971a7c41187df0796173434290708fbb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc302819310be26340ec86db1e7a088409490192171400e7c385df20050ef62c2947b1ce6217c8a5435fa64a3fac328803300460f841de8299044203a4882835e9fd7056c08b8feaa29743bc8014feb82b63db41f384f89a8f1b14361837d0152510c6a349518ca613b44a88feaa2930cd429d5041a08205628a2ccf11a2e09d459551438bfa0bdc82d511d8ada4f4a4d6c69d13592f0681c88968fd31a9c3f491d0904f209c5e04f2780425012792c08f1e49381e7038f2715d210945754f27884e10a46474e0799122b942188c8a9827381c12447d19826244a3e4c37b071e4a6c94c883503221f443e4829d052603926f1c6a31bc51f461fa815f25d11f26327887b243a1f420fac6510b7200a414b815f0f9207d479340718dce01c287fc68307650986130880692330c0c17f891893131a5c4c483310a7943be1238245006d280634a8a0095331a240b2436385ee501c1b185fd065e2a626bdc06901221304717441f890e0f5620f870b0f1a38ac1d4830707aa17b46bd474d8d861d32872c1db03ae049c9ee49cb9396253a852c6d30d9e0b3416782e71aa93506308942496672cf45994c7180c2016c7fe42a381ca0a8a637c52d1b651eee78e87bb1ae131b67ed869504b9302e32791ee933f140c1f183f7133d19f60bd867d059d302620a8b7c973f14bc6d44b718a5a36a25a0c0d901ae0e62564c3692035131e04790a4892b1c943c984c7293e45aa249c49309292b1e17f8b40957707dc0fc9234956f2b1c5cf8ab71a8205d45644ab7973e2adc55d4b5996e2302c6068b59231230225b8c16f18e22dc4636918918dd20c64188af4a1a70a441664f3f9ffa3cfc1634b339ade2ccc9454e7981da39e27fbc1db1fee07626abc01f1aad433e8738474a18f4c9490941af835e149a85ec2eb1add42864c093d91add23de10788f69ed718646414b1180c601a4588488b8132025c81f888a992f418c1654c759926325c3368c74847f0a4c11f499b87de0f744cd858a822b0b3408a82ce97ff0df45ff4b77a1424a2a5b2cb7718462ddc5b28bac9997194483382691ed6036466550878d461a4c2dd8e8e8bdf4da401b82470bdd3a3e32f8e8f006d266e0b08ed9133609a2838c651048e41b61fb9232a0af19442de82450bd1408634991e7035d405638b90fe9fef07cc79e4f558d423d527e7c98b1f0d3d5637394828a0b14147aa48b987e222e27aac6a524e24a7a7a9c061006d3cc66ff905b05ee35ba78ed07325e5256634f89588fdf13543f74f19929e084c4574ec58b0a3b124d6c69f12e1265e4cb912513592f3e298844a8fc31a5c18d831d282e14943f081468aef15dc2784827800a209c1588bce9df3090c44b4181830225f276cc31d26e93af60b181f926e214f275bc7170c613a766f587e09d07160c0a28ecd282537ae0a283ed28250fa61f480b1217911ae2358f6c8a0f141c34383f3028a14aa6e6cf0307fa149a3f1c319188e0de43f1838f153535a62e28928993741748384c4786320e3c7d44bc389da112a4d3d44b17850f661ec8c8108d60afc14889a69723044c25a40278526009a5a9c441096528a692288b285eb266c20882f48fc3311c3f043ff80aa0ffa507c3ff208e4c8a4c5c0b506fa161443b892503ad25462c280b123d5250e14a8284927f3c54404493da59e24f42e58f150a92056249ec8091db124be2778dea8957192c23384d3095524ae91e8df6924f06bc7df4925824e4c9a47fc6830ef523768cc9021053a00da404c54d20291a0e01a91f88ae343445694361a0da0d8227ac64b06f20a5c3ae80b3015a320404986470fb241bc27a90d108ce190a1b0c8b70ae21a744938361124a1a0c47f8fad13151a0e46e82650422393a1b0c8dd0c962d0c497906b103a06043418f1910120d8413f943c8f77195413f90208ae3006c12082aa87930c7c5a9401b8792006c00388eb1e390f26003801b129d0dfe0bd837e86b7326c7fe42658d361eea00dc01b259e1534454401b925619fc1e182650036048e1c783191e960d6c7f186c502450d6e352838f0632140c7a586c50da628a2132c69b0cfe0f348ef894a80370d6c00388b30ae2006c34d930720d61afc96783c307921a04353874502b2400449e8dcd04ca1534456493d927e250c132cf311b01006e34d930720d60f3400d86810d4e24f4473826523ee2e444b7457186b622cc003833912961a6c983906b07860f2434086a702b225448008bf90ae22532496c5bf10f90d6e4968d690c9a001c34d867f07860f341e48159141e3a0c83586bf0d061d143b98dcd0cc250f413f835b07021b8474dc6c51e953a0e83586a7128640047f18bf91d2e1c5c9e94a0f8d36283c4734dcda0021a9c476897b1fc604e4a474d69925a001c34d82ab0d7e465c3c28f2a925b24ac003867f20d60f341e486a7129605644a88503157e1054754833d1e4124ae496906d125524c62a98d8e925b19fc1e682ab20da22dc00386ad126224b420b906b218e3c6233fc69b24a619fc843401b8b96006a5a9c5c716a535160198d6886bf0df41af4cbd8052490a11fc5c3047d0a1e2df82869903171482b45078a0e3d52625c613189514261be850881ab161406a480f8b02203a559c32115652f2602b8bc8940346341a4498b9e3241aa44ece830dc518ae3f6862a8d531aa48354417852e) (ReplayFast.packedGroup 6 0x33741d5851503ca3d2c2538b7f008e12141e987890f221e4c38293b91c8e337c21e8af89d8b327c758c0a31cb136fe64f80a31b7e396626684f69b7f36fc2218af9193e028c5fb8cdf19ca338472c8ce709a213da72cc1e50b3e0a8462e8de190062dfa6dfc4f1193f028c64f8cdf099e4a9a65ec3ab07a5327e8a383f107ca3394051815919d210a46c98af8977b0b2461542a18852085e1d684c1177a391a0f2c0a303ca317410b8af91e6e327a10bc21719c62634126c44719d1085e1268e49049a079462e82171796395c65e424d849a0a8465ecc9f15f109361268cdd164b028c26142a1854207948de8c5c89b30bb426c8eb0842f085c57c47f980be37f41a042a1849a33745bf80a309862be401d82a1034a3394218817717962a743fc8ce8953b3f4c1d78ce11742337a3fcc2a10146093466e84c315f233940bb8bcb193e049421881a516fe00ec3fc843719be2e846708d4d149302645258ec48ff3292c3fc90470a3e2bbc47fd07f11fd1fe62ef8aee8543093466e80a309862be46728c9f02ee36fc5e5424d849a07947338c5c849b093457c8cd116fe2924243870b0f4a1fe48ab866d05520ab464c8ceb199e08bc54e82f3054233843128fe694932be41e18e2b15de085c5e5805d1492393466f8c9f0a624412524cbcb024a327a126cb7f049a33a250dcb250f1109360518087087e33948c48cde83cb028c0f28af9049a30040b38e7b17951c36243870c849b09345e5817519c926360518086849b079457c80a300fd085e0bb8ce48147028c6718a1b0146338c4c68cdd042e32f457c93b10dfa1e4c39287871c9a337c2998ce5180209341648cdb185651145e585a318ba1f1e40585530ada457c67042178f8e043c62e821719be14cc672816f1801085e4c68cdd020e2dfc02380a319c6121c72687950f461c2410b47c7931a33740518ce315f2292466f8ce523121f1c5bf4a498a66327a126c24d05924724615498d81b603640698de118ba043c2a38af919a2093499a8aef0462405a265c4cb19c51f1e0518ce302123174265c5a319c909360518ce319ca09345bf81091731093665e8af919ca29240518ce3049a33743e38c9f2312132a3e3c24d19ba1f1c06980db149203646f08c5d0a8e334465e8af9131a028c6718e471caa1bf415482b1055a1e1c64c8ccf0cda3e9c67586250c763964670424d8f8e034c06d8a4901b2378462e854719a232f457c898d1dce395415482b1055a32646678061049a177c6744ee781a6036c52480d91bc231742a38cbd15f233945258c9f02ee2f2c092852f1d463b163bd8aee8f8f034c06d8a4901b2378462e854719a2028c67187c708fe29240518ce3090633847168a4b21ad378667280a30b46338a65ecce50146338c0878b998b463172410c5331801085e0838b7f021e31748048bcb01e2035c0508217034a06a42a988211855085e07880d7201202847088216964b1e4c7264a498146338c50dcce713771674672498d8146338c67284310856109457c8cdd19be33a408880cd11ab33443e3c66d19d5085e5e5821719c118d61268cce89df10bc2148cdd19d2033466f44cb8a66337a10bc1a5035230ac093917c8147028c524908c83cb05e467240a399ca1f1c66e811919a20b640898af900c604345bf803b0116045c62e80f1085e4ecc37e80a319ce132c0f287a0814703c408c8113021a2dfc08b8c5d0f8e337457c803b085e4ecc57787030e961bfc384870102f2018c66880db01b2292c0518c2b0352077c62d8b230142027c10b891d21da3384667847f05520e6c5e584c91c5a410c7d38cdb00ba337c1b3863d0c6a09341db8ee71b66178a051c6ff0e121bf43e38cdd0232334416c811315f2018c0868b7f0076022c08b8c5d01e213bc7e887a119b60784600812d01461214670856d276a068c0d28b230bef0dac66740a38146028415681a5209e333a277c119022604345bf811718ba2bbc37f870901a6292c26484c519be33841db90e3298a11fc27790091ff62f2c2968ca10bee3b5c3bd47c78232334416c811315f2018c0868b7f0076022c08b8c5d01e2292c3e38cdf0992339421493b30dfa3f443d08cdb03ca077c0f08ce718563004577812d01a63cd419d8b9f118d1f1e21a811919a20b640898af9021a2dfc045811718ba292c67281790f8e14cc60088d5098a338424884f091ab0ebc069917715de04745b88f528f8f045c62e8ce50f2f167c67346059d4a4ac22f7c6e725163c8c37045b394361b522b7c6a10dce366a289c7c7045e1e5a0c9c1930a263e3a235d05726d2185c8bd43bd95760882058c0b107ea12ca1b2c6c706fe16441b2413784322c944d28eb1026d0d7e2d990ae8683197c1a042e791aa19aa149c35f10ee0df44dd8127012a02d41498285217243bc7348b991bee32f4815429386be21dc1be89bb024e11ac04a80b50d460a4c87783e117323db4873836d2176406a149c35f10ee0df44dd812708d6025403582e725d221ec13783e1006e0a4c1de42e780d60b9c1be835f137621dc093846b0d4606542b7951c877b39a46fb435f877a0d7c23586a30b723b5a235c46b0b7247a4a3790ef128600da235c3e108d50d7e1af837d0b0a02d40ec83bd28de1a8c2dc914b026a37821dec0b50b0a0df4351947b264a3fac762835f08fa0ef48f0900326d2)) (q (ReplayFast.packedGroup 6 0x28c24894930291247e045800917960794051811f03de383c8b682d10e4e2694384900918b9232657c88c9083a247c2488148923f3fec1d880a31b1e469c7dd8bf707f60fe43678ce300c24f940039034919310740518ce50862338c248934082a700245e581ab02421bf437f87330e1206240048bcb0356028c0f581e919ce336c26b855d09d2054a3fcd2172986068a3e5cc0100122f2c08f81ad008607948b787c79e8e1c9a39bd16f18010be60048bcb034e04840f28ce50f8e3bdc57c87cb19b906ce0048bcb0242077c39b81890aa6028c46682f919d633946c48cdd00122f2c09081e50ba63bdc2cf871b19ce1e4c29981b319bd0be60f282ed05f2334428f8cda8f970ec402a844322d11f1e0048bcb0b46338c2e980fb0b3e24746738cdd0a66362466f8553085226422e9c1df00122f2c0908c010ba62be407d8e01123a1cdc66e81890c53154c6c445d3801230045e5812103ca362c66e8ef71dfe1c6a28fc1011d3112de9de92ef1ded129e23f848307f6016c5bf449b887633a224ac04127650a8667281e5054111862178ce4874f362c57c430b885233920a9cccf164633420a4cce315f210c467240ed9b163372071cd8f0a6900260f28009083a03b40a98cdd01c605240d283a708fe125c5bf80470616101e72380f31e710e9e0768eb101c5052607180ed0146052424b87ca829303b400481490617093457c41b3899244220a4cb7f0292049c6158009083a079472386fd0e4a0494762414981da038c2668009094e46b420e8b7f03ca391c37f87090146326427b847f1caa455c154903d19a239c439540e399ca33a405180e300fe2be467080ed001210740f2843b19be06cc670800901da10ec66f84c102a6337405180e300fe2be40208063012210740498149038a06ec62e8c2b01f64ecc2cf81df0dfa339c3d084d104060b44077414980ae129c0a480e399c2054c66e80ed001210740f280a3180233a421d844719ca337c57c80410616085c9dc8b7f0f321e743e58db50e0a11fc16493b30ba630ac62e855303e6038a185c15319ba0104004841d03ca069462d8b7f038a06ec62e8c2b1e024eca0d9c21716fd054e00480ed088233a2076c4a701da337402f830b1802338c67285a318ba054c67380ed19ba002420e81e50366337c1d3844515f232f488785531b6a0b24615856d19c2174c10b847f1bc10e9e67281b30012338c2d190f318b90c2e092814c836703b466e821f0011062e3c98725080e005471c4153894e054c600812501da4c9c66e415399c633940768cdd0012054c0d98af882a7054c2c480ed19ba062c00441b3883a07940d98cdf043f10dc67441b381fe07bc00084952369062e21c853a81db339467188390996317473e80a300120f0c2658c5d01da300467181e515f24ec437e87250f0e1f1c5de40ed80fe516a004c4a700124734672400981da33940048cdd03ca028c6cb8ce3153a2be49d886fd0f261c947268cdf0b4614cc62e8c0103f20b2410f81b3185503b66cc86c30d8a339c67280090146167c62e859d19c615dc4a081c52381002618580ed19be129c0f28ce508c22be421484b7031636d43148ce30976168c07f8c5d00121e743828e4729562dfa004c47f061603b466f805f094e07949dc840719c20e9c0048ff309361cb4823807d16fe16f437f851f0e1230ac05082c9034a0524600462983ca12942488b7f0542338225bc0ed19be129c0f280a327120ec467082a116fe200c62e859f19ce168c9a08ce288c3017c0518082861703b42538a4b025604946ab886f2589062e38181e50852443c7238ce3094a2dfa076c05f094e292c76783af07f611fc3148c2b061652a4018811d0252049460080ed0b6e4802076c1e7075e07947fd841b26aa3bb45978ce101da12dc67382c90aaa1c9c39a87a3031611841aa82a721650c2e253805f075e0fec767858528f6129c02f8ecf075e0fec149830b1f221fe2405d0b311911fe6051938d094e017c76787f90baa52723fcca4b1dad0c2e253805f1d9e0ebc1fd80a3006e020c14987f915de247c67280a3061603b47a192a523991fe676a8ce88c53129c492451f824e06cc66c44a78ff2337c40583af0a3e129c6718dbf15f2339454c89a7180229240f280a31496168c2ce8c5d19ce07e49aa862918560b246da87031c8e3b845bf462980be02540d981270c524692405cdbf15f2129c6718ce5134e30040f28cdd20024ec437e87250b46202a6dfca99153b028c9c64a49814610ac2188cdd15f2017c04149a799ca129c67187f919be14cc41cc59d19cd1fe654c8ce5094e338c28a81e5014610942818dbf024a168c2ce8c5d19ce02040fc8e571d862be45bf88390436269c01d82a1034a337454e8ce10ff229226dfc5031be932f60f2910f02ae36d4405cc5d0592202c6154a9999d233942538ce303ca028c5258f15197a337c773814502864a8c6c983db15f2443c6da85a30b3a3174673880303f206cc5bf8c2b05420b246708c01013236fc7de8a989dcf129c6728ce30146168c2ce8c5d1b1a339a762c2c91801269e7268047090e269a65ecf15083a338c28a81e5014610fc21b8af919ba400495180412762363c3e586ff19c2270c3c58cbc9b7f11d423d93d301d62674706853a993f4ec424083ab22521bfa253cc9f09e236fc7628ce1083a) (ReplayFast.packedGroup 6 0x2e60048bcb035a005205bc55308f9005e00480f916fe02ec02780bd002e337424e84391531005e05c81a5017a0edc26a80bb002e30ac05b8ce703d600245e5812101f22dfc67281e51dee1c6c39287331c760624600855308ea125c67185a3026d02e607c8b7f0176013c05b8ce719ca028c05c849707f502f607c8b7f0176013c67280091796028c66f80bd017211fc24b849d19c6054c66e40bd816e339c6728cdf00122f2c00b8c2b024203e45bf81e5034a12dc3cb8cdc817702dc6738455055902de0048bcb002e30ac09080f916fe339405180bb092e12746718cdd016e02d405e8af901fe1c740d38d8d18b902f605d80f916fe127466e849719c611fc6728009179602f40a98cde826f37e462e40bd817603e45bf80b70166125c1db8ce319d210fc408919d11a902de00480f916fe02ec24e8cdd01462f2c00b8c2b024211fc24b8ce3017a02dc0d281e519ca3bdc390870327622be439187911fc2337c061cce9087e263205ec009179633940f2804f15f24ec437f8e09028102ee26b80091796005c615812101f22dfc67281e5014606ac66e8137017a02ec9b781a500462be477b891d08ea1c6c06185531e1504de0048bcb0356337402584d7002e30ac090808d01f22dfc67281e501460aa409b8023009e016423a885d15f232642a9862500c610bc4c88c5d0aae0b441488ccf04520a2c3ad87010dda4ec41d48ce3080e337a09bc1ab19ba38b426b80091796005c615812101f22dfc67281e50146292c05c81a51dee1c6c399813718ba072c0d984791b0a4f542a9818903ce07a46008cdb1e22074a09bc0091796339400b8c2b0242079477b871f0b46338c09b82030ba506ce312837d034a30ac00480a314961cec7be85570522333c78f86db19b506ae07c879716fd054e50d8fe0802f03e45bf8099014606ac67384d70ada07fc0778017034a429c0cf8031003e00cc09980b9016e2c647d484a1051e0de41e782eb1cda2c6a00bc15319c6339407c8b7f0356339c26b856d21e2337421580091796145c02581ff0146026407781e50366300408f8ef70e361c8c3ab87930f224eec66f8d8f298a11fc1e98017051a1bec0da8b98851b1894168835505360a3466741b38356339c2b684d70132028c09681a31e6a0c645a341ab82a626ec6714153814603e45bf815319ce125c22a81ab1eea0ab20d5c0a301f22dfc0a98ce719ca06d42cf8c5c82a7125c04c856d03fe44743778033004617146fb80bb21a23eba07ccce500122f2c0f280a3013603e462e81ad09b2005467384cd02a630ac2b681ff1b12233466e85170356300408f8f0d08fe3b720d5c56d0ff234f20a9c0f918ba13646738009179606b400a8ce50ba6080c09b871f05f104de3a481b281f3339404c80091796079407c8af901e604dc66f84291c8e0f5c61581ab123a054c00a862919b90f5e07c8af903ca339409b8cdf0852391c38187b90dfe1e2c37e879308aa0ab46738009179615b425e8d8919ba145c1d49109081615441eb84c90fd112f622a80f9055a339c2b6813703f200540d28d6b276a14e209bc45501f20ab467381f901462be46728099001212f4615856d1ce600540d28d6b033a04cc09b44bd876e03cc0048bcb035624744d3856719b903e631a80f9087a263207cc635118a337426a809b00122f2c0518ce3002a121c0d281ab185636944d28c0101f2339c87194c50ada1d347d186fa81f303e425e891e918b028ca66463599be18d4386cce500122f2c0f280a30106015466e8fe3292d18d612686348e1738ec6db93bc8c6b33940048bcb19c600540d281ab18563694653883889b3167c67244078936514a156cce519c20ab41fdc59d19c50ab66728af90146133427b8009179600f40f280a308fe125c2488b7f19ba10bc20381a5035a06ac62e91d31855052628b88c4802b29241fd933707f633445248af9002a1c3403081e50bbe052440d82a9055a18d21fdca490292292438582a915f20054386806100122f2c1fd81211856025408f8c010016047467180f90086079405184071c8e11fc241870119c20ec4396911d045e339c66784bd0b42317426c8f4919d6336c0f88f248e1b33a438680150146364a386ca9d0e172be40f2814910350fee00a8ce300122f2c02181e519ca1c2c1d8870d14922be42038e47103611fc37f82a91c1204fc28a8b1d153a018475783fb0bbe114258ec0091796010c0f28ce3002a3394385870d14922be472386ff1c1204fc28a881b0552101c23f9247153a018475785d9163a33441568e5d199d2c7632480a326f92a76154809b01462bbc822903c95330ec48b38d8e94932c9400a470d884a159c66f470b99ca005467180091796010c0f280a319c2120c3858af90e1a1074a49470d802a07940048bcb0086338c6728ce109061c2c57c80a31742533466f470b8862101a00acce319ba00542158ce4802b338c66e81e500122f2c6728f070e161c7c07c85171dee005438649a7813200245e5804303ca391c203847f1b1e44742a9815318551e5e0518ce5093a3e344d381cb09321e5c62e49a78146269c6718ce5107212741d8911d235e4fea4d3c49d1cb124960519492919310946724567883a028c2b394931191159e20e83b1014624946c78567134e2c7467149a789c2107400481491fbe01541fd4925883a))) (q (q (ReplayFast.packedGroup 6 0x466f841d0e1a3062000c011001631740d2801516fe338c000801901fe004a00cc01719c2337c9dc879d0e0a00440058c5d034a00545bf800100122f2c0f2932b002737e457c4011801631740518da30003004c00080091796300408f801719c2337c1d684c100d2002c62e8091004a4ee400c87270f461c24708845f0aa618940248ce70aaa30ac00881a5036a2dfc02180a101ee02943758cd10552089414092b9199d00460058c5d03e607bc0048bcb023e005c67084c1012207940cf8ce50e16109466e8ce319d23da470c801119a210145bf404999be005c6708c010002009400c87272772107400980a30e2a32640048bcb023e002c62e80491f122324671404980122f2c0248e0903ca069409e4019802e338466f8c01000200949dc841d075a130400980091796047c034809103ca028ca2e916b059251141928ce71856336c38a8c990092006422f87a50dda08a48068cce8033028c04a83cf002e0062012c0091796047c00b8ce1075a13040f280a30f2a1e643d18db508be51748b582c9288a0c946738c2b19b602541e78019a01a42ca009cc0119be005c67080091796079457c803d002600649dc401395f20c2c66f400180122f2c600801719c2337c26081e508fe000466e848516fe004c57c90b500963c4c00cc7990f3a36d4382802522d9004e0048bcb023e005c67084c1001631740f2804f1eea2fc40d28c2b19ca079c2108ef703161c6a000cc010002338c23f8cdf0146004c5bf801915f2110c9a0853a8033005c1508ce0802730040008ce3002e338466f84c1001631740048bcb03ca38640da8c2b03ce004c6688d8b15f200f407e8ce5085201f40c586fc80273d4470c400188fe00245e5811f002e338466f83ad00d2002c62e809103ca028c241848116fe337402d8d1f20c22fc40d28c2b03ce004c0828cd1057a0b0c6728ccf1932000411480188027079c0048bcb023e337c0058c5d002e338400987270e521cd46bd818905a2155467381f908ae137c67582d905be334415e8cce8027079c0048bcb03ca45b2008c09501460b4407784d319d60b9416f85f719b5002e672859f002e33840048bcb19ce339400584c1098a337c675801100262be401e93b30dfa1c9429987368027339c00b8ce10016130466f84b919c610f46c58cdd0a6600245e58ce50a2e005c67081e51802047c880812116fd004667280a3083a13bc57c8ce92a564672005cce5001633ac00884ef15f2004c05c80bb16fd004e0058ceb19ca00442778af901da002c6758ce5002213bc57c8ce70842337c05d8b7f0a661f2a008c00b19d6004466d81e319ca339c00b8ce1012200245e580a300ca2be401e80fb276602f437f870305ae0b74384874b19a21fcc00981ff16fe168c61582bd19c6069c48e8ed119b901960058ceb0022336c67380a30206019407c82d705ba33443f98f5f09950196673806919be019441040f9801633ac0088cdb19ca078c00b8ce101221c4438487a10e8e004c5bf85a301f2338a009c1e300122f2c0f281ad01723e0c28f82a91c963342005c01119b6078c672801719c202440048bcb05ca002c66e801316fe010c07a80b9026e0e9c05ec063017904de0048bcb00262dfc07a801119b60b940f18ce519ce005c6708091026e2be403184291c5e337c7008820826f1074005892519b9004e0058cdd19ca004c09b80bb15f104de05184310852338c66f84a517ed004e0088cdb05ca078c672801719c202440048bcb00262be4031803d01f602f670293b28027002c66e8ce519ce028c2d18ce309a2129422184f28017004466d82e503c6339400b8ce1012200245e581e50786145c05e8af90026019400580691802337c0908b7f017604dc23f84811eea338c8b2843d10f104de00b8ce1075600245e5804b03ca0f4c3c4878f0f0e1c8422e813f0aa606940d39217185504862428f0c8027005c670809119ca004466d81e305ca02f457c80091796004c05d8b7f01ea1214a2687108027005c670809119ca004466d81e305ca02f457c80130207040c07a8ce316fe03e686d8ce88027005c670809103c60b9405e8af9075600245e585170096079471787111f2a1c7c3c68e370e8e0f4c23f848516fe013c7ba936f034a0aa428f8ef719a2004c8289359199d02f6031842f01f6381424a401199ca339c00b8ce100122f2c0518205099613442808ccf017a337402585170756004457c8063085e03ec24a86fd0dfe1c043c3878b07a612145bf8093079e33ac7928db903be07842a98c2b1802068c096838b1e6900460048bcb19ca02f466e851719ce005c67081e5014600446758da1079e2dfc04a84851e1a0484615401180122f2c05e8cdd0096339c10280a3099613442808ccf0412005c67082df00220e8c04a8093185607445b98b7f105a12147144011802e3384667862719ba028c6688ce9088e389c64c90110ec21e9c7468010817b132c1d38ce7040a028c26584d10a02333c672801719c202440048bcb03ca03ec05e842909de337c675853305be445c60040bd81f600245e5803d19ce081405184cb09a214046678ce527661bfc38480bd16fe06b404f8b23055233441758f62817b1bfc70486fd0eae00245e5803d040a028c2688501199e005c67081e501263b4470c83cf055206946759359002604f205dc41d2201) (ReplayFast.packedGroup 6 0x1afc3a28283112e09fc2d8888f28fa493c17d83570b9e1dfc7cd418b916616c434e85cb06320e3c0c58d6f0caa3ecc378827f0fae379c076907a83270e3c18c88b301ca20d49d38d95115a05f43e088a88317062c45888b5031f22cc34d8fc1101a1ac435a86810a9220244538bf91e2a47dc2c488a91b0222b20c5c8b50d4e494a0c4d35f1d71054e337908b0ffe19e42f941498d4616e40fa91e9048a0a5c82987ea828322a4273869b21164b3c40488a9000e05044478149114e152435a88150faa340c45241498caa3f5c7f288b11b86195c89788b2828305042c19487114d05066b388130df222a427286770606229209fc289175504f6149889705fe40dc27588a6826f22a449f921912c222c2090ce452265047e198834e820b116c46b410386322ac207dc5bb0bd103e6136906724d503b677c88ae81c7090c4ca40df882a4f3c7d040dd9aca0fc45d78d7681a3015c09381bb028d030e12d80008177229405d88a2817b1a746bf40bb915602ec89386f70efa038c45480bd074244cc722859f0186037c06840bda24e22ac06e88a7241202f472240d1912e034445640dd81c622a489386bf0ed61bdc3be83032266391406188970612037465a912504961cc445940e3a24e477a06fd1270dee1ff4722820901be0e842d180c31ac6225a06fd1270d7e1dac1aa88331cee13842758fcf114e225c18080dd224a0c244598cb503260fa428940d19156449c37b8e450d7e1dac3fe830101be0acc15c809b01a20dec4518d631b0e16841ab815c81bf1bdc05d87fd01ba4af445340bba39602ea06ec241048639bc45740d189fe1614104918503ae04e40be8b4b0b3e0572061c585224e22ac104898b016a0df43298f6d1f9e24bc5ff936503ae115426682cd02fa1cac0c7921b115902f641287d5114e02f445486f70ffa0f2c4578293257a225a05ec3c723b22fd493e925f09fa11542c4931b115902ee96788b48173150c1ac40a589fe0b4a051c02d012e007404c82510c9a1912032cb0101c5013e32b83030ce101266178adc808700f402482ab008500f64e583030086272c91c8ff904ca00f41d2404980924684021404b996632bc0ab8bfa80934b3c021c309049627643e88353195500f62d192ce8033010c00c8011266e00f400986a30092008401a93691b520d04740853105d63d0408c8450809300f400c8ed90d66004c0248247210e2612024c01900220c2499b40438032004499b803d1db24e744c28308807b025c04c946f224600f4445903f108a153469b403d81c2037c06e80d300321acc17340198026004420e822d003217b420a8f61064a2c4401e8095012e024c04c8b97162e34046978d2b188a03cc9fa84c10f3238ac6da8e35182a0cfc68e81e929dd00f635180190b6e004c1168f61266210542c58c4a8033004c8dd905b01be08b44cd933f1bfe006495985e28033004c8dd801120b6037c116906720c61074843805900ba091c7f28b97162e2f7c8558cad034a206c0bb8d368027004c3598f290e9e1a8c2db91231676001c01e8fd705ee44e41ee80190d2e2b4413180430da21b3c8a080110cce012402581192555012e06b92ab1fea1f4c6a6834f03b6138c5e28bd304ee2b0a024c4f72555006643e90ea8027010c00880130d460064285830915ee2d3402440198caa519c2c886c30dca179418485bd1cc22bda009c0430612448c59d800700961954021801115ee006437089810666004a00cd1231676001c01e86c30bd63a941a980188097010c8918b3b000e00f48dc80110d46012c57b804927b20bdc99f866b004200c401a85bd1d4a08dc06d80eb09be1d7c64386990d861b3c36889d90dc63fc44df83330442353496484e317a5012e02183088093346c59882771999010e89180110ca24da40bd94250b6e350c1a9949c807b025c049803d0ca22d1201ec093012e41d40688856802300240084019933609aa008c011003200f42f385eb227216f4361933f1cc21b8201ec0191c92004459d80072372448c22184c3022200946e989d91a1232ac67b82af171500960bd87668033004400c84c3222a0c24a0540198222502a009c9d91a1d004600985610d66014c351822301a6036406d811310f626140088e210bc619ac36186df04922dc4224401187d6004c029822301a60f74993858b045e08c41f3843910f6261406d80d701b23a9c72485610d66448c35183531266388c33580111c82005e4c38ab90aca2f72009c6a3002610e42ec9120802b00ac01889a2802300449e58d3a802715840048ed91c4200cc35980532246392411180db02263e443288aab08ee003e72488b7130e00444e1825b131d002689183528003002c0008009043e3372004cce5001610740048bcb00222be401e8001002e33840f28517193e126c671400b80222be40058cdd08c2002c66e8009179607946728fe30291002e0098ce319ca20e40098ce300222be46728431001e00041d7800b18ba005c670800903ca028c0fc852d1186086c24684a6801f004457c801319c6005c0008ce9019a33ac1d7800b18ba07940518ce5086219b4668859d19ce07e426d93550e56003c405401381461c4c00040118186000666f800100220934386401199be2be4185800917960004008801719c2337c0f2821727722dfc3ce8705265603f47a88cd08003)) (q (ReplayFast.packedGroup 6 0xd4c1d640278062090c1f383ef07ba197c0128253004e0ca41e592990e5e1b1c87443cb8a32374c9b1432982f619448854027804e0392121c3ef07ba197c35184150c2616dc1218ad084a70fbc1ee865f07ce146435185b90d122684711823526c500961f783dd0cbe14641f591e507ce1a8c1c083cb0d1226840128e23045e0a54003821f93b2361c4aa4025843e1a8c1e583ef07ba197c4d08689070214641f591e507ce094c1228025000e026c41187ad06524b7c6c3432993563e7c4d44253871e1a8c1f783dd07961a241f3928d043e197c4d083810a320fac8f282530652001c96089d90666361c4d58d0686530e3c35183ef07ba0f2c998865f070214641f591e504820ca435983d3079f27641e743d387d60f0c4b5906b0d4e25ca10fc6a307964cc41f783dd0cbe268434483810a32087c8778308879f208c6c38769132e246a10fc2fb07d647941f383c3000e0c240bd821f1b0e26ac3f389a8879717640094201a39a034c10080138baa004a100d1cd01a60fbc1ee865f239a1a8c8f280110026176c1a9936304021b8c37286c70caa3c744d9889e81a7177c1a9801880231a8c20a81e50c26486400a83dd07de090c0088daf0b164aac06984f6878f16bc85b43bf94321b521d6ccff12250e9e20f8f6486b308b45ce433f81da083c8cb4227904e2dec0b58b348433052c7248e7d21c905fe0a5902b29063e42033c359067d01262df8eab0a0644f455f8581282e3c9c76b86470645011e28185150d5a0e9c0368219041e01245b18ae315ba2b545748aaf15ce011c033822721fa0eac0bf86e8809309cc1d68c5f16da30746308049220e14cc63343ad82f22ca21d3c9c504e600fc1d383ad02f2334c9d943ad98be2db42428c60874f33b45cd8cf086831a5c097947306824ada1c5c5031fc614e4357853686b31c5c0a5841b26aa140c8244341a68a059219fc2af02950ae657a817505710ce60979200861716fc2fd8d8f0c7d0be616780531a4d0b9e8e1902a85bf35446ac85f119e10b76274876e85a7354c4c342d1870e045c55b42c98c7219aa15cc847157a09dc13a8bbe85670bb485e418389ce0c0c1df8213100e20143c287d503063f1a157c50316f90ab655d8f0885572d646398c0f02ce2f5a024c04917dd0a86745950e85370a6c446821111310a6e109820f11b50a3e19590cd1fc508664728df311c506d60c88c8116923b0432587d90db21902071c0e3036a0862146c4eb21864302140c37d1ef909f6969847684f71a6c94941f39fbe1b1435d41158d3a1afa067c6c3022a033a071c1f301c5005600f8014816316140584267967a1812132c067098d0986099913484b31934869425783ee3af2128c5bf1ad109362c185068487170c30642378b6e3502114c1fd1591088e1f58cba843f1934888421b888a22f210bc5b9213507d6286905483df1a3469c41eb883a15120f3c57d08d10796625913883c3194c327804283b73f7c36286b883a70dec67d899324fd072e9c7877c83771ec43de80a4836713d40d6c241192906ae37387e2834f35741338d7c833b0f7485441938fe2422c2408aa6830b140c74e4141a8e60e2209fc0630b5504f61c58f70826f4404043938317210486923914e81f30d4c62440e3836a3cea05dd23913a101e6868840280eb038c48a406d80ea22d4005c00b08fe01b44578137027e1ad440b8785114a04f4090407580ea1464005818b115e0a2445388a500160c0c05d83a109d624442b7888e8017002c03ac18b115d002e0a088b52246050445a86e70d4622a430b8611116201d403c92351ade162432a800b04aa096c4508319031e0d242d685b9237e080c299812d2362064c0ce400b8c2e184403c8d6f246a229c4528303034e1ffc3aa827b0016061499f906705ee03e49478e511bad061618c8d6f246a4c3c308818f069216e42ea8533205e3dda005c34b2142002a03cc8b1071e22841a590a104b6002a03ac8a9028222d430b88a700ea0e044528261034d01d60a088b51ade195491a8589261e22a403a81851146185c45386111f0a13c445692d11bca1ff440288ab0fda1f5403c87a90c9216e457d815f1a520cac63d8cee830b1844458825b1142228c30b88a7114a069c3fe88070df21fb43c28fff0eda22ac1c0930f1ade2bec03cc8b1116619ac817882b05e6225c3288e8680eb22a40a088b50c2e229c272861111621b9c12085d70bba177c4528303034e1ff43ff88070df21ef43aa878504f2356c13e825504b2095c450807900ea063c45191330eda3ffc0f18381115648d46b785890caa0614420941d1d3e14120c2c8a9105e22b4845867b0ab2156c0c28458831f1b9c936838f063220a20c5c06d116a1b9c0c5903080db1ab449e88a9116a229403688b10d4e139c96c406d916a01b419c88aa80db063c45688b500da19fa0c7c4e7116a1a7428181ad031e06ac36186c51d2e11547ea87e6835b195433088b30b6243220d5c8b50d3a22940c786e10702493c989888f112e1934a1c41a789ca3f220c5c18b1166229434e81a72606225a0d3cc470c9a2294373869d0dee02ec3be94390241062e34e86250316069c32a8d6f114a0e0437b924f0ffa223c0d583bf115106ae37386a129062f020d3c8a30b621a744528fb30506225c37386a10d3a1bdc3fe81a729064b4445441a78d3a) (ReplayFast.packedGroup 6 0x28c80f81ae8147034c34a80a30401083e1ed8fe2814751bc051420181a60c6c0d780d306360c745c4824e83df40d469a4151872e3312069c0d3235217142dc85c7157e19340bd8503091a3f8c7818fdf0d8a07bc0b091fb203e006c01b83ed043a16e427890cb02aa0eec0a841ef81a6140c246821d1fc646a429c825108722adc036418b8b8a16e42e3864d02f6044402e805100ae2d1430f818a82a340d46494111806e4b1c0a340d3a352171c2e280d3022207742dc8abf0c9a05ec28186a511fe350c80f8fbf00be014402b9417028a2d5412c8b450d8a054431c863d02421aec7a281ef1cc635ba0f4c06d1c8a083c470413f9836314c5b58adb18aa313462b81e905c204fa0f7c50316aa048429c8251083a07ba090c01b043a0d4c0aa800118a209cc570411182f6140c35294891f7e051409040d382c246a4128841d0a0614dc2e28143004e40045aa93d3279e136c093801f0056171c2dc8abf0d4a034c50082eb28d60e8c78d811101f239847c581ef843a011c4e3806c83bb19340bd85030d4a33ec7ed8297024e03443bd8b4483170d4c833949c82431934a4487170ef60e340a340d382c200c40bd85032386034c0048f4b1d5208743678d43059e39243bc88eb1062062a069c161063a00cc00f802b0062140c352812101a63d2c36293cf1b9a13ec82f86b881a7007c0908085043a470c0b0831d0d4a03e41a980d3068647fc0ee801b02aa14440ac41dd840a470c018817b0b3200920eacc6b01f100260b0850f1d52002435080f8801305849e784370056007c287803302c23aa401880091d1d03e60b0831d006203e4a514027804e007c01881d51a1a052a0eac1d5004e05849e7843702960f9400d912302a907560138161279e10dc21a814b02c200c42878ea9063a075489180f883ab1a9410e933102c2143c7548031279e0c741a48a01272a31d20aac9d318f1009e0198027208e04869f58161063a1a949e7850f0b0211cc6d8800901a7143c18e94ff1db1009e3518161063a052c1f8886f1f25009632982cf163602b42804017a69e4ce40cd40139d2a0b2a008c519000e21d4008906b0d4e21b2003c013002e44e40af851906a600940698007063203943ed848b06861b4c1b2906705c605840b18de8800f004c00b91390a320d4c01280d3004e17a436186cf0c9e1b847a580070caa479410040278026005c89c851906a6009406983090d461a4c2de85bb03de0554747816102c6501c99f80d90dc21b9411086c50d8e164425f81d51e96052c87d802681a705ec137865113660552012c013002e44e40af851907020e3c012865120ae4d6c069402586a6048478a90fb00490486003802481a705ec79f40258612276452f821e802f005c1c7802500621a8c0108233006a1a249a7822d0d66004c82b8da905be14641cb8395024238f4298902b048e08740698b731c92077422540d3a1f6034a123c247089639246ce81d0848f13b497d8ff503a10486012822d063614641a98344804b004c00b802502421a8c2dc82f50c9242a41ca905b1a460b7c1cb838f0a320d4c123837f236e0a7c36e86db275e1b549fb858707b243ba090c6a30b720bd41cb8395071e0cec78889a10a62014c5e18120853f248c07c4247804a005c1cb8395071e091c02c812109da39aa123c017004a348c6f180370d2e0cec19441218046091c14f8e22804b146416f91e5002e0e5c1ca838f0702090400986a3004a4cc409083ad07820e6c12383530032184c87d83ce87371a8c9988de3073600da1e0c9511b550eb635182f58a161644788853682431a8c28c801305be005c1c7802526620e5c0cd83ad05ea142c2c889330af23c4409043ad872e0e5428c86a32432193c27683ad0d32268407c8053179d0eb61cb839509da1a5c19d89230b320eb4011805915550eb656f8329882214e217ac017071e1a8c28c801305be0bd40129331072e066c1c083291bc62b7c1cdc697067610441e092f50a790ca610e91e50482091c02c835316e60f3c44892ce85eb0b7c28c86a3004a4cc481542df802e146400986a31fca4a8c281805d1b5200446e1910502c203e2121d2cf0a9a01b200bc0130d46005c34986950b6e16ec2dc82431e963f94362877b02c2371a121c0170a3200968f2802500da1bdc3be880d0486094e40486b48487255498f8912804b16dc2de824706a6421a00bc013004a005a100cf1d1225009628c824700ba3f8c012805d00223f8c87d40258612017402989d90049067636286c711a100961a98d0b1a0a2f4c581851702ee234a00bc6a30a3200949788dfb0ca2005c0ce905b067a0cbc17a40178a320094208850d002e14d2013c21d09c62ecc5ec8bd30736230200bc6b30d464cc40098411078237ec4c2865102f6143438c92f1063214642c48591097e3f4c1a98fe3004e1b1436b931d043a005c1008e49088e232c2578b7301a6224430182de8403112c2708e3f16e6034c44886a71b9d034e27188fd17b9009e32886e110c246cc465844b1c7e0314a0d40258d464cc432f8037045a4d8a009c51901a60fbc1ee86a3002616f4344802480270fbc1ee865f0d46004c4d0402587de0f7432f80250486009c100851902f619444d9936284031a8c1f783dd0cbe16f434c802504a608048ea8dc9136908061f3800707d6009428c83090402)))) (q (q (q (ReplayFast.packedGroup 6 0x38a013c02500123c54023817b0a061a94367852102460312004cf150032004c023817b0a061a947ef820f1fc646a424686cf07da002480f831301a500960d08015004a16042c1821d003605541a98c82804b140c2928103004a194c00c850300261a9480984f124ea009c00a90cd0c462c9a081c027004a194c00c80150c32056427890cd0fe9009e35285030026006401286530d9e3d5c93a8522804b006400a8013008e05ec28186a502060094010802300ae3ff493b85c902c653fc1a9939c804b040c00c8013008e140c35291a9027a00946f885c929fe14e2012c13d0026040c0bd8201004e0d240b181ef002646a402380190b92106428186a51b6205ec59084f1128240ec01241ef8206004c8d4813d0b8624a20b1c103225904f600981030d4a07d2013c17b203e004c28185390a6e0ebc9aa85030d4a46a48168975004d040e0bd901f0032004c28186a502c2040c02f8ea307fa00dc82e828501c5040e951804702f6140c352810316aa0316062835a82074a8c0d0816302c205ec00a81030e2e051c02b82cf1d0a04f42c0801b02aa320a09ec015027a006c27881ee827b05ec02b82cf02c6058480f8013008e3f0c232880f0279040e0b083371c7a400408141c58b023f0a0d0c019002a188a00cc019002a0d4a00cc013235216f42818c6b002a05ec35281a11e2a3f941f592a316a200649ef85d7199604820d0c17b0d4a004c2818c6b235216f42dd8651002a41c48118e8e8147353c0828d2c802b005432880a3002605ec28191a918d6176480f8222802b004c28186a501460054a0b8fdf01c63a8c9ff908f0d0e4174142927503421b0c35c91a9065608e42d681c5058a2f241e18aa71e321de20e2c0130a061a940518015282e3f7c0718ea322364ffc847868720ba0a1493a81a10d861ae421b85391cc6011c0a1902d1cf240bc6b741a182f60054352813f8dce1b52071c027028d00560518013008e05ec28186a50d9e1b142c085830af6148435d86b923523a8c0698d3f1bde00546388dcc81a717247ae80c58042326a00acdb10bf22c3400a8e3d0205028e009804702f6140c7a592a316aa3f8c80086cf0d8a1aec35c91a91e4e2e8c80a835b018a2cfc2fc80a3161903160bd8c6b1d5a350c49480a39cc6040a009c695063a004c05191e72546051c7f140a38146140c00991028147004c18e831b0632011c0bd85030d4a451c7f1852311fe1b3c1ad4013818a0c6c18e8013012600dc1d78503014614e41988e928147031418d831d0026024c01b8b8907b60ebc88083df06a613c43118c0502b1004e28180c506360c740098037075e14e4198833d07b6034c0518683010a2bba051c503018a0c6c18e8013006e0ebc29c8331067a011c18c83db01a605ec34185631ffa1b0c35d86232939004e069831b063a0314009817b1e9a051c0518fde81a70c740bd865120462e22062c31b0632011c062401386360c640238013018b0314066c17b0a06194c059875100ba3ff2062c17b0a06505c367858318e23f8c6e1835a80273d6c00980c5264a011c28186a5019a0c7418d86950dbe1b8c3358f1105490336066865106360c640238e95018a4c940fc84570a8e51fa066c01328720872062c17b0189028e367824f203d004e0bd8013018a197a009c31b005e028c361831d06321a54023817b0d4a087406680d3038a004c074816303f207dc74a8347054a325a069c6c5043a028c3618319008e05ec28186310772094412b8bf10027088479e80d900250336362831b043a1b0c18c804702f6140c35280cc81470c7418d817b018a028c01b40cd9ffa40a440180e307720942062d2c7117d028e18d802f0d8a08740c2831d1d360f7c5c483b4808f140c069831b063a028c02380c50e5a4412062c0d30d2a0c6c18e80a3008e19340bd85030d4a18fc3228097006e031429083af1efa1b5c29a40c5808e034c18e80a30177140c88240478146193402f805d00ae011c78a858119ae12d4233867c808f028c0698319028a017c02e864d0d2a436402b9085034205ec16782fb04b2014401c8023055202ec7a586c50d761ae4198832f065a3d149cc8d8f061618fc8328655083a011c84488ea808f08749cc8047027d02ee05180d30632051402f805d0c9a1a5486c8057210a05ec16780510046007428180bb13fe18fc06284150826416430d8b86818b14e42258163018902ee06983190146017c02e864d0d2a43640a290850036014401189630176363c12340bb8c9a18fc32a80bb12d9028e7f781f301a60c6405181af0d2a479c28187510c9a05ec6c7863f0caa3f8c03083ed00b6033400d82cf03b640d417d923920f907ce05181f300c23f8a0f9c0a303e6016c7f14247a7a624d44c4421f9c2e19020f9c50301461d440698319035e006c0f9864d02f609641678fe3003a140c1f6805512c614d429c816306620d7458a41af803a19340bd9439015e27049388d4704b211c2051c0d3063a0c6c34a864d02f6140c051901f006e06bc39683af0c8a0a4410f85832872351c2c7824704a34c742a78ef2848f0c7418c84bf0a9e37da10fc0d306360c740bd864d0146407c01b81af075e07cc34a872d0c7e083c318801b043a258c0aa821e83e7140c9a581f2843f193410f82011c0d087e5c78ea0840344044908082835f034c18d817b0c9a) (ReplayFast.packedGroup 6 0x11c0a085031d064f5c02a814302221dec4a1801280ab160c02d404982f6006c2c1802b171a1a9400480470282140c02480551d064f5c00c80370286016e4d8931d27b50156015864d00361a940048047028205ec281805b00aa504a02dc1450286034403f811080ab01240bd801b0b0600ac5c686a50012011c0a0800f035e085c4de91a902660c8c87782951dc9012600d86a50a0601ac1498fc51df5006e015805b157e006c004800f005e1a94023814102f60154a44866118ca00dc09993d700ca19347bf80491b1d0196326943d0cc250aca1b862280b7011c015801b0012003c02d405580360024023802b001e015402dc6a50282140c0338dcd071616e41a091a880ab006c35280090056011c0a0802f0c9a003c0bd8661287a43d42df8c65057600dc19c8ed706a20874100900b00d9006e023802f0056003c00485030d4a008400f83230d322afc00d818b0ea1006e007802f005600240238021003e0c8c35285030d3216e491c8159077613c402d82fb00aa019400d80610125019681a8ff880ab140c029805500a23dd4852852880b7003c004804700561a94278802f0a06008400f83230d320eec326817b00b6014c926405b801e00ac35285030012011c010801f06461a642dc8159005e019402d809386a22c3a032c02b0012011c010801f06462afc017817b1d7e357c1a89336808f00ac14b8fad0c9a003c004817b0a061a94023858112ba2d0c27a8c811b5249bc3ec90df20f21a1c36d806517d9011e01582970c9a05ec023943901263f6c1b986951c85024e015804701ce006400784f1005e3eb4014861900120d440bd8583171a0aa40c680930d2a09841d9825d0ae20ec46c780a91399024e0238191005605ec2c18b8d0c9a50e428186a507123efc0ee80af24de033a032c297242e3f6c1b9832107260592023c6a50a0600ac20b8da9008e15ec9eb85b51a9d011e0158297001e05ec28180470d8a149429189c9212e49d434a83b104b9011e14b864d103e227483483930dba43140328c6c805f3a4c004834a8057002441b8027801222dc00485030d4a009c0158eb501ce3f148148da903cd00ae0138583001e0024281835100564c94863802f206a1fec051848d1d8602046088b1302e234c2017c653016a42747c383df08f900ae0178027001e00ac27880b30526024a015c02700120d442c1800f0a06011c81a87fb0056028c6968213135502ce00785030d4a25042788877159642e403581430ef637dc1ef836d2225024e007850305f6024c193903b0a69024e013800f008e40d491c8ff8808f00242818653016a413484e402f804e160c0bd8b8c804f003c0048351043a0554015800906a208740aa8027005e025400785030d4a16043298eb7008e024c0a3803716723fa48ac8da920ba2c7c5a240939d6e16047b38155043a140c3528031024e04cc7f491590d3217240498465032e4e842c88d4f1b6618041e892a9204e31d2049c6fb033e07f41e840479d6e025410e81550c8e011c093913c808f1a942818699062621ec7b5402f801e140c010801f004600ac2c0865307e6033405984b524de203c2bb402782aa0874004835127ae009c017800f0056194c0e2402f804e055410e800906a2003c28187510055009e0aa821d00120d44007817b0d4a00bc01386952802011c3238eb70055011e0bd800906a200bc01393d702aa0874610800f008e440404981811289024e1a8889511e623e447a900b070604bc3cf8c76808f28c45b988f311f241dc47a402f843a00bc049802516e6214a013c6a50a061a649eb8155043a00241a8800f008e009c75b8f6b0b02194c00788bb10f60fc4092923f26f22fb40568da70b3213e46e8402782aa08741a887fb004e31f44db80852231011e007800906a208740aa802b0b021a941a8821d02aa140c7ef904b190500ae278903518fd003e00485030d4a3c5400783c307d60fb40238ef11f42302477480df17f200c40158fef0d8a0ce409784991a9237bc2d688b724720d4410e8155104631f43ef85cd13ad01fe73282ce808f3c54004817b0a061a9403f804706c222dc2c1848d171a06140a18f7d18ca006436b8bb702ca4f6a023c07f008e003c1e182d280ff011c00783eb00121aa44c14047801e002428190310d8a3f7c5be84370d790096016802b0221003e7f1802500ba40049518f150012140c38b9105024a2064023800f1b1e2e92007cfe32546370c00784530bae46a2007cf7323763f8c7a586c520620d449518dc31e2a44bc0074047a54600947f188190a06017488281250e2e00247a586c520620d4410e90011e2a24d4023802705de044c77540479fc64a8c0128dc3225d009e1a8821d116e04140aa8c7c804b3d2c3628009206200247b98f4b0d9e3c547f192a3008e38945a28d5f20021c5c0138d8f27a611d401289fe804f389400d80270242046473d404782f63d2c36792a31e2a1b140048f73058e0b3c6af8f7515de40c41a84027869a261c4e180c3131d009629d80db00fd006601a80138c9a171c00940158c9a093c1198013852a087a004c0090026018402e8fe28027140c35280191df6002600c8015008e009478a802725460f0c0048953048648e44c38d5313ae1f9c4ea4009804a009c2818deb0012050c00986a5211e23ea013c0250012140c0138523282e)) (q (ReplayFast.packedGroup 6 0x1e42d8007128d02362fe86e08007000c512408b8006384a044c0031c3d01e6001871080ef47c413440718dce1a84150406583fa07fc91a400b80ca25bc4a68303051a002a032c06d129a002c2a5805b0602004c485400b80ca256c4be800b12ce2534181827a801725f400586b50a823c544b7400b929a25f40388213001501c640b878522662532032c07112b6253428c8979060625bc34f91230c2a25ec032899912ce3d54a3e88e880e3004c485895b0dce1f946f782ff00cb1d641ce894c80b713ac98a404984224bda015d22325a100a617f87ba803325b4478809d122500563258467095618fa001c243000500360a586a52801000e42c801510aa000c046808b001a06c43a187831c9d003600c8003802a000c424884d001a213c34f805a801b000c439800d10a215ec37382b506ca5072006c003109a00540068848802b21cc017801500060234048808b10ca2164425886309fe084439e4019841a01b200ac8730006212c42c8f9d04221d0c3c18fb11f090036045808f1f6e1d8c6ee808d0122016c33d855e800721cc006886500061b9c15a8199011a02440248862801b000c1bd802a80070054044808d011e1b9c00c92d30006003491a928b1f6a019461f8029168204c460f8e1b011a023c71f85a1187500a61cb802880cb18ec84a4029811203bc046808f1c3630cc083810b066630a2006c0291ade000c00a8019001a386c96986e70d420224046808f1f0a331487892a3056a072460f806500e24844a398da680e343440a080ab08e90196047808d1c364b4c7c290f1186a35bc3508e4915ae019431b8e5b266230c473f8ac702e62ea2032c08f011a30cc70d80c10196031c064921100ee37046d38331186e1a14914816d0e1d00a600180150032003470d92d30d42022410280290b224b549078da701562e04a3940298032005400186dd001a386c96986e70d4202340478591056a07248348c1f092e30ec2d18c3c801b4b4c37386a1011a022c67c90950c7a18ec6b7820527ee140471680ab16b62da4296860f1fb22d82001c0190dce00543508003212a18ec9458d6f0eee4fda001c01900ca4b4c37386a1034a0034001808b011e0ad4014856d03fe068c25f901b1256433c5ab81270b0a3b6c00281b716de45bc0b387c680534b4c37386a10116023c91a928b1f6a07f41cc91611706466c1968b570d3218dc495911f037a06dc0028b6f02ce01b200cc6e7002a1a8400c802900e20054373808d0122023c61c909505e201e415a8b9280f30244046808f187200540388dd5045e309c11e8cf9185a1b9c84a80191af2396c03c4071802a0064373808d0122023c6b78071187233e484a8aff1af235d4616822f1cb6309c03cc271188101c600a801900cb1b9c35080298382070c03240198dce1a84048808b011e2e145b19095003248d46b7856b1af235d47634019811602440478b8516c637540fe8031002d005635080910116023c03880a9002a00640148b8516c648d49458fb5269e08a401881352a5a0a9a014d2d3003200540548071005201e41be8e1b014602cc85c8e69015d02ce0598e1a815f37dc01981271b2221dc23a40a381d20bb475f892a80f300649454029803200540548cb1251500660548071003203ac0ff81f904062d8c5658edc803302a400a80710d420234045808f1eaa006497a93d30066439c0a084bf16ba2d7c658832d1add006635080910116023c5c28b631bee406c2b580310d3200bc3738079060a16e443340158ade02a403886a1002a4b4c96a90cf052e00641b48e1a80331d740148ad321aa43fa00ac0710116005400280a90122023c5c28b6306d60a5c5b1837d0d420234048808b011e1b9c91a8d6f0b12195415a86d503722dd400c883f107635cc42140198122022c7824015802a01c45b181bf06fa1a8415a813e802b02a4038801909ae028c3ae802908de017400a401988f21d7400c80291f1502a61be802b8d421b9c015409380fe21fa038c37d0d421b9c01586e7012602d41be86a1011a0244047807100f2160ca1c8f7d05824b5461c407990c621940468091200e3e5a038c86700f21b9c04980a9016a0df4350808d012201c4328846b039202bca118d2101860afc0af91b90c2e086c7f98ad9185a09cc61340c388d602bc2dc86510d420224787821f1582439c9698665040e51ca057c6e7011a024404792d5060a30e203cc6e7012602a405780b506fa1a84044808d0122023c03c80c525aa30e451382bf018608dc435835f1f4a2202061c0890d42024c37380c506fa02bc0548079011a024404780c3110a18bc44440c5815202bc1be85971f9a15d4160859506e60e4407740c381120df405780a900f21b9c05a808d0122023c96a8c39058250e406140799fb60a5c1908373072601e2061c69d011a0244047881d23b637744418f97110d024e37380928167068c6c786a1229e14f486780eb22c1028e6e2847a8127070c1be86a100cb0ad436a405b8116023c98c4055827601b2024d2651f2d011e2fe933e80570ad488f401b8d5a010a009c00f001205ec352802b0c9a011c0a0801b0b0601240098f6700aa3fdc0d780b5057a085ca1e8d6d043d0156009817b0036160c015864d171a1a9400480470282140c0a2814301a204443bd82951689004e0bd801b0b0600ac5c686a50012) (ReplayFast.packedGroup 6 0xec35186a502ee0b9c50b4039807e00ec351808d049608bc72f82a91f02018402e803914da27a45038a65142e121c2168e5502ee29c201cc08d045e3e0402e806100721a8c12582a91cbe001c001803f0d42026c13a8a53140a293450a8a571eca121c21683d51caa293c0bb866d0bf62a9204dc03f011a397c1178f8100c200e4351824b0552001c35089f513b627bc3368f65090e27ec4fe83d50bf627c2046c00300c501a64f893f5060e52d2031c06300d203444f0406984ee2b3a031c03b13d201a451b4007800600ec35186a10c3627ec539827514ad000e01d86a30d42000c30d906713f629cc081803b0d461b34364822d01a5000e0038003020d001e003803f0bfe181c54f866d1551000e003803f000627ec2fe89fd0cda27d2001c007007e000c5498a950bfa19b454b4003800e00fc00185fd28c600bc22680630205000e15480070bda00fc351868d0d421824311841d011a000c04d8a91060e1e543848f6504ee28441ac8a44813719b400340038076517c3508aa1151a0b640018a81069e0ccc19b8a8903da288a046c063011a09dc51f408d8cda09dc52240078bda00fc01d86cd0d9229cc53689e90bfe17f407f8a6714ea109c0668007140e026c16393e314c23d6419b8a63143e0b940f680031b7a0234532409b807600fc53985ff14ce29b40668105146d001e01d8a7314da033451b86a30d9a1a8435286c901360b3c00340cd80761a8c350806329660d641258a650072281c15483a6811b5124535406380c252ca01fc68f007e133c067403f80c600fc07b8a40807f0234031803b007e033401d8a3701a309d451a40cd84ee01a61398a46807f018c034803f011a034406f80f30882033420e8113046a387409081230dfa1e4c53d840b14f1048e01d93b3145e09dc5154121822e1572089c03b0d9a1b2416381078d461a8402141058d461a8401e40f380760412068c08d00c600ec08285ed28b1033e2688534811b00fc35086a313f6186c034868f13ba3aa473189ea80d3018c35186a10c4627ec5218aa3019e048a01fc1070bda018c06f8069083a00fc4f08a43147a290422080cd1476034401d8a3701fa1a8413a807d146a05c451c834f066e287201fc10700761b0401f89e913f609c404689e2807f037c01d803f04ee299a01fc069007600fc220827714e500fe08380df00d203dc01d844f007e09dc532403f807e10742f6803b075209dc531827314c2291c2fe8a75099210243ce8705276628bc09080f31792044a090c2e5099200ec0018f7903da05dc50f8a17024a3aca07bc03b13ee09dc538406981be018c35186a1005e04844d7802f00c600ec35186a5024627a44f689f105ae01a421089ef07f21244252847f13e6276c260804501ee0ac471981e303e2277c76489f8824700bc01d86a30d9a1a8435286c9085e10a45458a6707f212941678a0b056207aa090c9e1147a10a452040df820e037c35186a128a9037e4fd8aa3082a033e36586cd0d821b2401780cf01be017c9f385b282274f9c50b40f3807603f40798a06820f018c01d9459020d033606689ef009a2782083c9fb020b29cc081c2771485034e58d824a80c71a841a9806301a629e206fc6a30d4a10d476740d380c200ec35186cd0d4a1b2412586831f021004252807e80c700ec35186a114c227ac54286230c3610ec2f68a7b1506018c13a800081a31bf43c9840a80c700ec53080fd0d961b3436086c92286018c54383bf099205dc7bc40cf885e2a3a066c041007e28ea031c05d296500ee01d80cd01a61b2436686a1019e1a8c346868f05d63ae42c6860b01a21b7492a403b819a034c73c86c90d9a408c1548e690d420d3406786c114ee1b8c3708fab05ba19a41ae8661146653d475c8a8103c652942c68a0900c60004068803b05c210542d58a7d0e72112a069c6a1069a1a8c352824b1472001e00387d0819b1a4435080cd05d60ba49b140cd9b22033c35186a100863d1475c8d55055203342f686a10d4a107420a835328ae52b45198a8114f612ec7058157081a29e4510879502c21c249938f83294d034635080cd8d46188c06640cf8d461a8430d86a1019b0d4c54240c98d4a001a063c7d1142503160e59132805f251c4dc80c7005e1df40628f5500da23dc89940c5818e26e4373815906060c240628432805f031c4dc86e702b20c0c01783090dee03160628959127216041f8806d026e148c295851b14de279c0958ecb02f2071c516402f93721bdc0178958818f26e44ab818300d9031606286d10d9e1b0c4dc815910c2193c06386572846257a063c947120a0c0431280c701ca4b5c47186730422495a063c0c702b2193c32486c3212a251c49d89051166255c14183010191032e2d88192818b031445940c989e24b5c52e9292818f19440ac40c58c920562061c94b119e084c4d691308183240c79588d88133025c04c8f3281671614055829903ad02562c2864b032202541bd81b5053a0db40578036800f001c79640158c9216e43518e51053a0dec94d819106324574a0785850f92231c00a80ef01560a649b240af9d46428a054c241034d028e1cb8ded0dc5027612d8936800f42b4003409187c603ea00dd021048a08fa003c25300121ad434d801b051200442a492d7000e4b84482401b84a6002400d408f8d4a36a49418ddf0a4d))) (q (q (ReplayFast.packedGroup 6 0x1be40ae801103c619ba0aec01b071e039c90f80e5042e00544e781f123ca208c3ef81c502ba0f340dc415d83de44fc0f8401586f651e418c915d21a2394431d93c9002a02ac001909d096613b43e9804481cf0dec94d80e702fa057210bc37b2536039c0be86c50b063fc40aec58902ba06e2005c0e701c6002a107c4f103c6083c69640e181d6036c07087ee841f34cc2aa8c42841b0f6c1ef84f0840b0fac8194203899a05a20fec1b10dee1df479581c28017032c0fb800a80fb107403e402f884a00ba0f3c423005d0776213802e83af10a401741cb885e00ba03dc07b005d0726275802e8377108401741b3886200ba0d7c53f005d06b62a98586832b154c6fb400b8ae6002a0c1c46d0015058e2b4800a81cf065400540e38afe002a06fc57b0015032e285800a8163037c0c1409980be038a00bc1fd002d016e17982c8800f001c858404f8c9e02c2024c69d1929011650783f88057026446e402780da472c7e3401b8026070c0dc801b03620844a0491368037039c02d81b92396002c02d81b909fe006c0eb8b4a8037016c0dc801b0092070c00588b3052607c40dd87cf016a161432980271f8e01b2013c4ff09c212d41e1909e8037012400d81f10056009c0e288b30016139c0f3848924761eaa015c02b038a004c07381b90362123c8fb802e8057071402488b3003607c491c80cb03dd006e01581ef0ca20714273804f272e006c01784f1069a29fc022404f837250241e281c28057071402488b3005606fc02781c28057195c1bc929904fe00ac3e6405b804e01267d68c4703de06fc024865500b607140b186790fb9058e02d80490caa052637b87fd022b4b440e2405b83923eb40f7814909ea07c491c81ac80933eb40f782970c9a0de42e88faf0c8607c491c86930d2a17141ba81b3223a354c36f83c303ce1b1429140458396226a014c05b008a00a491c804923c900a637b87fd005200bc95e81c2805307bc02283c703e216e460582410051016e02282a90b7e016c90c9239007a00a202dc045050e09fc01784eb03860c0495e8ff90ffa48e48f287652862301a024c5b9035d011610188b30cae07bc32d8659055207ac0e0847f038e070c180811523ca1afc6b882b70f0a011481c80491c9e0e1410a805a822b070c18082a903d6070478a802f09d604546b081bf02c607747fc41158ee21dcc3b481151aba403c0f84203855207ac45981c30406479497342039e2a00bc275908b0cde19e431587fc8403139c0e241dd8612296201fc61309e2078c0ee803e83ff006450640cb8cae032a04dc09b019107e648692f9129d031e4a580c71211033e067832283ef164400541f5807a173a0f9c24b007a0d4c65c41f18486260a04ec24301390066121801880eb090c03a4155848605520f7c243130d07ae121934883cf090ca3041e3848640d20eec24313b1075e12184e283a7090c37a41cb84864b7a0e4c24310e9071e1218870838b090c4b641c3848625520e0c243128906fe12189368373090c4bb41b78486246a0dac243122506c612188f081f7193c1f080fa830b217c00540a18632032201dc5830a06061401d80f30791016e02d80a0835f3c543108d6483130024021416d8c9a0b1c0c482cc81a7034c0b641a7a34e002a0d1c19327b9006ea3b8319003631aa0d0cab7158d067e207844b005d02be36790dc8007000c057419980064a7a04ac0030129065e00189268327000c62c417f800605fa0c6c0030501062e00183628307000c63741818006124a0b9c003173d05b6001892c82cb000c7be4163800608ea0acc00321cd055e0018eda829f000c9a6414180062ad209fc0031b3504f60018ec6826f000c2c94135800652e2099c00329fd04c600185f4825f000c43e412780064632091c0030fd5048600193fe8227000c9fe41078006520a082c0031c29040e0018ed681ff000c6c140f7800636ea079c0031be1037e0018f5681a7000c80940d180063a8a067c0031b51033600186d48193000c34c40c78d3a4be204dc0210046172200ec01d0b810236001934b0d31018e00190930492188411888fa80c315f4005403b800649bc77740078c92099c003400b929a002c030897900c60c0c01d806c80f30f8c1fb865e80d3152c01740638a3200ba030c24312f9016e3848078807f0d3439f403b8a96016a01cc5b91aee16ec2de83f703a5001e9f1943e8007000c36486cd000e1a8c12580531f0208bc4654007800e4f9c064800300761a8c36686a10d9229043e88e49059d001e00186cb0d9a1a9410c86c900761b3400382cf01921a8c35080c6800f3924001c039000e000c01f803b0d461b3435086c900c6092c1658061011a27d44f189eb13ca27ec311841d0bda1a841a7832521c21d4c3ce866d13fa17ec034408d8d9200ec36686a304962c6c01082cb0d06470c35086a528be09d45298a570c4602341738a1502ee2952046c41d14ae17b40468a4d27621bf43c98307082a293a046c6a30d4a3b54a2494af149e294405a8e75029e1e7404d8a1480c300e4364803b0d9a1a8c001806304962c6c01082cb0d06470c00385ed007e1a843528a6d13d2296c5238a6128be29cc311841d011a2994a329449295e29c453580b500c239d40a7879d142e026e382932a811b17b401d86a1082a299c183879b0de60d3c19290e080c3) (ReplayFast.packedGroup 6 0x712012c1af22fd00660eb8c8880272bac574802f15c900366f1824e8013001c8f281fc800f009400380130085001e0128009069e00940368007001a3fa40f184f117b6006458981771a6100660039305000e0094036800d1fd2078c2788bdb18fe05d4698400d802600640068f4b0bc217642ef8a69235100360038025117200940068007001213c40f18351043a055463f400d801a3fb4012806d000e00241a884f103c63044698817102de2c4c0408c7e801b0094006803b001a00240928f671dc638340748f27028e0fdc0af83770d2a17a413786d11bb5003609280190012140c848800d0da205ec048802907e23f740af8f671c1a3cd470180eb2a6612ca014c025007200cc802811f001a00240928007004a00a40de8f35055e069c498820e8053003401c800921220494368887b0bd205ec7618007004a3dbca13820503c600a40d88c43035231fa01cc00d0da2001c012906c80670094004800d0da24244092800710f63f2a006c03307e20fdc0049091024a006443d8e0d00123b0c06b81fb001a004c85f40339e96006600380090a06160c29080191a9616dc03340198032017409285210175006629086cf000e009443785e90bc6004c00c86210012140c8028103019d0066003886f0b061b4c06f86cf0a4217a43fb800f80620c7c6e5822f20de4fe2003c007082a003c1f581e4801f003c0128042800f009400781ef000e07c42d7802503ea07c2003c02503de00cc0078f1500123d3ca138201037e06d404e801905fe054c7fc806f000e280a019c0251fc60f0c7f281f1001e00f46d64025801220da008cb67155a06cc5b24009806600443f280090c2235141448503051e00949518f4b202a13c410e80df033e24c49aa944f27f24b5c0f4803e804b004400480330fca18446a2850307ee0f8c2ea8c87005a43e40468e92801300cc00880090a061ae40ed86c30d8a1b1c534936d1e96505c0128c6b0445004601c806d008a01440a2821d02aa00441a9807b15c1011601c803307ee3f8a01cc0330a0600e40229413260201e40ea8b88808b00cc01c8fe90022002410e8155017e011403684f103c62ee40ff8ae9038a05dc81240458022021201cc0330a0600e40948c6b01f200e201fcc91191a15546114039802200cc0048503028e00e45d78fdd00c6037201cc033001200e4a378afb1bf6267201cc14700120394004806d0022140c0e284f103c6070c0f5821300d2050452e902480230044019c0090a0600cc36786c50b06037c2c081890d7600fc34e86bf0f0a00e44e58045067e0e9201cc5cf145216b401c80c8808b0c04060403f8066160c10e80090a06023c47583091232313c516804880731a5418c808d126204f2019c03310d200cc0c4894f001224347a58f191c9e1e0437c8fdf0132140c02f8143007200fc4598045107a25d44bf404993964c5c07640338a0606247a58fdf009216b405085b1013222cc019803e8093039c7a540458a0601143f080c8808b3d2c0368fdf0132017c281806901920c6c32f824d041a4b5c1da8d30807f050c02f80090a06267476090811fa60f6c09e86c311dd00e69368ec101c900ce42d806d04260312014c1e309e22e52011c1b506aa00a200dc1b923ca20943ea847f0402009a00ac52d033d002e8e581b88007006c32580e48003002c0118003002a00fc00d80e508aa1a543228d5f03de0d3404e80008007006c1bd80e50046115401d804d007e479400a88230dee1be43be800306e20e0401986550db203fc0a4403383de3e640f881c30166012403a80390369000e01d91e506f620943e1801b01ca00cc14e915d19f6008c22a804d02fa0c442ad85890dca1b8c33190d10d8a022c0558095213a12cc00180a7009e484c022408b803600ec8f2804d0066039414e8311104a1f0c0be855b0b121b9432a88230df2022c97981b68117006c01d91e525ce02a2019c02308aa006c01d837b23ca0394321836f0caa1b6409f81488047008c00d803b009a0dec8f280e51046209437c87c30abe05f41b983750d2a190432a86d901fe0452011c01b007601341bd91e501ca35fc41285890f86157c0be808b017a00cc01185c50c7e195407080ef1bf603ec0f1908a81df0a7404b858b1dea057a070c01b008502f601d91e5003601341bd8d7f0b1220943e1855f02fa022c04b80e5017a0d9c32386e3033a1b14766815f03e502f601d91e5003601341bd8d7f104a1f0c2af817d0dee1df441186f906e20e040e180b3836a1d042d08d628153074c845408b807e006c1bd80e5053a4f2404b91b30c7a1b9436f839306ce1b140648159015205a410180e1011623447188ecd02be186c59340a988ce03bc05980ab1a9a0762045cdaf020647ca026c4ff037100fe00d804300360394a1e829d2792198474b8015286e013401f9475194101361db80e50b7e038478b837b0b0a486409183f523c2057c9098c128077006c1bd92c701ca06d40e1830100da1694109877d0f021d9437c804d00760724748404d8b72267c054815e807307bc3558301038e07c491c868b1aa6012405e912b25ce0c5c18a83ab009a131410a820b0cba022a00ac01b06f63944a3c801501ca0a7494d81910632065c0a2837b28f20c6400d91a90b5a00e48b281f101cf0f0c55340158036085c07291e501ce487c32a80151046)) (q (ReplayFast.packedGroup 6 0x1441318073007e00f430786dd229101ce0288263004200d4016865f00621ebc1a480c90a5e01d2035c1bb03962c1a029cb051a22075c6894013802606cc0ee8c8a804b045c087803f00ba009402f803d033e001ca48403d81b6036401a802d0042015c8ce808900ee191c058402580ba00fc0848117021e082406d80d9006a00c40168021083618740cf887b0bbe176c028812f043a13f40038024805f00f40178af4804b008401a802d0cbe0f0c033917b0526427422a805325820ccc54d8075030616242ac87bf0f8a1ecc3c280252266252a029c455054646cc0c1806f00ee0e042c485590f7e1f143d98785073e00944a54005800e001201ed14515e2075c566401580ea0cb40644005807a019c01f8015000a43340298073166e067c1a580578bf601dc0378419065a02c201ec015000a015c866819f007a136c26e807680332ba400c8c8e80af00540338053000a001c005404da1ee01da005cb370baa002a01bc64f0c39009e21f8052802b001c00a8037000a009c57e804f007e0b9c579804d04e201ac5958b09210639e416e8ae900da00ee1098543129500de00293dd024a019c029843f279d009e00280271cf6036400393dd244e04ac09482690266049429c4027800a0054003804f006e027402b82e9283e009c9f180530d861b1c75d8308804f0274174941f15e6052c01d837d007e0ccc1978057004e114a01dc30d01da00ec4e5409d85d2489c13440018566000204dc43300010196032800080e301c40004099855a000204ac0b90001024e13e80008123063c000408f877a0002045cb33000102262f7800081033d54000407d96ee000203dd30f000101e66f7800080ef4a2c0004075a46a0002039c62d000101be6b7800080d71adc00040678dce000202fc6110001015e30a80008083185c00040399b32000201bc001009e507c5798b09165a185403380370002185483382c500ae489c9148076806f507c83382c50206376477281cd0295005600080152245009e1748eb90612420c131805f1a9a034408880d318d604cc8e18ab316f24f1c7fe4015800200e4002803f0c2a01040288015066e009c01b806c804f0ba40138268806f345c0b88c0c802b000401f80510c2a185c66a8cf121060c2400a812100da05e40b8800702f6318c6019229244e2f246c88125066200dc12c809a802b33c40398d4d033e14c48b880151bfa33cc2cf8c62808300e400282730002185c036800705ce32cc7338040807309d401c40538d720002028c34b007d0106663817918ad00e60038005244e0004002804100be00e407e82fb007e09dc6648c9d0c2a10dc0238e1d20ce467c1358cc7198632fc65180d1064a0cdc03b8bfd023a05c40f68088808300e4028800101fa00fc13b8cc9193a330430a8e610082331c1358cbf064a0cdc5fe817103da443403e4051a44e001201cc005009e0b9a002c00100ea01bc035805100ba185430b803f17ce1adc83f8683238601ec5e68079158a10fc222810517c62f840298795277a2fa401c8be5000a1c1c3ab8080807350d4716864d007205ec24f82f880a70004037805100ba185c30a807b179a01e45628053049e08bc5e882250d06470c83f810500ea2f5416a806b055238dc384828b0c4a00145f292d3286a2dda002c00100ea2f54037805100ba185403d8bcd00f22b142228be100d60aa47bd8e4900090206000807517aa014402e861500de01ec5e682d50c2e01e45628053049e089403582a9045e2f447298355051618947538bb9020211145f0843f17c61a0c8e1907f020a2f9c3c993bd17d215aca1a8bad17ca077c260826480f73cc4000407980ea09d45ea4075800201bc03582a900a2017430a8617007e2f9c35b90831cd239e415d82c320c62f440028bcd04560b6c16e82b323862ee46aa80f5158a3494024807d0dfa1bfc3ab87091ca6027c1aa81a503362d92037c00100a20174035908f178e0aa430a803f17ce1adc0378bd51cf20b741598d551d720c3c56280051a4a03c41398049179a01f409391c50dfe0ccc0d58709246a027c2b58b6480df000417d8bc700d6014402e861504ee09c45628bcd20ce3924162406b8002014402e861706122f541258bc700cf0c0c4e5405da2460002028cbeb17ce01745f181d7158a0cac02840638bbe3bf202ec00100a2017401f8beb0d6e237a02ec00700022fac2ff8bcd0c22014402e8ac5075e498489d405d80020ebc6c980db1e86184400383fe80a32f9c5f081cb158a02140288bd517d62f9c5f081cb158a06ec5f18463179a014c1388bc680a32f845f381cb0ac62b12027c519000101160228c1680972fcc0258c8e809b33d41398271165a3cbc68c404b82d605bc5dc404982f205dc5dc404582ce2f9a021c03311cd00fe7498000807b106c00392288077084c5744033806600ec061402f805e2bc201dc0010a3200044a583030dce084479581c90f021e0c37c87d50cea3ee42d4403982f60592019c94b04220312013c007244d008e95d84f080370724845400b82064c9a004c0ff09e1000e1848ab7034203b4576804b189d00060038009003600040e081e123ca070c0dc86f7103a20943be87cf1bba1edc011837d016a01b400580270b4a329405284e105f616240c2815b1f0e024c035400180060002014c1830961006e00381c30036) (q (ReplayFast.packedGroup 6 0xfc005805d066a0cc403780750a5e04c2001c05d0016017c001824b0612001c036806700f200b2003c00b00ce01e400280011c920264043808501ae007c00381d1002a065400740078072019c005807900da026400380690eea3924001800d1e421474002808700120a9c5bd82c5000232b414d8bba801b00fc033800b00f2015c02e400b80da001c006808f022e399c04c82090006002c00883a10a86013c4b880c51295004601b91450d3e44c400e400b8016003404781171cce0264001805d00ce041c0088af504963e4402085dd00320352008c00d04120e842a18917009e25c44a58ca912e5003601f800100164c04001801100262adc19a8331002a01d401e81d1057201640b081730019004e109800100ba0cac724838722ca0744744803b002a00740224011807e0004005805d002213841c38ab7066a005403d806f0042195427b84f91e2a013c33789ad20e5004601f800b0002000c02e806700220cac55b83350662005403d806f01a200f47a186550036139c00989490ef2041c76940138026013c1e180670f6a005c083890d1aa6243a00dcc8f00922ba200bd3810026013c0038400802300fc00580010022392455b819f066a14cc03a4011800201740e88e89002a012c0e4801d156e10fc0084015807e01940028335025a407403a4011833e00e400083030555002e01f800100ba0874005833500da2adc1958e49070e00e400882ab03d2005418188e0802b001c0198543196d004601f800b066a0874000806d156e0cb4033802700e1003e0fb8d9f0029002e01f807b00de002c02d8011000e008c002807527de019c1798a9b0c6646cc04b8655043a000c02e81f706fe003c10380cd022602340d68f43015a12b421d801a801f14bc8b8400b800a01d4007801127de002a008c003063a053c1a4400f800a000c34a83491ede002e003821d00020c94036804303d2150c6348bbb184a321409d8186800b000c02e806706320e3c7f88091014601ec03783490d2604c402d926b1ca24852000c005000e002c0278001029604e402e8067002e16140ab81cd001e192c0c18b530021005e002800b009e01b400389ad00ce01e40fc80c7012a00a4483400f80da26b437881f90f66426406340058002001c005804f05ce26b40338079029604e4326808106fa06340e780af04b20b3417d8e791e8a0014007805b00de0e046c3801c801f001c0a580810002019c0c680e32452002c02782e7039e02bc73c81690c9a18fc32a800702960004033818d0016013c17381cf015e0bec4d688008003001c005804f05ce019c03c92290296489c00185c90326024473f8305001e02041be82c501260b34000802b002e2a6a007c06d0016013c003806700f2068c184800305ce2bd42a180c70185002e00392290296000c02e806700164334012819f19fa13c4007810702fe2b1c016c06915e9009601f805d00ae0092015ce671d72508200ec4e71291000e01f805d066601bc2fe806705ee2a6c0238239046a00c48a18075000e01340fb80f7244e0654001821d06fe00bc0b6829b195a2e9c5d88bb506ae2402001c03f00ba0ccc0378047005a01d417b859b03ee013401880f7032a001c9138135003a0084001819e8043045c08681d0800700fc0038333009a0174037804701ee01d409a801d03ee00c40ca9227007a00b417b859b0012013c07984fd0bfa019c54d8239046a00d4010858922860cdc12a844108023ccc08380ab08aa000c2ac82090f7e1ef43aa87cf0056089c48b85a6802b00fc0fb80cb002901360338150807b399c0008eb903a100de4a58965042644cc8b9937a803b00fc04c8e49003a00dc199869300ea15ac0e89227245204da01cc0011aa900de01f8333031601ba017c03700da252c017814b043a07a42a18bba805f00bc01bc2fd0046026a017c8e100aa252a015c0ed158e09e2014c3c712d100969aa804c803301740108035005a197c00c805f00e1006600480210106067c8bd8067004a4a840478018804b017401f8009005a0094045825f0666166c03a402580120084041819f004a01742ef802e804b0004187400980120084042401180c200a2004c0070011003e029806b00ee2c2a004c05d007a187402e80db006a00f420d8031005a008443d8025033e00242f4803709e10026008803d00ba009406d80350836067c03385dd0012008c018802109c200b443d84f1001e50b401540238d3e010a007c02501b600d401e841b033e01742ee801100ce0024278800f0046415c01080b700fa058c0cc400f8da6003c030402580ce018c06c80d7007a0044012805d0bbe014401c833301ed018e01880d9007a0044012805d0bbe0144010802d10f60242028c26d06962bba00cc1c903d20062012c05d0022036c01a803d08360464085819f000e52442ef85db06120de4939401180ba036c01a803d0836009406b80d9006200b40108051000e187443d8067007e04bc0a680cb032a01fc0cf8063169e45ec039837f019a12a408d8011061246ac5a28a9b04fe0cd44768ab7224e0d7c449407f81ae00c401a8021005a00f4028861d10f604bc0658195000e00fc0a68067004a036408c810d09e2074401b837f019a060403f84a30bd208bc76f806d15360cd4168407783ce3452039c29301560c2408d403d80ba00b401880210f5e) (ReplayFast.packedGroup 1 0x3f0696019c02e8001000a002c02f8079001a01b4003800300122adc10e808f022e142404090408013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30558 : (runProg 6 (evenMask 217) (s30558,get4 s30558 0) p30558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h48 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z6030,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z7217 u28 28),Z1763,Z1763⟩,Z2651⟩,⟨⟨(R Z189 u76 76),Z4539,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1030,(R Z6550 u28 28),Z1030,Z1030⟩,⟨Z1925,(R (R Z7449 u28 28) u108 108),Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5194 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z6816 u52 52),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),(R (R Z7650 u28 28) u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3353⟩,⟨⟨Z609,(R (R Z5404 u26 26) u90 90),Z609,Z609⟩,⟨Z1553,(R Z6967 u108 108),Z1553,Z1553⟩,(R u126 Z2391 126),Z3617⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z6194 u28 28),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1820,(R Z7297 u28 28),Z1820,Z1820⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨Z269,(R (R (R Z4784 u26 26) u76 76) u90 90),Z269,Z269⟩,⟨Z1072,Z6686,Z1072,Z1072⟩,⟨Z1960,(R Z7499 u52 52),Z1960,Z1960⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5269,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z6861 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z7742 u28 28),Z2180,Z2180⟩,Z3417⟩,⟨⟨Z650,Z5527,Z650,Z650⟩,⟨(R (R Z1630 u30 30) u64 64),Z7040,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u48 Z2463 48),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z6386 u108 108),Z864,Z864⟩,⟨Z1856,Z7347,Z1856,Z1856⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z302 7),(R (R Z4836 u76 76) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,Z6737,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z7541,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z464 u26 26),(R (R Z5334 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1389 u123 123),(R Z6891 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u48 Z2254 48),(R Z7799 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨Z686,Z5670,Z686,Z686⟩,⟨Z1706,Z7083,Z1706,Z1706⟩,(R u121 Z2547 121),Z3738⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4274 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z956,(R Z6494 u28 28),Z956,Z956⟩,⟨Z1895,Z7417,Z1895,Z1895⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4939 u26 26) u90 90) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z6783 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z7591 u28 28),Z2030,Z2030⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u107 Z535 107),(R (R Z5359 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6925,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2321 u61 61),Z3525⟩,⟨⟨(R u7 Z710 7),Z5974,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z7147,Z1744,Z1744⟩,Z2605,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z6062 u28 28),Z758,Z758⟩,⟨Z1788,Z7240,Z1788,Z1788⟩,(R Z2660 u123 123)⟩,⟨⟨Z194,Z4679,Z194,Z194⟩,⟨Z1044,Z6582,Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),Z7469,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z5198 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6834,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R Z7692 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z621,(R (R Z5413 u26 26) u90 90),Z621,Z621⟩,⟨(R Z1579 u63 63),(R Z6980 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2401,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z6286 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z7320,Z1827,Z1827⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z287,(R (R (R Z4788 u26 26) u76 76) u90 90),Z287,Z287⟩,⟨Z1076,(R Z6710 u52 52),Z1076,Z1076⟩,⟨Z1968,(R Z7510 u52 52),Z1968,Z1968⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5315 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z6869,Z1358,Z1358⟩,⟨Z2187,(R (R Z7750 u28 28) u108 108),Z2187,Z2187⟩,Z3425⟩,⟨⟨Z654,(R Z5606 u96 96),Z654,Z654⟩,⟨(R u1 Z1663 1),Z7056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6409 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z7378,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z309 7),(R Z4845 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z6749,Z1125,Z1125⟩,⟨(R u7 Z1996 7),(R Z7559 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5341 u26 26) u90 90) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1393 u123 123),Z6895,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u48 Z2259 48),(R Z7810 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3471⟩,⟨⟨Z692,Z5685,Z692,Z692⟩,⟨Z1724,Z7096,Z1724,Z1724⟩,Z2556,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4292 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z6509,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z7430 u108 108),Z1902,Z1902⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z4944 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2046 56),(R (R Z7595 u28 28) u52 52),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3317⟩,⟨⟨Z548,(R (R Z5368 u26 26) u90 90),Z548,Z548⟩,⟨Z1485,Z6931,Z1485,Z1485⟩,Z2332,Z3531⟩,⟨⟨(R u7 Z719 7),Z5986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,Z7164,Z1751,Z1751⟩,Z2611,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z774 48),Z6098,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u107 Z1793 107),(R Z7252 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2694⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z6626,Z1053,Z1053⟩,⟨Z1951,Z7480,Z1951,Z1951⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5204 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z6841 u28 28),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z7705,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z631,Z5471,Z631,Z631⟩,⟨(R u127 Z1594 127),(R Z6993 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 (R u107 Z2439 107) 127),Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z6309 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z7332,Z1836,Z1836⟩,Z2748⟩,⟨⟨Z291,(R (R (R Z4794 u26 26) u76 76) u90 90),Z291,Z291⟩,⟨Z1088,Z6723,Z1088,Z1088⟩,⟨Z1974,Z7516,Z1974,Z1974⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5321 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z6883 u52 52),Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5655,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z7070,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2512 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),Z6426,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1869 u108 108),(R Z7401 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z317 7),(R Z4863 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z6754 u28 28),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z7578 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5347 u26 26) u90 90) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6899 u52 52),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2266 u43 43),(R Z7823 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3505⟩,⟨⟨Z699,Z5700,Z699,Z699⟩,⟨Z1731,Z7113,Z1731,Z1731⟩,(R Z2585 u54 54),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4305 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),(R Z6518 u108 108),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1911,Z7439,Z1911,Z1911⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z334,(R (R Z4950 u26 26) u90 90),Z334,Z334⟩,⟨(R u71 Z1169 71),Z6799,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7623 u108 108),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3323⟩,⟨⟨Z555,(R (R Z5376 u26 26) u90 90),Z555,Z555⟩,⟨(R Z1496 u125 125),Z6935,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2342 u125 125),Z3594⟩,⟨⟨(R u7 Z725 7),Z6002,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z7192 u28 28),Z1755,Z1755⟩,Z2632,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z6130 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u107 Z1808 107),(R (R Z7288 u52 52) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2713 u120 120)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4771 u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z6653,Z1060,Z1060⟩,⟨Z1955,(R Z7491 u28 28),Z1955,Z1955⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z5241 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z6856,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u46 46),(R Z7725 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3390⟩,⟨⟨Z644,Z5521,Z644,Z644⟩,⟨(R Z1600 u96 96),Z7017,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u127 (R u107 Z2444 107) 127),Z3647⟩⟩,⟨⟨⟨Z35,(R Z4004 u76 76),Z35,Z35⟩,⟨(R u65 Z853 65),(R Z6362 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,Z7337,Z1848,Z1848⟩,Z2758⟩,⟨⟨Z295,(R Z4807 u76 76),Z295,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),Z6732,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z7525 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨Z440,(R (R (R Z5327 u26 26) u90 90) u96 96),Z440,Z440⟩,⟨Z1378,Z6887,Z1378,Z1378⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z7765 u28 28) u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3446⟩,⟨⟨Z682,Z5664,Z682,Z682⟩,⟨(R u65 Z1700 65),Z7077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2538 121),Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4263 u26 26) u90 90) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z924 20),Z6449,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1876,(R Z7407 u108 108),Z1876,Z1876⟩,(R u56 Z2828 56)⟩,⟨⟨(R u71 Z321 71),(R (R Z4921 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z6773,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z7586 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z517 u43 43),(R (R Z5353 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1464,Z6906,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7845 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3519⟩,⟨⟨Z703,Z5858,Z703,Z703⟩,⟨Z1739,(R Z7128 u28 28),Z1739,Z1739⟩,Z2596,Z3775⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4473,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6538 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1921,(R Z7445 u28 28),Z1921,Z1921⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z338 7),(R Z4989 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z6808 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7637,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3335⟩,⟨⟨Z564,(R (R Z5391 u26 26) u90 90),Z564,Z564⟩,⟨(R u126 Z1535 126),(R Z6942 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2347 u125 125),Z3613⟩,⟨⟨(R u71 Z740 71),Z6018,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z7203,Z1759,Z1759⟩,Z2643,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z6049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,Z7222,Z1764,Z1764⟩,Z2652⟩,⟨⟨(R Z190 u84 84),Z4575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,(R (R Z6554 u28 28) u108 108),Z1032,Z1032⟩,⟨Z1928,(R (R Z7451 u28 28) u52 52),Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6829 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7665 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3355⟩,⟨⟨Z615,(R (R Z5406 u26 26) u90 90),Z615,Z615⟩,⟨Z1554,(R Z6972 u28 28),Z1554,Z1554⟩,(R u126 Z2393 126),Z3618⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6214,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1822,Z7302,Z1822,Z1822⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨Z270,(R (R (R Z4785 u26 26) u76 76) u90 90),Z270,Z270⟩,⟨Z1073,(R (R Z6694 u52 52) u108 108),Z1073,Z1073⟩,⟨Z1961,Z7501,Z1961,Z1961⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5275,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),Z6864,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),(R Z7743 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3420⟩,⟨⟨Z651,Z5528,Z651,Z651⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7043 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u48 Z2472 48),Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4035 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z877 20),(R Z6394 u52 52),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1857,(R Z7357 u28 28),Z1857,Z1857⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z304 7),(R Z4838 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z6738 u28 28),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7547,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z473,(R (R Z5335 u26 26) u90 90),Z473,Z473⟩,⟨(R Z1390 u123 123),Z6892,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u48 Z2255 48),(R Z7801 u52 52),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3456⟩,⟨⟨Z687,Z5681,Z687,Z687⟩,⟨Z1712,Z7084,Z1712,Z1712⟩,(R u121 Z2548 121),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z6498,Z958,Z958⟩,⟨Z1897,Z7418,Z1897,Z1897⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z4940 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z6785,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2041 48),(R Z7592 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u107 Z538 107),(R (R Z5361 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1475,Z6926,Z1475,Z1475⟩,Z2323,Z3527⟩,⟨⟨(R u7 Z713 7),Z5978,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z7153,Z1746,Z1746⟩,Z2607,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z768 48),Z6074,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1789 u43 43),Z7241,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2661 u123 123)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z6602,Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7470 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z363 71),(R (R Z5200 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6835 u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3375⟩,⟨⟨Z625,Z5444,Z625,Z625⟩,⟨Z1590,(R Z6982 u28 28),Z1590,Z1590⟩,(R u48 Z2403 48),Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z6294,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z7322 u28 28),Z1829,Z1829⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z288,(R (R (R Z4789 u26 26) u76 76) u90 90),Z288,Z288⟩,⟨Z1077,Z6713,Z1077,Z1077⟩,⟨Z1971,(R Z7512 u28 28),Z1971,Z1971⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5316 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,(R Z6874 u108 108),Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R (R Z7752 u28 28) u52 52),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3427⟩,⟨⟨Z657,(R Z5630 u96 96),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z7058 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4059 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6410 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),(R Z7390 u52 52),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z310 7),(R Z4857 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1126,Z6750,Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z7560,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5342 u26 26) u90 90) u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z6896,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u48 Z2260 48),(R (R Z7813 u52 52) u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3472⟩,⟨⟨Z693,Z5693,Z693,Z693⟩,⟨Z1726,(R Z7097 u28 28),Z1726,Z1726⟩,Z2560,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z6510,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,(R Z7434 u28 28),Z1903,Z1903⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z331 71),(R (R Z4946 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z6789 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 (R u48 Z2047 48) 56),(R Z7596 u28 28),(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,Z3319⟩,⟨⟨Z550,(R (R Z5369 u26 26) u90 90),Z550,Z550⟩,⟨Z1487,Z6932,Z1487,Z1487⟩,Z2334,Z3534⟩,⟨⟨(R u7 Z720 7),(R Z5990 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z7165 u52 52),Z1752,Z1752⟩,Z2612,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z777 48),Z6114,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u107 Z1796 107),(R (R Z7253 u28 28) u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2695⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z6634,Z1054,Z1054⟩,⟨Z1952,(R Z7481 u52 52),Z1952,Z1952⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5206 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z6843 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z7708 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨Z632,Z5494,Z632,Z632⟩,⟨(R u127 Z1595 127),(R Z6995 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u107 Z2440 107),Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z6310 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1841 u52 52),(R Z7333 u28 28),(R Z1841 u52 52),(R Z1841 u52 52)⟩,Z2749⟩,⟨⟨Z292,(R (R (R Z4795 u26 26) u76 76) u90 90),Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),Z6725,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,Z7517,Z1975,Z1975⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5322 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z6884,Z1372,Z1372⟩,⟨(R u107 Z2233 107),(R Z7760 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3441⟩,⟨⟨Z679,Z5657,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z7072 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2518 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z6430,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),Z7402,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z318 71),(R Z4866 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z6760 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z7581,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,(R (R (R Z5348 u26 26) u90 90) u96 96),Z493,Z493⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z6900,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2295,(R Z7825 u52 52),Z2295,Z2295⟩,Z3506⟩,⟨⟨Z700,Z5703,Z700,Z700⟩,⟨Z1734,(R Z7118 u28 28),Z1734,Z1734⟩,(R (R Z2586 u52 52) u54 54),Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z4307 u26 26) u90 90),Z141,Z141⟩,⟨(R u20 Z973 20),(R Z6526 u52 52),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1914,(R Z7440 u108 108),Z1914,Z1914⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4964,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6801,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u112 112),Z7624,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3326⟩,⟨⟨Z557,(R (R Z5377 u26 26) u90 90),Z557,Z557⟩,⟨(R Z1497 u125 125),(R Z6936 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2344 u125 125),Z3596⟩,⟨⟨(R u71 Z733 71),Z6006,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z7197,Z1756,Z1756⟩,(R Z2635 u52 52),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z6162 u52 52),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1814,Z7293,Z1814,Z1814⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨Z247,(R Z4772 u76 76),Z247,Z247⟩,⟨Z1064,(R Z6666 u52 52),Z1064,Z1064⟩,⟨Z1956,Z7494,Z1956,Z1956⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z386,(R Z5245 u96 96),Z386,Z386⟩,⟨(R u121 Z1276 121),Z6857,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R Z7732 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3412⟩,⟨⟨Z646,Z5522,Z646,Z646⟩,⟨Z1614,(R Z7023 u108 108),Z1614,Z1614⟩,(R u127 (R u107 Z2446 107) 127),Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4007 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z6370,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,Z7338,Z1850,Z1850⟩,Z2761⟩,⟨⟨Z296,(R Z4808 u76 76),Z296,Z296⟩,⟨Z1103,Z6733,Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R (R Z7527 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z453,(R (R Z5328 u26 26) u90 90),Z453,Z453⟩,⟨Z1379,Z6888,Z1379,Z1379⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7768 u28 28) u52 52),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3447⟩,⟨⟨Z683,Z5666,Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z7078 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2541 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4264 u26 26) u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z6450,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,Z7412,Z1879,Z1879⟩,(R u56 Z2829 56)⟩,⟨⟨(R u71 Z322 71),(R Z4924 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z6779,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z7588 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z518 u43 43),(R (R Z5355 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6919,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2318 u46 46) u61 61),Z3521⟩,⟨⟨Z704,Z5954,Z704,Z704⟩,⟨Z1740,(R Z7132 u28 28),Z1740,Z1740⟩,Z2598,Z3776⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4475,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z6542 u28 28),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1922,(R Z7446 u28 28),Z1922,Z1922⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z339 7),Z4996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z6811,Z1182,Z1182⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7639 u108 108),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3341⟩,⟨⟨(R Z569 u28 28),(R (R Z5392 u26 26) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1536 126),(R Z6955 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2380 126),Z3614⟩,⟨⟨(R u71 Z742 71),(R Z6022 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z7204,Z1760,Z1760⟩,Z2645,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z6050,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z7223 u108 108),Z1765,Z1765⟩,Z2655⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4627,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1038,(R (R Z6562 u28 28) u52 52),Z1038,Z1038⟩,⟨Z1931,(R Z7457 u108 108),Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z5196 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1202 56),Z6831,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2115 121),(R Z7689 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨Z618,(R (R Z5408 u26 26) u90 90),Z618,Z618⟩,⟨Z1556,Z6976,Z1556,Z1556⟩,(R u126 Z2394 126),Z3619⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z6233,Z811,Z811⟩,⟨Z1823,(R Z7303 u108 108),Z1823,Z1823⟩,Z2719⟩,⟨⟨Z272,(R (R (R (R Z4786 u26 26) u76 76) u90 90) u96 96),Z272,Z272⟩,⟨Z1074,(R Z6698 u108 108),Z1074,Z1074⟩,⟨Z1963,Z7503,Z1963,Z1963⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5313 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z6865 u108 108),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z7746 u28 28) u52 52),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3422⟩,⟨⟨Z652,Z5530,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7049 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4036 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z6398,Z897,Z897⟩,⟨Z1860,(R (R Z7360 u28 28) u52 52),Z1860,Z1860⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z306 7),(R Z4839 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,Z6743,Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z7551,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z484,(R (R Z5338 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1391 u123 123),Z6893,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2256,(R Z7806 u52 52),Z2256,Z2256⟩,Z3458⟩,⟨⟨Z689,Z5682,Z689,Z689⟩,⟨Z1718,(R Z7085 u28 28),Z1718,Z1718⟩,(R u121 Z2550 121),Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z6502,Z961,Z961⟩,⟨Z1899,(R Z7419 u108 108),Z1899,Z1899⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z328 71),(R (R Z4941 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z6786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),(R (R Z7593 u28 28) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R Z540 u76 76),(R (R Z5363 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1476,Z6927,Z1476,Z1476⟩,Z2325,Z3528⟩,⟨⟨(R u7 Z714 7),Z5982,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z7158,Z1749,Z1749⟩,Z2608,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z6081,Z770,Z770⟩,⟨(R Z1790 u43 43),Z7243,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2663 u123 123)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z6610,Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z7474,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5202 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6837 u52 52),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7694 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3380⟩,⟨⟨Z628,Z5452,Z628,Z628⟩,⟨Z1591,(R Z6988 u108 108),Z1591,Z1591⟩,(R (R Z2427 u43 43) u63 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z6305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z7326,Z1831,Z1831⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z289,(R (R (R Z4791 u26 26) u76 76) u90 90),Z289,Z289⟩,⟨Z1079,Z6715,Z1079,Z1079⟩,⟨Z1972,Z7513,Z1972,Z1972⟩,Z3071⟩,⟨⟨(R u65 Z424 65),(R (R Z5317 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R Z6876 u52 52),Z1368,Z1368⟩,⟨(R u107 Z2226 107),(R Z7754 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3428⟩,⟨⟨Z663,(R Z5648 u96 96),Z663,Z663⟩,⟨(R u1 Z1672 1),Z7063,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2507,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4071 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z6418,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1867,Z7398,Z1867,Z1867⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z312 7),(R Z4860 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1127,Z6751,Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z7566 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5344 u26 26) u90 90) u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6897 u108 108),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u48 Z2261 48),(R Z7815 u52 52),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3501⟩,⟨⟨Z695,Z5694,Z695,Z695⟩,⟨Z1729,Z7102,Z1729,Z1729⟩,(R (R Z2581 u52 52) u54 54),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4296 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z6514,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1905,Z7436,Z1905,Z1905⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z332 71),(R (R Z4947 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6795,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,(R Z7608 u108 108),Z2057,Z2057⟩,Z3321⟩,⟨⟨Z551,(R (R Z5371 u26 26) u90 90),Z551,Z551⟩,⟨Z1490,Z6933,Z1490,Z1490⟩,Z2336,Z3589⟩,⟨⟨(R u7 Z722 7),Z5994,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z7188,Z1753,Z1753⟩,Z2613,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z778 48),Z6118,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u107 Z1799 107),(R (R Z7255 u28 28) u52 52),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2700⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z6646 u52 52),Z1056,Z1056⟩,⟨Z1953,(R (R Z7484 u52 52) u108 108),Z1953,Z1953⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),Z5220,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R (R Z6844 u28 28) u108 108),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,(R Z7714 u108 108),Z2136,Z2136⟩,Z3386⟩,⟨⟨Z635,Z5497,Z635,Z635⟩,⟨(R u127 Z1597 127),(R Z6996 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2441 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z6350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z7335,Z1845,Z1845⟩,Z2755⟩,⟨⟨Z293,(R (R (R Z4797 u26 26) u76 76) u90 90),Z293,Z293⟩,⟨(R Z1099 u54 54),Z6726,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1976,(R Z7518 u108 108),Z1976,Z1976⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5323 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z6885,Z1373,Z1373⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7761 u28 28) u52 52),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3443⟩,⟨⟨Z680,Z5658,Z680,Z680⟩,⟨(R u65 Z1695 65),Z7073,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2524 57),Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4191 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z6434 u108 108),Z917,Z917⟩,⟨Z1871,Z7405,Z1871,Z1871⟩,Z2825⟩,⟨⟨(R u71 Z319 71),(R Z4881 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z6764,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z7583,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z514,(R (R (R Z5350 u26 26) u90 90) u96 96),Z514,Z514⟩,⟨Z1447,Z6903,Z1447,Z1447⟩,⟨Z2310,(R (R Z7828 u52 52) u108 108),Z2310,Z2310⟩,Z3510⟩,⟨⟨Z701,Z5741,Z701,Z701⟩,⟨Z1735,Z7123,Z1735,Z1735⟩,Z2589,Z3762⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4308 u26 26) u90 90),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z976 20),Z6530,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,(R Z7442 u52 52),Z1919,Z1919⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4977,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z6802 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z7625 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3328⟩,⟨⟨Z559,(R (R Z5378 u26 26) u90 90),Z559,Z559⟩,⟨(R Z1498 u125 125),Z6940,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2345 u125 125),Z3610⟩,⟨⟨(R u71 Z736 71),Z6010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R Z7198 u108 108),Z1757,Z1757⟩,Z2640,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z6178,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1818,Z7294,Z1818,Z1818⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨Z267,(R Z4774 u76 76),Z267,Z267⟩,⟨Z1067,(R Z6673 u108 108),Z1067,Z1067⟩,⟨Z1957,Z7496,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z387,Z5248,Z387,Z387⟩,⟨(R u121 Z1277 121),Z6858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),(R (R Z7739 u28 28) u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3413⟩,⟨⟨Z647,Z5524,Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7037,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u48 Z2459 48),Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z6374,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z7339 u108 108),Z1851,Z1851⟩,Z2764⟩,⟨⟨Z297,(R Z4809 u76 76),Z297,Z297⟩,⟨Z1105,Z6734,Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R (R Z7529 u28 28) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z461 u26 26),(R (R Z5330 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1381,Z6889,Z1381,Z1381⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7774 u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3451⟩,⟨⟨Z684,Z5667,Z684,Z684⟩,⟨(R u65 Z1703 65),(R Z7080 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2542 121),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4267 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z6473,Z943,Z943⟩,⟨Z1893,(R Z7413 u28 28),Z1893,Z1893⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z324 71),(R (R Z4937 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z6780,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z7589 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z519 u43 43),(R (R Z5357 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6920,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2319 u46 46) u61 61),Z3522⟩,⟨⟨Z705,Z5958,Z705,Z705⟩,⟨Z1741,(R (R Z7133 u28 28) u108 108),Z1741,Z1741⟩,Z2599,Z3778⟩⟩,⟨⟨⟨Z163,Z4489,Z163,Z163⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6546 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1923,(R Z7447 u28 28),Z1923,Z1923⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),Z6813,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,(R Z7641 u52 52),Z2083,Z2083⟩,Z3351⟩,⟨⟨Z599,(R (R Z5395 u26 26) u90 90),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z6957 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2382 126),Z3615⟩,⟨⟨(R u71 Z745 71),Z6026,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z7210,Z1761,Z1761⟩,Z2646,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z6058,Z754,Z754⟩,⟨(R Z1787 u43 43),Z7227,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2658⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4635,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1041,(R Z6566 u28 28),Z1041,Z1041⟩,⟨Z1937,(R Z7466 u52 52),Z1937,Z1937⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5197 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6832,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),(R Z7691 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z620,(R (R Z5410 u26 26) u90 90),Z620,Z620⟩,⟨Z1574,(R Z6978 u108 108),Z1574,Z1574⟩,(R Z2396 u112 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z6269,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z7314,Z1825,Z1825⟩,Z2735⟩,⟨⟨Z286,(R (R (R Z4787 u26 26) u76 76) u90 90),Z286,Z286⟩,⟨Z1075,(R Z6702 u52 52),Z1075,Z1075⟩,⟨Z1965,(R Z7508 u108 108),Z1965,Z1965⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5314 u26 26) u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R Z6867 u52 52),Z1352,Z1352⟩,⟨(R Z2186 u108 108),(R Z7749 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3424⟩,⟨⟨Z653,(R Z5588 u96 96),Z653,Z653⟩,⟨Z1659,Z7053,Z1659,Z1659⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z6406,Z909,Z909⟩,⟨Z1863,(R Z7375 u52 52),Z1863,Z1863⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z308 7),(R Z4844 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1124,(R Z6744 u108 108),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z7557 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5340 u26 26) u90 90) u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1392 u123 123),Z6894,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2258,(R Z7808 u108 108),Z2258,Z2258⟩,Z3469⟩,⟨⟨Z690,Z5683,Z690,Z690⟩,⟨Z1723,Z7090,Z1723,Z1723⟩,(R u121 Z2551 121),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4291 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),Z6506,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,Z7420,Z1900,Z1900⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z4942 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z6787,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u48 Z2044 48) 56),(R Z7594 u28 28),(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z547,(R (R Z5365 u26 26) u90 90),Z547,Z547⟩,⟨Z1484,(R Z6928 u108 108),Z1484,Z1484⟩,Z2330,Z3530⟩,⟨⟨(R u7 Z716 7),Z5985,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z7163 u108 108),Z1750,Z1750⟩,Z2610,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z771 48),(R Z6094 u52 52),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1791 u43 43),(R Z7244 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z6622 u52 52),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7479 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5203 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z6840 u28 28),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7695 u28 28) u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3382⟩,⟨⟨Z629,Z5462,Z629,Z629⟩,⟨(R u127 Z1592 127),(R Z6990 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u107 Z2438 107),Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z6306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z7328 u108 108),Z1833,Z1833⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z290,(R (R (R Z4793 u26 26) u76 76) u90 90),Z290,Z290⟩,⟨Z1082,Z6716,Z1082,Z1082⟩,⟨Z1973,Z7515,Z1973,Z1973⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5319 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z6879 u52 52) u108 108),Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R (R Z7757 u28 28) u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3430⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5653,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z7064 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2509 57),Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6422,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1868 u108 108),Z7400,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z316 7),(R Z4862 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,Z6753,Z1128,Z1128⟩,⟨(R u71 Z2010 71),(R Z7568 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5346 u26 26) u90 90) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6898,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z7817 u52 52),Z2262,Z2262⟩,Z3503⟩,⟨⟨Z696,Z5696,Z696,Z696⟩,⟨Z1730,Z7107,Z1730,Z1730⟩,(R (R Z2582 u52 52) u54 54),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4299 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z6517 u108 108),Z969,Z969⟩,⟨Z1909,Z7437,Z1909,Z1909⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z4948 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z6796 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,Z7613,Z2069,Z2069⟩,Z3322⟩,⟨⟨Z553,(R (R Z5374 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1495 u125 125),Z6934,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2339,Z3591⟩,⟨⟨(R u7 Z723 7),Z5998,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,Z7189,Z1754,Z1754⟩,Z2630,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,Z6126,Z779,Z779⟩,⟨(R u107 Z1805 107),(R Z7283 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2706⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z6650,Z1058,Z1058⟩,⟨Z1954,(R Z7488 u52 52),Z1954,Z1954⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),(R Z5237 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),(R (R Z6846 u28 28) u52 52),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R Z7723 u108 108),Z2151,Z2151⟩,Z3388⟩,⟨⟨Z638,(R Z5519 u96 96),Z638,Z638⟩,⟨(R u127 Z1598 127),(R (R Z6999 u28 28) u52 52),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2443 127),Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z6358,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1847,Z7336,Z1847,Z1847⟩,Z2757⟩,⟨⟨Z294,(R Z4801 u76 76),Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),Z6731,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z7520 u52 52),Z1977,Z1977⟩,Z3115⟩,⟨⟨Z436,(R (R Z5325 u26 26) u90 90),Z436,Z436⟩,⟨Z1375,Z6886,Z1375,Z1375⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3445⟩,⟨⟨Z681,Z5661,Z681,Z681⟩,⟨(R u65 Z1698 65),Z7074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2535 121),Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z921 20),(R Z6442 u52 52),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1873,Z7406,Z1873,Z1873⟩,(R u56 Z2826 56)⟩,⟨⟨(R u71 Z320 71),(R Z4899 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z6767,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z7584 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z515 u43 43),(R (R Z5352 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z6905,Z1461,Z1461⟩,⟨Z2313,(R (R Z7844 u52 52) u108 108),Z2313,Z2313⟩,Z3517⟩,⟨⟨Z702,Z5826,Z702,Z702⟩,⟨Z1736,(R Z7124 u108 108),Z1736,Z1736⟩,Z2590,Z3763⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4422 u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z982 20),(R Z6534 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1920,(R Z7444 u28 28),Z1920,Z1920⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4979 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z6804 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7633 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3331⟩,⟨⟨Z561,(R (R Z5380 u26 26) u90 90),Z561,Z561⟩,⟨(R Z1499 u125 125),Z6941,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2346 u125 125),Z3611⟩,⟨⟨(R u71 Z739 71),(R Z6014 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R Z7200 u52 52),Z1758,Z1758⟩,Z2642,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z6190,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1819,Z7295,Z1819,Z1819⟩,(R Z2716 u84 84)⟩,⟨⟨Z268,(R Z4782 u76 76),Z268,Z268⟩,⟨Z1070,(R Z6682 u52 52),Z1070,Z1070⟩,⟨Z1959,(R Z7497 u108 108),Z1959,Z1959⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z6859 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z7741 u28 28),Z2171,Z2171⟩,Z3415⟩,⟨⟨Z649,Z5526,Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7038,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u48 Z2461 48),Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z6382,Z859,Z859⟩,⟨Z1854,Z7340,Z1854,Z1854⟩,(R Z2766 u125 125)⟩,⟨⟨Z298,(R Z4821 u76 76),Z298,Z298⟩,⟨Z1108,Z6735,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7534,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z462,(R (R Z5332 u26 26) u90 90),Z462,Z462⟩,⟨Z1384,Z6890,Z1384,Z1384⟩,⟨(R u48 Z2253 48),Z7798,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨Z685,Z5668,Z685,Z685⟩,⟨(R u65 Z1704 65),Z7082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2544 121),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4271 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,(R Z6493 u28 28),Z954,Z954⟩,⟨Z1894,Z7415,Z1894,Z1894⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z325 71),(R (R Z4938 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z6782,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7590 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z531,(R (R Z5358 u26 26) u90 90),Z531,Z531⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6922 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3524⟩,⟨⟨(R u7 Z707 7),Z5970,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z7135 u28 28) u52 52),Z1743,Z1743⟩,Z2602,Z3780⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4491,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R Z6549 u28 28),Z1023,Z1023⟩,⟨Z1924,(R Z7448 u28 28),Z1924,Z1924⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5193 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6814 u108 108),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2089 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨Z606,(R (R Z5403 u26 26) u90 90),Z606,Z606⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6961 u28 28),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u126 Z2384 126),Z3616⟩,⟨⟨(R u71 Z746 71),Z6029,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R Z7211 u108 108),Z1762,Z1762⟩,Z2649,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30558 ok30558)
