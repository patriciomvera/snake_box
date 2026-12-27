import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644104312) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 112163071557696) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1026932872340865100) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 765688905285664780) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 12885426200) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1116987273641377836) (lf 12819226791) (lf 12819226791)) (node (lf 135254360342678) (lf 138001460928574) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326217) (lf 1044949469739221012) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 7517061144) (lf 14161240211) (lf 14161240211)) (node (lf 35738356260913) (lf 1026932871938015286) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214430625952) (lf 1130500273828397082) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440961) (lf 122056528871456) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 8412670146501176623132) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 126450951569466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 1130514569895690302) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375485) (lf 13556596806) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335431) (lf 9328869434) (lf 1335431) (lf 1335431)) (node (lf 126455515504774) (lf 13422641224) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750412361) (lf 1008922871877861460) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161204) (lf 7674566187574735667212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385041) (lf 94565113888792) (lf 385041) (lf 385041)) (node (lf 105564995960976) (lf 8412634126500250615852) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869853) (lf 1130517864806744072) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 1044936278686892054) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 7084324429206577840156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1153027620231119008) (lf 1026943867054456886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 107598678076773038304280612) (lf 137999447277600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391821) (lf 12349390886) (lf 3391821) (lf 3391821))) (node (node (lf 14966579355) (lf 1008892085954936860) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077023300) (lf 1035933474525855808) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584194605) (lf 1130525566220091472) (lf 7584194605) (lf 7584194605)) (lf 85770966892568))) (node (node (node (lf 4630618117) (lf 117656804606038) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 14227947604) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 1117010363386036310) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 114358605185036) (lf 2105581) (lf 2105581))) (node (node (lf 1695903) (lf 1035933474257109016) (lf 1695903) (lf 1695903)) (node (lf 16644571321) (lf 1035922479409578028) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034767) (lf 1130525561656688652) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 720660607472500762) (lf 3277089) (lf 3277089))) (node (node (lf 50029859676187) (lf 85769020948508) (lf 50029859676187) (lf 50029859676187)) (node (lf 1017928978064244931) (lf 1035933474257109050) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7047274567) (lf 138001058676774) (lf 7047274567) (lf 7047274567)) (node (lf 3490139) (lf 8560145030894435418160) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454623) (lf 11543461932) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291179273090748661770) (lf 8412679177889687191624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876647) (lf 7231817306008113594376) (lf 876647) (lf 876647)) (lf 136348770959384))) (node (node (node (lf 1122313) (lf 10469212184) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 123152819372128) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 936836688792256532) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 1026937269984591896) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244535) (lf 963875879145439286) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 1130493676490096662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 114359544709146) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236565) (lf 7527172387765978988572) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 1008922871206674490) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243941) (lf 16845717546) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457393) (lf 111063425695806) (lf 3457393) (lf 3457393))) (node (node (lf 3422904355) (lf 868406) (lf 3422904355) (lf 3422904355)) (node (lf 100344827939109294114897932) (lf 9150620998433449492552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13651122103079349665842) (lf 7674728314962298044424) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 13691314252)))) (node (node (node (node (lf 548871) (lf 954857688062918700) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 123158187999296) (lf 15369347237) (lf 15369347237)) (node (lf 663631) (lf 1035940071998275660) (lf 663631) (lf 663631)) (node (lf 974951) (lf 9395404812) (lf 974951) (lf 974951))) (node (node (lf 42334217805837) (lf 14362001432) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1026915279751823404) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398212635) (lf 137997836255240) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 6272586621870053474326) (lf 3260685) (lf 3260685))) (node (node (lf 10182728842672787832836) (lf 105563585773596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441187618913386528) (lf 1117004865827602486) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778806307) (lf 137999044624410) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 765702101304426532) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 8265105201110486532124) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 7822320312737077985344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 1130531062570352702) (lf 7315742763) (lf 7315742763)) (node (lf 3473789) (lf 15570108486) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 136348770959418) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 117661435084876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 1035944469642133588) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477928) (lf 8560027917512914272268) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1187979) (lf 105557411676184) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 954857686116761644) (lf 1466531) (lf 1466531)) (node (lf 6241820749) (lf 137998104690700) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 8560172038198548529174) (lf 3293463) (lf 3293463))) (node (node (lf 86871553228934) (lf 7895981168451274506268) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 1117018059967332406) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 999887086058979360) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 127554489745446) (lf 3342673) (lf 3342673))) (node (node (lf 8191210140627843104918) (lf 9150611967044938924060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035209) (lf 918844281186779208) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 630578715964833800) (lf 15906676941) (lf 15906676941)) (lf 94567060045848))) (node (node (node (lf 13221568645) (lf 1035945568885194763) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 123159664394326) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 123152819290202) (lf 1728595) (lf 1728595)) (node (lf 974943) (lf 10066509844) (lf 974943) (lf 974943))) (node (node (lf 1140957193) (lf 954873077803057176) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 105557411708982) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087583) (lf 137999715434516) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 7010528444612839030810) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 900805692213379100) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 954873077803057210) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986798663) (lf 1130514568285077542) (lf 7986798663) (lf 7986798663)) (node (lf 3408225) (lf 122057602613296) (lf 3408225) (lf 3408225))) (node (node (lf 864779649745649808) (lf 11543593004) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263389532354) (lf 1026930672914874440) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584194665) (lf 87970057289736) (lf 7584194665) (lf 7584194665)) (lf 900805696709787676))) (node (node (node (lf 9740205138888510980100) (lf 900805692213133336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 401455) (lf 126459138850916) (lf 401455) (lf 401455)) (node (lf 121510330785989) (lf 1117018059967381604) (lf 121510330785989) (lf 121510330785989)) (node (lf 3350935) (lf 792723697592205332) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 117653784674328) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 1035933474257109046) (lf 4362592311) (lf 4362592311)) (node (lf 123710025212113) (lf 138001058545686) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 792721500045443104) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 1117010363385823290) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 138000521019440) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424627) (lf 936856480001867844) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 13422362682) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 954875277229064268) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 936823494653034504) (lf 2023603) (lf 2023603)) (lf 1138778)))) (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8412679184486756958292) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 15435874328) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 8412580083304722071596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12765570287955625001034) (lf 1130493675550572552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 87970996813846) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 116555749425206) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1130525562596212762) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 96768029491236) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 1008892084881145884) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 954868681233039424) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355929156955920744490) (lf 138002265882694) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3383707) (lf 127557308317776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 109960491778120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 13691076684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 117655261102166) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958525) (lf 8560054939110678544396) (lf 958525) (lf 958525))) (node (node (lf 1695889) (lf 109955995090968) (lf 1695889) (lf 1695889)) (node (lf 1507506) (lf 1008900880974168108) (lf 1507506) (lf 1507506)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 111060741341206) (lf 3195163) (lf 3195163))) (node (node (lf 963857191810515078) (lf 774704905331245084) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5570617411) (lf 136347495825462) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 1130500274499485732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490133) (lf 12349423658) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 1116978477548781596) (lf 53330676293661) (lf 53330676293661)) (node (lf 127556839309448) (lf 954873078205808712) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584178279) (lf 693629111150739464) (lf 7584178279) (lf 7584178279)) (lf 112159246352408))) (node (node (node (lf 1105927) (lf 9329049690) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 14362214486) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 126450951569498) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 765696601867108372) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 109958276907032) (lf 2214731785) (lf 2214731785)) (node (lf 11584834533905444192282) (lf 6040272950) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269340878) (lf 138001460477972) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309863) (lf 12349292570) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 85769423634460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 1035937872303685690) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 1130531060959739942) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 13154844740) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453079184) (lf 12885426230) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112163810721930) (lf 8412724213885960978504) (lf 112163810721930) (lf 112163810721930)) (node (lf 7583965233) (lf 93467615510536) (lf 7583965233) (lf 7583965233)) (lf 1116978478823964700))) (node (node (node (lf 109960357789828) (lf 1026906483658555416) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 15435907174) (lf 4228243495) (lf 4228243495)) (node (lf 120960574963908) (lf 1117019159479058534) (lf 120960574963908) (lf 120960574963908)) (node (lf 3514795) (lf 127555697704980) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 123151745499160) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 954873077803057206) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 1130514567211335702) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 8560081971703559094304) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397517) (lf 7822338307344378200092) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 7516930106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1130525564072607792) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408249) (lf 111063828348996) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 737338) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 9150539935839179931724) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 111059801817096) (lf 1859795) (lf 1859795)) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 9329000502) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13422510152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 116555346821204) (lf 14966989007) (lf 14966989007)) (node (lf 16577781975) (lf 6272613637970259607564) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046280383705464964) (lf 94561892663320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 7822320301741961707564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810525) (lf 138001058430984) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 96767089967126) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 10469900316) (lf 47832447000599) (lf 47832447000599)) (node (lf 141300197695665) (lf 1117010363385823286) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 11006427172) (lf 3490121) (lf 3490121))) (node (node (lf 12819112095) (lf 1116978477548650524) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874309) (lf 8486511185782886891584) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 138004279394374) (lf 7315742797) (lf 7315742797)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 112159246647372) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 14227816532) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1026938370301657174) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711431637323710524) (lf 12349177868) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1302663) (lf 7516667928) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 1008900882047959084) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 127553416003606) (lf 3440925) (lf 3440925))) (node (node (lf 18143619751945) (lf 900805692213346332) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 963875879145439290) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 1130517866685792292) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490135) (lf 12349472816) (lf 3490135) (lf 3490135))) (node (node (lf 87046200935750735069642768) (lf 109962706092076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 954873079682203720) (lf 58829979623499) (lf 58829979623499)) (node (lf 925799) (lf 6124994647185017716744) (lf 925799) (lf 925799)) (lf 125353654517784))) (node (node (node (lf 581639) (lf 125351842578443) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 15435874394) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 136347495825498) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 765699900402040852) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 112157300195352) (lf 5436088337) (lf 5436088337)) (node (lf 4362575917) (lf 7114014774) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 2056212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260715) (lf 8560172040397571784730) (lf 3260715) (lf 3260715))) (node (node (lf 86871888846986) (lf 864776896402423836) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377182403) (lf 112156226453562) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108013067185963174) (lf 1130511270018580522) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506533) (lf 14899675230) (lf 3506533) (lf 3506533))) (node (node (lf 2885984291) (lf 14362001462) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 1026930673317609544) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 1044936277747367944) (lf 974931) (lf 974931)) (lf 1138746))) (node (node (node (lf 221195) (lf 1116978477548142616) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 16643981418) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 137999447662624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 114354578571284) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 123152819290136) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 1117002666804314166) (lf 105565935485086) (lf 105565935485086)) (node (lf 1013431976714698912) (lf 1130491477735243802) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 8560172043696106668064) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084556) (lf 918820093407363100) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834058006599) (lf 1117015860944044090) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 2056376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506553) (lf 8560226106682844512324) (lf 3506553) (lf 3506553))) (node (node (lf 1351717) (lf 868410) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 1035940071327088716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 8560226073697495678984) (lf 991349) (lf 991349)) (lf 917511))))) (node (node (node (node (node (lf 155653) (lf 16644137080) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 116561118134336) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1026932872743518284) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 855760899175251980) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 13422362648) (lf 1400971) (lf 1400971)) (node (lf 855780697969082534) (lf 864785690750566444) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 135254830145686) (lf 138002266234954) (lf 135254830145686) (lf 135254830145686)) (node (lf 3178765) (lf 14898937876) (lf 3178765) (lf 3178765))) (node (node (lf 945853788618670227) (lf 94568469331996) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356162593) (lf 1035940071326974006) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 138001058578458) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 127554087092256) (lf 3473729) (lf 3473729))) (node (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 126451354222650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 1130517868430622782) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391869) (lf 13959299142) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597575) (lf 126452897726522) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 13422690376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 1026937270387376212) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956299961) (lf 87970325725196) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 385055) (lf 94565516541976) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 918828889097732140) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321749) (lf 16845438984) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 104463671476246) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279848181766) (lf 7379472334386467536924) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1153027620231053472) (lf 123152819290166) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 107598678058756990325784612) (lf 1130514567882424352) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178833) (lf 11140644902) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035269) (lf 1035933474928508992) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 16846143582) (lf 7315693645) (lf 7315693645)) (lf 85771235328024))) (node (node (node (lf 4630683653) (lf 1008923973335646294) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 14227996756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 1026943867054456922) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 122055186694156) (lf 2105565) (lf 2105565))) (node (node (lf 1695919) (lf 105560230330392) (lf 1695919) (lf 1695919)) (node (lf 34638710399003) (lf 1035922479812231212) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 137998775795732) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 87971265249306) (lf 3178789) (lf 3178789))) (node (node (lf 32437539397651) (lf 85769423601692) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130507971215212582) (lf 7047274535) (lf 7047274535)) (node (lf 3211615) (lf 107763951239216) (lf 3211615) (lf 3211615))) (node (node (lf 106113677893777) (lf 123156845821996) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385855918090) (lf 963880278936961096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876623) (lf 7674539163777948139528) (lf 876623) (lf 876623)) (lf 10470088732))) (node (node (node (lf 40133852274697) (lf 774704900767711256) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 1035953266137808996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3285391) (lf 10737680404) (lf 3285391) (lf 3285391))) (node (node (lf 14026940557) (lf 116555346771992) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244527) (lf 105559156588598) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348640) (lf 1130494776001740822) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260721) (lf 8560226083593100328986) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236557) (lf 7822320292945868685340) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 116555346772026) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 1130525563669954602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 114361960628286) (lf 3482023) (lf 3482023))) (node (node (lf 6644129827) (lf 917558) (lf 6644129827) (lf 6644129827)) (node (lf 114912724082885) (lf 109958679838792) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 107761266884616) (lf 2056439) (lf 2056439)) (lf 14228185172)))) (node (node (node (node (lf 286731) (lf 963864887317676076) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 125357211287616) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 112157703094348) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 5682272791614206427148) (lf 974935) (lf 974935))) (node (node (lf 80999653353768227677749252) (lf 737304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 94565114003500) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909905947) (lf 1130485978969063432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 693636810684973078) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 109961632350236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 1008922871206674486) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 93469494558756) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 963856089278496796) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 7896107289032050409536) (lf 1646665) (lf 1646665)) (node (lf 7181459531) (lf 138001863196740) (lf 7181459531) (lf 7181459531)) (node (lf 3506557) (lf 8560226109981379395658) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 963875882433953856) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 13690945612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 1035944470044786772) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058410315186360) (lf 7010528436916257636364) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187975) (lf 109955995058200) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 954857686519414828) (lf 1466515) (lf 1466515)) (node (lf 6241820701) (lf 1130485979237498892) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 936831191234428950) (lf 3490073) (lf 3490073))) (node (node (lf 963857191810515078) (lf 774704903854850076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 126450951569462) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1130525562998865952) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 7010555475006696325162) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 1035913683316555804) (lf 1318945) (lf 1318945)) (node (lf 127557309112516) (lf 8412634141893413404744) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676909) (lf 5682227753418909384712) (lf 15906676909) (lf 15906676909)) (lf 9328574488))) (node (node (node (lf 11074117765) (lf 117657073172566) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 125358687682646) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 125351439925338) (lf 5839167571) (lf 5839167571)) (node (lf 974911) (lf 1044917583901540372) (lf 974911) (lf 974911))) (node (node (lf 2214731789) (lf 963880277192015896) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 109955995090998) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 137999849668628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 7010555466210603302938) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 918820090991296540) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 963880277192015930) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631)) (node (lf 3440993) (lf 127555160834096) (lf 3440993) (lf 3440993))) (node (node (lf 1008894837821505680) (lf 11543642156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 109958277054536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194609) (lf 8560009900915381501960) (lf 7584194609) (lf 7584194609)) (lf 918820095219302428))) (node (node (node (lf 79174032212100) (lf 918820090991050776) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 15301689444) (lf 3154468903) (lf 3154468903)) (node (lf 120960574963908) (lf 1117018059967430756) (lf 120960574963908) (lf 120960574963908)) (node (lf 3416479) (lf 792726996127137812) (lf 3416479) (lf 3416479))) (node (node (lf 11879587985) (lf 1008923970718318616) (lf 11879587985) (lf 11879587985)) (node (lf 34638576148527) (lf 105560230330422) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 1130507970141470742) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424567) (lf 7674638256163890004000) (lf 3424567) (lf 3424567))) (node (node (lf 33537319477269) (lf 900805694495195164) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377182341) (lf 123151745499194) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 1130514568956166192) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 13153910852) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 13690830906) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 8265096220299510841420) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 9127378952) (lf 2056419) (lf 2056419)) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960491499574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 112163608428616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 647239) (lf 963886876006727764) (lf 647239) (lf 647239)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 868376) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 8486367059599694495788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12765570287955625000986) (lf 1130494775062216712) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 8560009908611962896406) (lf 3260687) (lf 3260687))) (node (node (lf 30238247673875) (lf 125354795368476) (lf 30238247673875) (lf 30238247673875)) (node (lf 141300197744817) (lf 1117009263874179126) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 8560081973902582349860) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 1035913683048022044) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1008911876090445888) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 138002668585030) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 8560289163674697580624) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 963882479503720524) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 13691125836) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901350691461298454544) (lf 1117010363385856086) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 893021) (lf 7010555458514021908492) (lf 893021) (lf 893021))) (node (node (lf 1302667) (lf 123151745237016) (lf 1302667) (lf 1302667)) (node (lf 1458340) (lf 94565114265644) (lf 1458340) (lf 1458340)) (node (lf 15101304989) (lf 1130494775330652172) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 114359276273686) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 9150359765465805717532) (lf 18143619768341) (lf 18143619768341)) (node (lf 5570650179) (lf 900825483422728250) (lf 5570650179) (lf 5570650179)) (node (lf 130307497435301) (lf 1130507971080994852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 11409080362) (lf 3539285) (lf 3539285))) (node (node (lf 35736342700049) (lf 11543167020) (lf 35736342700049) (lf 35736342700049)) (node (lf 127557309112456) (lf 8265096218100487585864) (lf 127557309112456) (lf 127557309112456)) (node (lf 925803) (lf 720650709317615624) (lf 925803) (lf 925803)) (lf 116557292929048))) (node (node (node (lf 73735) (lf 136348770959450) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 136353804124246) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 126451354222682) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 855768595756695572) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 109958679560216) (lf 3288473609) (lf 3288473609)) (node (lf 4362575931) (lf 123151745237046) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926440472734) (lf 16844898324) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162411) (lf 882790194058133530) (lf 3162411) (lf 3162411))) (node (node (lf 87421711769747) (lf 1116978477548388380) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 109958276907066) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255501365474) (lf 1130500274902138922) (lf 135255501365474) (lf 135255501365474)) (node (lf 3391845) (lf 1507398) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880453062800) (lf 13422362678) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113263322349706) (lf 1008916275210747976) (lf 113263322349706) (lf 113263322349706)) (node (lf 13577312604388730732592) (lf 96766150443016) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 11543863340))) (node (node (node (lf 109960827576454) (lf 1035913683047514136) (lf 109960827576454) (lf 109960827576454)) (node (lf 385063) (lf 15435956326) (lf 385063) (lf 385063)) (node (lf 14765695172) (lf 136347495825514) (lf 14765695172) (lf 14765695172)) (node (lf 3547567) (lf 12751192084) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 136347495645208) (lf 1543675923) (lf 1543675923)) (node (lf 105565935485086) (lf 109957203165238) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890896033) (lf 1130517865746268182) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391803) (lf 12349341728) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682637) (lf 918820091930968092) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 1026943867054456890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 16845832262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424633) (lf 8560199085085080240196) (lf 3424633) (lf 3424633))) (node (node (lf 12013887651) (lf 15033172026) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 963882477960216652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 8560199052099731406856) (lf 1859763) (lf 1859763)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 9060614198) (lf 1335429) (lf 1335429)) (node (lf 95668720124038) (lf 123158724870216) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 116555749474388) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980976582794) (lf 900814488306286616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 8412616112101741101100) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321755) (lf 1130507969201946632) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 8560081966206000955414) (lf 3195157) (lf 3195157))) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (node (lf 141300197695649) (lf 126450683035702) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162520133) (lf 138001058627616) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 114360215797796) (lf 3195211) (lf 3195211))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 1008911876761583680) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1130517869235929162) (lf 7315742765) (lf 7315742765)) (lf 9059893259))) (node (node (node (lf 4630585349) (lf 1117004867103031372) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 9150611998930776129622) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 104463000387596) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 136347495383064) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008927826794610844) (lf 137998105100300) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178785) (lf 6125039693076896153626) (lf 3178785) (lf 3178785))) (node (node (lf 1261025489527685140) (lf 918820090991263772) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235326147) (lf 105559156588602) (lf 15235326147) (lf 15235326147)) (node (lf 1062975421309026468) (lf 1130525563267301412) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359067) (lf 7453340386469849055280) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919820304) (lf 112161729380396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 9150539933640156676168) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584145487) (lf 82472499068936) (lf 7584145487) (lf 7584145487)) (lf 126452897726488))) (node (node (node (lf 1122439) (lf 7517061131) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 868442) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1026943867457142880) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 855771894291628052) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 112157702848536) (lf 5436219409) (lf 5436219409)) (node (lf 4362575901) (lf 136347495383094) (lf 4362575901) (lf 4362575901)) (node (lf 122609909481630) (lf 138003608223764) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309867) (lf 909811792090808346) (lf 3309867) (lf 3309867))) (node (node (lf 85772310036618) (lf 8486367050803601473564) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747322053) (lf 1035940071326974010) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255501365414) (lf 138000118366250) (lf 135255501365414) (lf 135255501365414)) (node (lf 3391851) (lf 15570763880) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 737334) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 1026930673720262728) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 104462731952136) (lf 811091) (lf 811091)) (lf 12886007872))) (node (node (node (lf 352267) (lf 11543085080) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 16643981424) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 137999716098084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 573460) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 125351439925272) (lf 12013723795) (lf 12013723795)) (node (lf 105565935485086) (lf 954875276826345526) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564941984) (lf 1130493676758532122) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 10737991712) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408716) (lf 9150503880653881835548) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630151028807) (lf 125351439925306) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 138003608961118) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539321) (lf 122058944790596) (lf 3539321) (lf 3539321))) (node (node (lf 1315075282931302404) (lf 917562) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707854109071898132620) (lf 1117004865827717196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 122054918258696) (lf 958565) (lf 958565)) (lf 1106032))))) (node (node (node (node (node (lf 286725) (lf 94561892663303) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 117660629778496) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 76970511728652) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 13690830872) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 94564040261676) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 138003608412254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 15570108436) (lf 3195149) (lf 3195149))) (node (node (lf 46730922074131) (lf 10469425180) (lf 46730922074131) (lf 46730922074131)) (node (lf 1441187619047702576) (lf 112157300195382) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 8560289137286418513952) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 954848890426392604) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 7517061178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080077512) (lf 16845881406) (lf 136355080077512) (lf 136355080077512)) (node (lf 3416479) (lf 1044949469739221062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 7114014727) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 1026937270790029396) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775456441) (lf 7010501415318493364236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647199) (lf 1116987273641295896) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 918828889500385324) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 1130525561388253192) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 882787995034877974) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279781031942) (lf 7527046286976412385308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027619828400288) (lf 125351439925302) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 107598678076773038304034852) (lf 1130517866417356832) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211601) (lf 114360350015526) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 1026906484061798428) (lf 14966579351) (lf 14966579351)) (node (lf 114912455598217) (lf 105560633327680) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 15570215016) (lf 7315693613) (lf 7315693613)) (lf 1105944))) (node (node (node (lf 9463472261) (lf 1008923970718318603) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 136353669906516) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 1035951066443415642) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941725) (lf 127552744914956) (lf 1941725) (lf 1941725))) (node (node (lf 7600842271574581133446) (lf 105560632983576) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 33539064422427) (lf 94565517049900) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338135) (lf 137999044263956) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 6272640667264605274138) (lf 3195173) (lf 3195173))) (node (node (lf 50029725442067) (lf 1116978477548355612) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412161093) (lf 105560632983610) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1130511269750145062) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 11811733552) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454621) (lf 125355869110316) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 9150548940839411433544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876591) (lf 84671522357256) (lf 876591) (lf 876591)) (lf 10470121500))) (node (node (node (lf 9739988966106397196292) (lf 85765531074584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 15033253984) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 9150621013826612281444) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3293443) (lf 1044923081459761172) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 116555749425176) (lf 10805715081) (lf 10805715081)) (node (lf 4362592315) (lf 1008911876090232886) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738600452128) (lf 1130496975025029142) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309873) (lf 127553684439066) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521691) (lf 900805693421453340) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377247941) (lf 116555749425210) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 1130507971886301232) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 122058542137406) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 16643981366) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 1117002666804592712) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651)) (lf 14362402902)))) (node (node (node (node (lf 286739) (lf 94564040146951) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 12885770304) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 1117004865827848268) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 82472767504396) (lf 974903) (lf 974903))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 94565516656684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383))) (node (node (lf 10182981044251920580612) (lf 112160655638556) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691389089) (lf 1026937269984591926) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1130517866014703642) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 8560054952304818077732) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 963856089681149980) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 8412616123096857378880) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181459499) (lf 16845930564) (lf 7181459499) (lf 7181459499)) (node (lf 3539325) (lf 127556905664586) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 918844284475113544) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553310987325458780586000) (lf 116555749605460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200477880) (lf 7453250294686092181516) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1302673) (lf 136347495350296) (lf 1302673) (lf 1302673)) (node (lf 12416606373) (lf 963864885371519020) (lf 12416606373) (lf 12416606373)) (node (lf 6241755165) (lf 1130488178260787212) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 10066903062) (lf 3522841) (lf 3522841))) (node (node (lf 117657878806662) (lf 8486276978811053899804) (lf 117657878806662) (lf 117657878806662)) (node (lf 6644342851) (lf 126451354222646) (lf 6644342851) (lf 6644342851)) (node (lf 130307766132933) (lf 1130494776941264932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 96768432144426) (lf 3391829) (lf 3391829))) (node (node (lf 35736342732825) (lf 1035913683719208988) (lf 35736342732825) (lf 35736342732825)) (node (lf 114362699776136) (lf 918844282663174216) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906480301) (lf 5903588682303826657288) (lf 15906480301) (lf 15906480301)) (lf 9328607256))) (node (node (node (lf 13221601413) (lf 117656804786262) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 126458199326806) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 125351842578522) (lf 6107603027) (lf 6107603027)) (node (lf 778303) (lf 720660604922314772) (lf 778303) (lf 778303))) (node (node (lf 3288473613) (lf 1008916274136809496) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051498) (lf 116553870164022) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162959) (lf 138000118136852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 792718201510559770) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 85767947239452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 109957203165242) (lf 55531042021381) (lf 55531042021381)) (node (lf 6912794663) (lf 16845684774) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 104465953243198) (lf 3490145) (lf 3490145))) (node (node (lf 1008911880453079196) (lf 136350985551916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927853687049044106) (lf 109958679707720) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161873) (lf 90169080578056) (lf 7584161873) (lf 7584161873)) (lf 1026906486276390940))) (node (node (node (lf 900799099506311300) (lf 954848888546885656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 15301738596) (lf 4228243499) (lf 4228243499)) (node (lf 14765695186) (lf 126451354255462) (lf 14765695186) (lf 14765695186)) (node (lf 3449251) (lf 11811553300) (lf 3449251) (lf 3449251))) (node (node (lf 14027071633) (lf 1026938369496236056) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 1116998268757737526) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490641) (lf 1130511268676403222) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506487) (lf 96767761055776) (lf 3506487) (lf 3506487))) (node (node (lf 33537050976269) (lf 900805694897848348) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167502018) (lf 126450683035706) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642341) (lf 1130517867491098672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 1044942872669372484) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 14227767354) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 954875278302806092) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 1044909887320539144) (lf 2056403) (lf 2056403)) (lf 15301927012)))) (node (node (node (node (lf 1106053) (lf 112159514787894) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 116561655005256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778319) (lf 9150548947436481200212) (lf 778319) (lf 778319)) (node (lf 16712130791) (lf 693631313126834188) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 917528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 864785693569187884) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955624935450) (lf 1130496974085505032) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 738672806958759958) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 126454307012636) (lf 30238650343447) (lf 30238650343447)) (node (lf 141300197744801) (lf 1035945568885194806) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 855774093852000292) (lf 3293511) (lf 3293511))) (node (node (lf 10805829787) (lf 85769021243420) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 105560230543424) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194667) (lf 2056262) (lf 7584194667) (lf 7584194667)) (node (lf 3441023) (lf 127558247841886) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 112159514902604) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 136353133035596) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 1008923971389489238) (lf 123709085573321) (lf 123709085573321)) (node (lf 892989) (lf 96766418878476) (lf 892989) (lf 892989))) (node (node (lf 1433739) (lf 125351036928024) (lf 1433739) (lf 1433739)) (node (lf 1507492) (lf 8412724198492798189612) (lf 1507492) (lf 1507492)) (node (lf 14832804045) (lf 1130496974353940492) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 8560226081394077073430) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 85765799723036) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644392003) (lf 918839882200645690) (lf 6644392003) (lf 6644392003)) (node (lf 1062977070778040516) (lf 137999715713060) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359063) (lf 127554758180906) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293657) (lf 11543199788) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 8412670170690432434248) (lf 1663051) (lf 1663051)) (node (lf 7584178255) (lf 9126969352) (lf 7584178255) (lf 7584178255)) (lf 117656804573208))) (node (node (node (lf 188423) (lf 123154631311456) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 15033172058) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7517061210) (lf 14430150867) (lf 14430150867)) (node (lf 17248821441) (lf 84667093172244) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957257) (lf 1117002666804314136) (lf 5435957257) (lf 5435957257)) (node (lf 4094124077) (lf 125351036928054) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340830) (lf 138002265882644) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195179) (lf 7674728324857902694426) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 7379562406379015110684) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 109958679560250) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 138001058709546) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424613) (lf 13557497930) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 13690830902) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 855785093397463048) (lf 958547) (lf 958547)) (lf 1105974))) (node (node (node (lf 109960827576452) (lf 85769020735512) (lf 109960827576452) (lf 109960827576452)) (node (lf 516143) (lf 136354877866086) (lf 516143) (lf 516143)) (node (lf 1761367) (lf 137998105485324) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 936856480001851412) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 1035951066443415576) (lf 1812111379) (lf 1812111379)) (node (lf 12886466734) (lf 1026930672914726966) (lf 12886466734) (lf 12886466734)) (node (lf 141302345375905) (lf 16845553686) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506491) (lf 104464342564896) (lf 3506491) (lf 3506491))) (node (node (lf 87971467575436) (lf 8265060165114212745244) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670172895966150788) (lf 123152416636986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 138002266783818) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 15301640250) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 9150548943038434689100) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 114358336749576) (lf 1728691) (lf 1728691)) (lf 1106026)))) (node (node (node (node (lf 1597573) (lf 109960491499578) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 125357748158536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122059751022794) (lf 1117009263874228308) (lf 122059751022794) (lf 122059751022794)) (node (lf 1693419988264583272) (lf 720652910891106316) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980775231620) (lf 918828887084204056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 900814490588217388) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869909) (lf 137997836664840) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 855785094336987158) (lf 3227925) (lf 3227925))) (node (node (lf 47832447049751) (lf 774704901438930972) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197630113) (lf 7114276918) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139018789) (lf 1130507970812559392) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 127554355527716) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1008911877164236864) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194661) (lf 16845979722) (lf 7584194661) (lf 7584194661)) (lf 117656804573195))) (node (node (node (lf 1409392645) (lf 963886877550231636) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322191048) (lf 9150621006130030886998) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056429) (lf 107761535320076) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 900825483422728216) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1026915280557473836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 6272613645666841002010) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 85767947206684) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1008911876090232890) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070777794724) (lf 1130496976098770982) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391835) (lf 104465416306736) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919787536) (lf 116559775957036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 963880277460566088) (lf 58829979607107) (lf 58829979607107)) (node (lf 925775) (lf 8559964864919107715080) (lf 925775) (lf 925775)) (lf 9329000472))) (node (node (node (lf 1237127) (lf 136348770959466) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 917594) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1026943867859796064) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 87965628104724) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 1117004865827602456) (lf 9731940489) (lf 9731940489)) (node (lf 4094009373) (lf 900825483422728246) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 936833390257684506) (lf 3178801) (lf 3178801))) (node (node (lf 86871821664394) (lf 864776897476165660) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840344261) (lf 112157300195386) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255434215590) (lf 1130514568553513002) (lf 135255434215590) (lf 135255434215590)) (node (lf 3441003) (lf 107764890763326) (lf 3441003) (lf 3441003))) (node (node (lf 3422871587) (lf 15033172022) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 9150611991234194735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 882780298453483528) (lf 811059) (lf 811059)) (lf 12886040640))) (node (node (node (lf 614411) (lf 442392) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 900814488306368556) (lf 11745452199) (lf 11745452199)) (node (lf 135254830145746) (lf 138000118751274) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260681) (lf 127550328717332) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 125351842578456) (lf 14161207443) (lf 14161207443)) (node (lf 12819218590) (lf 112156226453558) (lf 12819218590) (lf 12819218590)) (node (lf 9445746397716005126304) (lf 1130494776270176282) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 114359947362336) (lf 3375425) (lf 3375425))) (node (node (lf 120957017759884) (lf 954848888949997596) (lf 120957017759884) (lf 120957017759884)) (node (lf 56630687899719) (lf 125351842578490) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 1130511271360757822) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 16643981370) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 1008918473831350348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 127552476479496) (lf 958549) (lf 958549)) (lf 917515))))) (node (node (node (node (node (lf 548869) (lf 900814492802809900) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 12885639232) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 1035940071595622476) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 909804095509004300) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 14227767320) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 1008900880973905964) (lf 62126769446959) (lf 62126769446959)) (node (lf 52233044189211) (lf 1130480481410842632) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 10469457948) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047702560) (lf 112157702848566) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 7010528450110397169700) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 136347495825466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742795) (lf 1130525565012131902) (lf 7315742795) (lf 7315742795)) (node (lf 3441021) (lf 14898937926) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335435) (lf 9329000506) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 9150611997831264501844) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956185273) (lf 90169349013516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81605370723245044590002182) (lf 3892756504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 107762206408726) (lf 3277079) (lf 3277079))) (node (node (lf 118208171532435) (lf 7822194192156302082076) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 125351842578486) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 16845635616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 122056931524646) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 1026906484464451612) (lf 14966841503) (lf 14966841503)) (node (lf 128106595131529) (lf 7822338331533634011208) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 16846225512) (lf 7315497005) (lf 7315497005)) (lf 196619))) (node (node (node (lf 11074084997) (lf 1026938371845161046) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 14362034262) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229187940496) (lf 123152416637018) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754267504860) (lf 693636807732150292) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1187857) (lf 918844280247222296) (lf 1187857) (lf 1187857)) (node (lf 34638576115739) (lf 1116987273641803820) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087639) (lf 137999446966292) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 747682205236772890) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 864776894657544220) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 1116998268757737530) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024039) (lf 137999849930790) (lf 6913024039) (lf 6913024039)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454609) (lf 126455380754476) (lf 123708011454609) (lf 123708011454609)) (node (lf 113813212455107) (lf 1008916274136957000) (lf 113813212455107) (lf 113813212455107)) (node (lf 843855) (lf 8559982879317617229832) (lf 843855) (lf 843855)) (lf 864776894657298439))) (node (node (node (lf 79791760533807327459983364) (lf 864776894657298456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 15033303136) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509764628) (lf 125351842627684) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3318163) (lf 765702099425329172) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 1117009263874179096) (lf 11879456905) (lf 11879456905)) (node (lf 35738356211759) (lf 1026926274868150326) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401323032608) (lf 1130500273559961622) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359031) (lf 6494001599448057430048) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1117009263874179130) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 1130511270421233712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391859) (lf 127556100358206) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 12885426234) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1117002666804641864) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 8560172030501967134728) (lf 2023635) (lf 2023635)) (lf 1106010)))) (node (node (node (node (lf 548883) (lf 1026915282100977708) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 12885819456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 647243) (lf 8265105231896812109908) (lf 647243) (lf 647243)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 15301640216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 1116987273641410604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 1130491476527284232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 720658408449245206) (lf 3211535) (lf 3211535))) (node (node (lf 10182981046451145187332) (lf 116558702215196) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 141300197744825) (lf 116555346772022) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 16845586458) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 7010555471708161441828) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 9150548916650155622428) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 900825486107148352) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1130525565414785092) (lf 7181262891) (lf 7181262891)) (node (lf 3359103) (lf 122059750096976) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 109960491647048) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 125358016593996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 117654858448982) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140754200363192) (lf 93467883945996) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433745) (lf 105557411708952) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 9150548925446248644652) (lf 12349489316) (lf 12349489316)) (node (lf 15101305045) (lf 1130491476795719692) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 999881586957139990) (lf 3162395) (lf 3162395))) (node (node (lf 117658348609670) (lf 774704904928591900) (lf 117658348609670) (lf 117658348609670)) (node (lf 5033746499) (lf 1117019159478976566) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 1130496975964553252) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 8560081977201117233194) (lf 3424597) (lf 3424597))) (node (node (lf 53328528777241) (lf 85769424027676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044949476249731208) (lf 9150503904843137646664) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307430383788) (lf 76974940848136) (lf 130307430383788) (lf 130307430383788)) (lf 105562176487448))) (node (node (node (lf 13221798021) (lf 9329000538) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 14362165334) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933443) (lf 1117018059967332442) (lf 5704933443) (lf 5704933443)) (node (lf 210014640521278) (lf 747682203089190932) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957261) (lf 1026930672914726936) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051482) (lf 117653516009526) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025162911) (lf 138000520839188) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260711) (lf 101165405093914) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 85769020981276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1026930672914726970) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427854647335) (lf 1130525563401519142) (lf 65427854647335) (lf 65427854647335)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624773776) (lf 475190) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113263389532298) (lf 1117002666804461640) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584161841) (lf 91268592222216) (lf 7584161841) (lf 7584161841)) (lf 85771235967004))) (node (node (node (lf 900799099506311300) (lf 963856087935844376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 385067) (lf 136354743648356) (lf 385067) (lf 385067)) (node (lf 14295908548) (lf 1117019159479009382) (lf 14295908548) (lf 14295908548)) (node (lf 3482023) (lf 1507348) (lf 3482023) (lf 3482023))) (node (node (lf 14027202705) (lf 117654858416152) (lf 14027202705) (lf 14027202705)) (node (lf 4228341791) (lf 918844280247222326) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 137998776188950) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 8191147090228696973344) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280084) (lf 9150485866255372320796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7822338331541218279556) (lf 7114276922) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 16845766704) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375481) (lf 7674755369545411149892) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 14362001466) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 954875278705459276) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 7674755336560062316552) (lf 2056371) (lf 2056371)) (lf 15301959780)))) (node (node (node (node (lf 1138821) (lf 123154362794038) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 117661166649416) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 1008922871206723668) (lf 14027448523) (lf 14027448523)) (node (lf 16712130775) (lf 84671790792716) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 16643981336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 864785693971841068) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765561280206010400794) (lf 1130500272620437512) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 91269531746326) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 10469851164) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288670369) (lf 117655261069366) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 1130496975696117792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 104464611000356) (lf 3342663) (lf 3342663))) (node (node (lf 10805829783) (lf 85769423896604) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 105560633196608) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 138003608223814) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 112159515033676) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 117661971955796) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556937) (lf 1008923971792142422) (lf 123709085556937) (lf 123709085556937)) (node (lf 761917) (lf 8560081960708442816524) (lf 761917) (lf 761917))) (node (node (lf 1695883) (lf 7114014744) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 1008900881645305900) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1130500272888872972) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 122055857782806) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768329) (lf 864776894657511452) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 954868679756480570) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040484) (lf 1130514568150859812) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424599) (lf 855785096081817648) (lf 3424599) (lf 3424599))) (node (node (lf 87045020344130017658339344) (lf 105564659515436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50032947060803) (lf 954873079279550536) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584178223) (lf 1044909887320129544) (lf 7584178223) (lf 7584178223)) (lf 123154362794008))) (node (node (node (lf 319495) (lf 125351842578439) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 15301640282) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 136347495776346) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 10334978068) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 1008918473160097816) (lf 3288604689) (lf 3288604689)) (node (lf 4094124061) (lf 126450682773558) (lf 4094124061) (lf 4094124061)) (node (lf 123160269275294) (lf 138002668584980) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 107762474844186) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 7896071240443822080028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 1117002666804314170) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558852821158) (lf 1130507971483648042) (lf 127558852821158) (lf 127558852821158)) (node (lf 3457381) (lf 13960151120) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 14227767350) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 12349145096) (lf 974947) (lf 974947)) (lf 1138742))) (node (node (node (lf 106507) (lf 85769423388696) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 917610) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 137998776573974) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 13153894420) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 123152416636952) (lf 1812127763) (lf 1812127763)) (node (lf 12886466718) (lf 109958679560246) (lf 12886466718) (lf 12886466718)) (node (lf 1153045214564942032) (lf 1130525562327777302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 107762877497376) (lf 3522875) (lf 3522875))) (node (node (lf 120957017759898) (lf 918820093004709916) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412670172896167501956) (lf 123152819290170) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 138002669437008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473785) (lf 8191291225207982391364) (lf 3473785) (lf 3473785))) (node (node (lf 8338730055520019054755) (lf 15435874362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 1008918473160212556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126035161941164210) (lf 8191291192222633558024) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1138794)))) (node (node (node (node (lf 1204359) (lf 112159514787898) (lf 1204359) (lf 1204359)) (node (lf 126455045701766) (lf 126457259802696) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 7453205258689818394636) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 900814490990870572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869901) (lf 1130514566271811592) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 12349259798) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 774704901707366428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 869299194036617376) (lf 136347495645238) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678076773038304280644) (lf 1130511269347491872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260747) (lf 855785095410728998) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1026926275271098432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194637) (lf 1130525565817438282) (lf 7584194637) (lf 7584194637)) (lf 9060614155))) (node (node (node (lf 2483134469) (lf 116557293158484) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 126458065109076) (lf 59926672416811) (lf 59926672416811)) (node (lf 8265082710607389065360) (lf 1117010363385987158) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056413) (lf 9395814412) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 963875879145439256) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 1130517865075179532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7010483408616565243930) (lf 3244321) (lf 3244321))) (node (node (lf 32437673631771) (lf 1035913683047727132) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 1026926274868150330) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 8191210149419573297200) (lf 3440987) (lf 3440987))) (node (node (lf 106113677910173) (lf 117659287601196) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 8265105225299742343240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925743) (lf 5903651732698609958920) (lf 925743) (lf 925743)) (lf 9060614168))) (node (node (node (lf 1368199) (lf 136348502524016) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 16643981402) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 963886882651390098) (lf 9150612004428334268512) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3227907) (lf 909815090625380372) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 1008922871206674456) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 954868679756480566) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1130491477466808342) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 10335338522) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 864776897878818844) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 112157702848570) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 1130517867088445482) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 12751257662) (lf 3285391) (lf 3285391))) (node (node (lf 6644097059) (lf 15435874358) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 1035937872975020104) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987)) (lf 13422878792))) (node (node (node (lf 1155211) (lf 475160) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1008900880973873196) (lf 12819226795) (lf 12819226795)) (node (lf 122060220809366) (lf 138000521404464) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293449) (lf 13959299092) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1117018059967332376) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 1008918473160097846) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 1130496975293464602) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 8560226086891635212320) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 8265096193911231774748) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 1117018059967332410) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080093924) (lf 138001460543550) (lf 136355080093924) (lf 136355080093924)) (node (lf 3219847) (lf 8560289157077627813956) (lf 3219847) (lf 3219847))) (node (node (lf 1315106069256880132) (lf 109964048269376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 8560289124092278980616) (lf 2023543) (lf 2023543)) (lf 1138800))))))
set_option maxRecDepth 524288 in
private def p29365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42e63308691014d42de83e826920fe33fc6ad8d5f192a104c2e88c531706052485ac0a70d1a1a4432c86610cee1c44841d08300d142ce36887470e2942c602b80591a8d42be03d8269215e10242e88c6d18a62e0c113828f0dba196434686c9014e42a40a48cfca15f352c6c990a908261b44333871507060e1c19784751b36106c26d50ad83aa08da855cd2b207a35ea854c1db0429429e6b490a58a9a0cbc1c4504580fe4112851c32f08ee0e22850c54d0705427e0158236a13b09fc11b509ba0ca346284bc4131ad119762c7832f091a0f12004c0090cba425a84cc19905f9421653b822713f541c60328003023d1b9606d84090dc90a4614880a6a0df42142048ca0999301ac0238cc8a0a3022c146892b8d0a1dfc36f465da0be40fc140805f0c7e414417a82fd04360bfc05980c102fe069c0cf802f03aa07940bc83d320de197468c8d01196e34c46a98d711ad6058c24682411255197602a909920e2197411d823d196141c602a9070a13318fc0bc8cb51a5e33fc68b8d5d1ac6090c0b1848d125541be0d180b3207e41bc67240098502017c3b08008a12f18ec8438199064a0bd284ad08d014d422684480a6a1271db43524ba3974a17045d15091941a16cc507508f8b662252846c6a521171db434850898d263f8e7f1811ea10f0a0417e508584d241f465086e5814e1744148c6950522199c3725083800e0e0a840c58f14b541fe03c807b19fd41f606d80d3194141ee3be86a08013002483a507980aa00e4068813700ca41de0539033a06619da83ac28120e7017c10d4ab38ebe1ad232ec26f00f6103c2c78ab304561b5432e868f014e035c67c848d1a5541be015904f005e03040d381a307a6339c6708cdd19e233dc11d858f091a2aca406c2270b8227da335c9c90b82271a004c02b209e00bc00d863d050201fc837825904220b7c17a902d05fa0bfc04c8095018205fc0d381a303320f540af83d30012339c6728cdf19ee338466e8cf104d201ec06b8415091a08ec4069036801318f412c8055001241c42c7866b13c141c6137807b1ad634dc6918d9f0476035c20a90368cd7163c4e489f914b60b54153860d05761ba433586f3059e123469d823b1ae1002668b8d5319fe358c6ae80d704d201e407b8415091a0022837c1ed046d41b629f8388a0d70c2c17a506984ca015c81b906785fe0bd2832c17120a5418e3be86c8a0c31dfc358505f8c7a096c12f808304fe416a82ec25f20b7079c11b50598efa1c3238fc40500b20634053868d0d22196433087230e2210b425f83808cc71dfc3474009829e1ac435a865d0cc61a3c38f80a700120efa82bc19904f60c4417c5055814e40cc35d505381020562828c199061a0be2827c19f05ed4136353875f0d9d412e08f806520931a843be8676a08f1dfc34d503f810640fa822c3e7079d3f860428fe0a0870114035475b8f0a1d6a820c6d1014e199c34a503f84fe08ca81ec30d05e940e60409038a077076c109503981f2057281bc28d206b029c36e90338efa1a32818c0b901760bf2817c9cb0ace271a816c0ad205702bc17e502980be0a043b0c1e5043501c602d80708cdf19bc3b050278c7a17ac02380490a75409602483a4a047039403542f78102057217ac2f7017e0bd2810c35b0ddf12d423546738ce61bba0f8c1ef03e217da80fc5790c51407623287310c4219c63388778a017129c0d784e28dfb1bf4183416f828e05ba33ac76f0cea1e3c300864ea00b401437844e58c7213948058782a037176432750198dfa19d43c79014a02f115423650158c1a193a809c455202312dc236500f8dfa40363c886e6a0171e143a450098bf21882803c11905791da63b485e08d731ae4397c7750e5d1d0607f85f68d5719c435546f58e821d3c37a473b8f221cea802c7910edd19b633686eb05791cd63c88734a007184c800c11908f53ffe32886289ffb18747fdc4e1088f1dcc3ba874a887b10f405884469ff314d4322846a9fef183417482ba9feb17f422584629fe70064016836e9fe3020c0f38fef84fe08c27f6c05b01ce01aa7f5cdf5072637aa7f4c6510c5d3f9e05680b109ad3f9605880c103953f8e3af86a68eab18e43aa87750f0d07a60f481eb0bed3f8620d83d29fbf12c41fd44d38336134a7eec6530c5d3f6e26184e49fb303940cb81ca9faf03947eac05b00d5074e25883fe839b074c05681cc9fa716b43234fd189de10642224fcf8b0a160430a862d0c7617da7e6c0eb062e0a827e5c70d09071df4391447f8906179c23f4fc989ea13cc32344ed89da13a432344eb993e123465244d5833607240e5865509d6191a1e5c085066e0f2a268c4d5018213427e3c19b09de0f8e20c84d6874b016c07483a500d90f2e1f1841707953f1631c83050f061e1437f4fc3841a08140184fc18b5a17b47dfc4b90c8d124624886390e763ef63c887809f7717e430f85211f731dc43a9c7850ea53ede2f68fb58b5a3ece25886469f63126c2494faf820205da7d6c435087603127d5c76f1f531e443c74fa78bf2181431041578202055a7d2c5f10bce154a7d1c5f91f43181c3104a9785b60b7454b4f9f92be0b644984f9d88ae116401845b78b6e3e6e2cd8a768b6f08244e545b58b6a16dc0534f998b420a242e94f97854e0b8416982cc8743108c1d0461d8bf218721d0c37d0741) (q (ReplayFast.packedGroup 6 0x5fc0298cd101e6048423b8d7ea2e3359415c8ce6a23f09ec88f516fa1261aca8b6caeb168545ae34a82290db71d1c36d4d319a62354c82dc08320b5456e0f3915aa2d3030c22247178df61c5a8b3c07f049608ca861d0c3014d45963bf868f014d458e01b805301a20584033869b8d36042288dc0d10192345488d8cb2a2c303d40798cfd2072338a8afcd53059235928aec08304f9456e04182490469450e09a9142a2b343ec0db5157859205328aac0f7023d454e1648228a2a3126c22884bf0925453e02f8772a29b01ec114501da03a029a37ec5f90df9452e16982e50609452631e825f04ba451e13b82368de71e14379514580a603440c181b7023e424c35f46d98ebe1b628a1c13919bd450607582a0a27f1b6c89ec7470d150a6607082510531433e03f80e104a2433a89dd0571a0144e6374870084fb07b413e8236a26f1b6c00986658e8e199280dd039203544d613c821a8c3f187c899c6390ee21e143c15033814e40cc033512f8032011488ac17d02b5415682a81baa03b1d7c3494d2799ea349c09b8ca2a0370684681c64d19ed33662fc844d093a4072338c6710e611dce13c87608e7b111c27146fd8c02187a378c7930c431e1439e415993f218840d58159141a0b9416989e10c63445c37887910df90566310863102b234141868d0282b318c431081ab14b61fdc0ca8159038a2994261849b09c6130c3a4874d0f0a1d3c39e879720363ec2318c63113f11ba63ba87728dcf341481c8cea8c4327e4310863185da2782310c7f70c7e44bc3108cf92072067c827815919be331c00c817d0fea224c8788135191d188666c912f226627e44f082f5054e183415e86e70dd21e443c2876f0de60b3c3188621222944ce67490391a0544c639c874f0f2d3366449813319b11cb63c2872ca25f3474682903919d633440998892a24f08dc6ab4aeb85fe2bac893512d8ba22e12895caeb168544a63268d1095d70bb41728aeaa24f0ba456c5125838a0c8a891c60b098a193a890d0e31b014476040911ca23f067c17e511d846a08cc01580bf05ed446e0ca9064a073067481c5119806e334288bc2a705da0b3a88ac2bf14f11a6e34d877f0cf1444667f858f1a1513ae2758c8c899305242648d10a1ff098c1328d3ca1fb10446a3421184220a148754ca9a1fa43fc6548161195943fe0b48163198943f66638cf902ce32ba87bc05d034604a287acd23030633c27f1c17f1a2e06040c18cff20723392108c2110bd6178c2ae866a8b8f3f8c02b86930d9e029c2e382188cb30a1432c4663814e198c36a46d38efa1b4a32cc0090bd6178c32c855d21ea0114023905f207e19ac86dd0ff21b632d287ac65900b640b403550698902136a3d3c41308121004330d0e32105196687e90eb21ee196433084131939198687590f721fa196406b8661192a01ec8864661810609fc1198237047200ac827906900f2323232cc0d70cb2020c13f8233046e417c010802b005e413c330910f00f21e9c09b8cdc8cc31004204840f082a0f4c6cd8d9f01c6069c062465981ae015c88886610802102420784131ab643d432c8677222633c409b85c31125444e8718cef006a04dc032511180f61e9c09b8ce48cc3035c02b8269014e1a3434886590cc219dc366910d19ca04dc0328893000a170410a510d80ae09a405386910cc21b3434686590dba443287ed0eb00ae09a400485eb0bc643f481e90df0aba3484209854d0fe629c488785b31a2e203481a510f810609fc119823920d1443685485b905ea442e17f8292a2130f3c87183d5006a0232883c1db0a9a0862882cce5199a3254881c135023d440606980cd190d43fe121823d1a5d43f602d90fd03320c3407281c900d642f400c82f6a1fb016c02b826921fa01ac05680af01ba03a417c905f195e349417f903f00ee1b9411e8d16a1fb18fc00c8045008e413c82f8caf02f2344c6638cf902ce090c48150f780ba068c81e82f5205a0bf417f80b5018609fc87b80d7019a437c8218caea1ef40e483f805d0c7e43dc67f8d17025200640358ccd02ee32540b0813910c143ee35f90f98eda19ea87bd03921ee33e481c805d02520064016806b07a633146468d0b0272163c44950f7a072017431f8129003200b403583d302ee43d432c86770d7643f487b90fb19a943de87c90f6a1fb348c87dc58f13f2296c0a38916a1f304e465150f7a1b2323c0b081b6a1eb015c134868d0d92029c2e390a8a1b3015c86c50f38b1e3522878c0dd00d543be09b81b6a1db104c6a350eb80123532092c055014e423409250e988ea11dc26d8d4ea1cf036c0534d998f221bc22a1c5430a9a3662872c0c105f9438e04283cf19760f9c6c950e18a8231b286fc0d701a6323a5d0cba10b722e8a86ec5b9051d436e11d8cb0a1b300dc03250d79a9215346c8492b9256023a86ac77f0d0940d681a828ea1a733f4868c54d1a113ef62f086391f7a1d923c7c64f0c723ef43c750cf80960252866c07b00ae076c854822b0d96432e3bf86d4a117422c36650c9838a0c92863c18102c64316053808d21871a343be8682a18316cc5c049ad98a62e0c0a389aca17f017403690bd8c7e01140bd50bb806a199c03482150cee004432c870d0705411620b9044a107103c2098d908cd31c5c05386690d2d199e36486d10cb2199c33b87152105) (ReplayFast.packedGroup 6 0xae4693504b80f209c405f80b300a60b240a38d63046e08cc8b381d50472330410980c9006a022c89e86d09a4f0b944e746cf857209c4088817f00a601840cd8d270d9e45526b3c1db059208e411446cf8d4e1d7c367904a998b34440cd8cf8959f0ba456746e385d245fa33dcae305da2cea2ddc3171a810bae0198d150336353c05f909905c719346a1403385c60bac01985bb20d635022ddc2eb05c643ac019c1a7026e0344029904d00661afc360876d0ebe19ec35286cd0d261b8c032813702fe014c00181210b7635c423b8d688b77001400080d100a616ea019d04d034e04dc068817f00a606f40db815f198a1a84353877d0ebe19dc36e86930d9e01940198001000a00d401d85bb1ae2137c6b345bb82fe099414980a70b7608526b3c0ad016632dc6b390fd1ad933160bf80d1026e06dc0de81a70446014c88d8d11098a04840798cc4a237069c0bf80f702c204842628cdaa09b41ac6bc46bd80a64132175cd850d7a05fc09b82eb01a209c43544b2d8b662cb235ec2eb04460b8c09b8cfd01ee446c8a242eb8356044411181a90d7a33f46a182eb2237058466546e1a1f21b82175d11b1966088c67e82e3026e03440bf80bf0166014c0db83850d820bac164875f1a7a1b8c119916704720a3469f511b844633f403c82e3026e03440bf80bf0166014c0b181b7070a1b04164875f1a7a1a241198239006a022a1c2c0f700f21acc0a642e385fe0b8c17a86bd070943fe05f80b303aa076c89350fd87de025a35ec2b91b091ace35986b10eda1dfc35286bd024241c60dc901b88ea1374268438585fe0b8c17a82e91a850b8e09b80d1044605fc02982e3070a33f403c91550d421a9c3be875f0cee1a4c87680a7203634b4826c03900c9406e06880ad0166014c0328033006a32cc86780951a7e093487f4657806a195a663c13701a20994354465782c6022a171c2e3070b04dc068817f04e61aa2171c63f0356088c0bc815f026e03440bf80c10166014c67e807901ee455435086a70d4a1df43af876d0cee1a4c359814d029e0b8c6a483cf208a0fa46a38d4b1a8a0e5401d806685c701e40bf848d1a9e069c6a18aeb05c60eec0534223818202fc059819f03420654826901b04460e1488d8d431a9e34548c191811a7a447411b8239005600bc0ad83d302be352403e8657060645fc69f917d22ce1d7c65986890115195e09b914522c2332a1c2d01b032a068481c915d070a211420a8656908b18fc2f1863b0bda01ec03b807d1a2e32d46ae8d5b208a11dc24284fd1abe137c4224657a2ba06540cf817f00a6195c6ab8d1701a209d4053901b032a457468b813701a20e14111817f0166014c348876d0d4a047c078815b02be331a32bd01b032a40e483890fd070a088c80d819f02fe030405f80b90166014c32b815b005600b407883d3023e1a9c3af86930e26029c136821d1b0214fc8518d7ea1fb032487e518784da098c6b2465782be0e140bf80530cae43f4663918584de029a663c223203606540bf80530d1a1a443be876d0d761a9408f812301e6331c26281b8a1fb04f40ac819501a203546928caf208a163c6914657832a18fc043817c870b4574111901b032a06840cf817f00a6361c6958d6301a204dc03d826d070a029c348876d0d4a047c0798cda870b0684173c4131b2d088e80d904d032a06840cf817f018202fc05c80b300a60b9c6a78d871a56457406881371ac601ec13687611a7600e40ec907900ca19dc3be870d0cae43f46cf83d31b2e00bc19383370446004c6c7853f02360e441c250fd8816365a697c58f1b3d0b9e80d904d032a067c0bf80c1017e02cc0298d2f2236350c68a813721fa460c8c08d3d223a08dc11c802b005e056c1e9815f1a9201f4173877f0d0a022c65991671a7e0c0c133903685cf1a3c35e80a705ce06da8c0d04d21fa067c6a1911b027a05640bf805300f609b405386910eda1c448c090f2a30700dc6655181a09a43f480d80c10166014c1e98d47064e0cdc23b838107223512697c4151a5e4602836c0c1017e02e40598d8107a635fc017832708ee41b41115181a2ba406c0ca819f02fe030405f80b90166014c10d802b005e056c1e9815f1a4636046ae80d1026e01ec13680a70d1a1df435d82e9036d34be8ae901b027a05640ca819f02fe01f42c78d571a2e09d43b090791a5d1d8605f80b90ec145ee1c88382a2e714fc10e514389be10ca856c0bf016640ec10990ad19c9413680d819500c241348a180d121be34628a1d173032a40e40bf917b04e21aa4838d143026e331a825c0bf016640ec10990ad1a2d1aa602986a90e8e1b44109800d000a412a826d173032a06840bf80bf0166014c8bd8271209a460469581370d521d1c368903b042642b46b146a980a619fc3549070a09b45ec1389173032a05fc05f805301a203246579167198e345c09a80f32076413408f51818c9a45ea845d08b042d45ee8b9819f032a06840bf80b300a6446468e8d8701a204dc03286770cf61df43b686a10d7e047c09180f1098a45ea8bfc2e515a145f636086a702fe02cc0298137023e048c07884bf22f7056c0af81b8a2e745cc80d5179815a02fc150501ba072067c80d8ceaa2ef459c6555175882233ba8b9c195033e014c15c91191a3a034409b80650cee1df4350819f032a347409b81a11b0e))) (q (q (ReplayFast.packedGroup 6 0x88c83f817f00a6029c346877d0dba19346b187611a7608ec146416580a6088c01985bd0012457432b816520fe05fc84890d10b1e421405386910eda1c4437cd085018202cc029864d0b821be40cd8d2307a63484193833707060e4468f46f9818202cc0298d9f07a6365c19383370df142168bf8415210943761ab853aa123056484890d19a2e42b60cd90a18c9a358a848c2c913f14216209819b1b2d05968ae907f02fe446c68e8d051902355c6c3819702ca33ac05380f70d1e1dfc35886d50e3641b42c7848d078a0ccc0a783c30022054419a82db095a192411582cb047f08fc7de506d82fe059405386910eda1c4483645bd8066457406080b30c7618f40d580090646421484885bd0606355c84c802f03ca0f4c12c8d810b1e27222dec033001218ec0d58323210a42448ae86570b79426601980bf0172086a2dec2230066457483f817f00a616f481b509185124242842c63b035600cc004832322ba088c84c9085172e2d145d2822719fe355c326814b028e0bb46b181a519ca04dc8a25085a2ba0c0c8428d56a13300cc8ae80090cae18ec0d58323044605fc029863f0c7a428418190991a0a021c0b1817904b624c2850d07f0522170c5d2509981820c0c84c8409081e104c8905099844600cc8ae907f02fe014c81a504d9b0e0694675504b8d1a029a820d0451b012e8618182c91505195e8c382671aad16d683f8cff03b61a520b2c4111afd00ce01981a302ca0bae13982751a850b9e01c81fa82cb16d401981a305d6088c0b28d4f1b0e344432b8d6305920b9c32b8d6303b6088c688807902fe03040598053014e1a3c348877f0eda1b54388822f0b1e367c1e98d97064e0cdc2a686f9a2f6363a32bc2231a2201e40bf80c1017e02cc0298237005e07541e98d9f081e1a542a68d9682cb16d401981a30cae059437c82e31742068c32690fe974310540bf805300f2029c346877d0dba068c34a864d017e02cc6ab8d65046608e486e46f98066068c111864d1a09059631d80330346065c32b8323082a088c0bf807b02ca33f46828cf91a02076c1818ba08caf10542da822302fe030405980530cae056467e86f920fe444405383d30d22434c6848327066e1db4683871122f51be6111817f017e02cc029823722ce0754656807721a21a5232bc033032e068c32b864d1a39195e20a85b502fe014c03c80a702ca1a343be86830066068c3268079017e02cc6ab823322ce08e432b8cb88d9319346ab4165882a16d40bf805300f2029c348876d0d9a1c44347877f0e361b54358868d0efa1a0c0198197034603040598165079e0f4c1ea83270d920cdc20f90450df2412c8208cbb02c64422825c0791a8a32cc01d8163011941060298c778a9a42a237cc0531a2a348468f86cf8a9a45ea364c0b3018200cc0d18197082a05fc0298079014e1a3c3bf86b10daa1c6c0b283d3064e1a443b687110d9234546928d21072a4282364c033032e02cc06081a3082a05fc0298079014e1a3c3bf86b10daa1c6c0b283cf07aa1a343be87230c9a360c6bf84df072a10b20b2c079082a05fc178864d1a8643fc6408d81091a163c5b7822b07860f1416282cb0c920592178c2f11a391a2e2c78b6e8b6b00cc0cb81a305d6088c05f80d101a6032406a8cf91a3a34ac68c8caf1a4a459c8228d1705e3348c164858f091a2dba019c2eb0066088c0bf80bf00a633746718cf700f20bc48ba868b19ca09cc2da869501a603248bb8ce68d2b410410a468b8066338c13582eb19ee45d4178822319ba01e463b817f017e014c3458cf1091a163c5b786490c9a0b141658ceb2132337c06880a70d1e1dfc35886d50e3608ac1e183c502cb169c0078333066a3ef40b2814e8d170bc41118cdd00f20304059805307a633bc19383370a9a33b401d839107061c3c3bf865b002603d4661467f8bd6178c2ae8b8085d700cc0d28ce3034e33ac0cd8cdf05d62bac37182f10446337403c827101a205fc06080530d161b443a386950cfe029c1dd84090826444c678468b84e20ba410942eb8066069467182f1034e33ac138805305d608542dac54d19dd0bc605f80b303aa076c11b8ce485d7014c01981a5034e33ac1118cdd19c6066c66f80d105d601e4138817f0c761b4436487470efa1a5436e82f122e20c8c14985b522550bc60d280330336337c068822319ba01e467181a719d609c40bf80530da21d1c34a80a70d9a1db436b868b05e233940ed82c90b8608ba178c223034a337403c819b19be034405f80b30466459c11c865719550bae03c827102fe030405f80b3215a1b4436687470eda1a5437c80a705e20b246728237005e0f4c2078cf0806700cc175904d21fa44f48be86cf05720444326904aa2ff104c690504b85be088c0d48d7b1ae20c5c33d904b159145f601982eb209a43f415c913d00a6034c326917d0d9f1b3c89e517d80f209c48be8d630592273a8bec17f018202fc0598237046600bc11c83d3206e103c6cf5161847208ca89ec223198b193466250fda1fa3612893c58f1aad2e86139805301a6029c34686910efa1db436e86cd052608542d8853f174143f605f8033223643f4175909905ea088c67c807902fe346c1858d1901a6346420a910f221a345a88dc19b034e3472826d04d05fe0bd46c247678f0a1d9c2f050fd9b0e4264695504d85d6) (ReplayFast.packedGroup 6 0x14c20890b91b45410606980c9196d368e02987110d9a0e0c1c890a91a89050e0c6807900a60cac6ad8d59019200d420883910286029a68fc391047d1dce17e8d808e3f415c6b542f1847a2e8214cc38108ea04aa111c0230189059603c80d5072a1c7a0a5c0a70072050e34890f900d100ce1118143019203540198cad1a1a411488440338286035406480c105e206640cd816521c60a64019814b1b0e367c164868a829700cc14c814301920354060816521c60bc40cc877316de19340a5477380660bc40cc9066806700cc178819b0332457467442998286032406a80c102ca438c178819b033235fc3b082f1033612346d1416585e2066c0cc819702860354064803322ba0594674877305922dbc2c782990ec11dce2f685e3090a361c6758d83197211dc822814b185d0596178819b0332050c06a80c901a6344c14c8761091a05946b842998c9a06fe66090451b410596019915d0286032406a82f103360cac0cc8d130592065c3b980f70142088c83f80bf065e1234660858f02ca34ec86781bf0531344e6c38d831972123482047738d6632ac8228cf28657358c65a8d5f091a41146ae42f18286034c0688d1905e241ac68d42f1828603440648caf01aa34948228d230066457468b858f1a3a0bc4164832b16de347c1db83ef16b90bc60a180d1019232bc06a8d25208a348c019915d1a2e163c0698d190142088c83f80b91a3a0bc41648d2b034a337c07b81650ee6344a0b2c0530072076489b822e8287088c0a181651a1141c616481508cc31984690506785923612697d06b1aa933b63268d2e99d342846ab4165828605940cc819b07091d863268d9e8e271284164858f091a123c1de822d045e0f04642864b05ba444a359ccf7091a33c232ec64d1b2d059632e8165034a069c0a182230066457483f817f00a63484677871301ee04dc359471399de356c6bf80f722ad05960b2908502860304330c1630812198232fc76d0cbd1be613a871282cb19740d381a502be050c0b282230066457483f817f1a4233bc6ad8d7f02c609b465d90cf20f234d232ec65d02ca088c0d4906b028635ca32ec14303460e166cb821b8c9a35fa0a1c2230066457483f817f00a6104c0a18cff22aa46120a5c58f1b01050e0a5814304360cd65b785b316e1086e0a581430cba086c0bf8053066a0e140d3911b0df233aa1c2c14b0cba104c111803322ba41fc0bf80530ec2029c137838501ee33923b0c33502961d8219ac14b0cba104c0a29173034e0e14674414b8cba086c019915d0bc617b40d58199033619246ab917719d6121423b8d810b1e123461741438286197410d8413044600cc8ae907f02fe014c0a58335014e419c2f185ed090a45d219ac65d04360594111803322ba41fc0bf868f0efe1ac40a780f7066a33aa0a5c1430cba086c20982230066457483f817f00a6052c67680a7070a419e0d3871384de355a1c2c03322ba05fc06080b300a609bc68b8ce51ac611dc24683851aba1a9c1e9875f064e0cdc389838107223562676c21b02fe1a34348877d0eda1aec3528761097a069c88d904d026e41c41c247618d1a1df435d865d02ca088c0bf81a920d6346c3b0813720ce06da3b0c65d082600cc06080bf017202cc67b848d19e20f4c3b0833719d9197610d8413044600cc8ae907f02fe014c08881a3209a355c13780a70d1e1dfc38d91770cba36028bbc2230066457483f841302fe014c10d8d5704de029c06080bf017202cc836c3d30ec20cdc6be41438436088c019915d20fe014c2f185ed028e050c8bb81ab032e06640cd864919d612146ab847704de30bc2c7906ca2ef45cc0d39173034600cc8ae85e30bda1214674917584de33946b184770b8a30ba674d17303460594019906b0826088c8ae907f02fe014c05386910eda1a9468d8ce9070a11dc6bd5173843634740b08cd09a0741fc8b9815101ee340a8b9c2c92141455620980330446030405f80b9016644241e98761066e341a8a2c3d5079d42b61ca813500cd424609a8120870b014c09b81208437088c019915d20fe104c0bf805304ea029c348876d0d4a1a343be86bb2122442410d90ad1a2e45141c290a0a28b00cc8ae81611999086e8489109044600cc8ae907f082605fc0298275014e1a3c3bf86d50592086c11482392289086e01980bf0172075410d514582ca02b489ec0bf0539448629f8220a227078c0f085a71f794426019915d044643f68888158a1a3163c1e250b5858e42661618fbc870b088c019915d19fe05fc02981a519ca04dc8aa838505c206da848c0c101660f4c01790988ec31a443b68711064e00bc029839122e60e0a37cc1370709192688d8d87033234aa2ded06b1af50cd68358ce882cb00cc0b28335001235921dec26d0592003c0088151077a08ba19ac22302ca3404019915d1aa60b240bf8053066a34643268d71034a339c09b838502c2333a19ac19b066719346b8423f80a642d20b2c5bd044600cc8ae907f02fe014c004865702ca446c68e8d051902355c6c38197210a33ac05380f70d1e41b43bf858f091a1ac436a871b02a2053c1e183c505960b14256864900220cd4199823f045505960b2803322ba002432b85bd044641fc0bf80530c76421405387610d2233e468b83230eda0b245a187110b1e1be23b0c19b006600248ae865702ca)) (q (ReplayFast.packedGroup 6 0x16e421942e784ea062c0508439028a32c4050818b00f2353413a8053014e0b9c05d821381061a443b686cd0d1a1df436e82750066014c6b48d13047208d401581d504260ae40948cee9a2709d4146828f06061744361cd211f8e364a173c083046608dc11c81d503ce1a343be86c305ce34d2658c08304ea01e40c58053014e1a443b686cd0e2200cc4118d4921ae085410b81d500220ae411b838919e202ec8ab482380f20a046a6471f81061a343be86c3046608dc11c81d503ce0b9c6964281865e020c02980a70d221db438880330a9a0e2423a84db018608dc0ea8694828b020c03c8053014e09dc8ad8431046608dc11c81d5028a0a046c845cb81d61402140c68f0efe196c346877d0d0601e40298d35197600e4140414580f2014c053868f0efe196c346877d0d06172c01c823f1a9232cc1978144847f014c11f45cb8d1e1dfc32d868d0efa1a0c03c80531a6e32c41978035028b0514045443984ea01e40c58053014e1a443b687111aba34f46ad832b8066014c197854d071242e423a8d5f0832136a122c2b90d5106fe13382711a7d050e07b82b9024902860a180a11b2e0cac0df82191b0e09140c090aa848b10e4137841300f2014c0ed823f8a9a1a5210cc1bf00f2062c1648218837f032406a81be843309bc1228d970826021402980a70d1a1df434182191ae208fc1db8da1208a105c3678cc0876f17442e08b84843309146cb841304de014c053868d0efa1a443b687110d9a086402f868f0efe1b54391803304f2088c6d083b7221214fc10e81d50b8208ba1dbc26f010a0c9c00883d1045e0f542d9842e843309bc6cb84130066014c2f585e31a9e15740ed854d0432208c1c382b908ea04bc67b432b828602846cb8413010a01e46b1827d1a9e09cc2a6832b076e361c0c585ca8657050c6b180a101a60cac13b8d708b97091411f8d96848b365c1c883951b1e0f2c6d040a1828601e46cf824501a2034c0648d2b1ae2330482b8d870862358c2c782c90b96028236bc5411701172e13c8fcd1af502860698d71019233042188d630142353c0ed822f0dae1db436685cb0e2716e45c245cb8142014c85445bd9a9e17ac2f18d970a971574264c54d170110c613b9166848b050c6cf840f048a361c1db8d630b1e10c421ccd4f0b7a0022218c143076e358c03c813d086235c488684c913f110c6019827b210a0be21dbc033056f09fc17e42458286103c03c8053031609d4053868f0efe1ac436a871b048a45746b1858f05921c4c117800d029909160a1840f00f2062c0298275014e1a3c3bf86d51a9e09146b1858f0592076c11742458286353c20780790316014c13a80a70912123c64283b71ae209142e582b71b2d0c062c58fbc856f103c03c818b04ea029c348876d0d9a1c442f585e3065e15342ae86950712085c86081dd03be184c84c4245810609d405386910eda1b34346877d0dba32141499035060208e411a81d503ce1a541098d3b0a96151c15b82451f790ede041868f0efe196c346877d0d06050c03c805304ee459c1198237198208e40ea80350503455404583b7028b0514009414380661c7c21c864d0286034406480d51a260a046d180088287050c38f84390c9a09bc0428415031a01e402980a70d1a1a443be876d0d061c8c3889079001235946bf84311b06419c68946cf847a1b3a83cc41500f206340a1871f087219341378053014e1a443b687110d1a1df4391803304f244da833c23d082e1b3e8a2915488731c7c21c864d0d9e034c06480d51a2609ec8b946cf8e3e050c21c864d010a030c1e98337064e098420a818d00f2014c05386910eda1c44367827b22ee419c2a690ea8d9f014c6bf8d430d9e35f221cc71f0066193421c80d101a6032406a8d1322e6368e11190571a4910e60a1864d04de1c7c20a818d00f2014c053868d0d221df43b6872322ea45dc388826f010a00cc261843120f20f2c20b83cf07a6008c19380c51b4610e42e085b918c145de6bf8d47221a35a28bac41500f206340a1864d04de014c05386910eda1c44346877d0e461c7c0199137844641e401984311ae735fc17c830b1ae526b60198d43135a0be2111c085044541e601982fd1b05347e19b80e107fd088e20b80ef04460f4a218c053072a021426384c3070210b419383d507a1050e019864d028645748438d568287193438f8085082a063403c81430862030c130827f04ee0f4c6bf8d431aca0cdc2a680d31a3e35f2218c1430e3e00cc195843105d609a413982f91a7e26b61858d408863021411b802f07a20f541e98417046608e42f185eb0aba10540c6807900a6029c346877d0d061c8c8aa91370126130c0b289ad0862352c2a68d9282cb16cc2dc90c1028e26aa0a1c64d1aae41e469e82731ab61c7c04280c3079e0f4c1ea8327066e05940a15173a08241146b6432b810a00cc06380d30192035419582370042031420b8d6d22ce32fa8aac035011d44de65f8cb319760e5488dc54d047d1c7e2468415031a01e48aa911b1aba19346c0828104f61c7c89b515788ea04ba88dd155091a446a38fc0d101a61c7c6915155891a00cc3268772a26f35248868d6aa23709fc3268d80a227435c34a50b98806014c19790b8a213014c85cc395070542161858d7aa0f300cc17e414b80a609f411b8d4f03ce09c40a58d3aa0cf) (ReplayFast.packedGroup 6 0x3f1c68e421d82820284019814509ae137426d847502ca01e40298405072a08748ae80091aae359413785d108661c9c394876d0df61c4434b8387014e05241db421d872a10140a080a10066051426b84dd09b611d403c805304d208740a480a703c60f2210ec5e30bd615744118b5a82830284019814509ae136c0b2807900a6050469a82790b7e084c84185cb04de26b4053821d0ee526b60c082fd1a390876197827900be11d401980530c7e18ec348876d0e220e2429f821d004e363407785008b97457417e8d568b7f050413c80330142051426b8d3502ca1dcc0298145014200cc26d847509ae13740a08395080a107c03c863f0c760cbc1c0870d0e221df43b687230d2210cc21683b90b7e029c0a488270b9636322a4c53f135905060a28165014201e40198053082615246aa87130e221db434880a7030205041098d231a3a351613d8da284273f1c82b8d82828305142098079006615246aa805301421c4c388876d0d22029c0a0814903021c343be8683027a18fc1da8d4518ea021c01a808d0772084c4a78fc702f11c4e3898327065e36746b9c08507a53556130826f04e60bac69e8d4b010603bc697d03101891c4e209803309b611d402983890a9a35322a4c165028a104c050803309ae137426d847500f2014c1ca8713079215242a68d2f1a8609bc82b80a7030234522a4c053028a028401984db08ea135c26e8165072a1c4c1e484130bc617ac2ae80790a922d6a697d0d70a9a02141e98d3d005e451a5adc413218226b61c38fcb08650f26209868d0d221df43b687230e2210b41c0838707aa0c9c1e490d68e270e540b281450826178c2f5855d014200cc26b84dd09b611d403c8053065e0e0438687110efa1db43918691086608b42a4c149014e098413989ac845b16e4173414582ca02842f585e3028a35fc5a8822d1ad2002421cc5d10aba0f6653985c114ed08b601980c302ca35cc0a2c165014210642f585e3028a360c11680091a9615742a68a710b6629ca116c033018605940508419028a360c17c830b1aed05160b280a10836100425e807900a60e540a2826f045a10e40048d8119023594244858f0ba22e140a482c5014e1a34348877d0eda1c8c388842f21720f642a4878e8873028420c822d028a09bc1ca841b080201e409e80530bd6178c2ae84390b1e078c05381490e2510e601980531ad6435c85741e38d221db4388868d0efa1c8c1ca8053065e42e41c0854d08ea34fc26885d103c508b60b280a1083608b46c0906b1ae908b621c814504de02c406180790b1e08b4389c713170108b629f90b90e1e0a743bf82390daa08b221cc0a10836030c0b280330ee6100403c80a1028a09bc0298149014e1a443b687110d1a1df43918395065e10e20a2c165028a2d6c8ae80091aad2d6e0508419028a0e5420d8401018602dc09e85eb0bc61574195823304721b0c0a482e7104715341db8d3e8d8709a403c8053104635ac2e8903484d309a41398d3e8657014c0308d531a7a153485b414582ca05148ae8d2f1aad05160b280a108361064200807900a617ac2f1855d0d8624ac39281450862355c69e905704e60cac7f18668828b059465c814520ae060465747258c7e18f404383db07f62d742e08b5a8d8705940508401018601e40198149028e1b0c2a581450862355c17c830b1aa90516050841b080232d40a28cb28d87028420d84011aba35240a2c2730289152e01a832f07b6023434386850eda1dfc388872504f90596050816501a203542a586c29b1f0ae456cc58f15b12d4620c8d928a9702840b280d1019203546bd807f01a6344c63a82c9018e00cc03085eb0bc6152c6c68d450aba41141e78d4b07d2153463d83ad16a1363602f82790189152e050841b0a9535ee65f8fc7195d35162f585e30aba34dc7e38d231a2a163c2644d379b36163c1094d139a323f1c6b64c758cc23f1c68b8431195d198665f84311abd152e0b280d50192034c05084191b3635b465f84311abe1246164858f13f1078635886d50e360782109c5eb0bc6152c6a54165814200cc10982c90922106c26b8d131a6e059469a84090b8631d20b2c0a1083604f431f85eb0bc6157420490e31b26021c7e3866102f205944a84d378826344a69ac08507a60cdc01183cf0c7a09e411180c501c2074a689c491010a028420d83d3066e00cc19384db08ea084c13680790316014c05386910eda1c446ca8053070231ee1c88d8c8923420c2484c7585be18ec6c98d691f8e34841918b8386062d0a248c21304da062c03c8053014e1a3c3bf86b10daa1c6c2484143831601e40a1449183c236721e0c6d50d6201e4007801106620534117822909420b742c48490877b02c4061829c83c7137421941e1859209b40c58079091e12241de858f078208bc413822d07aa169c00681d903c6078411c864b029a057c16e80891f7a31d463d804b013924ae86b82e7a1822e0a13ec053072a0e0480d842c8427062c050807905ce021420d83cf07a60f540178337042609f411b823504ee08e42098d691b16102401d90e31256344a13ec4131ab5084e019841b09b611d404283d3066e0c9c011802f05be014c6b0827d046e0bac13b80a70d221db43888d350426351a69ac05307020e241c8854d1a890b9e84182e7196345746b04439a1720e0423a84d109ba)))) (q (q (q (ReplayFast.packedGroup 6 0x339a098c007014217ac2f1855d03c6062c10c85d10262359210ccc550b82314a0f1c0c300660bf40038269043201e402980a70bc617ac2ae839505c6086c6a78d4308360b240f1892a85c7001c13482e3043701e488d4219800e030c05b813d083e0e5410d8233046e08e4017807900a6029c346877d0e4608641c286c308390e161ca83d107aa0cae2e8842e8437178c2f5855d0655086669f8d3103ae08fa098c033001f030c17e4007814200cc003805f04f2003c2008131082a103c10980ef018a170c42742139b42366c69a84d6826310042028403080e135c69a8d90801f001c13c8033001e04c40c589ad20ae084c0c64131800e09e401982fd0262003c003827900be0284019813f043219343b942199b0603bc111842d018904fe5a883848263001c13c803305fa003c003827922ba028403c803300a604fc37c80a70d1e1dfc38d81310c9a086426b8d3519621c746ce413f801e001c8ae807900a604fc37c80a70436360c20c8d8684371a3c3bf871b001e001c8ae80a100f232c410c841908361c746cd413f801e001c13c915d014201e401980530df2029c347877f0e361934098cd571b06088c38e8d80801f001c13c805f014201e40198131001e062c4d6905701d60634062807f010a20846bf8cb91b0204fc2a5400f8e4e04c4003800f04361dcc6bf442d885a36023b9d15d014200cc6cb84d71a6a35841648b6f0e53163c6c8421b8436003e098800722ba028403c803300a60e5439486f9014e1a3c3bf871b001e355c6c3871d09ae34d46c0400f8d221db4388868f0efe1c6c358800722ba028403c803300a6086426d8475070232c400790708433028403c8d6304321c746cf47298262001c13c915d00be028403c80530df2029c347877f0e3619346ab871d1b020214836413182621c9e003803304f20bf238ec32f21a104c60988d7f000e457409880a11ab616fe16483348263001c05080790066014c1ca8727031606240c68ceb0836360419785bf0e3a1db438881308e4f001c8ae86f9014201e402980a70e4e1a3c3bf871b0e52361c20d8d81065e16fa394c00722ba1be403c8053014e1a443b687110d1e1dfc358827900be028465882c902a2003c89091088e4f0e5400380a100f200cc02980a70d221db4388864d026212f42f185ed090a33ac23b8c2f0b820e1a098c27900be44d4110802b0a7e04c423a8386831b062c0c68d8685f300cc13d82f90616415c68d46fba116029a003c0070d2f00cc2e5c27b05f910b60419127109d0f266a183c38bd6178c1e14007800e350c05085eb0bc60f0c6bf4007800e0efe2098d94800f0efc00383c9031601e402982eb014e1a443b687110e2636521e4c0a10bd6178c20c8b511a960f0e2ae827c877f0f5c1bfc0a10bd6178c2ae865d04fb153462885b318a5031e3268da0800f361420480c7000e0bac01984db08ea01e40c58053014e1a443b68711029636520b2c085079d052e02983950295001e0c580c7014201e4029841b05d6029c346868f0d221df43bf876d0e461c6c38880071a8e3524197842d04f9001e03c818b00a6029c347877f0e361b54346877d0d06106c06180b7014205941ca8d9106fe0f0c1df858f000e0f220b2c0790316014c053868f0efe1c6c36a868d0efa19dc20d80a10b9636441bf8165077d172e03c818b2235101e2038d968873014c053868d0efa19dc03480050d29031e06384391afd16fe86883bf1aae0f6c2188cb88873031c32e43d78c9a353a1e4cd5b086208cc65d8239011d0dfe13880b1016e01e41ea83d707b6362c65d8431009a356c6b3809882cb014c1e440c7814201e402985eb0bc610141ca80c705d615740b28d871a8606342a680a718a21a3434885b30efa1db43918711086613140a54165818e0bac1ca8405014201e409e803300a6062c053868f0d221dfc3b686b10e22052c23a816501d60dfc04283d3004600b406282770256340a1bfc6910eda1c44347877f0e361014050807906fe442486b854d077e10b686883db078b34f42188cb286ff0cbc3b0416580a610141ca86910eda1c440a5868f0efe1c6c358868d0efa1c8c33b818b0bc617ac2ae8165010a0f3c1e983d5064e10bc2dc910882cb107c31d863f09fa0e5420280a100f2059488490d70a9a0f146a78d150b62450a0b2c0a100f2014c003800f065e0dfc033814f1a4606bc622414b87020e1c193832f1ae6435a063c395080a028403c80530bd6178c0638d871a860634175855d0a9a029c628868d0d2216cc3be876d0e461c4421984c5070d050665c84311aad031e1ca8405083e01e4019805303160bac20e80a7028211d406380790316014c053868f0efe1ac406180b7014204f4681814b046e11dc0ea823f19c50506348876d0e221a3c3bf86b10d1a1df43918677031602c405b8395080a028403c803300a60e041c38327000e003c1e88067029e0f540af842d09ba06bc2a681cb1a29031e05e812e814300cc05081650282031c06880d3019203541db8d131af609ec82b807f1a4a106469741418282365210ec5eb0bc610e46b44145814e4234090414182ca05040a280091b09051610e8141028a028403c80530bd6178c2ae84130e2609a4388876d0d22029c0c081490b963f1c2df8d148b97178c2f5855d1a9616fe2a682e68793001c03443b79b06) (ReplayFast.packedGroup 6 0xf4c68f8d8c84fb064c003803304fa0efc04283d31a1200b40ae43bf84fa0bac0c9800702b200cc20e826904ee0efc2c78d9c877f40e46ae8ce5031e0cd6040803302ba03c481c800702b2014c03e840f0b1e34f46668ce5026a0ae408f86a70ebe1a4c05380d10192345c8328cb484fb0bac0c980070066014c13e84db08ea0cd404283d3005e00b419382f719fa434c20983890e2a1d1c3689147000e014c8548cfe866b064c019827d09b611d417585e30bda0cd481c8480866b420c003805319fa342c109854d065e456c1c48cfb0e2a075c3a386d1042909f60c98007006609f404283d3005a0bdc894427d8326001c0ac8033066209a413b8ced214109a631f82688427001c87e41938326084c06180bd22ba0efc111c00702b200cc68682232221084e0038193047e030c05b81590066084c684815d005608dc6ad858f1b22088c6c9423f818602dc00381590066106420d8d0d1b3605742c7802b046e357a109c193018600cc1098223018d084e003814b05d6030c05b81590066084c81c815d005603c411b806101a20324850858f1a46419465e42138802030c05b800702b233f4685911100fa10c411b8cad03aa032411f4193817a02dc0198335032609f420e4193800e0cd4109814b05d6064a109c0c3016e001c0ac841b0e52084a0c9c0d50802030c05b803300a6107481c815d005603c411b8d5b1a8e33bc669807b057204d484440618802001c0ac805300c201ec05386910eda1a942c78d4919e20f0c66a40618802030c05b805300c2064c69e8ce500fa0ae4053908d220910760038d08866b0cd41c280bd077f02dc019827c870b030c05b803302ba00ac11b80f12072001c0ac83bf08360e14203c18f19e20f5e2c78ce4870b09d40038159070a0dfc2a690f287870ae4881438581aa100406180b700a602846a4819319e20e1466a43bfa072030c05b803302ba00ac11b80f101aa1934003814b04ea014c6b18d4f19ee336c1c2c07b03b60ae409a85c686ff153469e4335800e056419a915d06fd0cd60038275072a0354200815919fa153419a837fa222106c8944335800e014c21890bb19590cc6003912885f311dc84842e384e234f2134c08120a6057400f826901890b2e003803301a2032406a8d25197e419468642c588ee424466b427d82ba00ac89a426981c203ac0be421d8702086682c8676831b001c0198d051aae02040c64213800e00cc684818d1ab5064e00380331a1635740c6d09f02b9052e0c7819319ee40e468840a180a601f433490b8800f028400380d30296063410c8d68831b052c00380d105f1052e0c680330142001c06980c901aa052c1098cb9208a42046c0421b9a8617ac2f1855d1afe15346284213814216fc0c6c00701a60354068818d1a26086a0c6c007019203540688c75028206348ae90a0831b001c06483c501a2035463a837e829717ac2f18d6d1b061984164864d16de36842c785c11b362db420d82130ab904fe1818b3a800f0efc0034131847a2a12004c6e30cf5001e0038131001202842f585e314b617042ae8a588263028410e81310b7e35fa098c21d0262063403c80530296001c09f915d0cae029c347877f0e361a343be8683014209a46c1871d1b02021482284170d9e32e2134c21d014216fa10eccb1027f04c40c6814b00f2014c17580a70d1a1a3c348877d0efe1db436e86b10daa1b3410e827d1afe0284098813f05d6063403c82c916de05440068229047a438c87980a100a609a4854427d9b0a3534098818d00f2014c17580a70d1a1df436e814b01420b1413e82698b8216e41348b6e858b08746ad427d8106029c346877d0dba1a540ea86e3046a08e4146421d8262063403c805305d6029c348876d0d9a087413e82c918ee350a13ec5e30bd615740508b6f0b822db210ec5e30bd615741758131031a052c050807900a608746a18d5701061534628869503aa16cc11a823920690876098818d00f2014c17580a70d221db4388821d1a7a09f438983d684fb030c38f421d8bc617ac2ae80a104f906360c58181076e063210cc009078634fa098c4090262001c10c8009043909a617282928433052c09882191afe457409880a11ab617441648b708433052c05085eb0bc61574162414b800e35ba098c007014217ac2f181310012157416282191a7e15342d98c508263001c0988395014200cc029814b22ba09a4165818d09b6135c2e882c508ea13742a442cb8296457437c80a1000e09a4098839500f2014c053868d0d1e1df43bf87230e360b2c6ab85d10e3a214421791451b010b2e0a5915d0df201e402980a70d1e1dfc358868d0efa1c8c33b80a1000e09a4098839500660b2c16482e285971744219864d09ba135c6b1414b800e04c4050807900a617ac2f182eb0aba052c053818b058a35920a5c5e30bd6157401986910eda1c440a5847509b6086c162c5d10431086e1998d648263001c050813122ba0024134821b031606346ab841b0ba236042c78c5484370284003813122ba002413486f9072a01e402980a70d1a1a3c348877d0efe1db433b87230d621c4410d82e305920b2c1628c810ba23154219842f0b1a16242e084a522120e1c30583311f790b8e050807900a60544001806884d3457c19a421b9aae354c2e88c550c9a17046b190b9083635720f1cd7108ee)) (q (ReplayFast.packedGroup 6 0x174007907f1a2e018403a80a70196410c65a4075881e34f402b86910eda1c4467484db1ab611d4197837f0711018668b8d5d081e34f402b800f00c2029c06c8d5f083233a2030c40f1a7a015c0038c9501ce1a443b687110d92358c6ad8419065e0dfc6af838307160e346ac804900e900ee0678cb500670114878400f801e09b41358d42801f0b8c6ab400b871601ca003c0330016421c0058033018e0214003815d005a003c1e940078016001c019803b056e33fa01dc03b000e33f40638d0900c2029404f80a30016056402985eb0bc61574869880d138e42a482f8667208a0e5468640c7801600cc063808102ba00ac84e80c7006640e401d800b000e0564092814b20ca417c10880f10b1e08f465e40f1810200cc0ae80f120a6057c81c8061013e33341118ce5006e04d434d418d8ebe1a7a0a5c061000e05647f1858f21e9031e0058033056e084a030c00b00c2052c0638033210d052e005803301a203540a58d45077d031e0308085006606340ae802d07a6030c063418d8076002c00380530bd6178c67e8d091a0209942ae84130a9a16d43f9910e80c3002c0199087001601840a5911f077d052e06980d10016001c89d8cf880c3002c019806104c20bf2030c061000e170c0ac40618016031c13f806100f601f46ae4061800e056401d800b00c2031c13f812500a6029c346877d0cee088c2c7910d1a91031e01982fd0015018601d80071a02342c67e840f000e342c03e800b221e084a01dc6970017001c01980530326002c6828d650dce020481c815d077e00ac01680f1007636041e983d11afe030c200841708360f540c682370df2361c03d8191042e029a01dc0070016056401d8d4322ba449a01dc07d000e002c3738d050066334409a905302be064c1df911921b219e43bf8685007606440c18d871a3a0edc8328cb907b6023201dc1930016359400386e71a0a0204019815d19a204d41df90d90cee1df4350868d04ca01f40788053014e0484200840d08ea136c6c3400b8326001c019805300c20214005805f22ba09bc01d809f014a06140a5841b09b6135c6b983cf085a11d4193833707aa40e46808d0919f231ec27783811a1a1c3424181e2807702140038033007634240ae802d07a6106c32e403b810a00cc029803b018e05741df802d01e20f4c1e88401082e106c1ea8333042e029c03d807719ca358c65a90651089085e029868d0d221df43b687230d4a078c67982c51b41078e1ca832a818f001c01980531a02337483f80d30826029c348876d0e22078c6b98327066e341c1c8838108ea11dc26d8d108077001c01980532072340483f80d30826029c348876d0e22078c6b9802d064e0cdc68383910531002e03080070066014c005809f014a052c20d84db1ae610b423a8327066e40e46838d0918f600ec10e80688017064c0df8007001635a46848d4701a640e4217400b8326018404280330016057401683d3070a105c20d80c6801706fc00380531a0233f4869841301a6078c6b983371a0e0e4421c8667001608520f1c41b066101860308d9103c60184003815922ba163c6ad41e380c2107481c858d03260184175841d077e40e42a482eb0326018420e8335081e447403e80810066057407883bf2072014c053868d0d221df43b686770d4a078c10b918319c6332c09a8064842f01f402980a70d221db4366868d0efa1b743418239000e056414790370b621b8c34a8217077200140eb82b9011e33841268caa83c7014c6738ccf078634fa030c193000e0564030915d042640e41df8407042609d484181e31b3a00cc81c85e30bda41a413a805300fa029c346877d0cee001c0ac90390832163c13441e384260204019815d01e240e4841800702b2014c0f1807d014e1a443b686a507ae163c0298ccd05f2358a0f1c0531aba33c466a8d9f00f604d423b8144824b35ac2c78d5280c3064c00382eb050240e4030814b085a0e1411f406183260bac140808100660574078802b0bc640e41df85ed00c241a417581930502020481c83bf0066057401580f100c2420c02982e7014e1a443b686a50596064c175828120720b9c040803302ba03c41df908304fa049488e823903c50b9e2f685e3090a17ac2ae807d19e2367c86b84771091078e2f185eb0aba014c81b90350a9a430417086fa824b35ac8b88ce703c601f4092427d8502020481c83bf0066057401580f100c2420c029827d214201ec0ed911280c3030c11b80608503178c2f5855d2106001c1098d0b19fa153414082ef05cd0a0603e80071a02034c14091288b1b063c67a4589936e152e17289b4885f33bc2178cd28a9335246788cd5085f0ae409a86a8885b001c01985e30bda41a40a543bf80660344069909b208109f6197840b00fa06fc040803302ba03c481c8053014e1a3434786910efa1dfc3b686770cb61a94366822304fa0b2e6718ccb21d2424213ec08100660574078903900a6076c009803719860ae481d4223a072333467282231a7909be8c386571aa509a61658053199a33946af80372159088e09a90d88327001c0ac803300a6064c68286e70102057488c802d19a204d4111807b04de163c6c083d31afe100420b841b0596360c6c38395032240ca111c193031a09dc6ab4193806618fc31e819304fa457413c82690446084c20f8085079e) (ReplayFast.packedGroup 6 0x8f40668a8b04520eec331427584ea0b2410d863f0c7a0c0c5d08b4321b60ee40238b35074a0ff213ac007191e0bc464342238592015c03c8007192e346465b805b01d2032c0b1891f129e253412083b90776431c01e8cc8843b062c03c8d53196a345c0b180cd0606078e0dd895d12b21b041dd901c83ab1a4c053413f8c76002c191813f029618fc31e825b02f2075416481e30436123469582f11981086e59d8a85060608f465741e39a3232dc6b88163091a25320eacd53196a345c6b18163060612344ac413f800e325464b8c8f09d60b2409f41938806439a0bfc0451fad052e022805b21e1052631e825b196e33042468a8521b605060238fd681e3100c05380db01b23462063c63b0c7e13f46a98d171ac6357c181848d09be2e4a030c50109ad002e00580b3017e05fc0308d051a1633f403e805704e243f48ad8431046608dc2078cfb195a08e400d803f018e027c0658cc4818f001c64683dd07b6341c1d28d0c8147360c6c0863f0c7a32e41fd817907b6058c4bb4075808e3fb2030c079001605fc858908305d601846c08d431afe43fc197854d00ea33ac07b80a30b1e355c0a0915b1a6600fc009865b0efe1a3c38780a72146032c32440a38bc6350c6bf854d0bd6157431f821b170212340a38d871356066c0bb40759a8635fc2a685e30bd6157431f8111032e413468e848d0436163c6ab81410862058c0bc899280c3178c00585eb0aba052c0a4800b05d6178c2f5855d210642c403c817f015a02fc05c80b30c7e028c030819b00ea08948ad8431046608dc0bc823903aa031c0788d4719c634541e28d2d065e03dc0b1803f0196004c10e808a81e30ae46778cdf195615340658694818f001c0c980c71a8e324c2a080f11aa1031e0c980c701e2150a0c9cad71636051c49f40c7800e32746438c8f0a9a058c49f40758bc617ac2ae80c700ea03c40f18d471a7a3544164858f0dad018600580ad017e02e40598061049a33a405282368293178c00585eb0aba05240a5cd4921ae052c67882b9165a2caa0a5c1a50ec1052600582eb0bc617ac2ae9083216201e40bf80a30292066c0a58087086201d40f183c51a963454164858f01b2064c5b741e38572078c1648ce480eb01d40d4c2c915b1031e0038c950592031a0a5c5e30bd6157431f863d07f605e40a58d4b196634541ed872502c60bb449d414b8c7a18fc1fd828f050209d20a4c5e30146002c2f5855d216201e405f80b30c7e18f403081a919d2456c2188233046e0fec0a5823903aa03dc111827d091a0a3c2dd80088147002c05f80b3034a0934030814919d1002e051800700163232051c0a3000e326c005c00b010609dc0a4c149046d0a3e15c8cf319560bb4392427d8862089413a8281078a09f46a5427584ea2c6a140c54d1b2632ec13ec3db0b822c1213acb2b07722c0a051c00b010609dc11b802122b610c4119823900f2062c05180e7014909a616382c30c963ef2051d0832162001c64f80a3049a09860778419018905260738148849b001c11fc64d1949088e6d08d971a763304197803f07b6033c0478013043b197c343414b8c7a18fc1fd86b319e632ac1ed8b5905da2bf20a4c021014b006c03540a3800e324c6508c91190e09c401f83db019e027e861808e801717ac2f1800b21fa062c6c08d431aae163c2ae8d7f043615340a48b80801f028c0e4400b813e43f42f180070bd615740058c9b1b02350c6bf805b01ce0292005c5e30bd6157404f90fd00160b240078d4919e2435c15c8ad6801f027c87e800b001e41fc030821d0832052a10ec5e30bda41a2109c93505d2251a0a5c2c902962b642f185eb0aba078c2c78aeb1a820c5c5a141e3857233bc1eb84c882970b2434582c9210642c456c814b1a96078c68a414b857233bc1eb854d0cfd031e0038c931b1e322a04fd0fd0016355c6ae8d3d19ca0ae403acc7d0bd6178c6ad855d06fe2b5c58d8b2b00770b1c161848f0912192c2c585871f79002e01d90fd0016031c03a805d013d01d62f185eb0aba031c073805d00ea36046a18d7f014b0f242a6858f1702051c4d580a3a17a01aa03ac5e30bd61574164892b0592178c2f5855d01ce017431f863b00c2135c28080f10b1e2e042a18d470a823542030c2c90b1e19342de400b8076002c06380a300ba052c26680a4801700ec063840101620174007907f0bd6178c0a584bd083242c42ae80611b02320c6a48d9100ea0b242a680a716da1a3c348877f0eda0f04388800b070501862f185eb20fe00ec063814b0aba42c420c84010162003c1098d431afe0184197854d014e163c348821b17021db40a3871113560e0c1c590be84270b2410b82130d15085e69b8d9284270b242f185eb0aba42c4200858f03c22e043bf868f014e036468a854d1a41078e06c8193a2ca07820a5c14b0ec236020a5c14b1b0e0b242c785bc82971234326858f043503c61d48581204e01ba063c0070bd6178c6498c9b193e0b242c7855d0992327204fc09f025102967ec90bd2045028e02e812b013f006481140759b36036469140619b06036468e403ba0fe01840038c951aba103c69e805700ba003c03a80a719d23f1c01d8d5e80eb001c64a840f1a7a015c073805d0d221db43888d5b065e0dfc1c18389071611d40368019025501866ae840f1a7a015c0038c9501ce))) (q (q (ReplayFast.packedGroup 6 0x8ec6688cb9007635f2007c007193603948ae805f0c7a003a030c03300c217bc0a082b280db065c094406180da00cc005915d000e325c64f824d1f8e04fa01dc3fd02ce0f74492400f8076003c0758279053900ee02f8047204500ce005915d00be001c31e806d0076326c6c08d651aae163c01980e900c201bc0238045217a096486d8ca9125d01866b28007193617ac2f183a91b12154c6bf85cf21c100ce01d8d81001645746ab858f1a3a001c64d805f0066028a01dc63b00da0c8c005915d007635ac6918d5d0606052201dc00b00da18ec191808700760184164812500be0292063c1e5041d018631d832322ba09bc8ae8d531a2e0c0c3268d630832035c207818b20fe178c2f68d5b00b2029c346877d0d76018403f81bb09a2135c0d2848080c3103c83f818b1aa6345c06b8059014e1a443b68711065e0c0c3268d630c7e05e465a821d02c613744ae84d10b8211d41c4403b801601b431d8323010e457401d82c9024a031c02f806b0c7e18ec05680b100c100ee6a98c7d1a2e357c18185d1174a2e5c01d8b44818f031c32682c91ae234ac18180f0824b18fc31e8045217a012465483fd129a253c1dc894a814b03a40354087a2ba001c1478c9680db021c005800700da326a043c087000e327c036800a810f002c036800722ba124464a406d80ea039c13c915d00be18f414e800fa0860972005cd0f1b0a01e40058007031606fc043813103363f1c0078c9f1a9235ac6cd80570812036c2e880a70d1a1df436e8723014a039402d81c903a242f426e806c814b442c6b5400f8016021c09880a5033609d4072805b001d01b6036838b086502967e381bf031601e417f840f024a05fc0a8805b00660504072805b010618f40524151800e324c83e8ca100ae029c2e8868d0efa1b741494125837e18f47e38125027e050412c81511a7a34b46a582c90476174454641519f8e04fc0a0805b081e0bfc0c580790066015c86d86e5197e06a469c413f800e325465082c90b1e44b2092c5eb0bc604948af8b850aba08b2098c7610016021c0988151010618f409f80bb015e09340a080a584be029411a41a98486033481b417f8106001c64b80e5028205fc00d8045229208d20bfc0071faa325a098c087026205460bf824c8263002c0438d6f026233a2043c00b037e062c03c863b0646021c05980bf02a235246b58d2300ae0c0c06b864d1b3e0694678912b05722b2416485c30b6635748b0829082a3021c05f80b30c76002c1918151034a06a411981e31a2a31e466f82b903c1078e11c8009037e062c03c81e30606035c89583bb0436338c02a8216843744ac02b82178b660a420f1cd3f18fe45c40f0cd27001212242478217225506a631d8323037e07840f18d151a2e337c15c81a883c70024244848f0606035c89583bb07ae163c2c5858718fa34f415c81431592182c85a41e1824a457c8b641518016078419940f18b1e2d0a043c63b00160c8c0df818b00f2001c31f80f1193e35246b58d2300ae0c0c06b8151010619346cf81e3010e086c26b850103761b043af86930f4e029a10dc4010435078e6b58d2301ae01e431f8cbd02f204fc0b180c312ba135c2e184dd20a905466b58d23060618ec1918d5d02930b245a185b3168903c631d800b064603c40a881e103c60524003814b191d085e2c5858704d22b220a4c083037e062c03c80070c7e18ec18180d7042e324c876814909ae14040dd86c10ebe1a4c85880a6829317ac2f184191a9615740a4421781ae0c0c041818b00f218fc31d8057081e029c346877d0d76085c10d84d70376140210dc0570106030c1198239206d085e0c5807901ae015c20780a70d221db43888303000e085c26d8475214a327210bc083000e030c20c8233047241ba0ddc4dd01ba011402d81bb02be09f404b41e3837e062c03c863f02f204fc06184d709b6137423a81e31a2a45fc6578057019a029c348876d0e22429469041e3831601e418180d7042e32cc0b187c703c5085e0c5807900ae078c0b1840f014e1a4465d876d065e1534388838883c3002c0f0814b0499078631d83230c7e05e40f0864d1a550786181864d190a33040b18959128e00ec4ae4151837e34fc68c90970c9a35c41148057031601e465b80cb014e1a443b68711027e030c26d8475214d04fe041863d20ba08ca078c63b00160c8c0df818b00f217ac2f18283050204fc147805b01e201fc06e80c508021064858855d04360b2410b81930d1e1dfc35886d5044600340f081508447163c117421b9a2e357c18181498ba22e8a078c00b0c760c8c140863f0c7a096c0bc8299029204fc31d800b064606fc078841909ae137411140f1801618ec19182810c7e05e414c82c90c7a096c10d813f00c2015c16481bf031601e420081e10efe1a3c0788216853318f412d81bf18fa34f468b8cb500ae0c0c0b1821d12b224844a3895d0936123c2cd82d5058e192c180428f800e3254647858f05922e0a140c1bf024a34fc6a9915f212e20945b78b4305d207843bf86cb220e35a20a4cd1505e232ca098c2c9001606fc0c580790c7a096c0988149047a03345428805151612341dd8d4f014e076c8b54131800e13ac0988c8684fb10dc0374275800e328a114c0070296325a111c057031601e431f863d04b605e410e82c903b6088c10d8275195e) (ReplayFast.packedGroup 6 0x10fc0af8548828b03fc17b405580aa051207cc19d01f204aa091c183212a048a36ac4a309c21d243a5872d0dd20f341e4838f0bb21872368c2530547038404c429b854602bc14d46cf85da3e8c7d5864e8d9b12e4049817c84c30c9413085008d97112c1e446c9898a448c363c4e30d8b0bc43cb46c3895e11aa360c5e30c8d1aee23583778be214d21b6c36d003a0dda35ac0e301311ace02683e90d630cdc1b746af8be614ea356c2eb056d1aa632886468ccb165c33246a78e5a1d4c1df85db07891a9610482b28d430d94238469f86be1a7622a846e8d370d7c23946978caa13da34ac3650a751a4e2b6861c8d2319540e283208d1f0d7c7fc468d8a2200c2345c72f07911a1630090088d07144428780308cff0f141a1817d07fe06ac20f84e68cf744e4183466580fa01ec33246678dd24022332c5070b21198e32a86468cc301fc06f80c487bb013404b41cf81da073a1c1d0d50e1d0cbe197839704330e0c10c8052813f03341ee8041013d197e259817c8cbb3d141c88f4289ff16b41fe44f989fe190c27c430381fe05520a8c303030a054232dc18f0572047a32bc20f05520ac2326c0cf00820f7c047464b853a030c220400b80160852324c19903a118e6077829c8a2f145c2fb45e180fe05ea2e3c27b061616ea2e1c33906dd0c7618e86468b7f115423545bd8632191a2ddc0ef054116d607082a08b1b0694094458b802e3f522c3c0bf039115261ea808c8a8703ac22045259f9210fa0e7c4ef039d148e25a864684c309ec0d382608a431154810451f86520e02275c33906e5133687d81b88993069c26d4491874e01c2247c4b508d912261b985a91fbd121615685f6827f037c09f425584aa191a241cd990521119e017837088cb07a41074463824245bc0a7443985fe0bea219c329070510c619582c2885f14c41b9442d8302058401b8150883b038c1f78098883703b40e5440f85860cac183433986760ce42fb4409809609541fa8098880f03b421f413f888a04fc22043d7a1660e0a1e9c07720a1027e03b809e80af015c34a40a18816028202cc0590ccd0f4603d9152828709c40a140f581ea458a019c18300650f3e0c18cc680d309ac866405380a601a2032c05300c9019e0298066829b17ec291407980f20532047c077011d08ae03d822a829f01e40a7438380b20e0a045c07701150e0602c8380871301641c4438780b20e1a10ac0570429048602a812082470154091411f80aa047a046c07701190f362fe8466879317f423243c58bfa118a1e1ca971f3d0f062fd8524877f17ec28f43bb8bf614821dbc7750ed10e963ba8736870b1dd437542998f0a0a621bfc7850e410cd63b686c686671db434e43318efa412a195c7090e0d0c0638486f685f31c2435642f18e9e1d32177c74f0e710bae3a7873085cf1d3c38c42e38ec61d5a13ec79104f90b2e3af8744858f1d7c36040138efe004a162c77f0d890b0e3c68638856f1e2c31c42998f0618e2148c7810c710a3e3c4863885071e1c31c42818ed6178213ec7650bc1004e32d801282a30344029815084f3014c0c080d3027200dc0b0815084df017c89a42698c2a407a126c6170c5908fe0418fee846f03b47e8409d80fe027204cc07f013108d604283cc846702141e8421f80be087a110c05f044108c60418236845f020c1184229810608ca111c083046904a602e8128825f0174097407380b601ca04bc07f012d025603f8094813701fc04d412d80ba04b2095c05d025501be02d806e82af02040ab4155810205520adc08102b5087604191468437001c64e4217800e325a0f1c007192907860038c8e837f001c64541bb800e32220dbc007190d06a60038c8c8327001c64d417f800e329a0aec6bf036d05468ac806482930fbc220414181a6436209fc3f11f9104c632a8fb280db017403641258c2e18a2078c0f102c6058470340f19c3e059c72f40a78336136a052c6d90d69028e0768440810f2b441728ae280d7063c3544061810e41ac004403b8efa1aba007c077019a090c01f808a8017004c33286d08013003c0058081000e00240ca815d003e00648118c9f193601f40ca905302be419481c8007192e322c8808c871912099c02a818f007a00ec04586850efe1a3c0c980a7194210347e38ca48077001c11c823d223a3252004c00b000e028c005800700d6003c030915d04de18ec191800b007601f481c8007192e437c6458c8f00aa063c1818c8901e604cc05281a1194a1034053868d0d221df43b686bb0d4a06f409084bf0011029600390391916015403e905302be06dc35f86c10eda1d7c35286930242029c23a8401081a136c65240618016001c03080a38076326a035c03b193d0186005863b001e0c8c051803b80c2016c31f806b21e202b401d40a3a072001c6498c971916323c15c830313a100ce0798133023d003e0058081001e06540ae802b228e002c0078081032a057400c801f027a00cc0ac4087800e3262019c0eb00d6001c64f858f1929003e005800f000e00cc64d4061810218fc897403b82fa414a007c00b001e00ce073805b010218fc035904300324452007c13d02b202040038c9f0b1e325413b823700560bdc0d0823e8017002c8ae90fd00c2002c019800f1aca001c64d80e522ba355c6c0805f0c7e18f40a0806b1a66096402290bd0092)) (q (ReplayFast.packedGroup 6 0x1102030c0bd00b6008c6b980608e9b12743a649ad817a02ac1f284409357008c00a83730b520dba4c9c4410b5216124acc05f1e4520867c1839f1f11156e73d855b0fd625341ca8e831cfe01742778e491042398a4a6c05b1b6907760ef81dd04f9252e13e876e927f0e2c231455b89ba156a49ac38f1bc1215628385970775156e2ad838b017a02ac22288549257143429b485f8be217942404855830a016c6fa48398b0a160c286853a904714141df46d58c32208a2adc185071602f405586d50ab60e5c2228e808ab706141c580bd015620e22abc55b0bca155a36ac185071602f405586d51073111473c47ff896a405a36ac18507161ffc1c884631cea1b5441c858490a302e405581d09073157c3ff836510021f8437e84a51ff51b563ff86d4900b3a7c09b8ef2885f008c00a842e8dab200436a87e2885710ac76081671c3910ae0b481611c290616402842b030a017441c883f826a3ab241cc1851cf51e7e09b8e488d43017474781351cb919a622a84e3896a1a82091c2b904e2048a215c1850843016c6f543898b5a024c1ff4185884210ac21487ff07260e541c6885f0dfa1dc43b787790e5a3ea41788839107e128c7fa83cd078a138c2ec844f030a04cc3df41858f3e017c02e805b00a236e4327818504e215343348388907321443ff8429084620e41c683950716016c6f183650b0921461c9839500b637f240dc2fb1bb5205e40b8db31b52058c6d84817902e36b40b38dbe902f05a40b08daa8433206c40b40118946138a002c011000a0862424c39b1d49206e214881a870319dc82c8380906f16ac3234825906e2092422c05b1bf60e547c3483780ba0e5475681371df520963db880588521efa3ffc7ff1009208e02e84550901201640282bf00ba3adc40680b9015607447808821826e1e92406c05b1bf5200e02e8802900b1ffc7ac480388fe1f923ffc0bd0172135a3ccc32b0f311b6e05d80ab05411ade3d287e502321f52344c6af055d1526286855888c702f4055844480b3016410a433fa01e0c1a164c2730429011602287fe83e300740118029005e3e742374079818202c40e8400d83e241ca001c2c9047a118c03c8003001a0cfa231c6b715661b6c34483d1000a022a19fc2630a91062619f85f681ef062407b81610266118a3ffc0dd00dd1fce0da87e98cf61bf23e9c7710ea60efa3e6c6030c391f1e1a487bd8a0e0efa27ec4b309f91e9e32091248f230d2435347858a1a1e12358c5370a6a013c358478d85560aca3c5c35306c600c237bc2e90ded1e26026809c8e4b1c943ec4489810a01fc014801709120fda3c3c4ab020e1b2a3c2c5770a691e0e308850b1f791e0629b85f3055d1dfe05b80a908891df62fa82b08e4b1a4c39280b501660bf23bac4370a011d3e17583c48e9312a43b1473185321c863b886fc8d271c8415f88030e9e1f6434987d286030b0c18091168d271f5c3be87ff016a009c839831706161ce43ba86070bf21cc42c985ad0f8a0b5c3a482990fde1dc43494749895a128441a47318c0e01fc041825d03f240243b887530e8e1f342ce87310f9d1ce603f80830b561ce23a3c7470e3e0b243a4477d80fe020c12d82570b2616ac3ff81f90fee1fbc3eb85070ada181c7dd477580fe020c040817502f60c5c322825a8e9f1d3c3ec477380fe020425b817a8eaf01fc04087568edb12bc80b458b8152162a3a4c07f01021d2438f47638cce0a0a3a7c721057e200c3b1830d0e9e1db411387f68edb02d40139073010602047448ec51d920ae43eb474f8e9e1db23b5c241047638ca3b1c721057e200c3a787630ed61db63e281470fd11dae054801701021dac1138fd50f7a1f3c42a81af1d0e393409a8dbe8ed7020c0408e890106020475e87471ca204cc3d147699c4a08f478747658a0e0eea3b1c655047202d405980a9053a1d8617e83228e8f020c3a3876102c6059c72c47618e8e01fc0418e0102c238623abc4b3038a05e23a7c07f01021d5c3a784b902f51d5e16a85f90b4e1d5c3afc2830dd21a123abc07f01021d5a3a7c2d50bf201fc04088151f421ba43a782830eaf12640bd474f8b3620da3a6c44d07911d2e30990068e931d2415c8e471d0e05a4705474980fe020475d8e4f02d2383a3a3c07f010602047088ebd02d239423a2c25b016a1d12398c5070e611d1605482a0865f102c197473984120972394c2bd0e5218720fac2d503e91cde2f982b28e630eec2b687fe8e3f01fc040871d8e3a1c7a397c6070e5d1c7638e8e5b02ce386a336c66d0f291c7e38f8ebe8e5f0af480487298ce61dea241c14709060b3a1fdc44507f51c9e26184928e4b020c0408ed11e620b247a747238ce20f22390c025016604a2345c68b05051ab635683c48c3f17e430f471f9ca605a4709471d82c2058c701471b82ce388a38cce6f1da2059c71c451d873a147450e4715809a0262389ca3d144e0d1c50a41f58b36089c1488d99059907ce0f981f50bed1c460778442866301f420683308e1f3d441cd8f568e1b15c42b68bde8e13159c2b5856317b51c1e2b58f290a9a3e2237dc56d07821be67dc861c8def0b6418346eb80ba11fa373c4b3202d1b9602784ea8dc717e47d182d922651b7616c82891f891b6633787768daf00d401b8e088a9308f4045913f2299073e17882b6833b032401a81cf09de) (ReplayFast.packedGroup 6 0x1edc3df88430a0100860c1805f00b6373c07980bd017201442e38dd304ca035c0ea8055058e11d423b880d09b202ec05c84dd0219004e3cd818300b6017c6e780f3071602ec055805100661a8c010908901b2032c06b8df51b5e374c0478de30652010c0098dd104960a72010c05f00b6373c13282711ba6048c6ed4001802a052400f80070716016c0108df5071a10146f1819d007a036c01180f300b6014408f90890d4601dc03e8001208e36bc6f883e90215036e02d80bb01b6063a011c38b00b6007c0108df5071a378c0de87bf017a02e40c88845004604fa01ec05b003e00846fa8149000e03cc00a8405007a017c6e780bb01720ae440d41bd8292007c010805b1bea001c0798015080a00f4428419d80be016c6e780bb04ca063e7e68dd2807b017c02d8dcf00a20c5c1868dd31bb6099406d82b9031e1e6c8444021802a007c1c580bd0156111402d84ef0dd600846fd401580b609d40a4801f000e0e2c05c80ab0266372400a8de3071a0e3c6fa8dfd007a07440e484f509e613bc23986eb1bf611dc41e8345069220cc42381178b523efa01ec4630ab63f2200ac05b000e04cc6e4805f1b9e05241c580b9015606746fa801503a20c346ed82b9043100561c580070292016c0998dc9033a09d405e80b90f7e005418d84f70c8e008e4d5901709b500561c587bf003e016c0038149026637240ce8df5080a1e7402f8dcf017602e40558051004600540e4815f027e19047e689ab0a5a374c236901706e2099406d8fc107aa0fd44058daf022e01dc01e90c4827f007c02d8df504ea0524323813f09e2374c3758dfb08ee1744426419d80b609d454284cc8293001c02d87a5029204d46eb414980ba3a7a086c4390379023e05e80ab0291008623b87b4803f3d4c00f84e91e8a0e2c122801f000e108401b8023002a2acc09a80f30042023c4ac8265028219dc33c9063208e0b140868f1903ae085429f819d06e614640ff419d82160d942c0410b8156008c00a809706de057c085408f80b6086c1c580bd0156100c41084ed0a490086559838b0042208471f83cb026a034c05e80b90156017c0288f23104a3e041328141061a19dc33c90d5033a0cc47c34021956603cc09a80d3006e0e2c4ac81410cee19e483d90d5208e0b140868f191c7e075c01180150042090c1ea81fd0a320dc2010c021011e10fc11c823d0cb608fc784433183220cc2086c42f08c2043232dc05d1d2a3c54079865a848b1084003801f048a19743d7c1350f49197602e88491d550916274838b017a02ec05580210cba24fc2798473100a1ebc22085a90b5a08bc122880f10120d247b54245848a38fa2adc2bf0ab52096069805f00ba3ab47918f5f04ca2b22402c38b017a02ac222805b04363f22350c6a107360e747c246a19ed20e7c7b644ed87162084542854289d302ec7e644cd817a02ac7e48444880720841f78542803f108400f86a10f49007e02e84e9003e100c0c18eac88073e0c21080070272034401b81850999042e230810a830b13740c2401f89d2001c05c801f02be058420181551db9100e003815f08420e6c20180b9003e0552201c16102be04e4068805b043602ac02f805d00a200542158ec71d9e3a2c769809703060fcc1f483f51db604fc03e84031d9a0504132907689d320140c1805d030e3abc21080070272016c10d838b127e13b427488250f5e05f43d04805871602f405584450842001c41586bf126a43e402f8f23100a04e41c580bd015605043d08441017602ac36683ef053a197249ac421000e04e432f88250f4120ae26e8421000e04e406881b9104b001c402c16102be02e400f81551dbd061626f8184811b05a4046401380f6076c009408d819602323dfc023002a12bc54647af817a02ac1f884408f53017c30c85588db70e4c49a44cd899a01922adc0bd0156264a21fc243011d04fe2de86da82470c2c36d409f844e3e5a030c6710df9001e003838b0046005404f84b1095e0dbc030409f900a001c1c580bd015610fc1f5806180b636d473d83911ced001e402805d1c92156c412805f1e46017475680611e8a156c0c8882b127e001c1c580bd017602ac028802104ca048c09b8efb1f922a147b5813f135a110427f8e3f1f021034117809f048b08f4799412384ca20ac069855b0322048c49f84bd048a001c1c58f5f108613ec323830d0f5e02f405584410b5a1ea43df4843817602e432a82fa8247156c25e86eb00ba3d4c0918e9e9057156c02d8deb00ba36ec412c477100712f44014805929a39ec1ca8e7e824711dc3f240618ab6016c0918dd7104a01841c580bd015611147a98825097a1bac1c5805d07223a7c7a88477150a3f2440287b4904b20ac7a983951ead1e7656c8ae28247156c09183190db5150e7b5839d1f1110461c883971ef9048e25e838b0a8613ec36d838b08c60c2c4128123097a1bac02e805b1b9237d46dd84df08ee210a091c411097a1bac02f805d00a20e5477e8f251d663d8c068813708ee1e7409148258716118c21088251f052b8e02d8feb1bf92b661ca83971f21150e0308647017a02ec05c80ab062e074427b85430b5a0a7a568c1db00ad2a1605e80ab15091ea614487a89593063c1224ab380ba3ab254bc6750df92a36258836e9057016c6eb46df858a1b7a405c84d10560a244054a8587da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e32a8b5a970719545c0c1c5096614025b6c4b3047e40f427d4b5b8b5e191a4d5c9ab05212d66305860d16312d4615f8320968b1854328901e966b19443ba4b2d8162136a595c6b50cbd2c6e1a48bae960b18642fb80778a2601da581c35508e12bae017820e95c7182c08c824b226211ea21fc601087d1d962518a388de3165c3b24465809e11921fdc4a309860fec37890148ecb18747dc876495b30b0415842cb85d20c120eac1d50596132a3acc13d02ed0b9e1738758957b15e4092424d8ca60afc12646c78d8e193a218c2d908621bda010c4270041253614c86ff1299206e40d85950b36165c55e4ac98986131461848e9898613144744ac58946126c60d470385123e6438183049577046474d479b81ca05f23b5c76b0f35238658688e1023230421d2c451097e0e948a84ab38cba0f02388c3451eea3dc41ed8e3c8e0719bc381429f8e2203bc061829e954315ec0924a8d81fa04b2542c0c1088526b620b816493571cec2494011836a00424d1c20d056518be32982bf0c5d264e49f8991809a05ea4bfc451097e400a4bec3450d5925d61b1853892e7270c1448a0892e30d147fa49598a1a1c323cec50d0a71196e3ce865a929b0a24184494b9ff6402249fc17702f6037c04c4727803600bc1b7465b8cb6129424d8be88cb72fac24f8c1687f7113439343cd8bf2180c285894b0cb502de03f8085015202dc1fd427189460f32035ce9f1e42375c79c8e6f1e9e09c415c813501a601aa3b1c5f90ec524d60cc817690a312dc23944df9dea3d8c26f8f648bc302042f041f78a2207da426c1d102f121260bb817b01be0742423c277045d208641085990b3616545524845908a16642cd8aa6908b2b1c2d38c0c90871904314483d8bce18a2419c5950b362ae22adc5a90ab5125e09e84969057131480548219042302c2d38ac48e7f129c2528976874b1cfc1d29002904b0cdc11948218b3e1684551481b903616842ce8aba9037319c2d28ac4901f129c24d89948e7b1cf4804475f8bf21d7a406c6190bed202e405897b094a268a405c4ad094e2ffa404d019060d201625689108fa70ba47e247cd8f9a126c250897e8f9b305c253897c8f8f165c37c87bc8f7f169414c474f8e9e1d623d9c4ab0f651eee24e84a3188d1ede2d1834b0d591ed61a483c48f67127425189908f63013c1b947af889a1ab23d0c34b0d4d1e7624e84a909462fda346c53d0a6e0da4346447985e20bbc175860b0896131423c46ad8bfa1ab219ac57106690cf6025809c83130cf40c4476b8b2e1daa3cdc79b0b4a168c551479b9576169c600476b8b36166455047698ed21dac4b884a512fd1dae25384ad17d51da625484a3095625d23aec04b012d1d564c384ad17e11c6e17483068e1f105c11a470d8c32154a384cf631ebe0e347ae46eb875601241d943bb8eaa0eea36dc6150ab91b3e0a389688d47182c263878e8d0f06c443a467b835a19ea33fc2e1085919ee174842c8cf318143b145258b3a149233bc41f058919d625c87710ef21cb4178867e8ce3111407681788cbb0bac3ac465b8ace1f322e3c5f10bca11f22adc35d0f09150e07684448a4b15b439844fd8aea143427a44f389e630b227ac6150aa513ce2dc8c2889e316cc2e08bde89db16cc2e08c2a88f30f1423c838d09c1043622e85f68217042c08644e990d213363878dd68913041c66c4463817e0742223c4470df910fe33a9008876f0edc3ae859088730d247fa442f86ba14ea216c67b1f45082e1b4820b0a751086283840a88230d2437d440b8c023eea201c27705410fa63b8861c8007099c00143d58c1a1b3a1e9c0cd07a501462b1805087a3039403943bf8ed61da2050c0d50141048e20f812280fb0b5c03e4389872e1b6a1bdc4110a850de62588488866b165c3e343318ac61c32164c139085909b613683d081eb04e407a42c789363f6a0f7c1ef043d0b1625c838884970ba480a424582b600b482980c11ae6067c004423f8ca20932002c54d000908663388fa6842b071427e41ff83ca41ca0fec1e5043d073e2ce83be837b17cc2ac419d81a600120a8c139006e054202cc0e3013500160028058831f12740c74191832206742cf859d180106760c88c670b46302a0c8c5950b32165c601418f895612a44b9401380261c6c7614185895e11b20b7c8fd11b60d2c472414981de03ac27c40cb8ade032a09fc56f0ad215cc6324123872a1a8208fca250ace287a085c10b1fd504366fe810b95b2208206dca1d019715cc53740bd86960d24509408f8ac215bc2b68be0811b2f743848bd680fb12840b740778a2a00c202ac5a3077d014630185050fa6187200fc5a31f75001e2a682c8800302f4055805d0716007c0008051072a3acc2228001003e001c1c5805d00a20e4475383951d66023c70680551d2205a409c865f0f4101561c5805100ba0e5475983911d4e2a1402d81bf1f91014602e805b1b7500f625c817c80671a1c19a81fc8047127422683c48043073c27340158306035c02a400180021ebc003401382d2058470b4001800e03cc00f805b002a00046e48183002610141bd8379081637d43dd87b5024237c436a86a307961ecc86a8de3068a010c3d8808d07ce36ba009c01500b6001c000879b1b92017c6e78149003e004c15c8ddb0042016c6e4801f071637d41c681851bc6) (ReplayFast.packedGroup 6 0x2b42034c23b00d12cf62bb8ae78b5620e2048c09102f92b5e56b8de3072a3dd256bc38d072237d256acad515ce0bb459f4ad585d20b9456a441388260ba41728ad695cb2b941768b3c81a303448774ce998f6004c4974375809e0dd2454c1a120a5229e45388a899cf33946714ad385ca0ba45694ce599ca06d40d7890899cb28240d6891099c7223444081b110c130c61748c3099c30b6c169894895332a64255892299bf0e541c68de699bb0e647c14cbb81ce01ca622c6b106d9203600d802f06e51b1622a880c858f1b14163484d8c0a1d22010c4a500411f662d487d88793113408383c88fbb3e8c8028f96810b089c040c08500fe020c04080891c5a38441dc8147104d004e0098cba8fb312d41b28c448faf0d7c2df469b895e1a6a3e2c64310991c7e120823d1cd11b762d68fbe8aa717a42f9855287a7168436e4035806a0f4a350c55f072e1a822f0c7d90e4a07443e287d70fba02d405982e105e61c7c05980a90391074603f808102ea02cc05481d10966178236cc5a9016e0d74622442b88561b620dec5e903791a362d4868c99b716a429a4cd78b3212b414c43358ae20cd24c0c4a709462602623c25d01c3038404b480f901e267c2508c4699ab16543b14cd386960fe237dc59d0c3d105e2ce86fa87cf0f9c0718417088133460e284fa8e1741643854ccf87de0f725f4cbe90dd5333635383e888cf006c2334ccb855217da664c26f229e0aa41574cc78b56082449546df8b5614da146c17307ea16ac38a41fb81a6098c0ec803904760a3436f81fa8df3181425f8ffc8d6b012c35a433798a60cdc00443358df20cd2662c2ed054e0b325a0c5a90a792ba625b847088272d041768ae8800b104c0024cc3896a11ca660c34700a932fe27b80ed09f532f62fe84ab05311b6636c8e049977382472b81631cc51b6672e81631ca9158e2b18a6f14f6158453a45d38db2174a2b1c56314da159c53445638ac615b45394cb99bae04dc74f402980520dc20d3c419088202bc0d382fc996f07cc1174cb583e608c2659ce81072a39f219dc33b06e132c630d8584995f0bf4656c0af088132ae32383ed01de110254dc5a10b3a2a6a654c0ad018211025fac0fd02552c262578500933b0a9c16741a5834a04ba46ec8dd17ea04645844873933a21cc0da895a994f194428043e3834a0f8a652c50d0aea14da4abc1ff008e02bc7ea4849909222fe0cb817680df04bc09680ad003201ba437c8bf036a06c443748bf917e06bc4ab41a3834604ba651c4ab0ec5328632881248a27144c2ac43bb8bf6187c2eb83ba8e370b6c38d4b738996053c830874296432dcc1768b20993f11742404c9d85ae0a62398c5f905ae12b43984c9b9fc211f237ac6f509252cd659a86849933287c51085b114450676132819c992f167c5184c958b2a1664519466d8c1a19b480a4195832a055218ac3150c8d0cbe7778ee908ee3a32064c0c9065d114e079845308f5001e20981d7000d324e1c88f7890831fac26284c310811cf6251873c8db31b6430e4c91826a04cc6e547238e46187259ac7710e5a3fd23e6c35f0f091ef60998c9089ff024c27f47b389622cd210ac65504291a563d987cc841716b410543f98b2e1ef21fbc5a90d29080e2d5820287af0fe432283f6800f15341eb80069923060c09047bf8bf61efa647c297052a0312646c49f050525c6254897099170aac1584be183f20f0235cc56717c101f6250844d020e0f2435c807c991339bc6eb81351d3d321e12f825d052a08c2642c4c320292136040807f1099311603f808507f90dee1bd8de3188a37f2641cf951f0e0e5c6fd4beb810201fc05480b317d5033617083048007033400147af893a1eba640c1c50cbd229e17288a698530dac61442038a22080c29b4463815e118a61fc19505ed07d60fa8c3e95db08345764211842e08440db4c7f86b2115c238410d8c3204321dfc3bf1e5638ac1218f06909b02a4059884c98fb3c5c79e82431c7531ee63d8f2d1c6a09047884c7b98f608ec1218e2e98f7389c11e8f0a98f327ac25489ec89b3106426c4c7781d6074263ac04900e12fc61558bf0842340fc108823d03c5079e0f382228f3f319c731879f1b690486079812098cf31946dd81391d21319609981351b9109e677b8de31e8639dc13c8ed684ff09fc1184c539ae60022596c0ad1659122e379876709160b3a1e7cf031bfa3d2c75c83cf1e51054e0a98177032e040a628c5f90e610c1e16982e5060d31161c78dea91e323c47394aed98560ac256dcadb15d930c61728aca9823304469389d0985f1cdc29b4c2b85520aac0184c2986b2303220ec04d0839304617482ed13cd2d1e00087de95db2d1c1768aec81433d5c7aa8f211e9e3d4c6eb8ed104e615340c580a0981b1e3415982a90061300e17082d30859300625b8f9d08d92ffe16082b4966f082412f4acf85ca2b3a478cea3026a376a474c8e911e2131c475417382e6191a56fcb3705da2b7a56dc2e905ca2b6a5fbc4b30d512d663008b5889ff12e427f4bf185ee05d208fc11f14452fae0e8817497d303ec24046a3893e1a8a5f0c59f0c3d1d262fc874897bf12cc33146eb8902163423e459187661bac7ea4225844a0ed42c84bd78aca31c25d1c5710ada288a5c9c4c717252e862258a46972f046474f4b9388a2400258dc34b1635)) (q (ReplayFast.packedGroup 6 0xb5c4994123824637e46498f8483170b5416b89228247048c0c58dec8a230d7466d445f820224fa219c57b06be18a432086430d750f7e28881e50a6d0e3e1c7816702c639821c7ce0902c2388206dc4af08bd032e0658ba301b629b2065ca7b019628921c6c38f19b90d3e7be8f89071a3e42020c3df00820e3419484330e160d3a553cb2d09f103662fd85fd184d033e06780d91c4528462578472939b3e7423848059eca11dc7af47bd98d616cc63443839eba3d7c71d83831ec51ed62f88b608eab29ec4e682891421066e280819b09ed1ae625486b88e5f0fcc1ee464d894a201228fcc5d098a30e21c1c51f070619320cec3950339111605680c108891c7e25684a912c515f6046857d1eb5193e3aa84ab095225ea318c71f1c11182681c81748acb413c0ba44c181de1112216c42d180a169c55f442d8b4a168c55343f78b4626ea182c5650a0a3302167c4e30be20fda131c6090986193a0dcc5fb0b3a327207bc6f30c420b3c2ef8fb080f70b843184029802e00a2030c57100c21ed200ac2e1054e3e8c216872f0ee21dec099818701e61ef4379832b21263e5c4ce83050d7e01ec131816101ee035c00a84c10371251e4a384a1167524de27d819716d91bd637a899c90130ba44044213926e084a5c9c167000524de17282ed126d2dce22a86c296db32fc0e484fa96d70b842074b61820601da5a8ce6519223a4a59ac5cd0b9e3baa343c6871736267c0d688f6918b23e446281b110ed2c86072826a960717a42f785f5196925a62b68573169e0b5c4b440ff81fe056a3d0c2ed202915a62d187a0879312741e4413f8ad204fa3dac4a30f69074615f81d083170e4c66f40d183060342001c18b00052a1e32a8a868a3f101428f4ae1896a2c0a108d05f0421144e30c851295af038c66746b98c061ae2381c2d90e052b463288b6c9187182c5c9477589621dd21d4cbbd098a2f1a1d3c0df07b909ae56b826b1ed50abe32982ae858b0ea41d382c48d0f1a1c0d781b512b91a1e34388c2956312941a58ccc888f111c80543a1860e44e434242e785ce0e823c7c2e11355132e08c84ca8e7b046475946cb87d616f2229c4c505da1e3a0aec44b0c0a128c804873d0ee21dbc3bc872d0e6a0bc43658ff508f6114c2708043030604cc08480d90666057223cc4a308f11e660d8879893570a9c3a5469197ea11b2130c6550966098434847598942051c4d54493889a1d6424947a189521e8211ec5fd04792a3e30c845508f91c8e0838722950f12cc6684a4985ba16841414483854e120a3ccc24b0f321c6a135c26b1f05287e65f844109ed287650e8c710b8231ca50ec5b30b7231ba4bec5fb0bfa2ed228ac5150461172e1048bfe84f709ec14e80ad0b9525d62968580855f0afc15785e90c591d9e153876692431104280491f8ca62d4246fc35d168122ce459892105a6247a459c2d905aa251a389c2dd05ae2a3a05ec0bd0e2628ba2c3c0af0b0d1fa6015802f0e4e1a341b947138e2602f41a28a1c817b02f4389409b81be026a1c0cd7307ad014e029840507011eee025817a8d071a0c104811a8e870824357c64518521abc1594485890a18aa369cacf15c1158636985610ad22872369ca1f0ade29a209fc56514d90236046813f0da615c42b58c628da704fc6358519027e2f5a208c59d08211aae0158019041d1a6602380708d1f0b5c3b1468b8d0614e233cc7370a7117fe1b386ee8aa314342bb89748a1306b43f444cb8dfa04ec3558778887f167c4be423d895608f21a6c4ab12c908f6083868a847708f471b8e29047638c20e9c43703a50b465648c4884d72b5c1cd8dea845709ac56841db99723bca0a7c2ab0d4904761ad8cc2823716ac29d41138bca179c347403b8076179c808403b97c200ec0898c43098e2c8421f41138226331c5f089dd02362ac426383d5150d046e30c89dd0d0a1dc460b86f302262f8408d86370f75046e34285f90bca2cd41a185350b2619e416a8cf116d5044e5f089dd14aa1864268855f0dfa1dbc39a85510bfe1144263843f08f60ae479340a59e520ae475c403b80761dc42ff9008807727740af85f90c3217fc379872d19ea237c45982a705da044c2258cf70d0a1cbc21f87670ede047408d84c70a0e142480682bb04e6029431b86cb166a0d3408486990da600ec115814f05a102966629117045602940a7411393ba22cc30c8cf511be1bcc2ff8a490c32277417682a702be17fc47586850e5e10fc3b7811502261054265900d16e61d0c15d82d12196076c135822b0b6630da524c2a70bf211343b38507186922ce30c89dd11be1864524868513ba22cc2638a549167112c3b787350bfe11ec08c88b291bf303c5b088df19ef0bb415381190e5d33d637989dd19ea30845b082cd844e0a9c17682d50599305e6078c170bfe1a143b787351726237a67accf30f7e1bcc4ee87bb893a2dac66282270f7533ce16a89f299e31dbc39a85ff172622ca5f0c619149122be1a18be0878b112c1a584a90789229e10382b287fb0ff407180948663229c17482ed115d08f611e8f2f04823c4a11ec243047a3c32047c64302f902360468331011e2f9a677c44119da11142d6866299d70ea4675449180921242219c405071a10ca676c44109621112675c0e900e5147e1c6851e8d7b034c35e4053872a03540294ad180f6) (ReplayFast.packedGroup 6 0x9f446982ed0dfa33dc3b78bc31f521b9c5e98c85179909f6303827d096e167430e861f0ee21bcc1768a97222e121c09e8177038a405c1d4434d839e12dc3fa846c84fb032c57a82ed119e33dc37e8bc10ede1b9c7d48bd1190a2f22115c22b0a362bc2136c655224908ae0e784b70456181c13689e905aa2ef44288801108207e41a18093082e2a7a136c4b7169e233c67b9017178108ae0e78acb04da0b5453e8813096e259c1a18af5080618d437e87710ea60f040fc8bbc81af0bb415386011f4619fc3b8876f0ef60f540c386f3201a0cac20a8cc50576452c06b822a839f073c13e8af916ae25bc17682d7090509f6065827d039e0d344be83b10c0e1494153861f0dfa0bb43b886f3133a1b3c2ce8bb909162f32292cb4f0df62d5213ec1cf04fa15344b482d712d909f60e7827d0a370b5c4b685b312d509f60e7826d0c0e18743b8872d169225245a683c9116109b656582d71271073e065897d039e09b45dd8bdd17ce2be45ab8bcf0c1a1674153844d093a0a4413e850717c909b60e7826c8917122c54b43b195ee2bd43a78a9a84db25f457986070c3a09b41d882ed0c0e18743b886f312fa267428d8bb917620f5424385248a370a9c303897d07aa122c5e685b31795122e30e87710e5a008c24e848b0a3631421d8cb4916aa0ec45a6426d8ee218843968bb517921274226802318a209b41a183b50f012bce4be8af715ea1d3c2924261838a1d5c1308a86839f073c5f385b317c928665eb8a96839f1bf45778771039e2bc450c8af3177216cc5db4af392fa1bf43b8860705aa18dc31a86a7089a0d0c3b38507017a1dc43108a9d076b12e41da4af196aa16cc5a941cf8c4218dc31a8af115962bcc0e786a705aa113425c8343076a29f2577cbdb0b662f62367c6cf17910d361a68b1b12c5120e4be8bbb17ba2f9c57c8b57179e25bc1a6859d0905264657b899115371674628474f95e21274579426d8dd21dc44be826d05321d3c5d88c8d174d073e5788af7039e2bba3c0c78115362f6a58dc4ab09422ec256ecc3115ba30c41768b32960b3a8c6ed81371de907ce0f98222876f089c1db4aed894e187a56cc04f0f492afe3d2846c939b12842568ba892c3127c4b0499192721284579496788e205d422c8457040e080401846d599c21b5459949358aa60ac2424c197025d19de05880c1039109b613686771755210625b846d03b311640bdc1d902f5200625b846d08e6116422b8371100201340ec44e5897e1392401c2010f490cfe17081b5067e26aa400c99106e11be624d86f88b6b09642da825c8ff740e4424454d8a9a2d5a0cfc19f12691fd62fa8ad88fe340e475c4001800227323dac0010f69098600082608e8700043a1468b80021a2a341c0010d051fa600087e880ef000403b47ed80022c12357c0010d5d1fae0008c8e8fcf000457647e5800230023f1c00118551f860008c288fab0004606468d80021a323c5c0010f15198600086608f8700047e140c5800203123d4c0011f5900c600080308f4b00047ce46778b4616745d6424197ce2ebc120867717a9199e30286668f0316942ce8a9e8e9f12742548ba88e430b543b146d585a60b5c4aa46b7895612a44b045d98956128c4b341cf8ada18dc1a583e90bae17643a781ce80ab12a41a5828b0bae17643a780548cef109c7ba43e98ad20fa22d8c3430cee139a24bc6070ec50ed604984ff02f60ed424b434d893a0d322a6cb4f0ada2d52270c5ad01260972201caf70ada2be21d8c49d0a490ca682d825a850f15a439042719efe3dcc2468ed884db167c2d18bda84832eec58d8bdc83b330fc0be408b807e09040ec808b227e09b202dc0eb08050006000805b057e000402d865300bf18b42f482b0800f0ca4003405d841216ac3c0405b968e017c40085b1050e1f543d286071f461dc43bc872d05e21fac20f805b07620d0c02e87e306be0d6c3f687e10b46014425287f112961b54420405d80ba016c251827109ce06ac6334287883e157c3f58bf50c3a1de417887e709361be440184e080bf20042d882870abe2d1c1c5843707461fec3f08bf50c3a1dc402f87e30ad21fb42dc8abe80bf017c25786c31746179c2f886b70aba15343f84287968e01743fd82870fca217c3d485b90fe10a1e3fd805b1f4e1dc43a9872d07620d0c60287c3050e1f8c1af87ed0ada0fe43fa4c058f4a000402e805b038a1e7a2d8c05b168e0ecc5a3838b180a1fb42d88abe981f16a40984c05968e20042af8c0517ea1f1c3fa4c0580b60d0c1d64bf58c0e1f525f0c65521912f5e25e8a8682eb05d41594bc7856617d45744bbd856617d42364ba38fae1b542bf4b9b8c1a0bb43634b61861e191a558cab105652cee12a8c808cbb0d2428284390cba073a558c5f503091f7e7ff85e7030905d62fa8470800b02640ba40019562001400085b10fe20b042bc87de957f1fc42bb87de95632ac402f855695631fc42d8c7fb0b621fd22a6c05f00ba153474b47db8b2a3ef23c1c0930b5a097a249c5ab17ed11de2cd878285f711dc74c428b8b462ac210cc219050f12ac7fa40bb893a124a05cc77d15d100160028b468157185431640058faa1f6c05d80b905f61fec05582a107160ba402f805b1e6e3d346ea8f1f050e0a2c0024933895e13da402c4a1193915362a68eac8e17201475146bb85aa))) (q (q (ReplayFast.packedGroup 6 0x1d8c1af84a7081223d21d5c59514e2156c549435b8a3e15c434d80dd0ae2157c24b835b0ab625642a08a370756221a2a0c4a9110a28a41d5ccf718f10d6e2b38813093a29620c3cc2d15560b345b240dd8756037480985410cbe0eac06e84b70ae217840c3819110360d6c4b34187830e299c3b1849b14b9197e2f083ab01ba15c41af8409978e2ba41068a7c830f03741d5861b012312dc0c38bbd030a284432a81c5190217b4515864701221022243c85b0cca216206ec3ab0f4e290c4f1860701ba299c2518fa30e921d8c2c9881b090e024c33a844d189903761d585710abe1d2421b83b30b220374072865e8e93278c30381910e9228ca151c25105451e9e30085710f4e156c28f8763146612a452147a79026278c303851f0f4e1d3e3a787628f4f278c30385710bc2157c30d851f0ec612a4519835d19b6237c2d485eb0a1e04c44b6454989661e9c33185e30a9209d23d3c551198e156c0e2865f01321b4405780ad05fa1e9a3fac35d19b612c42d485eb0c8d0eae1d589390ae20d7c3fa8205041a17844b2c7a506be11ba49cc3ab0a3e15c4300893911ea156c4ad8762927318041d5851f1272328c40949398756147c2b8855b12b61d7a28fc5710abe147c49c89650412237a28fc55b198e20821d5c89512322bd428f8a770ae2157c2fc84af202e29447d3877119ae0eac519451f93c6181c2b88a67094e3e8c3b187790322121c17885210a3e402a1d5c437075526364a88cf713191d6622884c70eb12bd63008919148612ac3b1848714d92bce2af855295e317e414186e91f4e1d8c30389d895df3e9c7d189d88aa308342a843ab86b60eaa1bbc5a906ed26764ce8983095225da4cec4ab095a2fb24adc99d12b52b2e48984ad145d2a4e2ca8c9692df0b5c18044e7835e139a2a0c6050c0e2c5a064cf5f1bb63c5c71d8f6100721504064495b97de12b44c241bd8bea17a400681bc8ba725bc2e946a18c061a82496ca93125a0b644ad4a9385b60b745494ac5920a0b744d94ac381722b061588a9f86c20d443f14a9b95362bfc2548b0a953712942518afa88b7116c3754a918bea2fa2544c7e3056119363268a2d094e24324c0c2a90565200e39f899e831f063c40144039302100c60f4a83946212b448b45718ae215aa1dbc2a7076d1ade35b89148d4318143038b148bb3176412c45718c36157c2b886a1198e073a53ec2050f491b8e1b5835900611a8635086e30ae2186c0e78a3f8bc212dc63f8bbd08da11643e146a18abe1b8c2b8861b039e1a841d8857114fa28fc30389cd0ec529f64dc82dd121528fe2b889d292c30b743af45718ae215cc371876d13c627ec44a8cf714a11a8628689608ae3157c2b88cc70ae6157c2b886e30a1a258441089e314ce28cc4e589fb094a28fa2b8c5730ae229b21c4c6a1071237741cc8de89323038c3ae421184220c8a495c4ad09422bf2390c79f11d2320a371c55f1322331c3718a150dc615cc52146e393221434495872114fa27fc4e68a831372274c50984a90dc52a0e30d85e10abe25a44b6c2c10fcd1c86495872112da29f454184b3038a1a64441817720721e7a541c9d30c0e28844dc8a1b13d2128c16a8cd494fb157c523c553056525b649589cd1372274c485860712d91c864958af71322181c286855f153e273480487710e5a291c5d684a90e41291e66d834300462f32390c72116a924ae2b989cb13f60b54495849d14b924ae2b9899113c6181c2af892b0ec528fe30387209257164c2db892a939b27345f1859b153d28ae5c0841d190127362ca85a11539267625584a912f103de53289f9122e03dc52d499b85ae0b5448149918c36032a4b7c2d305b22a223eec2270fb925b616e8ca292d30d5c66d49658df6159c38f4963809605f24abc2d905a626d237dc9570df524e649c8567192a29da49cc93918da1664604496186ca336a4abc5950b422b024a5c9010b36228a49cc5950b3e301a47ac9190ace2452459c023148e28ac2548ff4902728fc2b38a429007289c256890e900316ac59b47f58abe19e23f6c0af07b91fae075829c8e9f1d3c2b38a63094628fa3a7cac514cd1c7e7cd89ca8df731b42cd8ac2888702bc06184428ad715ac30d811e8ad715cc2b58a728a730b544db43af875e14e2367c9ed05aa26f235bc4a1095a2fe22a4c9570a9119fe43981ad036223d22ecc75d04b50dde1b2837709c5174e54882d5167d146e459851b05ae0b7454145cd805e007410745c5838605da2a6c8a7100514962fb863f08d90ebe4ab83ae8a370b6c459448b8c02126c261894a890f165c53b448393f607544e5423d889608f220bc49b0c02130c2e6894a88072604255899a87ab116c3f6434d8bb20d344b143b1939a25844b243a98d6e1c7c5d343a18fd609b2142c6010966071432a83a104da0a142e9841f0a010e8616f8a1881ef0b5c1768c850986051c07b87928333066481581ca869b17642538bb284fb0b743df422b896214020eac2d50f7d06ce1d484c3098e2efa0c3c7f5030900563038cf707aa0e8400a8187082a17140d98cd903a9073e51280cb04fa073c4f4822b05da2bbc1a6896d0dfa1dc4379899d028e2f321a6c59d06990c060a384a106010d36303861d152e16cc30f87710de626742438bca84fb073c1158af5080626420e7c0cb13a6073c4f4822b069a) (ReplayFast.packedGroup 6 0x1a942f982a90f16046a16dc4af0fad061e2cd8599113903362ca894a813f08241af84fe802b00544f080151126005404f80cd0d36061c16d40cd802a027c06680210c0e18743bd832b0bfe245a066c09f002a2d0c30d80cd0b962e7a066c0210c0e18743b8895d0bf22e942ce88051729027e00a82db013e1b3c01086070c3a1dec19580cc81af28c46468a5a819b272453b89f90512033204fc61b0b96005416d809f01ad074e535859d14ed035e53b85b901ae27e204fc01505b60084303861d0ee21d4c30d82c10c6a027c1708a6b002a290404985ad05a618dc31a877905e21dc401086a70f220d0c3d381d30b610b8630d82c1002a0084303861d0ee21d4c31a809f14d6008400a86070c3a0b843b8409f8042027c53542e1948215a451842db802a283204fc5510569005600a85b313c5005684785b3141e027c00a80210c0e18743bd832b1232272c0d686f6844b143436240b9835a1f8204fc5b301720084303861d0ee21bcc00a89cb013e27ea05cc0b9002a181c5078a03136e279c50382d5093a335200ac61b0b96005207cc2090569016e366878300b6138205cc0150c360b0405c877306b2018a00ac7f3002a19d450585b305b6269a00ac7f30cea16cc07c87f30fba089426e80210c0e18743b8875b090e309442b82e1002a2df2170c2d316f903e601086070c3a1dc43a9861b05821ddc11284b30c360b0401082b50ece1b9c34c858501f20b823f9c0210c0e18743b8875310aa07e430d8bfe844b186c1608225039a339c77942258042181c30e87710ea6186c16082250eed19d633a88fc8eef0ad40fc8855111d089630d8021044a0b0425b82b50ece1a643fd858505c3376475081351ce108963ee861b0042181c30e87710ea60b04112877705c10896303822514c206d460189f4844b18743b8875b0b2e089432d876305a627b41f489ea8fbb186c0108607058218743b8875314161dde42a81f90569174e1ac87e285c30084303861d0ee21bcc2e9880305c227d2337cb0304b114262538c50830f0084303861d0ef60cac3bb866f030e00844808509135d16c62d88b7a85c31f7417087f31569204e2f48a909007227c04f88b4844b165c11247e98b5630ba378c12d025e00ac05f8230844b1bc428387c703f20d0c11240f9825e03e445f47e79d7204bc03781970cf73a146fe81391e05001609780f9015a065c00242db85b619ea3f0c95f036a268227fc78d09fe046c2f988a68f4f186c0e7433f85a60cfa3a1c0270e851a3612e868c8e1b1c34204c77308111d9e3b98ac28e9f12dc5de41138af6044a287c63f02f90976287896881b317e406c421d84be087412e47498946187a029c39500a51d0e00d87e8851b037c14646838e721d0a27fc7390d05018e3f382b480af018c02b422589c2089427f473f991604b2332c66505ba0b544a7466595160b5c49745b185a618dc31a802116ea199445b80550d4e06d42d88b5c898b1314223470d8ee61f82367c2d905a62a2a34dc69b152a0b744ae469b85b20b6c497466596c60b4c5c8465f90ea25044c588c3132917fe0d6871a875717d41d544cd887a13322aec5e90ab9178630c84550dd515c601d86c2814f19dc0534551915e02e2284c2e90a11152655c8c6116460b345bb45418ee614e65e38a9f056511ee61084a71305061e01082e9030e3e64497850911410eae57083aa88b700b422d43ab8bfe1f8a165c2ed1355061e2e882ca81bb1cfc40184ad17f900ee1b087a50309008606e80210b56157c10485370be61a92010c021007640bc16a89fb0076008481782d50ace27da02ec187162100ee2b880dd15e601742af847b00761524159403b81ba2bcc01d8205056500ee01d847a842b273c16a89b2807715c401080dd0a821b3c2a88af30ab614342f0855f12b214e43c283ab00620854577803b0ede1cd432f82d510f626cc4df897f1381197e43f89cf13e225fc4f743ab8ab614347d283aa8a73156c1a188b305d61de4577447b875e008222fc90f05ba26f21d7c99b120e0b744da435b8ee21dbc39687351166221c51d8a3912fe28da02ec0dd0abe186c160805d06b600821d5c3af06810d6e4ab853913cd0856322863d08be17da06ec65f0c36158c4f180dd0756195430080210ae2157c44a8665096607140488a4320121dbc39a835b14a20464225847b097a32040bb8553042a052c81c82b3086e06fc12a86b48ccb246416b89fa8757186c2b1855f058224d21adc65f0c02008430d90090ee2158c1ad89e281bb0eac06e89e2876b0d0c1da441792f20b7455243ab8c36158c06e88950756294467b89fa875703747d1877100420d6e303855f0bf227ec16b89192026290c52e844d0ece140c38640dd8ada29842b6841714ad00861ad80dd0ace277c2af857101ba0d6c33285670756008434d855b13ae2754254895915e100861ad80dd0ace277c010835b0cca15c42ad8a9b0abe03742b383ab0bf20a0c333895913b10ebe28689ad075e155a010c6650ae20d7c06e856707560d6c2f085f90812277448289df10fa06bc2ad802113a919d62d988fa86b70d6c332c0dd0cbf15b428fc5b314d50d6e1ad85710a3e15062af835f0f3a17842a8820512c9125e102898086b715c428f855b06b6196c2b880dd0ace0eac24b451f81ba159c2b883ab06b6298c30385e10e9e)) (q (ReplayFast.packedGroup 6 0x1bf43bc82b304160aac643812d074e1e7c07c88d0812b0ad403ec00705fe07e403e862f02ca36946fe86a71d0a01ac480887511a223bc47184ab0c0a199c2088a4911f60824450407d812a001c13a82ff0abe01f42c28209181e1a9c410899d0dfa31443b8876f0e5a1cd423d82dd0cbd01f604a8655000e09d415f862d0bce17a42f28fcf041214bc29883251f9206ac135807c812b001c17f80950c5e28840b28dfd06f60d0c3538e8500d621d4477821911c505960108a78827701ac7424095800e1a342c2853114421f5c003868d0b0a082404182ff0d4e157c298820d012a033207cc8ef11c611e447b40cd8cca314204ac821019a1e7c096812f005a02b40608445012a0e02066c9010b42228203ecbcb12d62edc468807d16a5030e575837280df0b5c3ac404187fe0592003c007008a04ec34c807118ea01cc1598981003202bc05680e501ce03a403782a504620554009825718f624a4493891d1262248c431860508960cd408c83cd0081025e21e810a80d704d43f3400781f2125c09d802100d637f413a82ff019a3c7415a8007181e0acc2f485f3014214dc11186451e6a09e40fd83171e95001e066813b004201ac07c8497000e0ad404b8223018609ec79a40079e3a1e747be821f1e523e241bd8006819b03e424b813b004201ac6fe8275041a08240b6852b0a66062c3a28c0f1d72311404e8f8d1d0a391409a80cd1f22042c1ed88c6819b198c32a864b19523f24066832283171804010861d0ee21ba439682771e6a09ec0c54277a2ba1bc41178ff11e523ae413b81871ece0ae41e7427b82160f2c2c78f8c82db03e4104820d027600840358dfd04ea180413d8745181e3ae4410809d1c8a0dec1d4861f1d0a04d40b6886884f704ec07c860104120084035861d0ee21ba4396837b03170d344e6818a81f303e4035813b04ea1e9c13d836d02620fb4085427b827601ac13d40f9827600840358dfd01f21e9c300837b0c3a1dc439683430f8e100c1598e85055604b475c88e1026a3fd447640f9827601ac07c804f04f70dec3d340f9827601ac01087a71d0a0dec1b9802d025a1344641810b1d7223a42718c6481c300847ad40a1823616ac070866280d704ec30d8cb104ea01ac60780a10b06143424b80f9104218043f985b312b509e632a850109f6192c6548419195e0c8a07cc11b0b56198c64383a715ae2a9c397406b80d604ec658861b0b06028407c8021053a09e4410827a853b186c41c832b0b2609ee3b483af18a109e6658861b03971a4c0ccc3690aa103e6286809702350386643804d07e61cbc07085c3015e19ba04bc5ab04ea03e42de880104b2013424b8231015e082c04b40f98b56125c64383f30975028609d8cb104ea14c429782090142303c331849901f23f2430080210c3a1dc439686e9104209ac0c5c5f90506062c22f894916961e1c45840f981421d143cf908e81d7004c13c886910da0d1443540cd8d9e0bf40578cec814304ec65882090a62028427180cc814304ec65882090a620284066c26b0187008437e87710bf20d344e683af05310286104813b00421114097879f0c02033444383af0e922232035c2b5027632c407c82750e7e14c429780c300d63f2460781c10136166c189406b8186028409d8cb1092e1cfc075818720e601aa0c3c0af039503ae0cc80c3814204ec658861b0b06143418f90290aba0ac2050c13b196214bc29880f90c3609d401090cf199218e40c38655181e09ec18880eb03820a742cd80c302ca0282189cc890e3213a20c3c7d5030d072e05f81ca830f1cfc0ed84e906260c8432183ff0c021da40c3861f05ba0b5c44c431386260c923bfc43d0efe13823f9c0210fbb0ebc30f47d789c609aa3eac0eb227a072a31cc585041218e432580c3098209d460747918b66288a1c4c38902451e0e32a83171956106427d477b895e19542c283650a5a198c4128009061a40b4367892085f3229455782f91501192e077864a8e7304ec26687388ecf1d9c2b787779876131c62747679882131c62c475b8d261f52341c6990569148e34c8c75056617d423744f186f6042c21e83ed0a45133632982bf0d061334316861509e11a0e15f8d790d05133632982bf055e18b47ee85e70bd217942668fce85a32b24168413b8b6604ea3a2c655025e068c0d2806f017e02b406081c1064613e413a8cef05391cce4f2811914a50be608c82f91d6101067068ea71d5a010475942f9946a0ee452f413b94f616cc5288919148622543c381070e561ccc80682f9027606ac48f82df112a27ec4d589e2827704ec08c89e28e7316cc53d46f7895612744cc42d1986e131c16846cf8186439221cc349156610e2353ca0d0d1a29e2271cfe50a85133629884e30d32133234dc91705ae27e2346c653057e017a341c2bf0ca618b430a85e71fba12bc36189750c8d0c96192827b84f60c8233acc1b094226122e5c6050c3d16c6495893b093e24f223dcaa315522ab44b88a9c810711ec25184ab133d01fe041807f0e890ed61da8022841708242d682b3041617cc86e420b84121ce415987d50be6082a2cdc303056105d663f817506d61f522ccc2010fa915a63418739041213fc3528c7f06d61f8a2a8c5a9056620e41ab87e289c309743e1868c890f284401d820115610cae2d4883916810b8639c8209029e) (ReplayFast.packedGroup 6 0x12e4366831b1fa503466fe8e85006e04ec13a84b902be0bfc230846d021e1164199812d0d7e3ae406884f106363c0a030c007000a00fc04280e100c203ce0e28b83007a1b3420e40e18b5230ba030c0070e9e00fc065813b039e223c44b8887111a22242258060810b001c0028029147e00fc04282750a662f7c04b843d1fe6220c0968310810b001c0028029007e1fa413c8007000a00fc17f8029147e057c04b80848053036c1b6802908ce1d3c56c846c807f00fc00285850a620ad201fc0050b0a038429881ca8067374c7a383951e89003e01f82430066003a070c0050b0a14b40038a3f04ea2f7c0af82ff010a001c2c28a3f000a3fcc096852d04ea2f7c21e853102be038418d879f007103860038585147e00147f9812d0a5a09d45ef843d0a62057c01c879f01c20c5c146880080730bfc0468df51d663c6c73f803901e60424199818d0d7e19f406886bd1dfa0c5c7a340e19fe604b439382750b0a14c42af83430f3e0c5c1468825044631ec07086fd05f22b1a070c35b13650016120827b000e0014130873f0e4a018c016825d0efe0e24070815d11a90016120827b000e09d4349837b0cf20ab400284b9181e336c27085f102a6220c0978344800b001c120827b0cf20834104837b06822e0c441800506230c44010815c868310f454384190882038c640427b800e214413d8b8302be0bfc1a08085836602120aecbc515f2057439e434589a206cc6fd8eb7026a3a0a1a0c26b04f70904003827b0966195413a8c0f066b20dc13cc4b3038a09e213dc241066a001c21e85a909721b6434480630a5209ec3be8340866b1114097800704ea10f425c82410b52191c20f855f06361e7c4458897111a1be444443258712073a0b2c7a702c909ee222843d005a0f9c1e382f70ce109062c2820386f6073a0b2c43d048105765f38baf084e2f5206dc4b709720db2042ca25142e286c0ae8a14800f001c2918084816f05940c39072812b32446de40898e66225a042c0b7012a036c003808501120afc0e7820306ca03e40108a2481f3273407c40b7812a036c04282bf000e157c05b8a251216285c44184c51435025606d8089010a0afc04a827b040a073a13dc0850056006c34982bf0d16073a04ac089000e021415f8585040a0b3c06d83b10b062cf44e6855f137228944858095142d03e650989b9144a242c25680f881b7001c0428089005604b415f80db040a07942c280cb02fe09ec23384b502160fb40988b610b7a138c052cf67014a0f3a13dc085057e022406d82050b0a0dea06dc085011200bc00d875a816f0afc3bd4089810a0afc06d81cf000e021434980b701b609ec02787a506ca082404e818509a206cc7218a13137202244854311887a04ec7c882b991a6231c21388cc84f7001c0428693057e1e3437181ce81b7001c04280b701b61a4c15f827b019605fc15c804f0f4a0614236864309e10ae60038085016e036c349878d0572042c1888031030a0d9c21e4311800e021405b80db02160ae41aa81850879035e34d80d684f709ec010831084f702dc003808506d61a4c3d2836501b6061421e813b011a3e4206dc2bf0b0a0dac29883590eb502de04282bf01b609ec33c81cf000e036c15c86ef04f6036c33c80b6864324642fc8a5d100a27ea05bc2b9000e11ac32280b6857317d415940b7810a0afc00386c3087a02da13dc00701b6021434982bf0b0a20e4322817481b7021434982bf000e0ae41578019003a0834065846f198611cc06d843d04f50c4617f87390d4d0ae60428693057e001c2c2820d055f1e9423740858d06021214ec76719050a4e268808d11d23e3a091c3951c7d023618888f9084a235a042c2b5000e0214027872506420234042804f0cad02160038085095e0aba042c085056902de41c80cb0245021600380b7053a02342c18293009e15f41bb8359087a021214ec29d057214c449a40859512042c042432186b22a2213dc3890641023604682b4816f186c00382ff099a1a9a046c08d04f608242c08fe90af9023613d82070412001c2c0808d1932042c21e85ad016d0236317808d064902de25a8355016e2a22192c37b064306cc2688f94863f042c189c79114410c46211842911b50ae6055858512690abe3be8470853b0a4c003427b84f624d2149c77d08dd09ee10485850157194c05542778f4e235209dc13b1bf909be43b887110f2219443686070821086608581ce8333242c0838a1483171684347416d815616020b2c26f20ea0c8a07bcdcd1e360e5478c40cd8f3e03aa050cfc90835025616e85ca810b20c4416881d100e1f24042882e810714c4061406b81ee2782034cdcf1e460e54792406581a60a4c3708064800f020c003806b05fe1a0c34c8c7500e60afc15989810cf2154c05780e70d4e059411881cf043e3d2c78e8f350e0e01a4794408380d6011400386830d3231d403982bf0566260441c80af015a03940738585046216ac1818ce880fb1a8430f406b800e0bfc03e82af02ca020c6fe86a71126278452787e7026e01ac2654083800e01f4157816504ea0bfc2c280950d261a9c0508083181e267441080cc8107020c3328c510b0a164c4108199107103e616e8c50814301f415785850b0614344c0827501f20acc2f480a081f301f415785850b56160c286811b000e0bfc35381651302)))) (q (q (q (ReplayFast.packedGroup 6 0xafc3498003000e0c5c067843d02be0334322817d02ee1b4481c89630f3e00e444140cd819a17cc156853a819b0acc4d1820505460a74304808b8b06217c29a40538966140427d80ef006f106422040078006001c01b84b30caa0cd201bc08b000e000c34982bf000a0344156820d040a14c4295810d087a11d4809809706de047c1938e851f2237f47c4803700a5022e003800301160714259865504da05dc41b819f019a01860308b82819b0514159408b8006001c34982bf000a10f406882ad041a0814104829d0b060e2444182f9023e088c18681c31d0a37f404c81350fe203aa030c6b51901001e00182bf000a404c0038b8303960182003c003087a0714259865504da069c27d4003800a000c18580070bda178c00486eb005a326a003c003062e001406680070116048409b85a90b7a0fcc08580d30026242a09bc003000e022c09080cd057e0862090c3ed0d95022e00380cd00061a4c002808b09c209746078b4119b6117486785e510be326c1eb83e30b8d040e47e834911c902de35282090be61b7a003c0cd0d260afc00280cf016e001c156820d040a082414e822481a740e4454847e800f02dc06980cf019a000c1858317057e0bfc61785ab0f120acc15582a9108e056c00380130042246a05bc0d3019e033400180b70c8a30bc104864a81a703340698389000a1a4c0678679055a0814106829d00060c5c15f82f881a7033406786790412192c00140cf819a0afc002808b06da1db421e8218800f001c7728f0305923a1205bc7830879022e06682bf040501961c78ee0800f37146ed8df51b5e37446e68dc9019e058c0454003857e0014068800302ea001c2f582450352085c0dd817f00ca0c340048193024208243348cdb03ce1acc0f18b93036d01960108245035207840b0891a800f05d400180d1055a1a4c15f800508ea001c18d8065041a08143348c0f053a02dc34a84e30216047c6fe8f4b1d0a3ca47c48f91006e10140ce80530a9e289450a88831216113c3914065800e0c6c18681750006034415f80cb00ca07948ae80b71f6a1aac0638195009603aa032c2bf0196001c18d81750006034400287ff039e034c0988fb50d5601941c480f9809e030a032c06d061a070423a84ef07ca055403240d389c6042a032cdfd1e963d9c7948f8d1f2a3ae477280d3081a050a003c175000603441568693057e001417f8007041a08141048669181e0a740fe80650ad603e408f83971df639ec09c889681f336d444b8a45020e246a032cdfd1e963a147818f29006e04e41328065111a21ec44b88610b4205ac28440a1891a37ca04ec09d16a1001e15f8007019605d400180d1055a07e434980050ffe073c6fe8e851e0604e4137816102d23b947229039009602940f281fd10be043204ec139026e392a003c17500060afc00287ff000e006401683730405001e15f800501a240a40ba847521ee1e7c0658dfd1e963a147948f031d7205040c1809c800700140c6876d000e0c340018103014218f42f586b1001102860688103041208141068003031a001400381c1055a1a4c15f829d044a0284299837b01f1040e00182bf02060486065817e820700140c6876d06da000c15f832501a200140c68003000e071c3ae81c1061a0afc05080cb02a201b481c86ab049e03ae7a58ee51e6a3d9c7428b931c89000e068818d000e071c3ae830d0396082406682450352085c0dd8193036e079c0b3800303c5033606881cb040a083400282ad0d26033204ed0490241001e06880070412001415f82ad041a02741088693040a0a740758225031a19541918ca905fa1b3c65640eb800a1a4c06882ad000e08341028209013a0844066c29d02c9001e0c680050eda0afc1b681cb039e0e240688991057e00140c68655064640a40e58693019a08040658207055a0bfc00390390eda0db47428f031bfa04e407540079952032c003845d20a6040a003c76d000e00c42898276819b063432a832301a21aac87b833d000a1db417f836d209e0332003c36d017a001a0c6c0d1055a1a4c15f800502ea063413a8279041a0814104829d04f50be608f867b11050a76286810c84f310f4030418d82ea034415f829d1fca101c0c682790412089608580f8831b034414e818703fe3f94186800508aa05d415686190a26314c112818c853b0afc0ba80d104f2082400282ad041a0274108822504f7025c07c42118c76084213cc17504f2057621e815c84f3001422a80d1055a18640c6417581a20ab434982bf000a072c10682050a5209d40ba42779122170444941cb857e16120c6c46f0a4a013c19d406186da01820bac583021b04341ea803081f328942b580f882cb0afc2c1415d821632620a8c23708fd04ee2cb859514d9043e016837282131abc0ba40f381e6108c2148a3281e7299c2128a2c81a30014042c8130565018e23586450a7501861c48164800f3be46f381371d510016002800700e201cc02280190386039c01fc08f0aca0c8a002c68d000e001404284b900c2098401f83570db2018a01fc00700c2098401f8f5b039e1344641829d0ae60b42030c085000a001c0798061055a1a4c0038085097200fc002815f04ea038406885a9022e13845b085bd06363ebc0a9812f0f3e13444748dfb1e023a0c7b281511e91034602780cb018604ec068827681c3) (ReplayFast.packedGroup 6 0x8d41168241078108d62548234845b014c11286fd0ee20dfc3b580c1048e08b4120c34b046b0a14521422d87c2107c5c142258dfa1dc4300818f018209f422f83e9121907ee4dd8287137905a602989c503f61c940298225045a05a4113ca1905da089a116c72503f608940298c5105aa089e1428b7c84331c9429c8224842f243452489ba83f7014c3b5414985422cb40a441c181ba25dc64e8b5c836f0e8c27b41a185da3212073c0e704bd06762d5825e824304c456e837d082503ae0d080c480a7014c06cc01505c2000a03ec05309fe014c00a8003130216ac1b1835d0242321c3f6823080a7014c00a800303820aca029c61b0e6e07ec029870d00420acc37e87710de6022441080c9093a204c03e40c993b6296c4e082cd13e102264eb89bd13da0b34520405380a6186c0108051059e0054001855b03f617ac60783af0d2a314438f85b90df5014e392801480a3014c04483af00a21dac3af40518c6612640c78acb0b7e0d0c0cb80510d6d030630086fd0c3e1dc411387bf07ed02260298015042e1a7c001406390423142029c22500c6014c159808501b210b432782b705d60224152808501b210b432782b705d60b0c3398b59045a06dc17682bd019223741e280ea8113254c5b38b690f0e22ea029c063044a0acc15485f50112000c2b8842d010a014c2fd80c080a7202c15b82f100a6254c45d8b6910562de2044c22505660aac56d82f5025a0b040444063844a018c32780850566086400181c10339018e11282b300c60862113c9c50b4e28ba112c235044e0acc11a8015000617d415485710c02089211ac2b3002a085c031c5f305560aa4001878b0bea018a116c8e7182a0b2c5894227831e1dac1d7875e84330bd4160829b043108963b583af0c9a1d8a10cc75515b63cda0cac2c105ea30447a740538386014c4d48999128a263c4bd85fb05da1a8a029cb5900a617ec148900d032a2c643ac8b1e832b0a9c1768301032a0af2029c0531652313c3bb85d505da051c37a408981123a7210bc8210c020084108c18f0fb9074e0568a84827704ec0e941fb8b5207ec29b4203829601d412d41e1867207820fec4430b7507ee217858283d307a428b41f58f7624fa0d4cc1302322c4204cc5990061012e25b8a3f035205ec02580ad05ee1712025c0990e2a012c5e341a98d561e3203ec0210bf206c403e81f513aa289c4dd8a31054e06a416a847680fb271c16a807c83eb1a842fc81f503f6278c10a86b883f706a415381fd05aa07ea0fec9cb079a27220fdc02100f907d652089bd13ae28e451b850b077211441db41e593da27cc14589ea83c7312c24488fa83c30dd415941cf96ee254422388b88397181c1538728838f109c27341c38386266424f897a838712b42508bfa838315dc2a941bf8be61ed20ddc5a10b3a27120dbcb19128a1e1c45641b1845a27ea0d4c44d174106760ce8a7914ea27944fe8a53148a29ec28582a7089617f43ed41a7852a0c5c0cfc7a90a0101ee0d8807a833b067458c860f165d06763088613187903060608c4f16fe051c4d44187830e0c8a026c17b009a264a0cbc78d0bc10656619811911e506362d485f30fc60da429d416b895e05ac499418388aa2b0423741818f561e8c3a387ac82ff04e409a8ef710923a9a060cc5f189e30ec47f83a51651023604682b8806f0304596803702a105d63188e668183287c0608b6c82d72cb40a841438cea12ac24e8996809b01340a14169961a12a4580416795a62b920b2ccb31b6d058e25487b681932dfc47f8b29135630ea04ec0c91ecd021e10984a1010e0ba41768946812b027404a8db682c304e47394039807236ba0adc1970d2105460cd81c90a01022e0458f5c828b0dac2e9400585ea00120a1c17b0132050605682f6826f13b427941318da60bb45678b3882470d3c1c68f7507263daa090cc4704b1047e37b8c1d0942261a086cadf05ca0ba456640f99022089c41440eb96d207d455740e18f4a15c2069c4db09f103467ae8ddb073a3d9a067cf631bb60e547af400586620012066c67f1181022e6ed83911ebd001626888e91ec9000e0028003007f17bc00ec6990565001600280030d3201c400d8073015e011407382b30bea17a4065822f015a039400c803f0606007407480b118ea1a4c15f808b02120cac11a8c7b002624944918711124d032e65a825681170afc0018585019601cc05680e701ca01c400d80af045e1d840018073015a1a64159804501ce03940388019007e0c0c18780ea808318fc31e8009066e0102042c6bb0e26254a029c9a9189e2dfc4b78b288007000c002c00510260ac201cc1231c81001e0e281e1000e09b432c8216800f06040c181a9207206fa001c275000e000c01c81310caa071425c850107e2320201cc007000612e434982bf000a00e408b831b00a60d5c1b487e3007a05dc15983ef207214c43cf810b1105014e2d484b906560ab4106820502ee0a7481c808a8073001c00182bf0b0a00e418c86dd039e0ef4260810a807300e415f80070006032c2c2800520263d2c6fe80e101f20bfc78e874303f6088c79a4039857e0902003c003000e0c5c18c8053000a0afc3498003019e001c01c843d062e404c3938085055a0834298829d02160be201cc2bf0006001c06780cd0c962e0c01c40cd84122b9c3f44039800a)) (q (ReplayFast.packedGroup 6 0x13640978720807331d40018ff3087a04b47e4879f0071027600182c10066051414d8c7505ea32640348ad70796033c3a1822318f6162404e40cf8066000c63a82c1028a32640348ad70686189429380cf06ae06342fb8449026e146c06e83d90d5a12ac2d98916819f0a6c393822318f619aa034c2f500d2033a0a2cc75028a0d9415985310fbe0572019c03300060b040dc86990382075c31381d483af1a6408b843d17ee14bc0eac37b1931070634c81c08373000c019873705660bd429d82ab0c8a04b40dc8c9901160cc4209813106fa37ac41f8e7a806700cc1068205055e1a640018c9905ea0752046c79f110500ce0018679011a0bd40198ceb19320756045806984260cc4209810d02620df40838e7a8067000c03482c105360bd40ea82b3130217cc15582230a7604b432285a91932075c019814b18f6162438441d7994e2c840a841d58c82189c29e41cf85ea022c0e3cc7b0b1107061358c988373052c3cd8072833f067c441411b8e06226a07bc8630e06219a046c6af08e501a635282090be6046a01cc147110500ce0e6879f011a339c77e400f82be1464001879f033e0a34034803301ee00e40eb800e8353274408c8a04833f286c4e989ff13d20cfc50b407b9156233445e88b100f621a20a3c881111221fc4458895110a221c1698451028d03e607c885c831f27141448a6c83132cd477f85d11de105a644a887b051222020acc3fd0879051e254843e828712bc0cf40e1835a262206ec71f0b4216544e440c9819228ec24e8a548193126c3b2406b911a2224448888300d62212049ce090c62090c7354089831208ca035c34705ce0c1202ec7e506ce11ca02ac48f06e211ba025c015006b0084001801f006a0144025820700aa19542598b8304c210ec7ea8c8104aa09440034055806a014402582070402007c02a87730fc9015601a805103f21bf43b8875310aa0152025c03500a2007c030801f006a14643b5805103f2102c283804b00a900d600f805d0006024c2d6823909720bfc0af806b058a09d4366864706360c7418a8e391bae3ce401a8f4e80df024c32a8fb5038a143a035c5ad0972369c7ad864706361b3202ec01f0006017432a81c50ee9017600f86fd0ede1cd43b886f30ea6000c02e85210a8207e442a8a4f01922994449897f13c1017637e87710de601ac02e85490946120a035c6fd0ee21bcc044877100d601bc0ea85b313f101be25185b314c901ae2d989c8806b099c01a401f802a008400f80dd0c0201ac3e38343000603840a185210dfa1dc42d985970bf6051c03782d1193a073a0a3c943131a21da0a1c6551f6e1b0a070c06b0b66038437e87710b2e17ec0a18c9d02d1038603585b3123101ae00f80dd122e01ac00186fd0ee2180432a8fb51f6e056481080e1028e22dc2448b6281c331545b78c19095606e206ec0e101ba16cc4e540e19392037607086fd0ee209f425080dd0b66297206ec0e10dfa1dc413e84a105ba007c06e880f0932000c21b8b1d05da2a5c25e869681c31bf43b886f3120e038448b82cd1209038649785b31261037637e87710de6032425087bf18a2165c545406f80de126c25089a080df31242538996803f146400f821903f607e406e86350a32007c03785fb0c021bf47dd87710a0e070206ec51903f607e403780e101ba0eea070c519032103760fd81f90842037200fc02103f607e42d1806f0c021bf400f87790a0e0bc406e89170e622dd445b81c7170901be0378219002a000c03781fb0bf2063c1008207032206a40708815106a1f2c4b7881e835301bc0fd81f9032218047dd85db0a0e2fb44bb81a911b1063e0fd818f095e07e43b586fd0ee21d4c1e083430d8617b45ad418f80de17e437e86e9031e18dc10b8416831f07ec0fc876b031e0eea037c0150042089430380030b4607ec0fc85f9003e187428387710ea60f041a1834b15060eec3328201040e089c5b980e11096213c3e7806f104d089e4c182d716c5089600185a303f607e42d883bb158a080410385a30c021bf400f87710a0e1d4c40c83c101c20d2c58742198ada28ca0fdc0510029078e00d859882df05bc0014113822610ca004c63b0c7e13442808437135a002421a84c88397182c22941a989561c8a0b7c6550fe9035e17f867e818315bc32e40518042000c06080d70a8201442d981e280a3030406b80510006150402a40518006150402986fd0ee21d4c02881fb07f216cc0b782190352334c5838b5f19ee2fca0d4cb65162206a417681ca84331d5c5c18a19150e10d416f84cf074107ee001854100a606443008285185a0fa4605405594ca28c402a8a4081af014c0c886fd0ee21ba42fc80d700a6064419040d78b66035a0f1c60114860fa451941698c022dc45b28951091222e2060c02101821bf43b78fa900a629b42d98168834316cc62e416998b62c945bd81a1189503060608053145d0306029861b018205a404881e313ea1cc42d989a483c7269c3988b7c82d303040298169050a089c59341698182014c0b481e303cb16cc4d341e38e6227d20b4c6011846078c4d240c180a60642028c0210006086402881690cb6014c30080c103f60b540f2416980a2196c02989c501820b544fa40518c361c940b4809100a105a6029876b02d207ec112822d050a28ca116c053044a1bf43b887530ed6) (ReplayFast.packedGroup 6 0x16e0d58609009901060a581ab00b6194402e80470d323f543d980a9015e02b405880e90286010427c82ad009a069409484750c2e2a840f086ab04720e0a02ec05b00ba328400e804c80bb016c02681ab19d613e42c680fb0565016e0d5891f19c9016643980d7035e2e62026cea3026639ca01ec7e1035e02e45ce4039896e40444288459009900ce1af8408803b04b40978019015a3f5200bc86f11d5003e00785ef05661a6413a400f80060b040078615002e14342ba801d055a3e942fb401d8aea01a200bc0030582001400780170e9e00740e88615011a013c02d820f018e07ac2ac401d896e189c323874f2022214422b8459009e00e41b8401780060b040078615003a0ab4372801d055a001434c800305ea005c01e8add006606940d98f64807b000c17a8c11011500ce17a897d15ba23c446688b111a622ac46588c9119e22f425182d30b3a072a00bc4b3002e04b40978a8d02a5005e00182f50d32005c34c8032803b003c1598553000a0acc15580030582189c00e80db0052191c01cc3f502f50076001800505660aac096809500660bd400bc08b06622b5408683491bc605fc73b400580060b040078615000a18a432180171f4a11b200bc0030582003c30a80050c52194400b82ad0d3213f401c86e506f5001600b869900060b040078575003a073401e80050f3e04b45468019005a0152002c003000900f6001801d039a0b040078575002e0ab434c8039007a1e7c096812f01ce1114135403d8aea1a6401e85cd0f62000c0e68ce300b900f600185750c2a081c27581cd09a223a47bd8f01020616cc3434039800600f200ec0030582189c0078575002e00740c28a1108ae12bc027864706e20fb40b54037937e28141448a50803b000c160800f0aea157c00b869903f20bd400e86ab0b9a04b43d8881b0066022c0988ad5021a021c21c403385ea2b744788882803b000c1608627001e15d400b82ad0d321854103811709d60074097807b151a02fc05686450bee052428a85d8803b000c01c801d0cee028c135401d85ea029200bc00f148e000c160800f056617cc154801700e602bc83986da802f000c00b81cd05660aac09682f50f3e0cc46738ef4802f00cc00182c105662ac4155812d0bea189c00785750abe185417a80370536005c0f980590c8a16bc03583ed003901ae0a88b2d09ed0166001829b15620aac096855f0c8e12c407f836d01360cc4135841f00b23f24035409b8f3e026c04e40178a362b7401c84b1002d00de55882ab025a15d4001811706da00e413580b50c8a00da05acfc9014b1e7c198808a80730db401c409d85ea071c478406b91e21c7407b8876802f1e044be806b002d01ee0d2893680d70a6c035841f00f60664739407b8236234a035cca7033606ac33b85870cc2103c63e8a98803b0fc40e74017917a2e345c78b8912aa2e2c2ce823c801f000c00785ef003a0bd40c981210435003e00780030582074400780b3000602d41798025025a005c0388027043e02a40e4879f0301017677b8efb0722372201ec1cd15ba1b5417a8ef51bb639cc09c80f500f500e644189d3142e02f408c8ea6806701cc67580ad01620394069400f801e000c1608581006600f463a8039009e016c2e680c31932036c04e85e700a9016e156804f0402036c014805d0dba188c27540398066003c01e8c750b02000c1608039019e0acc155812d014a016c1b687df00d502962c08c75056617a406d8003013901ae079843d1bf23ad40b2813500d6223a04ec10b0c521074328809d02f900e62c0800305820acc155812d0072016c1b687df033d00e614d8039110500f6019800f0b02029401e409798ee02fc8a0403d8b0202541bd80950b0200f204ac14b00e60acc05680e517e100e64dc85811446274c4ff8a170ac20a2455d4033801e160400182c1007231d464c8095009e0ab4019836d018613ac2d686230d820fac0854033812a00e4027800f193231d42c0800305821f7c01982010f4a042c247843c8067000c16087df0d5604b463a84d1006502560078c99019e00e463a858100060b0404b836d0e86039c096810f012a030208bc6511f69043e0e6865109623f4c08b40e78032043a060c88701ce2224448888f0182225208bc587045e0a6c0858ad7047619aa04bc58100060b043ef82b30756025a073c8610956221a068c5fb0bfa28f2067c13f0ac229ca01cc00f0b0200e4052c69903a9023623784730bce190c31440398b02000c160808d056617a41558629025a190432881cd0072052c073807280730bd401c879f06620342046c58100060b0414d808d039a0acc0f780a500e603a406740a5855604b400182f50b0200e4052879f027e2242067c123193102362c086510c5217a4159403d800600e617a8add1ece3d7478b851d1bb500ce0e68721039a0232007c039006631d400182c1001e08242d580b70926053c352820b0c4e04b4154843d043a3264146879f0525003e01c803318ea000c160829b001e01a42998bf71932042c20e843d007a027603c854280d31cdc15985370bd2210a007ca3f18ea000c160862712ea14c408b8bf705663fcc21e8c9903de04b40078146807300cc63a8003007208242d585691302087456b8069193100e60198c7500060b040a2809d0a6214cc64c810b00720fac35481cd088a))) (q (q (ReplayFast.packedGroup 6 0x14401d89110c9a0b743b1403b8016001c0258a6101b2270c2d08033007501464e185a1023a00ee0648cf30ebd001e03080bd009600ec06c80070fde244c0288a4b1f4e1dc43968787090e28f2028c04b01b218040038913017a004c51e813b09561a3c4fa403b8076008405e800b009601444e281bb0dfa1dc4374862100a6244c37381c509662a1c51e8069097a02ea029c04b0bf20b740528cbd145e047451e405180a6083405e808b00a207145958b828117156c04a40518c0202f416d8821042100ee05e800b0c36022c08e80911042014404c8205007616cc3fb4099809627144898acb12c1022e010800b011616cc527408b8016012c28f86fd0ede1cd4030808b118601a2045c00b011605bc41089d713aa0854426408b817a15dc045406f8936026a021c973157100c640d8298801303644e34007800e052c64040078d1a01bc0038051001616cc53c40078012001c32a84b31675001e0038be08013000c0188757038a12cc1308a870086133c0044031852a0a5c3ab81c50966198c1298179170600c45434047805e011a01cc8a7013100a6428874f202200e40148a9f0a99028e3cf8168813f37042468dde811309ac1d68312806700cc05e405980823bd201ec03d0b720162040c6150ca2030a034c00b0b66296a032c2c704c5013634c8c750a7500d63cf8060806310640754001813e00cc00087d910221f44429883b01f20202000c35f0212083410280010c8a1f3450e402583ce2604111401f87220c4a009c69d06c20d7c22a90130026009405480b31faa04a439280e9015202cc0e4802502520b040ed87c1003e1ee2009c0f3040201a4809869d06c20d441af834301b614841c5845508ea00c454f85710306405c322864301ea14fc30c80a3151e2af436280892072049c25e8fe709aa0b0428184d707ba3f542c884010abe004c01a80ab03ca205c2158065070e035438b8681009a111c0d040ab98b623ec22389a4802719340fc87bd029a1d447d4873b002603dc4d88c5701e21252009c013015503de2d98b870f422cc207ac0f304021a741a8818306be036c22a8a9f03d2185c16090170c8619142b88069202615fc07a8203076503d6124827f030e08c2079c1970f1a148422a81fb0dd6185c50e40698d3a204c1d1835f0eda0ac4060806901460f8c54740698582287401a806881d3185c24040db8bc611542f785eb0a49035e30c845a80ab02bc8b4402d88aa1bac24080fb08ba00b400c869d0a4a149c02a40d38016339c0c440cf85a62daa066c9bb0512280204eceed1d3204cc736403b895e00ec239408783b60182041c00f0c5901f63b984870071018600585b3112500462dc800b8016283c00889e28017002c53d824d14a20afc4f188950e7e2e5a005c9e30d0a1dbc7d48a5d0016299c64282ed13f5013e07d812c808f009c0f140438632069a011c04f0105002e4f1800b141e004600888948017002c130802314f6002c0e28655006a011c536877500a60364030402380160afc130400b912a002c53d802314f61a1403e87710b6e0c82011c01f14d9002e4f1800b057e02745214011804606d40d68a671232010c52180110dce2942008c043148600441258795070a0ba4067874a8087008c0da8a67035a246425981ab05fe010c32884fb097a297412587930c4202ea008c08700222942043c023035a24640da86e714cd008e0438a5101ae299c0118a43019a034a06bc0d7097a202416989fa81af035c0438a5101b629ec60189fa81b712cc30b865100ea13ea06bca5d010e294448c871b0dfe1cb43b683c91485034e3cc90131231033e2ef8ae2810f27ec02bc307201e1e3a021c01514f5008e174860d08c2299c06481b5019a1b1a008c4c714b9002e2fe824d057e2944225861314ba230c177800b05620a94140400b819e1e5c281800b14a2131c1258a0f0ca6000c15f8087056a0ac453985f50bde17a428284850af629b2005c0cf0dda17743fe87f900221cac011874d00860cb4082824d141e3fdc2a3827303be002a008c0cf00220ba41268a0e80231cd406786ed0f2e17742eb844d0bfa1ff464282bd0576299c088811503ba034c11f80d71232036c0748a0f0022092c189805b0a8e105413980571bb503a60e28b8319d62c1206dc23f15a212f412582bf141d035e0678705057e17fc50740d39942230c52840cf8ef23e8c53d40c3818618aa008c01114ce2d1404a4011912a0ba406690150f321e5c48c82f12026004452140cd89862972061cb451942003a060d0170c86049205ec0030029026e3968621013502e61a98784814b0b7405240b58f1a1baa03dc57500f502ae4d88999077225ea052c4ad0b4e0a0a051c619193e178204ec77d0309026e22683b4812b022c1ec4093825603f4237408f90662adc2d08c60811716e42d98a70810f0afc055407b8c2a18a201ec03d1189016602c80cc80eb11f423f845d00d901ae0498174809b0e54026406994d616cc5364067831e282a002c4550bda179c033857900d2073432880050c5901a625b81d880cf179c7ff88410399013636b8066808f000c160404183563d3c02082c100d20c8c0a5808f0caa013481c801d0e3a204c15980471faa03a448881ab1fce137a034c07505660134409801c808301047a7405b8d320252020c0410296016a02ecfe708fd) (ReplayFast.packedGroup 6 0xcc26380d4805740b4032401f82021d0200dcf631bb602947af4015803e00540578221005e037c056802b004e006c016800f0fc6081404e8129000e07dc02e807704561c9c0444077840a02bc07780e3033a08a200fc581002b005403d801f101a0134233401fa05a00d400f4015804e00ac00d80770126027c31d8ccb0126009c015801b00ee00540f68558802b024c013802b003601dc2ac80b1015a024c04f809b001e01a426b80070c8203c40798643015e00bc00d83df03fe20340408d7302b20052079c0ad02ad03c606f80930056050404f864302ed03b604e802c81bf0394076831f001e037c015806d00b9037e05880ed01ca022402d880d0a5a1c9c06f802f1ae63f7a019cf8f1bf602947c3402180660082040c0330b69010e01980428013020400440eb8066118a074c03312e5001600480330009025e019809681bb045c00440db806606a200bc033002d0236046800880ff00cc03f40d980662faa06ac0330261034e0198150819b00cc33b40cb80661fea061c0330b0d03060198ce4817f00cc3e240bd994a002205dc03310dd02d67ff8008816732840044079806601e2055c033021902a641e8008814f1aa400440a3824a0022050c2690011027e3148008813b189c004409b8ca20022049c615001102460198a04811700cc501408780662422041c033039901ee2ba800880e715e4004407180660a6a037c033141101ae2bd800880cf00cc4f3403f806600fa032c0330c91018e01982f4809f00cc17a804e80bf0fd40b9405b800e003e007802c809f30447b1404d805a001c08e800e809700cc05340498066274201fc587228100f64de85a5147900360048221001a17c427a4015802a00f401f8049011602a46e140499ede123476a403f8132024404f403d807a02640488de4807b37dc0458f76802b0284138809b002900e645085b31145000e00182f4805b00b401ac033182100b6019802c803f3d747af801f1bb500ce3468008805b0bd47a740198d060024022800305ea003c34c805b00e201cc01f83d11976001c30b8019015e02b40aa82b30bea032c65b80210e3a0efc4814021866204341098589020e01aa00ec013151a11b2009c0090c861a3400384b5095e12dc034801d0c52179c30a84d1039a004c010841f00920a7c3b5803d005a00cc2638f050b9e3bba019c0090d1a07341e184c7006634a40378b9c8067131c694880900de2c8a016ca05149a16e461b8b1705d20192010c0090c86007431485e7096e004c257868d0536008200ec0090c86017c0038035003a018401a858b006617d422c84570072002425b802d096a1a3425781cd0226190c1348069000e0a6c01b809c806700cc237403780121dac346803700ce17ec02583c30b7224b2025c0090d1a002c67380cd12e6109c0374035801200cc23784590bea07c43468645006a01fc01c403580121a3425b84af039a001c01984b50112074c049806909b211bc0ab81f10e1e07f405180628067002431284b7095e00b408980070c7e11a4248801308ca0acc004868d039a00d2016c02d006500d602780348067002402586450c8618b42f2804d000e12bc26884b5009201ec34684b7039a021c0d1803302ce3d3a025c0090c8600b40b6401380121a34322801308de12d40038061009604bc02380bf015a45e411885d880970024257868d039a1e7c81284911fda0082024c009022610f2019c0090d1a137c0908f528027004c1b0846e802711bc23684af091e10f4004846d009212dc25786430032001c18f80830012001c3468625002500b6003800e802704b40094021839a034a00acee31f2612347c54007802a001c0014015805a0652009c1cd010d001e80b863f08aa404434e869f002600b400386190bc211943c64007800e17ec0108343023a00cc025856310460b8c00a828e815337bc2468df6805b185c060802d202e18fc34e80a90c2e11540098465016902a630b8113005a0302050cdff0142371a004c00b0b660022052c3950625026e1cd831281330e7c189409187320c4a045c39d062502162148312805328fc014400182260002037c49b09c900ee2f781bc80430654010803b023a000a031c2f500c6059c09884bf1e91018e79d8ecb091a3cfa029cef1065e3b9c2a28a4c80a3130c5cd4007800e29ba000c0070001012e0038a748077001c0e14033800e2112010c007023d00560038084801329e4003c0150012036401983af017a047400384dd0066193401080d900c50056004804b13ea00540258913000e02f408e8a2f094a18040c8868e802b02f408e804b0fde00a2004c0070096002401d891313ea28f430090090ee2014400a82d5138a01bc0344015800e1374064801480a3012c0458a2e807700ec05e80510ab606c2028c00713d6014c005403b81b200ec16a80511376022e005800700a7109c245806880a3036405e855b0cd500ee30080d9000e1374064802101ba187a004c04b02be00241d782d701b227d2004c00709ba0324025800913ea03643af89b50b42002a004c00b000e13740648009002b04ec3af4009800e002426e80c90ebe167c01d855b0179002600384dd0192012c00a8a69001218040c54015800e180c2b3801515d900ee0258a2f01b2208200ac13b01b20372003c015017a012c005800714c2036430089c30b42)) (q (ReplayFast.packedGroup 5 0x444007866d02ee12cc03484c300dd002601a8007001a041c0058011002640e403181110bfa00240bb8499096601a425c83d3089a3bd40da89f3138628b416980b702c62982004c905120e183415382bd070a1c042dc8307122a0024060401380221e7c031803500b200460028094801f007c0518848801b0004003800d016e002c0688a3d0002167404589d705d2018c4f6800f00ae033c51b80b30191003e09c80411bb50036000804f00e202ac0318f3c800f018c01a8e72800300d4003800f000e003400080a100222932006c001001a016c009847308da0e8c054400d801a005c2578001000e003c026807d002a034c0728088802f0034031802f000e1344385400d801a001c2688007003a018c385400d96120006321847300b60d840108015000e007408e80010c8603b404d806908da13442fa82b3041e031c7d28027005201c401b800d002e006a010c05b0c86190403f802106c2011c55f40218c8611ca00dc0531dd1005600a808301b204740144015802611b42f3811d000e026c05a81b700fa012a002c00500e6016c002807307a2005403d836d00610056002807307a209d4016804d0036001403983d1013a009400780030106033401f80c301ae01a42588379033603740628661002a08bc05383af00e6164c6b983d70686008c01580211e790096016804d000a01cc03d803301ce01b404e805f0dba008c03883d10006009401a88f1077e00e2019c00500e60f44018c089003700140398237012601d400d402b8f5e013a00dc00500e6003a006cf4505f63d22002c093013e026c0758005008e41cc04b8083017e007c320803b0aaa229c15981bf02e20ca2002c093013e026c006802b000e01e426980690106190c046846d00ca001408e8045083a006a00fc09b0106190c065400d8086024c04f809b01920034024860d006a024c0d586c90d8e024425e8074801b024c04f800d0136020c05f801f019206ac01889bd13ae00f406884308063024c04f800d0136020c06481ab12ae024c04f809b017e007c018881b0bfa152c20740318bfa00cc18480310dfd007e321863b0c82024c05e850d00ba02e43e1801f03e9010e049809f013603ac3f5802b019206ac51d85fd00d601dc02a80430126027c04d808f0861010e55c804305d21f4c2e48f4080ef0b644e1406b8126027c04d806e80ab2c8c53f85a11299013e045803313790036049809f013618ec0278055001a155a027c093013e0f44038809b00d6013c005808501d101ae6e98f4701323d2a032c08d08da264c0b8800480bb01ac28840178122005c05d80e080670a24005402f8026001c0ad401b8036) (ReplayFast.packedGroup 2 0x2000c039809480070064001803500c202540028ddb02c23bd2000c06100c60024006804900ce00d4000813d2072003c03783fb00d100060048049054e001c0058001001f02cc06d8ea280030004064806f00d20a9c2618051026619b2005c007001a041c00480870092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29365 : (runProg 6 (evenMask 217) (s29365,get4 s29365 0) p29365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4182 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),(R (R Z5116 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1977,(R Z5739 u117 117),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6889 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5220 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5918,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3359,(R Z7165 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1608,(R Z5458 u91 91),Z1608,Z1608⟩,⟨(R Z2506 u108 108),Z6252,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3616,(R (R Z7483 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),Z5015,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5577 u93 93) u117 117),Z1787,Z1787⟩,⟨(R (R Z2715 u84 84) u120 120),Z6580,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3873,(R (R (R Z7819 u44 44) u99 99) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4392 u93 93) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2035,(R Z5770 u117 117),Z2035,Z2035⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6941,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4780 u76 76) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5262,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),Z6012,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z7255 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z515,Z4924,Z515,Z515⟩,⟨(R Z1655 u94 94),(R Z5488 u91 91),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2582,(R Z6324 u99 99),Z2582,Z2582⟩,⟨Z3672,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z746 71),(R Z5039 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u44 44),(R Z5643 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2787 62),Z6680,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4590 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z5814 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z7027 u44 44) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4833 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5303 u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2403,Z6092,Z2403,Z2403⟩,⟨Z3472,(R Z7300 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z603,(R (R Z4962 u91 91) u117 117),Z603,Z603⟩,⟨(R Z1706 u99 99),(R Z5516 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u55 Z2619 55),(R Z6412 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3739,Z7703,Z3739,Z3739⟩⟩,⟨⟨Z794,(R (R (R Z5065 u20 20) u84 84) u109 109),Z794,Z794⟩,⟨Z1894,Z5674,Z1894,Z1894⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6771,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4733 u20 20) u76 76) u84 84),Z141,Z141⟩,⟨Z1129,(R (R Z5172 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2136,(R (R Z5847 u117 117) u120 120),Z2136,Z2136⟩,⟨Z3322,(R Z7077 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R Z4862 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1554,(R Z5434 u91 91),Z1554,Z1554⟩,⟨(R (R Z2475 u44 44) u64 64),Z6180,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3547,(R (R Z7388 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z653,Z4991,Z653,Z653⟩,⟨Z1753,(R Z5544 u93 93),Z1753,Z1753⟩,⟨Z2667,(R (R Z6480 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3829,(R (R Z7783 u44 44) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1950,Z5700,Z1950,Z1950⟩,⟨(R (R u57 Z2948 57) u61 61),Z6858,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4214,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z908 90),(R (R Z5120 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5744 u120 120),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z6897 u44 44) u74 74) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z267,(R (R (R Z4759 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨Z1197,(R Z5229 u93 93),Z1197,Z1197⟩,⟨Z2304,(R Z5960 u74 74),Z2304,Z2304⟩,⟨Z3376,Z7176,Z3376,Z3376⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4908 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5462 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6268 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7505 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),Z5022,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨(R u55 Z2723 55),Z6596,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3877,(R (R (R Z7828 u44 44) u99 99) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5139 u20 20) u84 84),Z1044,Z1044⟩,⟨Z2047,(R Z5779 u117 117),Z2047,Z2047⟩,⟨(R (R Z3118 u108 108) u122 122),Z6957,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4800 u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5273 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2365 62),(R Z6032 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z7270,Z3428,Z3428⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4928,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1663 1),(R Z5497 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z6337,Z2590,Z2590⟩,⟨Z3696,(R (R Z7628 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z754,Z5045,Z754,Z754⟩,⟨Z1863,(R Z5655 u109 109),Z1863,Z1863⟩,⟨(R u126 Z2815 126),(R Z6713 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4603,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5158 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2083,(R (R Z5820 u109 109) u120 120),Z2083,Z2083⟩,⟨(R u63 (R u55 Z3228 55) 63),(R (R (R Z7049 u44 44) u74 74) u108 108),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4839 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5418 u91 91) u93 93),Z1461,Z1461⟩,⟨(R u63 Z2417 63),(R Z6116 u74 74),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3498,Z7334,Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4967 u93 93),Z615,Z615⟩,⟨Z1726,(R Z5522 u93 93),Z1726,Z1726⟩,⟨(R u55 Z2630 55),Z6428,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3759,(R (R Z7727 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5681 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u55 Z2879 55),(R (R Z6789 u44 44) u108 108),(R u55 Z2879 55),(R u55 Z2879 55)⟩,Z4076⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4739 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5178 u20 20) u84 84),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2167,(R Z5858 u117 117),Z2167,Z2167⟩,⟨Z3328,(R Z7084 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4868 u76 76) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1560 63),(R Z5438 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2482,(R Z6196 u28 28),Z2482,Z2482⟩,⟨Z3574,(R Z7437 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨Z1757,(R Z5557 u93 93),Z1757,Z1757⟩,⟨Z2672,(R Z6508 u99 99),Z2672,Z2672⟩,⟨Z3837,(R Z7798 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R Z5709 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6864 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5125 u20 20) u84 84),Z917,Z917⟩,⟨(R u7 Z1995 7),Z5755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R (R (R Z4763 u20 20) u76 76) u84 84),Z287,Z287⟩,⟨Z1206,Z5241,Z1206,Z1206⟩,⟨(R Z2316 u61 61),Z5976,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,(R (R Z7198 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z493,(R (R Z4914 u20 20) u84 84),Z493,Z493⟩,⟨Z1640,(R (R Z5470 u91 91) u120 120),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6284,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R (R Z7518 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R Z5029 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z5613 u117 117),Z1822,Z1822⟩,⟨(R Z2744 u61 61),(R Z6632 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3881,(R (R Z7844 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4500 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2054,(R (R Z5793 u109 109) u120 120),Z2054,Z2054⟩,⟨(R u62 Z3190 62),Z6980,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4814 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5285 u109 109),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z6048,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R (R Z7279 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z545 u91 91),(R Z4934 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u1 Z1674 1),(R (R Z5506 u91 91) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z6360,Z2602,Z2602⟩,⟨Z3713,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z774,(R Z5052 u117 117),Z774,Z774⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5664 u109 109),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u55 Z2826 55),(R Z6732 u74 74),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4640 u109 109) u120 120),Z88,Z88⟩,⟨Z1114,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R Z7056 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4845 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1473 u61 61),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6136 u74 74),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3505,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R Z4976 u93 93) u120 120),Z625,Z625⟩,⟨Z1740,(R Z5527 u93 93),Z1740,Z1740⟩,⟨Z2648,Z6444,Z2648,Z2648⟩,⟨Z3775,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5687,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2888 55),(R (R Z6825 u44 44) u108 108),(R u55 Z2888 55),(R u55 Z2888 55)⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4745 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5866 u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3337,(R (R Z7135 u28 28) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4876 u76 76) u109 109),Z387,Z387⟩,⟨Z1574,(R Z5444 u91 91),Z1574,Z1574⟩,⟨Z2490,Z6212,Z2490,Z2490⟩,⟨Z3589,Z7442,Z3589,Z3589⟩⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨Z1761,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1761,Z1761⟩,⟨Z2680,Z6524,Z2680,Z2680⟩,⟨Z3859,(R (R Z7804 u44 44) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4356 u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z5130 u20 20) u84 84) u109 109),Z943,Z943⟩,⟨(R u71 Z2012 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3058 121),Z6934,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z296,(R (R Z4770 u76 76) u93 93),Z296,Z296⟩,⟨(R Z1229 u84 84),Z5248,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2348,(R Z5992 u28 28),Z2348,Z2348⟩,⟨Z3412,(R (R Z7244 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z503,(R (R (R Z4918 u20 20) u84 84) u120 120),Z503,Z503⟩,⟨Z1650,(R Z5479 u91 91),Z1650,Z1650⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,⟨Z3658,(R (R (R Z7548 u44 44) u99 99) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z739 71),(R Z5034 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1830,Z5633,Z1830,Z1830⟩,⟨(R u62 Z2780 62),(R Z6648 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4542 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1076,Z1076⟩,⟨Z2071,(R Z5804 u120 120),Z2071,Z2071⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5295 u120 120),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R (R Z7288 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z557,(R Z4954 u91 91),Z557,Z557⟩,⟨(R u65 Z1694 65),(R Z5512 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),Z6384,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3722,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z780,(R (R Z5061 u20 20) u84 84),Z780,Z780⟩,⟨Z1879,(R Z5669 u120 120),Z1879,Z1879⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6751,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z5835 u109 109) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7070 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4855 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1515 62),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2452 u127 127),(R (R (R Z6156 u44 44) u74 74) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3522,Z7375,Z3522,Z3522⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4983 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1746,(R (R Z5534 u93 93) u109 109),Z1746,Z1746⟩,⟨(R Z2663 u99 99),Z6464,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3782,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,(R Z5694 u117 117),Z1927,Z1927⟩,⟨(R u57 Z2940 57),(R Z6846 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),Z5894,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,(R (R Z7153 u74 74) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4886 u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5452 u91 91),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2502 u108 108),Z6236,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3609,Z7466,Z3609,Z3609⟩⟩,⟨⟨(R Z702 u94 94),(R Z5009 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1770,(R Z5570 u93 93),Z1770,Z1770⟩,⟨Z2700,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2700,Z2700⟩,⟨Z3863,Z7810,Z3863,Z3863⟩⟩,⟨⟨Z864,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z864,Z864⟩,⟨Z1973,(R Z5727 u109 109),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6876,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4184 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5117 u20 20) u84 84),Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5740 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z6892 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1177 u119 119),(R Z5222 u93 93),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5930,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3372,(R (R (R Z7167 u44 44) u74 74) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4904 u20 20) u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1614,(R Z5459 u91 91),Z1614,Z1614⟩,⟨Z2507,(R Z6256 u28 28),Z2507,Z2507⟩,⟨Z3617,(R (R Z7484 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R (R Z5578 u93 93) u120 120),Z1788,Z1788⟩,⟨(R (R Z2717 u84 84) u120 120),Z6584,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3874,(R (R (R Z7823 u44 44) u99 99) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4402 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z5775 u117 117),Z2041,Z2041⟩,⟨Z3104,(R (R Z6942 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4781 u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5264 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),(R (R Z6016 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R (R Z7261 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z518,Z4925,Z518,Z518⟩,⟨(R Z1656 u94 94),(R (R Z5491 u91 91) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2584,Z6328,Z2584,Z2584⟩,⟨Z3689,(R (R (R Z7614 u44 44) u99 99) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1856,(R Z5644 u120 120),Z1856,Z1856⟩,⟨(R u62 Z2789 62),(R (R Z6692 u44 44) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1088,Z1088⟩,⟨(R Z2080 u120 120),(R Z5817 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z7031 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4834 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1450,(R Z5304 u120 120),Z1450,Z1450⟩,⟨(R u63 Z2404 63),(R Z6104 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,(R (R Z7303 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z605,(R (R Z4963 u91 91) u120 120),Z605,Z605⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨(R u55 Z2620 55),Z6416,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3752,(R (R Z7708 u44 44) u108 108),Z3752,Z3752⟩⟩,⟨⟨Z798,(R (R Z5066 u20 20) u84 84),Z798,Z798⟩,⟨Z1895,(R Z5677 u120 120),Z1895,Z1895⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6774,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4734 u76 76),Z159,Z159⟩,⟨(R u7 Z1132 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u44 44),(R Z5854 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3324,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4864 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1555,(R (R Z5435 u91 91) u109 109),Z1555,Z1555⟩,⟨(R (R Z2477 u44 44) u64 64),Z6184,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3548,Z7390,Z3548,Z3548⟩⟩,⟨⟨Z654,Z4992,Z654,Z654⟩,⟨Z1754,(R (R Z5547 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2668,Z6484,Z2668,Z2668⟩,⟨Z3830,(R (R Z7787 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1951,(R (R Z5702 u117 117) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2954 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4218,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5121 u20 20) u84 84),Z909,Z909⟩,⟨(R u7 Z1990 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6901,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z268,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z268,Z268⟩,⟨Z1202,(R (R Z5231 u93 93) u117 117),Z1202,Z1202⟩,⟨Z2308,Z5964,Z2308,Z2308⟩,⟨Z3378,(R Z7181 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z462,(R (R Z4909 u20 20) u84 84),Z462,Z462⟩,⟨Z1637,(R Z5466 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R (R Z7508 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),(R Z5025 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z5589,Z1818,Z1818⟩,⟨(R u55 Z2731 55),(R Z6604 u99 99),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3878,Z7835,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1046,Z1046⟩,⟨Z2048,(R Z5780 u120 120),Z2048,Z2048⟩,⟨(R Z3119 u122 122),Z6973,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4801 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5274 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2367 62),Z6036,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,(R Z7273 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R Z541 u76 76),(R Z4929 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5499 u91 91) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6340,Z2596,Z2596⟩,⟨Z3707,Z7634,Z3707,Z3707⟩⟩,⟨⟨Z758,(R Z5047 u117 117),Z758,Z758⟩,⟨(R (R Z1865 u99 99) u108 108),Z5657,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u126 Z2816 126),Z6715,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4608 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5159 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R (R Z5824 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7051 u74 74),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4840 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,(R (R Z5419 u91 91) u93 93),Z1464,Z1464⟩,⟨Z2423,(R Z6120 u74 74),Z2423,Z2423⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨Z618,(R Z4968 u93 93),Z618,Z618⟩,⟨Z1729,(R Z5523 u93 93),Z1729,Z1729⟩,⟨(R u55 Z2631 55),Z6432,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3760,(R (R Z7728 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1919 u109 109),(R (R Z5683 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2882 55),Z6791,(R u55 Z2882 55),(R u55 Z2882 55)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4740 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5860 u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3331,(R Z7107 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z368 71),(R Z4869 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1564,(R (R Z5439 u91 91) u117 117),Z1564,Z1564⟩,⟨Z2484,Z6200,Z2484,Z2484⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩,⟨⟨Z664,(R Z4998 u117 117),Z664,Z664⟩,⟨Z1758,(R (R Z5559 u93 93) u109 109),Z1758,Z1758⟩,⟨Z2674,Z6512,Z2674,Z2674⟩,⟨Z3840,(R (R (R Z7799 u44 44) u99 99) u108 108),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨(R u121 Z2958 121),(R (R (R Z6865 u44 44) u99 99) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4324 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5127 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5758 u120 120),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z293,Z293⟩,⟨(R Z1207 u20 20),Z5242,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2318 u61 61),Z5980,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,Z7200,Z3386,Z3386⟩⟩,⟨⟨Z496,(R (R Z4915 u20 20) u84 84),Z496,Z496⟩,⟨Z1641,(R Z5471 u91 91),Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7520,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R Z5031 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z5625 u109 109),Z1824,Z1824⟩,⟨Z2772,(R Z6636 u99 99),Z2772,Z2772⟩,⟨Z3882,Z7846,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,Z4518,Z35,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2055,(R Z5794 u109 109),Z2055,Z2055⟩,⟨(R u62 Z3191 62),Z6983,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4819 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5288 u109 109) u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z6052,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R (R Z7283 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z547,Z4935,Z547,Z547⟩,⟨(R u1 Z1677 1),(R Z5509 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2605,Z6368,Z2605,Z2605⟩,⟨Z3715,(R (R (R Z7669 u44 44) u99 99) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z775,(R (R (R Z5058 u20 20) u84 84) u91 91),Z775,Z775⟩,⟨(R (R Z1869 u99 99) u108 108),Z5665,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6733 u74 74),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5163 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R (R Z5829 u109 109) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R Z7059 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4846 u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1504 62),(R (R Z5424 u91 91) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2449 u109 109),(R (R Z6144 u74 74) u99 99),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3517,(R Z7370 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z626,(R Z4977 u93 93),Z626,Z626⟩,⟨Z1741,(R (R Z5528 u93 93) u117 117),Z1741,Z1741⟩,⟨(R (R Z2660 u99 99) u119 119),Z6452,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3776,(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5690 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2904 u64 64),(R (R Z6835 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4746 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R Z5869 u117 117) u120 120),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3339,(R (R (R Z7141 u44 44) u74 74) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4881 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5446 u91 91) u109 109),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2495,Z6216,Z2495,Z2495⟩,⟨Z3591,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z693,(R Z5004 u109 109),Z693,Z693⟩,⟨Z1762,(R Z5566 u93 93),Z1762,Z1762⟩,⟨Z2683,(R (R Z6544 u28 28) u99 99),Z2683,Z2683⟩,⟨Z3860,Z7806,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,(R Z5722 u120 120),Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z6872,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4358 u91 91) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5131 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),(R (R Z5765 u109 109) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨Z297,(R Z4772 u76 76),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),Z5252,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),Z5996,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z7246,Z3413,Z3413⟩⟩,⟨⟨Z509,(R (R Z4919 u20 20) u84 84),Z509,Z509⟩,⟨Z1651,(R (R Z5483 u91 91) u109 109),Z1651,Z1651⟩,⟨Z2566,(R Z6312 u28 28),Z2566,Z2566⟩,⟨Z3663,(R (R Z7557 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,(R Z5634 u117 117),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6656,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4548,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5150 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2074,Z5805,Z2074,Z2074⟩,⟨(R u126 Z3195 126),(R (R Z7005 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4824 u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u109 109),(R Z6076 u99 99),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3469,Z7294,Z3469,Z3469⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4955 u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R (R Z5513 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u122 122),Z6392,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3733,Z7699,Z3733,Z3733⟩⟩,⟨⟨Z782,(R (R Z5062 u20 20) u84 84),Z782,Z782⟩,⟨Z1885,Z5670,Z1885,Z1885⟩,⟨(R u55 Z2831 55),(R (R Z6760 u44 44) u108 108),(R u55 Z2831 55),(R u55 Z2831 55)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4711 u117 117) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5839 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z7073 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4856 u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1516 62),(R (R Z5429 u91 91) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6160 u74 74),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3524,(R Z7377 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4986,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1749,(R Z5537 u93 93),Z1749,Z1749⟩,⟨(R (R Z2664 u99 99) u119 119),(R Z6468 u99 99),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3803,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5695 u120 120),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R Z6852 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z5898,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,(R (R (R (R Z7154 u44 44) u74 74) u99 99) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4890 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5454 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2503 u108 108),Z6240,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3613,(R (R (R Z7470 u44 44) u99 99) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5010,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1771,(R (R Z5573 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2706,(R Z6560 u28 28),Z2706,Z2706⟩,⟨Z3864,(R (R Z7812 u44 44) u108 108),Z3864,Z3864⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1974,(R Z5730 u109 109),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6878 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4197 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z899 90),(R (R Z5118 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R (R Z6894 u74 74) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5227 u93 93) u109 109),Z1182,Z1182⟩,⟨(R Z2241 u99 99),Z5942,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3373,(R (R (R Z7168 u44 44) u74 74) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z444,(R (R (R Z4906 u20 20) u84 84) u91 91),Z444,Z444⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5460 u91 91) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z7486,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),(R Z5018 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1789,Z1789⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6588 u44 44) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3875,(R Z7825 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4405 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5136 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2042,(R Z5776 u120 120),Z2042,Z2042⟩,⟨Z3106,Z6950,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z315 7),(R Z4782 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5265 u120 120),Z1235,Z1235⟩,⟨(R u62 Z2362 62),Z6020,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7265 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R Z1658 u94 94),(R (R Z5495 u91 91) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2586,Z6332,Z2586,Z2586⟩,⟨Z3690,(R (R Z7623 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R Z5043 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1857,(R (R Z5647 u117 117) u120 120),Z1857,Z1857⟩,⟨(R u62 Z2790 62),(R (R Z6693 u44 44) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1089,(R (R Z5155 u20 20) u84 84),Z1089,Z1089⟩,⟨(R Z2081 u120 120),(R Z5818 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3207 126),(R (R Z7032 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4835 u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1455,(R (R Z5307 u117 117) u120 120),Z1455,Z1455⟩,⟨(R u63 Z2407 63),(R Z6108 u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z7320,Z3489,Z3489⟩⟩,⟨⟨Z606,(R Z4964 u91 91),Z606,Z606⟩,⟨Z1723,(R (R Z5518 u93 93) u120 120),Z1723,Z1723⟩,⟨Z2623,Z6420,Z2623,Z2623⟩,⟨Z3754,(R (R (R Z7714 u44 44) u99 99) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z800,(R (R Z5067 u20 20) u84 84),Z800,Z800⟩,⟨Z1897,Z5678,Z1897,Z1897⟩,⟨(R u63 (R u55 Z2840 55) 63),(R (R Z6775 u44 44) u108 108),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4736 u76 76) u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z5855,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3325,(R Z7080 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4865 u76 76) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 Z1557 63),(R Z5436 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2478 u64 64),Z6188,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3550,(R (R Z7393 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z656,(R Z4994 u109 109),Z656,Z656⟩,⟨Z1755,(R (R Z5548 u93 93) u120 120),Z1755,Z1755⟩,⟨Z2669,Z6500,Z2669,Z2669⟩,⟨Z3833,(R (R Z7791 u44 44) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,(R Z5703 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4221 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),(R Z5748 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6913 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z269,(R (R (R Z4761 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨(R Z1203 u20 20),(R (R Z5232 u93 93) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4910 u20 20) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1638,(R Z5467 u91 91),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6276,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z7510,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R Z5026 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R u55 Z2732 55),(R (R Z6616 u44 44) u108 108),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3879,(R (R Z7838 u44 44) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R (R Z5141 u20 20) u84 84),Z1047,Z1047⟩,⟨Z2052,(R (R Z5783 u117 117) u120 120),Z2052,Z2052⟩,⟨(R (R Z3120 u108 108) u122 122),Z6976,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4811 u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1316 90),(R Z5281 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2368 62),Z6040,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4932,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u1 Z1669 1),(R (R Z5500 u91 91) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2598,Z6352,Z2598,Z2598⟩,⟨Z3708,(R (R Z7639 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z770,(R Z5048 u120 120),Z770,Z770⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5660 u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),Z6716,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4610 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5160 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5825 u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7053 u74 74),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4842 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u61 61),(R (R Z5421 u91 91) u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2432,(R Z6124 u74 74),Z2432,Z2432⟩,⟨Z3501,(R Z7346 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R Z4971 u93 93) u109 109),Z620,Z620⟩,⟨Z1732,(R (R Z5524 u93 93) u109 109),Z1732,Z1732⟩,⟨(R u55 Z2632 55),(R (R Z6436 u44 44) u108 108),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3762,(R (R Z7734 u28 28) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5071 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1920 u117 117),(R (R Z5684 u109 109) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2884 55),(R (R Z6802 u44 44) u108 108),(R u55 Z2884 55),(R u55 Z2884 55)⟩,Z4100⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4741 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R Z5863 u117 117) u120 120),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3333,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z369 71),(R Z4870 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1566 63),(R Z5441 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2488,Z6204,Z2488,Z2488⟩,⟨Z3578,(R (R Z7440 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z669,(R Z4999 u120 120),Z669,Z669⟩,⟨Z1759,(R (R Z5561 u93 93) u109 109),Z1759,Z1759⟩,⟨Z2677,Z6516,Z2677,Z2677⟩,⟨Z3854,(R Z7801 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,(R Z5713 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2959 121),(R Z6867 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4328 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z5128 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5759,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z3046 121),(R Z6925 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z294,Z294⟩,⟨Z1210,(R Z5243 u117 117),Z1210,Z1210⟩,⟨(R Z2319 u61 61),Z5984,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,(R Z7208 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z499,(R (R Z4916 u20 20) u84 84),Z499,Z499⟩,⟨Z1642,(R Z5476 u91 91),Z1642,Z1642⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7532 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5032 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R (R Z5628 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u62 Z2774 62),(R (R (R Z6640 u44 44) u99 99) u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3883,(R (R Z7849 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4524 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5146 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2061,(R Z5798 u117 117),Z2061,Z2061⟩,⟨(R u62 Z3192 62),(R (R Z6988 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4820 u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5292,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z6056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7285,Z3446,Z3446⟩⟩,⟨⟨Z548,(R (R Z4952 u91 91) u93 93),Z548,Z548⟩,⟨(R u1 Z1678 1),(R Z5510 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u122 122),(R Z6376 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3716,(R (R Z7683 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z777,(R (R (R Z5059 u20 20) u84 84) u93 93),Z777,Z777⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u55 Z2828 55),(R (R (R Z6744 u44 44) u74 74) u108 108),(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1121,Z1121⟩,⟨(R u121 Z2112 121),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3306 126),(R (R Z7061 u74 74) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4847 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1509 62),(R (R Z5425 u91 91) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6148 u74 74),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3519,Z7372,Z3519,Z3519⟩⟩,⟨⟨(R Z646 u93 93),Z4979,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,(R (R Z5529 u93 93) u120 120),Z1743,Z1743⟩,⟨(R Z2661 u119 119),(R Z6456 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3778,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z811,(R (R (R Z5091 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R u57 Z2936 57),(R Z6839 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4747 u76 76) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5185 u20 20) u84 84),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2189,Z5878,Z2189,Z2189⟩,⟨Z3341,(R Z7147 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R Z4884 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5448 u91 91),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2500,(R (R Z6220 u44 44) u108 108),Z2500,Z2500⟩,⟨Z3595,(R (R Z7457 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5005,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1763,(R (R Z5568 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2694,(R Z6548 u28 28),Z2694,Z2694⟩,⟨Z3861,(R (R Z7808 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4376 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5132 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5766 u109 109),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6939 u99 99),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z298,(R Z4773 u76 76),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5254 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),(R Z6004 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z7248 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z512,(R Z4922 u91 91),Z512,Z512⟩,⟨Z1652,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1652,Z1652⟩,⟨Z2576,Z6316,Z2576,Z2576⟩,⟨Z3665,(R (R Z7562 u44 44) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,(R Z5635 u120 120),Z1834,Z1834⟩,⟨(R u62 Z2783 62),(R (R Z6660 u44 44) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4554,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5151 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z2077 u120 120),Z5809,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3197 126),(R (R Z7012 u44 44) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4826 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5300 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R Z4958 u91 91) u109 109),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5514 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u122 122),Z6404,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3735,(R (R Z7701 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z783,(R (R Z5063 u20 20) u84 84),Z783,Z783⟩,⟨Z1888,(R Z5672 u109 109),Z1888,Z1888⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6762,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5840 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,(R (R Z7075 u74 74) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),(R Z4857 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1520 62),(R Z5431 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3545,(R Z7378 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4987 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1750,(R (R Z5538 u93 93) u117 117),Z1750,Z1750⟩,⟨(R (R Z2665 u99 99) u119 119),Z6472,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3805,(R (R Z7772 u44 44) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6856 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5210 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5906,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3355,(R (R Z7156 u74 74) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4891 u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R Z5456 u91 91) u109 109),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2504,Z6244,Z2504,Z2504⟩,⟨Z3614,(R (R Z7479 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5013 u109 109),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1773,(R (R Z5574 u93 93) u120 120),Z1773,Z1773⟩,⟨(R Z2713 u120 120),Z6572,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3866,(R (R Z7813 u44 44) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1975,(R Z5734 u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6879 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4208,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),(R Z5743 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z6895 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R (R (R Z4758 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨Z1191,(R Z5228 u93 93),Z1191,Z1191⟩,⟨Z2299,Z5956,Z2299,Z2299⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨Z453,(R (R (R Z4907 u20 20) u84 84) u93 93),Z453,Z453⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5461 u91 91) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7503,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R (R Z5584 u93 93) u120 120),Z1790,Z1790⟩,⟨(R u55 Z2722 55),Z6592,(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3876,(R (R (R Z7827 u44 44) u99 99) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4408 u93 93) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5138 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2044,Z5777,Z2044,Z2044⟩,⟨Z3115,(R (R Z6955 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),Z6024,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R (R Z7268 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z532,Z4927,Z532,Z532⟩,⟨Z1659,(R (R Z5496 u91 91) u120 120),Z1659,Z1659⟩,⟨Z2589,(R (R Z6336 u44 44) u108 108),Z2589,Z2589⟩,⟨Z3691,(R (R Z7627 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R Z5044 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨(R u62 Z2792 62),(R (R Z6696 u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4598,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1093,Z1093⟩,⟨(R Z2082 u120 120),(R (R Z5819 u109 109) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7037 u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z334,(R Z4838 u76 76),Z334,Z334⟩,⟨Z1459,(R Z5308 u117 117),Z1459,Z1459⟩,⟨(R u63 Z2413 63),(R Z6112 u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3491,(R Z7325 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z609,(R Z4966 u93 93),Z609,Z609⟩,⟨Z1724,(R Z5519 u93 93),Z1724,Z1724⟩,⟨(R u55 Z2626 55),(R Z6424 u99 99),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3756,(R (R Z7723 u44 44) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z804,(R (R Z5068 u20 20) u84 84),Z804,Z804⟩,⟨Z1898,(R Z5680 u109 109),Z1898,Z1898⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6777,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,Z4069⟩⟩,⟨⟨⟨Z163,(R Z4738 u76 76),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u44 44),(R (R Z5857 u117 117) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3326,(R Z7083 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R Z4866 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1558,(R Z5437 u91 91),Z1558,Z1558⟩,⟨(R (R Z2480 u44 44) u64 64),Z6192,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨Z1756,(R Z5549 u93 93),Z1756,Z1756⟩,⟨Z2671,Z6504,Z2671,Z2671⟩,⟨Z3835,(R (R Z7792 u44 44) u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z5705 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6861,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4158 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4230,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5754,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z270,(R (R (R Z4762 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨(R Z1205 u20 20),(R Z5233 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,Z5972,Z2313,Z2313⟩,⟨Z3384,(R Z7195 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4911 u20 20) u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1639,(R (R Z5469 u91 91) u117 117),Z1639,Z1639⟩,⟨(R u121 Z2541 121),(R (R Z6280 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z7513,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),Z5027,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R Z5595 u120 120),Z1821,Z1821⟩,⟨(R u55 Z2735 55),Z6620,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3880,(R (R Z7843 u44 44) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4484 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5142 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2053,(R (R Z5792 u109 109) u117 117),Z2053,Z2053⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6978 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4813 u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5283,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z6044,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7275 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4933 u117 117),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u1 Z1672 1),(R Z5501 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,Z6356,Z2599,Z2599⟩,⟨Z3710,Z7641,Z3710,Z3710⟩⟩,⟨⟨Z771,(R (R Z5051 u117 117) u120 120),Z771,Z771⟩,⟨(R Z1867 u99 99),Z5661,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6727 u44 44) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4636 u109 109) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1109,Z1109⟩,⟨(R u57 Z2091 57),(R Z5826 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7055 u74 74),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u61 61),(R (R Z5422 u91 91) u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2434,(R Z6128 u74 74),Z2434,Z2434⟩,⟨Z3503,(R (R Z7355 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z4975 u93 93) u117 117),Z621,Z621⟩,⟨Z1735,(R Z5526 u93 93),Z1735,Z1735⟩,⟨Z2633,Z6440,Z2633,Z2633⟩,⟨Z3763,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z808,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z808,Z808⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5685 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u55 Z2885 55),(R (R Z6814 u44 44) u108 108),(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4742 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5181 u20 20) u84 84),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z5864 u117 117),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3335,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4872 u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1569 63),(R Z5443 u91 91),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2489,(R Z6208 u99 99),Z2489,Z2489⟩,⟨Z3579,Z7441,Z3579,Z3579⟩⟩,⟨⟨Z675,Z5000,Z675,Z675⟩,⟨Z1760,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1760,Z1760⟩,⟨Z2678,(R (R Z6520 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3858,Z7803,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z5714 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6869,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4342 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z5129 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5761 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3047 121),(R (R Z6928 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R (R (R Z4766 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨Z1222,(R Z5244 u120 120),Z1222,Z1222⟩,⟨(R Z2320 u61 61),Z5988,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R (R Z7223 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z500,(R (R (R Z4917 u20 20) u84 84) u117 117),Z500,Z500⟩,⟨Z1649,(R (R Z5478 u91 91) u120 120),Z1649,Z1649⟩,⟨(R Z2556 u117 117),Z6304,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R (R Z7535 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5033 u109 109) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R (R Z5629 u109 109) u120 120),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R Z6644 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5148 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2067,(R Z5799 u120 120),Z2067,Z2067⟩,⟨(R u62 Z3193 62),Z6990,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R Z5294 u117 117),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6060,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,(R (R Z7287 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z551,(R Z4953 u91 91),Z551,Z551⟩,⟨(R u65 Z1692 65),(R Z5511 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u122 122),Z6380,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3719,(R Z7688 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z779,(R (R Z5060 u20 20) u84 84),Z779,Z779⟩,⟨Z1876,(R Z5668 u117 117),Z1876,Z1876⟩,⟨(R u55 Z2829 55),(R Z6746 u74 74),(R u55 Z2829 55),(R u55 Z2829 55)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4681 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4852 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1510 62),(R (R Z5426 u91 91) u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6152 u74 74),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,(R (R Z7373 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z647 u109 109),Z4982,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1744,(R Z5530 u93 93),Z1744,Z1744⟩,⟨(R (R Z2662 u99 99) u119 119),Z6460,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3780,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4748 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5886,Z2207,Z2207⟩,⟨Z3351,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4885 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5451 u91 91) u120 120),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R Z2501 u108 108),Z6224,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3596,(R (R Z7464 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5008 u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1764,(R (R Z5569 u93 93) u120 120),Z1764,Z1764⟩,⟨Z2695,(R Z6552 u28 28),Z2695,Z2695⟩,⟨Z3862,Z7809,Z3862,Z3862⟩⟩,⟨⟨Z859,(R (R (R Z5110 u20 20) u84 84) u93 93),Z859,Z859⟩,⟨Z1972,(R Z5725 u109 109),Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u122 122),Z6875,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4380 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5133 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨(R (R Z3093 u28 28) u64 64),Z6940,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),(R Z5255 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2356 62),Z6008,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z514,(R Z4923 u93 93),Z514,Z514⟩,⟨(R Z1653 u94 94),(R (R Z5486 u91 91) u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2581,Z6320,Z2581,Z2581⟩,⟨Z3666,(R Z7588 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,(R Z5639 u117 117),Z1837,Z1837⟩,⟨(R u62 Z2786 62),Z6664,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4578 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,(R (R Z5152 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2078,(R Z5812 u117 117),Z2078,Z2078⟩,⟨(R u126 Z3198 126),(R (R (R Z7018 u44 44) u99 99) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4829 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1433 90),Z5301,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2402,Z6084,Z2402,Z2402⟩,⟨Z3471,Z7298,Z3471,Z3471⟩⟩,⟨⟨Z602,(R Z4961 u91 91),Z602,Z602⟩,⟨(R u65 Z1704 65),(R Z5515 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6408,Z2613,Z2613⟩,⟨Z3737,Z7702,Z3737,Z3737⟩⟩,⟨⟨Z787,(R (R Z5064 u20 20) u84 84),Z787,Z787⟩,⟨Z1893,Z5673,Z1893,Z1893⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6764,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4722 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u109 109),Z5841,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3321,(R Z7076 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),(R Z4861 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,(R Z5433 u91 91),Z1553,Z1553⟩,⟨Z2463,Z6176,Z2463,Z2463⟩,⟨Z3546,(R (R (R Z7379 u44 44) u99 99) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z652,(R Z4988 u120 120),Z652,Z652⟩,⟨Z1752,(R (R Z5539 u93 93) u120 120),Z1752,Z1752⟩,⟨Z2666,Z6476,Z2666,Z2666⟩,⟨Z3823,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,(R Z5699 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5215 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5910,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3357,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4892 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R Z5457 u91 91),Z1606,Z1606⟩,⟨(R Z2505 u108 108),Z6248,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3615,Z7481,Z3615,Z3615⟩⟩,⟨⟨Z705,Z5014,Z705,Z705⟩,⟨Z1779,(R Z5575 u93 93),Z1779,Z1779⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6576 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3868,Z7815,Z3868,Z3868⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5115 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨Z3018,Z6881,Z3018,Z3018⟩,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29365 ok29365)
