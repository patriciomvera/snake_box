import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 8486511197877514797142) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 8781587002582412951560) (lf 123709085556881) (lf 123709085556881)) (lf 210014640652382)) (node (node (lf 614411) (lf 16643981412) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130512367516958732) (lf 7449468971) (lf 7449468971)) (node (lf 1126021967331868874) (lf 7453367392674450538516) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260715)) (node (node (lf 1812127763) (lf 810740298614734888) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 1130525563401519142) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 8191102056431446442020) (lf 128108608643239) (lf 128108608643239)) (lf 3359079)) (node (node (lf 2214846487) (lf 8855491092258906521644) (lf 2214846487) (lf 2214846487)) (node (lf 129207314800843) (lf 5903633718300100444168) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957436235982) (lf 8781560002974881234992) (lf 131957436235982) (lf 131957436235982)) (lf 16107233392))) (node (node (node (lf 1204363) (lf 117659287601196) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 8855491117547673960538) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 112711552835717) (lf 8043555121041219354652) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 1130491477466808342) (lf 11879653521) (lf 11879653521)) (node (lf 123710025162959) (lf 7969930271034297679894) (lf 123710025162959) (lf 123710025162959)) (lf 3211577)) (node (node (lf 1243022085866012676) (lf 981877084455125032) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 6778560579) (lf 1130522265537675312) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404841) (lf 8781650068370359042084) (lf 132506789404841) (lf 132506789404841)) (lf 3482023)) (node (node (lf 2617548835) (lf 9150548929844295155764) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 7231862342004387381256) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919587504) (lf 1071984267817238596) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 774711504212951080))) (node (node (node (lf 4630814725) (lf 131953475846196) (lf 4630814725) (lf 4630814725)) (node (lf 94569476931722) (lf 137999045009434) (lf 94569476931722) (lf 94569476931722)) (node (lf 122610110882003) (lf 7674755338759085572108) (lf 122610110882003) (lf 122610110882003)) (lf 3195157)) (node (node (lf 647215) (lf 1008892084880883740) (lf 647215) (lf 647215)) (node (lf 99517816152213) (lf 1130514567479771162) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025113761) (lf 7969885237237047148570) (lf 123710025113761) (lf 123710025113761)) (lf 3457353)) (node (node (lf 50029859676187) (lf 7896017206044386557996) (lf 50029859676187) (lf 50029859676187)) (node (lf 1035945575395639430) (lf 1130517869235929162) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 1044949473899970598) (lf 131407546245323) (lf 131407546245323)) (lf 3391869)) (node (node (lf 29140078370853) (lf 1117004865827602490) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 7453250292487068925960) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1071984269159415896) (lf 2056371) (lf 2056371)) (lf 9060515898))) (node (node (node (lf 1122439) (lf 123159664394326) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 1130512367248523272) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510288983) (lf 7305604288900155785236) (lf 6510288983) (lf 6510288983)) (lf 3277089)) (node (node (lf 3288604689) (lf 8855491083462813499420) (lf 3288604689) (lf 3288604689)) (node (lf 171531867422760) (lf 1130496975964553252) (lf 171531867422760) (lf 171531867422760)) (node (lf 15772442787) (lf 7453250305681208459296) (lf 15772442787) (lf 15772442787)) (lf 3490139)) (node (node (lf 18143888236565) (lf 8633995055385167888428) (lf 18143888236565) (lf 18143888236565)) (node (lf 50033081294923) (lf 7305541231908302716936) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1044946175633473578) (lf 1957999) (lf 1957999)) (lf 11543863340)) (node (node (lf 774711505958748292) (lf 1080992560946430010) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040845519) (lf 7969876220142187741192) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 1053968765970890854)))) (node (node (node (node (lf 548871) (lf 11274764328) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1117010363385938006) (lf 3288670245) (lf 3288670245)) (node (lf 1080978823360118928) (lf 1044957168468213768) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075)) (node (node (lf 1663115) (lf 131957099724906) (lf 1663115) (lf 1663115)) (node (lf 62125695672361) (lf 138004279689228) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 7453178242589612261398) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 10403094675) (lf 981877083783774248) (lf 10403094675) (lf 10403094675)) (node (lf 6644359235) (lf 1130511270018580522) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 7453277329477995986980) (lf 135805324288199) (lf 135805324288199)) (lf 3391851)) (node (node (lf 6375596055) (lf 1008905279020417076) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478226456714) (lf 7969669054559328321544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723713616) (lf 8781587024572645507120) (lf 202317723713616) (lf 202317723713616)) (lf 16644137080))) (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 1117015860944076896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14161584277) (lf 7453232280287582666764) (lf 14161584277) (lf 14161584277)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 8633850931400998748188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1130512368188047382) (lf 1466419) (lf 1466419)) (node (lf 123160269373646) (lf 8781650060673777647638) (lf 123160269373646) (lf 123160269373646)) (lf 3326265)) (node (node (lf 10537312389) (lf 1008898682219397160) (lf 10537312389) (lf 10537312389)) (node (lf 112163408068740) (lf 1130534360165761072) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 1044931881713664038) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3473779)) (node (node (lf 11476967587) (lf 8486511179185817124916) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 1044925282630533128) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 7969930297422576746566) (lf 974965) (lf 974965)) (lf 810742499986800684))) (node (node (node (lf 13221568645) (lf 15033172026) (lf 13221568645) (lf 13221568645)) (node (lf 128654337392778) (lf 138004682154094) (lf 128654337392778) (lf 128654337392778)) (node (lf 119311441649815) (lf 8191327223218675843084) (lf 119311441649815) (lf 119311441649815)) (lf 3211543)) (node (node (lf 1695889) (lf 1116978477548388380) (lf 1695889) (lf 1695889)) (node (lf 12148048020) (lf 138004279803930) (lf 12148048020) (lf 12148048020)) (node (lf 123709957996704) (lf 7969903251635556663322) (lf 123709957996704) (lf 123709957996704)) (lf 3260747)) (node (node (lf 50031738707987) (lf 8486313016404165951532) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973270597) (lf 1130534361910591562) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234498250) (lf 7453277332776530870314) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506557)) (node (node (lf 55528357404677) (lf 1117010363385823290) (lf 55528357404677) (lf 55528357404677)) (node (lf 6375989319) (lf 8781415865796572561416) (lf 6375989319) (lf 6375989319)) (lf 1126035161941164210) (lf 981902375571374166))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1130522262853320712) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272279) (lf 8191048004439824875540) (lf 15101272279) (lf 15101272279)) (lf 3195173)) (node (node (lf 10805715085) (lf 7895981175048344272936) (lf 10805715085) (lf 10805715085)) (node (lf 1414163272303001626) (lf 1130514568150859812) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1603345245797105700) (lf 7453376406470775062560) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3318163)) (node (node (lf 33537319477261) (lf 9150548925446248644652) (lf 33537319477261) (lf 33537319477261)) (node (lf 99739700883462732043010058) (lf 5534689829625983565832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 1044953872214982698) (lf 7584210991) (lf 7584210991)) (lf 14362402902)) (node (node (lf 1368103) (lf 9150593979034708475980) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 7674737322161552801800) (lf 6510223439) (lf 6510223439)) (lf 2039929) (lf 1080992562758418538)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 8486511200076538052698) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 6641584557038233780252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1130491477332590612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510338127) (lf 7453223278585886048278) (lf 6510338127) (lf 6510338127)) (lf 3309873)) (node (node (lf 12013723795) (lf 1080956277062320168) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 1130525563669954602) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1044942876695887908) (lf 135805726941351) (lf 135805726941351)) (lf 3211631)) (node (node (lf 10625756950164884652048) (lf 1080962874132086836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921925) (lf 6051225685288554807304) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192074449) (lf 7674737355146901635140) (lf 132507192074449) (lf 132507192074449)) (lf 981870490002604060))) (node (node (node (lf 872488965) (lf 12080070708) (lf 872488965) (lf 872488965)) (node (lf 25841543503907) (lf 1053968763756265572) (lf 25841543503907) (lf 25841543503907)) (node (lf 118761350267028) (lf 7674611223571009454092) (lf 118761350267028) (lf 118761350267028)) (lf 3293453)) (node (node (lf 253969) (lf 8264952078723155656732) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 1130534358420930582) (lf 12148170899) (lf 12148170899)) (node (lf 53332690018385) (lf 8191093043734633545754) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 1252017190627065862) (lf 1053934678895788072) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 6912925767) (lf 1130525565414785092) (lf 6912925767) (lf 6912925767)) (node (lf 136355549880488) (lf 7674737338654227218470) (lf 136355549880488) (lf 136355549880488)) (lf 3408249)) (node (node (lf 12013854883) (lf 1116991671688265780) (lf 12013854883) (lf 12013854883)) (node (lf 936861435992506508) (lf 7305658325498614562824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 1044957172628963398) (lf 811059) (lf 811059)) (lf 1035922481624170540))) (node (node (node (lf 11074183301) (lf 16643981370) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1130485978969063432) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 6272568606372032331796) (lf 122609976533143) (lf 122609976533143)) (lf 3162395)) (node (node (lf 1187857) (lf 9150548916650155622428) (lf 1187857) (lf 1187857)) (node (lf 2023591) (lf 1130496975696117792) (lf 2023591) (lf 2023591)) (node (lf 7181475939) (lf 7969930273233320935450) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 85232590957988797898440714) (lf 963864884029112364) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5973270537) (lf 1130525566756962392) (lf 5973270537) (lf 5973270537)) (node (lf 9224444022773874507946) (lf 7674728333653995716650) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408255)) (node (node (lf 99517145063587) (lf 1117012562409111610) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027448519) (lf 7674638242969750470664) (lf 14027448519) (lf 14027448519)) (lf 2023543) (lf 1053962166686400519))) (node (node (node (lf 79174032212100) (lf 136354072559706) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 1130484879725854732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354476007638) (lf 7453223277486374420500) (lf 136354476007638) (lf 136354476007638)) (lf 3211559)) (node (node (lf 11879456905) (lf 8633850937998068514856) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 1130534359360454692) (lf 4094124077) (lf 4094124077)) (node (lf 61029808365607) (lf 8191264183819008819232) (lf 61029808365607) (lf 61029808365607)) (lf 3490145)) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455107) (lf 6493920521460625080328) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 7674728336952530599984) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 15033524320)) (node (node (lf 10847144907794593103878) (lf 9150639015030982262860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965261) (lf 7674755336560062316552) (lf 7583965261) (lf 7583965261)) (lf 16712122584) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 1053962166686482522) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728659) (lf 7453160222693544607756) (lf 1728659) (lf 1728659)) (lf 3416479)) (node (node (lf 112710479126669) (lf 8264898035527627112476) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 1130514567077117972) (lf 11879686313) (lf 11879686313)) (node (lf 6376087583) (lf 7453277321781414592534) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 8265105207707556298792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 1130512369932877872) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 8781559996377811468324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375473)) (node (node (lf 15100813469) (lf 9150503893848021368884) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104516) (lf 8191047997842755108872) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057856689) (lf 1044946177378304068) (lf 132507057856689) (lf 132507057856689)) (lf 1053928084040663068))) (node (node (node (lf 1409392645) (lf 123157382692916) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 8855491124144743727206) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106488855) (lf 1044942875085275148) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 385035) (lf 8855247889082935050268) (lf 385035) (lf 385035)) (node (lf 3557187621) (lf 1130496975293464602) (lf 3557187621) (lf 3557187621)) (node (lf 1585320401457315872) (lf 7453367395972985421850) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227975)) (node (node (lf 14429642899) (lf 8855491090059883266088) (lf 14429642899) (lf 14429642899)) (node (lf 127008023044291) (lf 1130522267014070342) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 1044946175365038118) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 9150666023434607001652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1044926382142177288) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1044953874765119568) (lf 2023635) (lf 2023635)) (lf 1080962874132037639))) (node (node (node (lf 73735) (lf 128656551526476) (lf 73735) (lf 73735)) (node (lf 11068316686594672508964) (lf 1130494775062216712) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9076770979996205891734) (lf 7674521155976508391444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845)) (node (node (lf 5435957261) (lf 1116978477548732444) (lf 5435957261) (lf 5435957261)) (node (lf 20938391592) (lf 1130517866417356832) (lf 20938391592) (lf 20938391592)) (node (lf 15772475619) (lf 8781650062872800903194) (lf 15772475619) (lf 15772475619)) (lf 3490135)) (node (node (lf 119857237680266) (lf 1053936877918699564) (lf 119857237680266) (lf 119857237680266)) (node (lf 5973352457) (lf 138004683096174) (lf 5973352457) (lf 5973352457)) (node (lf 16175177933) (lf 1044943976610185258) (lf 16175177933) (lf 16175177933)) (lf 10470088732)) (node (node (lf 99517145063557) (lf 1117015860944044090) (lf 99517145063557) (lf 99517145063557)) (node (lf 14966972619) (lf 8781442887394336833544) (lf 14966972619) (lf 14966972619)) (lf 974935) (lf 136348502524004))) (node (node (node (lf 92368641532036) (lf 136354475212896) (lf 92368641532036) (lf 92368641532036)) (node (lf 3288719403) (lf 1130493675819008012) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 7453250299084138692628) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247)) (node (node (lf 14027202705) (lf 7527082322370501181480) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 1130512369261789222) (lf 4094009373) (lf 4094009373)) (node (lf 13208400242012121219142) (lf 8191327234213792120864) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 87971467575436) (lf 1116987273641754668) (lf 87971467575436) (lf 87971467575436)) (node (lf 129206375243971) (lf 7969660047360073564168) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 7674755358550294872112) (lf 131407411994831) (lf 131407411994831)) (lf 15435874315)) (node (node (lf 1035920284480454790) (lf 8634058128869695373398) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573325) (lf 8781559980984648679432) (lf 123709085573325) (lf 123709085573325)) (lf 25502318652) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 8855446079352376918102) (lf 3288670247) (lf 3288670247)) (node (lf 132505178579089) (lf 8191327221019652587528) (lf 132505178579089) (lf 132505178579089)) (lf 25636552814)) (node (node (lf 1155211) (lf 128658296356966) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1130514566540247052) (lf 7449468967) (lf 7449468967)) (node (lf 1126021967331868826) (lf 7453376399873705295892) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309867)) (node (node (lf 3422740499) (lf 8633886966795087544360) (lf 3422740499) (lf 3422740499)) (node (lf 5033730115) (lf 138004279902246) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 1044926384021225508) (lf 135805726957799) (lf 135805726957799)) (lf 3424615)) (node (node (lf 6375612447) (lf 9150638997438796218412) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 7305586267904576503816) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344877774) (lf 7969930285327948841008) (lf 131407344877774) (lf 131407344877774)) (lf 16107266160))) (node (node (node (lf 1335435) (lf 119858310889516) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 9150639022727563657306) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698569875) (lf 7453223273088327909388) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 112711552966797) (lf 8264916049926136627228) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 1130493676490096662) (lf 16174686377) (lf 16174686377)) (node (lf 122610245099727) (lf 1044949472826228758) (lf 122610245099727) (lf 122610245099727)) (lf 3227961)) (node (node (lf 1243022086335799300) (lf 8486484150990983086120) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 6778626117) (lf 999895882152001584) (lf 6778626117) (lf 6778626117)) (node (lf 136904835915945) (lf 1071984265669754916) (lf 136904835915945) (lf 136904835915945)) (lf 3506545)) (node (node (lf 2885984291) (lf 8265123228703135580212) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 7453223270889304653832) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367919390896) (lf 7674755370644922777670) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981877087072370728))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 137999850315814) (lf 128654404575394) (lf 128654404575394)) (node (lf 119311441748167) (lf 7969903243938975268876) (lf 119311441748167) (lf 119311441748167)) (lf 3227925)) (node (node (lf 81605370723245044590002182) (lf 85768618328092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148162724) (lf 1130517866014703642) (lf 12148162724) (lf 12148162724)) (node (lf 123709622460577) (lf 8191246166121964421146) (lf 123709622460577) (lf 123709622460577)) (lf 3490121)) (node (node (lf 50029725442067) (lf 8043591158634331406380) (lf 50029725442067) (lf 50029725442067)) (node (lf 1035945575865442438) (lf 1130522267282505802) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307900334283) (lf 8781587019075087368230) (lf 130307900334283) (lf 130307900334283)) (lf 3416479)) (node (node (lf 55528357437477) (lf 981902372551442490) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 7674611221371986198536) (lf 5302214727) (lf 5302214727)) (lf 1859795) (lf 131950724382778))) (node (node (node (lf 1237127) (lf 14362116182) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 909801899371872264) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 7453178241490100633620) (lf 66526963769431) (lf 66526963769431)) (lf 3293473)) (node (node (lf 5436088337) (lf 9150638988642703196188) (lf 5436088337) (lf 5436088337)) (node (lf 33539064422427) (lf 1130500274499485732) (lf 33539064422427) (lf 33539064422427)) (node (lf 1053968771877191842) (lf 7453277327278972731424) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3162463)) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 50032947060803) (lf 7453115184498247565320) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211051) (lf 8781559999676346351658) (lf 7584211051) (lf 7584211051)) (lf 12080701492)) (node (node (lf 810740302977712260) (lf 1117021358502264890) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8781650092566125297862) (lf 8191237149027105013768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781975) (lf 1080990363735162982)))) (node (node (node (node (lf 286739) (lf 112161460944936) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 9150621006130030886998) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670224) (lf 8781650052977196253192) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195139)) (node (node (lf 1155085) (lf 136355146301546) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1130534357749841932) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 7453205264187376533526) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 12013707411) (lf 1008898681950650408) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 1130512369530224682) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8191147092427720228900) (lf 128108608413863) (lf 128108608413863)) (lf 3441003)) (node (node (lf 1318945) (lf 98962757861428) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 8191029983444245594120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723713584) (lf 8191327243009885143088) (lf 202317723713584) (lf 202317723713584)) (lf 756690508633669660))) (node (node (node (lf 1597603) (lf 128654404042796) (lf 1597603) (lf 1597603)) (node (lf 1044931881915957384) (lf 9150621011627589025888) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14564237461) (lf 7674593209172499939340) (lf 14564237461) (lf 14564237461)) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 9150359765465805717532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 1130514567211335702) (lf 3959857203) (lf 3959857203)) (node (lf 123160269340878) (lf 6272613645666841002010) (lf 123160269340878) (lf 123160269340878)) (lf 3359035)) (node (node (lf 12147990677) (lf 8634085125178692206632) (lf 12147990677) (lf 12147990677)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 7305793449980110340134) (lf 131957033582760) (lf 131957033582760)) (lf 3506547)) (node (node (lf 12013838499) (lf 8855446060660679245876) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 6272640657369000624136) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 1044949476047454278) (lf 974947) (lf 974947)) (lf 810742500255236140))) (node (node (node (lf 10000375941) (lf 819258) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130480481410842632) (lf 1417261) (lf 1417261)) (node (lf 122609976631495) (lf 1071984264059142156) (lf 122609976631495) (lf 122609976631495)) (lf 3227927)) (node (node (lf 1695883) (lf 8265060165114212745244) (lf 1695883) (lf 1695883)) (node (lf 1466535) (lf 1130534358689366042) (lf 1466535) (lf 1466535)) (node (lf 123709555343520) (lf 8191264180520473935898) (lf 123709555343520) (lf 123709555343520)) (lf 3293515)) (node (node (lf 85231410240267290920763402) (lf 8633886968994110799916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294601) (lf 1130525566220091472) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234498218) (lf 7969786166841337839658) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539325)) (node (node (lf 55528894275589) (lf 1008926169741606970) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 7231916385199915925512) (lf 7449731143) (lf 7449731143)) (lf 991349) (lf 1008926172627337306))) (node (node (node (lf 2751602697) (lf 14630551642) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577741) (lf 1130525561388253192) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885015) (lf 6272613642368306118676) (lf 16711885015) (lf 16711885015)) (lf 3227941)) (node (node (lf 11879456909) (lf 8043555127638289121320) (lf 11879456909) (lf 11879456909)) (node (lf 1414163272302936090) (lf 1130517866685792292) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1603345245796859940) (lf 1044943975939096608) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408225)) (node (node (lf 10478020867438799962132) (lf 8265123224305089069100) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99740291179273090748661770) (lf 5682263782215928414216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 1071984266072408106) (lf 7449960551) (lf 7449960551)) (lf 14362435670)) (node (node (lf 10846892702916925472774) (lf 1117004865827799116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7583965263) (lf 7969885227341442498568) (lf 7583965263) (lf 7583965263)) (lf 1693419988264583256) (lf 1117021359777448042)))) (node (node (node (node (lf 1138821) (lf 11275108392) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 8634085152666482901082) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761491) (lf 6051207673089068548108) (lf 1761491) (lf 1761491)) (lf 3285391)) (node (node (lf 81000834017446539126980612) (lf 756690503197851676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 1130494775867523092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510338079) (lf 8191093041535610290198) (lf 6510338079) (lf 6510338079)) (lf 3326257)) (node (node (lf 14161207443) (lf 7896125290236420390952) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 138004279935018) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1044943976207532068) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)) (node (node (lf 1297089471455674384) (lf 1116991671687921716) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921869) (lf 6272586614173472079880) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074417) (lf 7969885260326791331908) (lf 132507192074417) (lf 132507192074417)) (lf 85770967482396))) (node (node (node (lf 1409359877) (lf 112162266251316) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 1080992560946430052) (lf 32438747504683) (lf 32438747504683)) (node (lf 14094467220) (lf 7453277316283856453644) (lf 14094467220) (lf 14094467220)) (lf 3162383)) (node (node (lf 385041) (lf 810733701544968220) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 1130491477735243802) (lf 1466531) (lf 1466531)) (node (lf 53332689952801) (lf 7453232287984164061210) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 1080956277062664232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98531217821735768159698950) (lf 1130534361507938372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7969885243834116915238) (lf 1925227) (lf 1925227)) (lf 3424633)) (node (node (lf 15235080355) (lf 8855473082258443518004) (lf 15235080355) (lf 15235080355)) (node (lf 1062963875027697804) (lf 7453232278088559411208) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13651122103079349665842) (lf 1071984267951456326) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1053936880133685292))) (node (node (node (lf 13221666949) (lf 117661435084876) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1130488177992351752) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 6493929535256949604372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163)) (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 2023575) (lf 1130500274231050272) (lf 2023575) (lf 2023575)) (node (lf 6778806339) (lf 1044949473094664218) (lf 6778806339) (lf 6778806339)) (lf 3490125)) (node (node (lf 120407060603027) (lf 1008900880973905964) (lf 120407060603027) (lf 120407060603027)) (node (lf 5973352517) (lf 1130534362850115672) (lf 5973352517) (lf 5973352517)) (node (lf 16175177963) (lf 1044942877098541098) (lf 16175177963) (lf 16175177963)) (lf 3441023)) (node (node (lf 99517413499043) (lf 123152013983802) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966989007) (lf 7969786148149640167432) (lf 14966989007) (lf 14966989007)) (lf 991351) (lf 1053962168901124186))) (node (node (node (lf 756683911430455428) (lf 15033204832) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062946280693907596) (lf 1130485979237498892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794139) (lf 8191093040436098662420) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 14026940553) (lf 8855211866882985787432) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 1130496976098770982) (lf 4094124061) (lf 4094124061)) (node (lf 65428391780423) (lf 1044946174962384928) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 88521223348365) (lf 1008900881242652716) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 7305577260705321746440) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090855) (lf 7453376415266868084784) (lf 132507192090855) (lf 132507192090855)) (lf 1106020)) (node (node (lf 11342766243) (lf 9150666036628746534988) (lf 11342766243) (lf 11342766243)) (node (lf 62128917192781) (lf 7969903241739952013320) (lf 62128917192781) (lf 62128917192781)) (lf 16712007896) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 8634112174264247173210) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698602707) (lf 6272586616372495335436) (lf 14698602707) (lf 14698602707)) (lf 3482023)) (node (node (lf 112711552868493) (lf 8633832917002489233436) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833321) (lf 1130517865612050452) (lf 132503030833321) (lf 132503030833321)) (node (lf 105784551419033653416149022) (lf 8191237156723686408214) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473717)) (node (node (lf 1220629) (lf 963862685945610280) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 909823889604427824) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 8191291207615796346916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408241)) (node (node (lf 15100813457) (lf 8043744285419708792884) (lf 15100813457) (lf 15100813457)) (node (lf 1495239061920104460) (lf 7453205256490795139080) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057660081) (lf 7969930296323065118788) (lf 132507057660081) (lf 132507057660081)) (lf 1080949681804935196))) (node (node (node (lf 2483134469) (lf 12080414772) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150639029324633423974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641372183) (lf 7453376395475658784780) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 253959) (lf 9150395794262824747036) (lf 253959) (lf 253959)) (node (lf 4094074917) (lf 1130500273828397082) (lf 4094074917) (lf 4094074917)) (node (lf 1585320401054597152) (lf 8191237158922709663770) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293511)) (node (node (lf 117657878806662) (lf 9150638995239772962856) (lf 117657878806662) (lf 117657878806662)) (node (lf 127008023109831) (lf 1130525565549002822) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 8781559997477323096102) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075)) (node (node (lf 1351717) (lf 1008918473160097850) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 8781623070961850581072) (lf 2023603) (lf 2023603)) (lf 1080962875944468532))) (node (node (node (lf 188423) (lf 131955086458956) (lf 188423) (lf 188423)) (node (lf 11068316684945203691532) (lf 1130496974085505032) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061472918) (lf 8191029990041315360788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178785)) (node (node (lf 2214731785) (lf 8634112140179386712092) (lf 2214731785) (lf 2214731785)) (node (lf 171531867422760) (lf 1130525562998865952) (lf 171531867422760) (lf 171531867422760)) (node (lf 15504007363) (lf 7453223284083444187168) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 981870491076804746) (lf 1080958476085575724) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1477229061658427460) (lf 5534653800828964536328) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175177901) (lf 7674755355251759988778) (lf 16175177901) (lf 16175177901)) (lf 10470121500)) (node (node (lf 99517413499013) (lf 1053968763756265530) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040714443) (lf 7305793433487435923464) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 136348770959460))) (node (node (node (lf 106507) (lf 15435874404) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1130494775330652172) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 7305703368091958116372) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162411)) (node (node (lf 1204243) (lf 7896017203845363302440) (lf 1204243) (lf 1204243)) (node (lf 1450145) (lf 1130514568285077542) (lf 1450145) (lf 1450145)) (node (lf 13208400242012121219110) (lf 6494001601647080685604) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 86321998758028) (lf 8634112148975479734316) (lf 86321998758028) (lf 86321998758028)) (node (lf 129207314784459) (lf 8191020976244990836744) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957436268774) (lf 7969903263730184568880) (lf 131957436268774) (lf 131957436268774)) (lf 15704580202)) (node (node (lf 1384489) (lf 8855419057754612645974) (lf 1384489) (lf 1384489)) (node (lf 132505178595533) (lf 7969930263337716285448) (lf 132505178595533) (lf 132505178595533)) (lf 2056429) (lf 119857237147676))))) (node (node (node (node (node (lf 286725) (lf 94569274638376) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 9150593984532266614870) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670284) (lf 1044953869933281288) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 25636552798)) (node (node (lf 1269899) (lf 131956831289446) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1130517865075179532) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 8191246162823429537812) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3375405)) (node (node (lf 3422773267) (lf 8855247895680004816936) (lf 3422773267) (lf 3422773267)) (node (lf 5033746499) (lf 1130534359494672422) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 7453250307880231714852) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 7453160220494521352200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 8191291214212866113584) (lf 1974385) (lf 1974385)) (lf 16643981319))) (node (node (node (lf 1597579) (lf 123156845821996) (lf 1597579) (lf 1597579)) (node (lf 792726454291169416) (lf 1035951066443448416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14564352197) (lf 1044925282898968588) (lf 14564352197) (lf 14564352197)) (lf 3260681)) (node (node (lf 6346382602072256233604) (lf 774704904525938716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 1130496975025029142) (lf 16174686353) (lf 16174686353)) (node (lf 1008928926708973774) (lf 8781587010278994346006) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277113)) (node (node (lf 10537312403) (lf 8634058103580927934504) (lf 10537312403) (lf 10537312403)) (node (lf 13758931139) (lf 1130525564072607792) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803241) (lf 7453250308979743342630) (lf 136905372803241) (lf 136905372803241)) (lf 3359091)) (node (node (lf 2886000675) (lf 9150566944242804670516) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 7674584199774221926408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367650955440) (lf 1044946177512521798) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1035920280117379083))) (node (node (node (lf 10000343173) (lf 13690830906) (lf 10000343173) (lf 10000343173)) (node (lf 128654404575370) (lf 138001997799494) (lf 128654404575370) (lf 128654404575370)) (node (lf 122610110881991) (lf 8191264172823892541452) (lf 122610110881991) (lf 122610110881991)) (lf 3293461)) (node (node (lf 1187979) (lf 1053928081825677340) (lf 1187979) (lf 1187979)) (node (lf 12148162708) (lf 1130522264061280282) (lf 12148162708) (lf 12148162708)) (node (lf 123709958062288) (lf 1044943975536443418) (lf 123709958062288) (lf 123709958062288)) (lf 3195211)) (node (node (lf 50031738724379) (lf 8264952087519248678956) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489704943750) (lf 1130525565817438282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 8191327237512327004198) (lf 131407411962027) (lf 131407411962027)) (lf 3441021)) (node (node (lf 55528894308389) (lf 1008923970718318650) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 7969759126551875895304) (lf 6375989323) (lf 6375989323)) (lf 1859763) (lf 1035940073810214988))) (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 1130514566271811592) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120901719) (lf 7674539170375017906196) (lf 8120901719) (lf 8120901719)) (lf 3326241)) (node (node (lf 5436219409) (lf 6641602578033813061672) (lf 5436219409) (lf 5436219409)) (node (lf 32439015923739) (lf 1130511269615927332) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531981545509) (lf 7453367399271520305184) (lf 55531981545509) (lf 55531981545509)) (lf 3211615)) (node (node (lf 15944730714125) (lf 8265105209906579554348) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 7674476113383164837896) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 8191291210914331230250) (lf 7584211047) (lf 7584211047)) (lf 1138746)) (node (node (lf 810742502000967812) (lf 1117024657037197370) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712209) (lf 1044942874816839688) (lf 1712209) (lf 1712209)) (lf 2023655) (lf 1117019160485757030)))) (node (node (node (node (lf 548899) (lf 117659019165736) (lf 548899) (lf 548899)) (node (lf 2751766537) (lf 8855491115348650704982) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898653840) (lf 1071984263790706696) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3219847)) (node (node (lf 42334217805837) (lf 136355548954736) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 1130485979774369812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510338139) (lf 6272631657866327261206) (lf 6510338139) (lf 6510338139)) (lf 3211569)) (node (node (lf 14161191059) (lf 1035920280117526568) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 1130514568553513002) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1044931881579446308) (lf 131407143526567) (lf 131407143526567)) (lf 3457387)) (node (node (lf 1297054836638056464) (lf 1035926877187293236) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8634058124478159274122) (lf 1044917586049024008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 8781650074967428808752) (lf 202317723467824) (lf 202317723467824)) (lf 774704907143184412))) (node (node (node (lf 7158066364012550996100) (lf 131952938975276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915941000) (lf 8855491120846208843872) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14497235140) (lf 7231889365801174908940) (lf 14497235140) (lf 14497235140)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 810733698726395932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 1130517865746268182) (lf 1482931) (lf 1482931)) (node (lf 122610177982670) (lf 7453205266386399789082) (lf 122610177982670) (lf 122610177982670)) (lf 3391803)) (node (node (lf 12147925125) (lf 8855446054063609479208) (lf 12147925125) (lf 12147925125)) (node (lf 5839118407) (lf 1130514570298343492) (lf 5839118407) (lf 5839118407)) (node (lf 136355080093864) (lf 7453367402570055188518) (lf 136355080093864) (lf 136355080093864)) (lf 3252619)) (node (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 6494001586253917896712) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 8191327255104513048646) (lf 974931) (lf 974931)) (lf 94567328596012))) (node (node (node (lf 11074117765) (lf 15704342586) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 666607519493423112) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211661586583) (lf 5682272796012252938260) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 1695879) (lf 8486421093999130017820) (lf 1695879) (lf 1695879)) (node (lf 1466519) (lf 1130493677161185312) (lf 1466519) (lf 1466519)) (node (lf 1859683) (lf 1044946174559731738) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 8855247897879028072492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973352519) (lf 138004280246352) (lf 5973352519) (lf 5973352519)) (node (lf 9224444023324234301610) (lf 7305793452179133595690) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 88253503491431971867082756) (lf 1035947767908483130) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 7305703361494888349704) (lf 7449862223) (lf 7449862223)) (lf 958565) (lf 119855827943514))) (node (node (node (lf 9740061023700435124228) (lf 128657491050586) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 138004279656456) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930391) (lf 7453205263087864905748) (lf 136904298930391) (lf 136904298930391)) (lf 3309861)) (node (node (lf 14026940557) (lf 8264916056523206393896) (lf 14026940557) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 1130525563267301412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892455) (lf 7674755349754201849888) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 88521223397525) (lf 8486484153190006341676) (lf 88521223397525) (lf 88521223397525)) (node (lf 99740291233317385855918090) (lf 6051198663690790535176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960527) (lf 7305793455477668479024) (lf 7449960527) (lf 7449960527)) (lf 14630871130)) (node (node (lf 88859811084653856798556166) (lf 8634112166567665778764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 8191246156226359771144) (lf 62128917192783) (lf 62128917192783)) (lf 136905775456473) (lf 1117024658043895920)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 8855446081551400173658) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794259) (lf 6272568601973985820684) (lf 1794259) (lf 1794259)) (lf 3318163)) (node (node (lf 81000834017453136398098442) (lf 7527028272577902870556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11216124826914795094032) (lf 1130496974890811412) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6376087639) (lf 6494019608349008805910) (lf 6376087639) (lf 6376087639)) (lf 3375413)) (node (node (lf 12013756563) (lf 8265060171711282511912) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 1130534359763107882) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7674755351953225105444) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 1297089471455658000) (lf 8265060178308352278580) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 1044943978355015748) (lf 132507191877809) (lf 132507191877809)) (lf 1035913685531148316))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 1117021358502264932) (lf 58827026571307) (lf 58827026571307)) (node (lf 14497120404) (lf 7674638245168773726220) (lf 14497120404) (lf 14497120404)) (lf 3211535)) (node (node (lf 647185) (lf 8486313007608072929308) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 1130493676758532122) (lf 1466515) (lf 1466515)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3162439)) (node (node (lf 1252047977422446598) (lf 8634112146776456478760) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 118211393151171) (lf 1130514570432561222) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 7674755353052736733222) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 12013887651) (lf 9150620987438333214772) (lf 12013887651) (lf 12013887651)) (node (lf 1062962225558880396) (lf 7674593206973476683784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 8191291228506517274698) (lf 2056439) (lf 2056439)) (lf 1080958477897957420))) (node (node (node (lf 13221798021) (lf 123158993305676) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1130491476527284232) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 7305586274501646270484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277083)) (node (node (lf 2214731789) (lf 8634058096983858167836) (lf 2214731789) (lf 2214731789)) (node (lf 135251876954262) (lf 1130512368859136032) (lf 135251876954262) (lf 135251876954262)) (node (lf 6778806307) (lf 8781587012478017601562) (lf 6778806307) (lf 6778806307)) (lf 3178833)) (node (node (lf 85772310036618) (lf 94564711350316) (lf 85772310036618) (lf 85772310036618)) (node (lf 5436383241) (lf 138004280361054) (lf 5436383241) (lf 5436383241)) (node (lf 15906726093) (lf 7453376411968333201450) (lf 15906726093) (lf 15906726093)) (lf 3473791)) (node (node (lf 99517413531813) (lf 1035951066443415610) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040730831) (lf 8191147077034557440008) (lf 16040730831) (lf 16040730831)) (lf 8121147495) (lf 1035951068926492768))) (node (node (node (lf 92368171745412) (lf 128657893703776) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062944631225090188) (lf 1130488178260787212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909905947) (lf 7453232284685629177876) (lf 52232909905947) (lf 52232909905947)) (lf 3260711)) (node (node (lf 11879587985) (lf 9150359772062875484200) (lf 11879587985) (lf 11879587985)) (node (lf 4094074925) (lf 1130500274633703462) (lf 4094074925) (lf 4094074925)) (node (lf 65428391780391) (lf 8781559994178788212768) (lf 65428391780391) (lf 65428391780391)) (lf 3375461)) (node (node (lf 720662262378037388) (lf 8486511174787770613804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509478091) (lf 7453151213295266594824) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 7674737344151785357360) (lf 132507192090831) (lf 132507192090831)) (lf 1138788)) (node (node (lf 15503532199) (lf 981902373222563926) (lf 15503532199) (lf 15503532199)) (node (lf 7584096337) (lf 8191264170624869285896) (lf 7584096337) (lf 7584096337)) (lf 2056427) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 98967589650476) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 8855473103149164445786) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134467) (lf 7453178237092054122508) (lf 14430134467) (lf 14430134467)) (lf 3383707)) (node (node (lf 95118293049477) (lf 8855193845887406506012) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 1130534358286712852) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195735) (lf 7969885235038023893014) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 10182836931262867980292) (lf 8855401018067335692328) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8338874188302428700867) (lf 1130514568956166192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1044949473765752868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009)) (node (node (lf 123156108116112) (lf 8265105214304626065460) (lf 123156108116112) (lf 123156108116112)) (node (lf 1495239061920055308) (lf 6125057697579801018376) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506789224625) (lf 1044949475913236548) (lf 132506789224625) (lf 132506789224625)) (lf 774711497837576199))) (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 9150666050922397696102) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 65427317907479) (lf 7674737324360576057356) (lf 65427317907479) (lf 65427317907479)) (lf 3326223)) (node (node (lf 385055) (lf 918820090991296540) (lf 385055) (lf 385055)) (node (lf 3557072917) (lf 1130511268944838682) (lf 3557072917) (lf 3557072917)) (node (lf 123710025179345) (lf 1044942876024799258) (lf 123710025179345) (lf 123710025179345)) (lf 3342663)) (node (node (lf 1269787) (lf 810742494819418156) (lf 1269787) (lf 1269787)) (node (lf 963883583311200390) (lf 138004280164422) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630361895557480490) (lf 7969930279830390702118) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847)) (node (node (lf 55528357404707) (lf 1035940071326974010) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 1071984268622544976) (lf 2056419) (lf 2056419)) (lf 119856096297018))) (node (node (node (lf 319495) (lf 136353133035596) (lf 319495) (lf 319495)) (node (lf 11068316686594672459788) (lf 1130500272620437512) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 9076798001593970114710) (lf 8781325800401094754324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 3288473609) (lf 8855473069064303984668) (lf 3288473609) (lf 3288473609)) (node (lf 20938948660) (lf 1130534359092019232) (lf 20938948660) (lf 20938948660)) (node (lf 15504007331) (lf 1044925284241145888) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 119857170497674) (lf 1116987273641410604) (lf 119857170497674) (lf 119857170497674)) (node (lf 1477229061658411016) (lf 5682227753418909384712) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15906480301) (lf 7969903260431649685546) (lf 15906480301) (lf 15906480301)) (lf 11275395112)) (node (node (lf 6641602578041397330052) (lf 1080990361923141690) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966972615) (lf 7453367386077380771848) (lf 14966972615) (lf 14966972615)) (lf 16712130791) (lf 1053968763756265479))) (node (node (node (lf 221195) (lf 15704342628) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1130496974353940492) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 7453277320681902964756) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 1543675923) (lf 8043591156435308150824) (lf 1543675923) (lf 1543675923)) (node (lf 1441952) (lf 1130517866820010022) (lf 1441952) (lf 1441952)) (node (lf 131407277777123) (lf 7453232293481722200100) (lf 131407277777123) (lf 131407277777123)) (lf 3506533)) (node (node (lf 87971467526284) (lf 8855473077860397006892) (lf 87971467526284) (lf 87971467526284)) (node (lf 120410416439491) (lf 1044916486537379848) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913796814) (lf 8191264192615101841456) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15704342539)) (node (node (lf 26940786663461) (lf 9150566962934502342742) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353743) (lf 8191291192222633558024) (lf 132506252353743) (lf 132506252353743)) (lf 2048236) (lf 123155772080156))))) (node (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 1035945568885309526) (lf 2751782921) (lf 2751782921)) (node (lf 1008921229322190992) (lf 8781623031379431981064) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 25636487262)) (node (node (lf 1400971) (lf 136354877866086) (lf 1400971) (lf 1400971)) (node (lf 62125695688749) (lf 1130525561656688652) (lf 62125695688749) (lf 62125695688749)) (node (lf 1126020317460381850) (lf 8191327227616722354196) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457325)) (node (node (lf 10134659219) (lf 963862685005856808) (lf 10134659219) (lf 10134659219)) (node (lf 5570617411) (lf 1130500274902138922) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 7231916400593078714404) (lf 131407277777063) (lf 131407277777063)) (lf 3359083)) (node (node (lf 6375596059) (lf 918833285130829876) (lf 6375596059) (lf 6375596059)) (node (lf 8634004080183119200394) (lf 7674521149379438624776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856716849) (lf 1044949474571059248) (lf 62129856716849) (lf 62129856716849)) (lf 16644104312))) (node (node (node (lf 1335443) (lf 11543543852) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957412) (lf 1080987063388242016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14564352149) (lf 7231871351402665394188) (lf 14564352149) (lf 14564352149)) (lf 3293449)) (node (node (lf 7526974222789667537028) (lf 8486276978811053899804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961228892078224) (lf 1130500273559961622) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123160269373654) (lf 8191327228716233981974) (lf 123160269373654) (lf 123160269373654)) (lf 3309881)) (node (node (lf 12147925139) (lf 8855419032465845207080) (lf 12147925139) (lf 12147925139)) (node (lf 13758931077) (lf 138004279984176) (lf 13758931077) (lf 13758931077)) (node (lf 136355549880550) (lf 7453277330577507614758) (lf 136355549880550) (lf 136355549880550)) (lf 3391859)) (node (node (lf 11208532131) (lf 1008905279289163828) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 8191093033839028895752) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085497268139327664) (lf 8781560015069509140550) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 810742494416699399))) (node (node (node (lf 11074084997) (lf 14630469690) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 138003608412254) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 122610110881943) (lf 1044946173620207628) (lf 122610110881943) (lf 122610110881943)) (lf 3162391)) (node (node (lf 1187975) (lf 1080949679992553500) (lf 1187975) (lf 1187975)) (node (lf 99517749035156) (lf 1130525562596212762) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709958062240) (lf 7674755346455666966554) (lf 123709958062240) (lf 123709958062240)) (lf 3244363)) (node (node (lf 50031738740763) (lf 810742497637990444) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436399685) (lf 138004280197194) (lf 5436399685) (lf 5436399685)) (node (lf 131407411765419) (lf 1044953871946547238) (lf 131407411765419) (lf 131407411765419)) (lf 3473789)) (node (node (lf 55528894341157) (lf 1053959967663112250) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1044928581165465608) (lf 7449731147) (lf 7449731147)) (lf 1728691) (lf 1053954472319729740))) (node (node (node (lf 1630343) (lf 136353804124246) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1130517864806744072) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967257) (lf 7969687075554907602964) (lf 8120967257) (lf 8120967257)) (lf 3178789)) (node (node (lf 9731940489) (lf 774711498777133096) (lf 9731940489) (lf 9731940489)) (node (lf 1414163272303001642) (lf 1130512369127571492) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1603345245797105732) (lf 1044942876427452448) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277151)) (node (node (lf 18143888187405) (lf 8634040091381441675308) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979607107) (lf 7969624018563054534664) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211023) (lf 8191327239711350259754) (lf 7584211023) (lf 7584211023)) (lf 13691314252)) (node (node (lf 810742502202318980) (lf 1008918473428697164) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465229) (lf 7453376393276635529224) (lf 5436465229) (lf 5436465229)) (lf 2023639) (lf 1080992560946429959)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858042454056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 1008926170010091610) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 6346436651858344083484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126824) (lf 1130488178797658132) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510338135) (lf 6493992586751244533782) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 10403111059) (lf 1053934678895444008) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 1130517867088445482) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8191237164420267802660) (lf 127008828350631) (lf 127008828350631)) (lf 3162479)) (node (node (lf 10625756950164884652048) (lf 1053941275965210676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1679437) (lf 5903651732698609958920) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 1071984266475061296) (lf 132507192107241) (lf 132507192107241)) (lf 85771235573788))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9150666047623862812768) (lf 1400875) (lf 1400875)) (node (lf 14497235092) (lf 7453250294686092181516) (lf 14497235092) (lf 14497235092)) (lf 3260685)) (node (node (lf 139275) (lf 7527082315773431414812) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 1130525562327777302) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 7453223280784909303834) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 810733704834072708) (lf 1035920280117870632) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6912860231) (lf 1130517868833275972) (lf 6912860231) (lf 6912860231)) (node (lf 1117024664621465768) (lf 7674728331454972461094) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375481)) (node (node (lf 11476983971) (lf 1080962874132430900) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027697860) (lf 7231871349203642138632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 1044953874094030918) (lf 811091) (lf 811091)) (lf 981879286095626284))) (node (node (node (lf 13221601413) (lf 16107044922) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 1130484879457419272) (lf 33538393350187) (lf 33538393350187)) (node (lf 135804653068487) (lf 6051207677487115059220) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 113259362467974) (lf 8633995046589074866204) (lf 113259362467974) (lf 113259362467974)) (node (lf 1368215) (lf 1130494776672829472) (lf 1368215) (lf 1368215)) (node (lf 6913040483) (lf 8781559990880253329434) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 85232590957989897477251082) (lf 9150395803058917769260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5436399625) (lf 1130534362313244752) (lf 5436399625) (lf 5436399625)) (node (lf 9224435015574619766954) (lf 7453367404769078444074) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707)) (node (node (lf 95119098552483) (lf 1053962166686400570) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027448523) (lf 7453277314084833198088) (lf 14027448523) (lf 14027448523)) (lf 958517) (lf 1035947770391609434))) (node (node (node (lf 756683911430455428) (lf 131956025983066) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792728653582860428) (lf 1130534357481406472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950553) (lf 7305649324896429572116) (lf 16711950553) (lf 16711950553)) (lf 3162407)) (node (node (lf 10805715081) (lf 8486276985408123666472) (lf 10805715081) (lf 10805715081)) (node (lf 4094124085) (lf 138004279885860) (lf 4094124085) (lf 4094124085)) (node (lf 61029808365639) (lf 7969903254934091546656) (lf 61029808365639) (lf 61029808365639)) (lf 3473761)) (node (node (lf 88521223397517) (lf 8634058105779951190060) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385788735498) (lf 6272559592575707807752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 7453367408067613327408) (lf 7449960495) (lf 7449960495)) (lf 15033491552)) (node (node (lf 10847144907794660253702) (lf 9150621000632472748108) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6510223437) (lf 1044943974328483848) (lf 6510223437) (lf 6510223437)) (lf 16712122600) (lf 1117024658312331376)))) (node (node (node (node (lf 1335429) (lf 128654135607336) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 9150593986731289870426) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 6493929530858903093260) (lf 1728707) (lf 1728707)) (lf 3350935)) (node (node (lf 95118293082253) (lf 8043537106642709839900) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914660876304) (lf 1130500273425743892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6376087631) (lf 7453250300183650320406) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 14161240211) (lf 918826689671823400) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 1130511270421233712) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 1044946175230820388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342703)) (node (node (lf 10805813393) (lf 8855355988668131672116) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 7969687068957837836296) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 7674755369545411149892) (lf 132507057856721) (lf 132507057856721)) (lf 1053928081825431559))) (node (node (node (lf 4630585349) (lf 119858847760436) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 1117024657037197412) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 7453367388276404027404) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 253963) (lf 8633886960198017777692) (lf 253963) (lf 253963)) (node (lf 1482805) (lf 1130494776270176282) (lf 1482805) (lf 1482805)) (node (lf 1585320401457315920) (lf 7453277323980437848090) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211591)) (node (node (lf 10256777031044682629126) (lf 8855473075661373751336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 127007486173379) (lf 1130517868967493702) (lf 127007486173379) (lf 127007486173379)) (node (lf 58830516477995) (lf 7969903258232626429990) (lf 58830516477995) (lf 58830516477995)) (lf 3473785)) (node (node (lf 15235113123) (lf 9150639001836842729524) (lf 15235113123) (lf 15235113123)) (node (lf 1062963875027648652) (lf 7969741112153366380552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023651) (lf 8191327260602071187536) (lf 2023651) (lf 2023651)) (lf 98965375107124))) (node (node (node (lf 7231862348606289805445) (lf 13691027532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 1130493675550572552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798002144061571222) (lf 7453160227091591118868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 3288473613) (lf 1008892085149630492) (lf 3288473613) (lf 3288473613)) (node (lf 8120606761) (lf 1130514567882424352) (lf 8120606761) (lf 8120606761)) (node (lf 7181492323) (lf 8191327230915257237530) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 981870491076804746) (lf 1035922479140782124) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5973254153) (lf 1130534363252768862) (lf 5973254153) (lf 5973254153)) (node (lf 15906726061) (lf 7674737340853250474026) (lf 15906726061) (lf 15906726061)) (lf 3506559)) (node (node (lf 95119098552453) (lf 1080987063388209210) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893198023) (lf 1044931879700398088) (lf 13893198023) (lf 13893198023)) (lf 974951) (lf 131950724382820))) (node (node (node (lf 92368641532038) (lf 131956428636256) (lf 92368641532038) (lf 92368641532038)) (node (lf 1062946280693858444) (lf 1130491476795719692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 7305676346494193844244) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 14027071633) (lf 810740295796162600) (lf 14027071633) (lf 14027071633)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (node (lf 61029808136231) (lf 8191291205416773091360) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 87971467575444) (lf 9150593961442522431532) (lf 87971467575444) (lf 87971467575444)) (node (lf 120410282221763) (lf 7674512142180183867400) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058063) (lf 7969885249331675054128) (lf 132507192058063) (lf 132507192058063)) (lf 15436144742)) (node (node (lf 15503515811) (lf 8486484176279750525014) (lf 15503515811) (lf 15503515811)) (node (lf 101553901350691461298487312) (lf 1044946173351772168) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2056411) (lf 10469457948)))) (node (node (node (node (lf 1597575) (lf 11543199788) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 9150621008329054142554) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430134419) (lf 6272613637970259607564) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 112710479093893) (lf 6641602571436743295004) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 1130488178931875862) (lf 16174686381) (lf 16174686381)) (node (lf 123710025195727) (lf 8191246163922941165590) (lf 123710025195727) (lf 123710025195727)) (lf 3178809)) (node (node (lf 1243008891726479364) (lf 8265123222106065813544) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 1130517867491098672) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1044953871812329508) (lf 136905372803303) (lf 136905372803303)) (lf 3457393)) (node (node (lf 1335331) (lf 963869283015376948) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367919587536) (lf 1044953873959813188) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 774711497837576203))) (node (node (node (lf 2483200005) (lf 128654940913716) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 9150666053121420951658) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151174) (lf 1044943974596919308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178773)) (node (node (lf 647199) (lf 981870486714007580) (lf 647199) (lf 647199)) (node (lf 93091568025196665124454420) (lf 1130512368456482842) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123710025179297) (lf 7453376403172240179226) (lf 123710025179297) (lf 123710025179297)) (lf 3424585)) (node (node (lf 32437673631771) (lf 7527082324569524437036) (lf 32437673631771) (lf 32437673631771)) (node (lf 1035941177349128326) (lf 1130534361642156102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 8191291208715307974694) (lf 131407546245347) (lf 131407546245347)) (lf 3375485)) (node (node (lf 55528894275619) (lf 1080976068271767610) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 7305676339897124077576) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1044957173836922968) (lf 2056403) (lf 2056403)) (lf 123154631229498))) (node (node (node (lf 581639) (lf 119861129461846) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1130511267736879112) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 6272586620770541846548) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 5435957257) (lf 9150620974244193681436) (lf 5435957257) (lf 5435957257)) (node (lf 20938948648) (lf 1130494776941264932) (lf 20938948648) (lf 20938948648)) (node (lf 15772442819) (lf 7453232291282698944544) (lf 15772442819) (lf 15772442819)) (lf 3473755)) (node (node (lf 1286173) (lf 8265060173910305767468) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 8191264189316566958122) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 11275427880)) (node (node (lf 810742502202319010) (lf 1117019159478976570) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 16040714439) (lf 7674728314962298044424) (lf 16040714439) (lf 16040714439)) (lf 16712130775) (lf 1053968765702455398))) (node (node (node (lf 352267) (lf 16107044964) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1130500272888872972) (lf 3154468903) (lf 3154468903)) (node (lf 120410684874907) (lf 8191147083631627206676) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 1812111379) (lf 8264952085320225423400) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1130522264866586662) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 7674593222366639472676) (lf 128108608643271) (lf 128108608643271)) (lf 3539301)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 5682272789415183171592) (lf 129206509461699) (lf 129206509461699)) (node (lf 131957436268750) (lf 1044946176036126768) (lf 131957436268750) (lf 131957436268750)) (lf 15704612970)) (node (node (lf 2751782949) (lf 1008923970986836054) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353741) (lf 1044949471886704648) (lf 132506252353741) (lf 132506252353741)) (lf 7986864223) (lf 10469802012))))))
set_option maxRecDepth 524288 in
private def p28686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c72e818d01a2035406d8a8b14de085c73bc04300e539760af8e75159639740b180eb151539d62fb8e73810a056272ece5d02c6020c5454e718b8216d4031806505a9209e02e8205026207ac326c64d0e2a19d23d4c0dd0f4f04c403686418c8e1cec30f42dd8cba02ee39e8640816f02ec0fd80b7104e39b458a807f0bea39c40ef8af1038a083410487a9127a252c3d587a714de2d64594823901e20bec06782a715ba0ee42ce8b4f01c6030c31986090cb61a7c0c982dd096a3942738c0bb03f6170416182c500a207840d38b050406081c5378de5165102ee2fb88231cda02ec58a4e6d8bea39960438244817702ec7368b5700fe018c40282cf160a01740d2827f03d619bc33986090c221a2c31b8e71165239941464e71816e0a8417d8add1ce2033c1dc83d30186038c5a74e7195ba020c0428a8b02f22b2c0b1878c9cdb01fc05d8063016e39641678b0500ba069413f81eb0ce6184431b80c301a2399417d8add01aa038c5458b4f0106079c0678acb079e11dc5a44e6581a2018c59480d701ba393e5458a6f1bf3010c038461d87420e221b3c0e5169d090e07d81011c9d06fe6ed8b4e817702ec5ab8ab1100a02dc41385f70bea17042da82d500ca07cc1218b150c3a2b2c08081cb037e0bfc1b38b4912c302246fc43678bea0d9c3d98960837f1924306860b0c8e1824314810100fe016c0df802f001e068c5788051009a084c54e8a8b14de034c0b2808e8397016c09841bf80b6191c32486090c1a1a7c3058e6503ca0b640e58af1037e003a732c2b705b1072e0f282d903962bc24b0cacb0bea0d9c182836312b22cfc4b0814507ba22a470e80ce8c3b016c2fb85c1010a057400a80fb02122a7416281e502622bc432382bd0c121a7c16c40bb9562016c05b85f70b82125430e8477159602140ae80bb002a009c07d8109162a2a7409b82c50c8e07943048af10cce068c15e803f039929260f589518c2a19da30ec48d092a12244138a490bee17d42df85b51692022470980bb08ba2c544b2895112ce134429c87070c3a1cfc7328acb02b20574014838d079e399e0cc84c89ccb0b8c2fc4e4b8ea21c263a18708928719dc06186150c75079e2fb8e64817717d412240b7817602f47378add016e2b2c0c28ab103ce39c434582cf05f618245828b290cde07ac7368e67033e2c543d0824083cf39bc56e80b7159606145588063104e07ec0f382cf160a07fc1038af114de014472541e783f617044a182c503bf077c00b81e6928717dc2e08af1058e07144a18147127902de7378add016e02c441385f7010a05640ae816d02be05bc00a802701f62a745458039011e18ac316860d0c221a343218e7103f6078457881c5023939c67378add017a02c417d828d165139be2fb817f03022b2c5588e69810a3992733c1fb017a02dc05885f70bea0a1414682fd0d161a34304860d0cde18ac73480cb048a399c58a8b5707a60f645a78b491cda2c141678ab1030a2b2c0ac816d02de2a7454583930072024a736c0bd017639ae0d281ea9cd317dc7348acb030a061c5588b57095a376c2238451169e2d4c1a68b3e9cd317dc0428e691cce12a45ab4e698bee05640ae8199021e2b740c08ab09ccf17dc0c4818715622b2c732c10f02b9398e1468e6181861a2c72fc73b0c6539760af816102c62a745458e5b8096029272cc5f70bea0f241e28e57967e384c5a4407580c201d272ac065034e07e238fc58b0c37186c38f4e5381e20bf2728c5d30c0637266e485ea9c9f39245654e4d88ca2082725c0ef00dd39262fb8e47810a0572722c5c10b6a0b52721c5fb0bea0a8c2d085a707aa160a376c46707ea1bb20d9c46b0be106c60d881b30b9139062ea85ea82d705140b54e3f8ba6181271ec5eb0b96186439846978e861a5a71dc61d1c731cfc2fc4e3787ea38d637584b6887f176c198843e9c670ab41624dbb8ac636ea718c5e10be11d0625c86eb8dd6186630c87410bf138be0d5802c9c5b01340f04e2b8806168a714c3d30b3a033c07b82fc9c4f147c712c5dd0bdd1b6e3a786da9c47387c2e446998e6a1a62710c2a5019d387e013802909c538760cb809902f1386e2de85fc9c3318042c4874d0e9e1c62376c5eb081b12dc39987350dd9101620280c90819385e030822100e93856160810b025d384e04483d706260e32708c107025d383e097802703c538361488e0b8cde1cec3454e0981920672703c34d17dd3816033833f0bc60cf2701c7150c99142619f84ff0a121722700c0cb019a00b26ffc5cd09d637f62fc86f90e6a1d120d5c1ab035a17226fdc06707ae0cf26fcc3d9071937de03080f700e137d61f080ce9be70f4c2524c87990e316c21c8c849be303bc0ce4def81de37b603080709bd711cc6ed8de28dc71cec3714de989820f4c2054de78bba17c26f2c06101e20874039445b80c20884039445588b616e422a4de394ca11dc5354dd781120c346eb4de187a2377e033830b067d377603080f300e5376e26083d30951376603080f300e1375e1cf83cf070937561e8833c9ba711e42fc86db1ba31d3c39f4dcf835e09026e6c7310def1d0c37b46878bf21a1c39087469b9715742fe4dc98e5e055e3a7874c822f045c0ab4dc7882e10640164dc58916104423c4dc388c20fbc6e145eb8b9617aa4f4c3f107ea27a26e1c33106b5) (q (ReplayFast.packedGroup 6 0x1f403f8ab8952b039406e8a669297069c02685c11cb6240e16281e48f53020c05b8065008217ec2e0827112060b3c161815105fa033c74c8a9d1cb61ea454a894b057a17042df8119152e2a34547827d030a2a6a4a5c5f511ca252c0fa856b12912a6e03e83b900b6040473180e501ba3a7404185bf0b7a293c54d8043079e0f440548e0107520c7254acab51d4e39da3d4c5fb04e20bf472d80831d5a3a943d485a307f602a454a8aa3156a040472f4a95849a2ae45528ea115293ab67538ea9049a3aae55d8185154d3aa655c818515493a9e551818515691ea62fd827105fa396c2e082c31d4a1ea455a8e7780fa39da752cabb15c62a9c54b8ea182023a7272dc08302e6396a74ec05b057a0b640988e8995621a7a3d4c083049a2ae4552805b02023a24052802f00861ea452d4e898bea05cc54a82bd107e158c4204e77877217ec13880830b8216fc5718aa3156a2b8402d81011cbe02a4052838f02e6046470082ff06e204c457486490a6a1834737c6c506d5397e02d802f00861ea452b4ab18e76191a54ecab100862a725a9c20915752cce10d8b2695e301b40618e5f0c3d2b9621d81369207005c4818ab183f601940a8806f153b2a2c571820f14ad2a2e104820d14b9240e0f980170bf6020c05b827100ca01042e081f7058606fc481824315c2054405282fd02e62a5415e8806920706fc0158017010617ec2fa89351206159449c85a301da02a41fd83a900e60cfc33381c71261199e5728a5706962b9a121c2370ad624320dfc5f511e215ac47740b78bea06fa020c5fb0bea02dc54580831d122c140208271037f06bc12440419d3a2c1417d8add1cde3a2457882cf1562016c12181310c8e182430f8041042e29bc01a80db00d9010605b824b15163a245788261162a068c5828e9d059e2ac402d82fb15ba39bc12181310c8e18243338a9d0c921834305807f010606fc5a78041166600d46ee8a6e966717dc2fa800f05fe0e2c5a4830306522cca54ec02f0096073415e8a9c8083068c03f83a907422ccc5a480410606003a0dfcb0505f62b7473782cf1562016c12181310c8e182432d80e31d422b2c54581bf00ca39dc5998193031a12d40b08b5308562a72750ce7502be063273bce7706aa29ba74ece89160a01945788a8b037e07ec1068e7714dd2c167448af1160a07fc7448af1160a068402e80b704963a7405880bd1cde2b7417d8e8d16513a767448af1160a068402e8a8b010606fc05b8e9d1652098458a807f04fe3a840f586730e5a39c431b80cf0772030a750c0b715163a7459482fb15ba036c0718a6f169e010c7504ea3853201ca750c2991bb93a767448b051516020c05b824b0bf617d414282710492005c0138e49159601f474e8e9701c2039406e8add169e37dc5374e9f88a604ea74ec5f51516020c124801d037e3a6e1dc80ce9d2f09ec02e8e629d2306140984e8995163a2456e8e99159602dc1338b291d2229bc06e805904c62c5413c807f010606fc1258e71041e3a5c0678609077219bc7318e6b030a2c141678ab09d3305bc73a4e97841e037474ac68b05193a4e019806c9d232a2c0268061037e01c2747c24b1d1b0a3470581ea9d171cec3374e8983162a2c05b826705f9393e030806e951702dc2fd8e4f010e2a2a727c0b70bf6393c545c275016e21bc17d8add1516092c744815f02c639d45654e8981aa39bc03d818d0cba1834315808f005e00c46f28a6e9cff1cf43294e4f816e21bc2fa825f0492005c01381af160a392457880b710de0bec2e08299058607fc5458add159605e40b18891057a04bc54e486f8bf617d4364c27304ee0d9e0438366837f02dc2fd85f5018a0a740df8273074b09dc1b3c1a9049106fe05b829d02a303a417e40b79cda2c5405b8e4f05f62ca41288a8b01d239b458a8e4f05f62ca405b82511516020c1268af1009a02940b78acb02be02dc7368b151c9e0bec59482511516020c1268af1009a02940b98a9d015209e403f85f701fe0d9c0a88ab100b60614098864b0c2218dc06183a51cb22d245ab83bb037d054605b8e6d162a393c17d8b2904a22a2c041824d15e2013405280a90bee05441d28b4908ee2d5c6ed8b4f0d92111c5a9834d08a22cfa364c5f70332129a1d2c5f70bea0e920a8cb2904a22a2c2fb85f502a22d241d2ce13074a0e8459f8b33068e2d3a309c73d0c6905465948251151605cc54e80ff071e01fc2fb85f510de2d3c1dd8e7f0d92184c32a8151046e21b273fc07f0bee0db411b884690df0e3c2fb8ddb07522d5c5998e59030e39fa1b3ce4f05f62ca405b8e6d162a17dc1b38b4901ca2d3c6ed8b5708ee17ec2fb8b29049a094414580dd15e22a2c537804d08b6168443743678112393c73882fb019e2ca41e783669cff0c0c0a683690caa1c543644e798cb6063a72ec07f04f2038473f4e4f95ba393c72e82fc9493292431d4e4f9cda2c5473c82cf160a09fc0d2805d15ba39bc72780d105fa0634078865b14de1824103866f03d5393e7368b15016e1e3c73c82cf160a09fc02e8add1cde39c403f8e4f1d051e3e2fa8083010a05e43cc82370f1d3a1e02e820303d63a160c6866f0e76196a741c0cf1d030ee473fc18d1cfb030c73dce5f0cb5393e56e8e7101aa036c7274e7995ba39bc73885c10b6a2ac402d82d505fa090c09886470c12) (ReplayFast.packedGroup 6 0x259c2e085b50426030c06a8ad30f620b524b3c5f70bea0f1c1e58859963a384c58c47b183ce2aec031886f1cda2c1c53f807b0bee376c07b8b25079a030c0698a5d0c8e033c0098df68c8f0f341e783d1163a2c6429a830508ee0dba109c5f71c8a079c55d818702fe2c946ed8ad280df2bd44378e6d160e069414181fb00ba07ac33986110c6e29fc03d80d90782030c72281e71576061c0bf8b2500de2b4a0f3c08503cd01be03d83c10ce21834362806f07b20f7458e8b190a6a0e4c182836a80df17dc25484ad097e1144590834d1631001e02085fb0bee17d4323886f00de3ab400382cf03ea0bf41098a7f154e3aac0c48e75164a06646ed84a9163e0f6458e83b30a6a0e4c42c421385fa02c4140807f03f601942fb821304a21ec4146868b0d1a1824306867b0c56259c6ed80f71cbe033c73a816d079e057c0478005007208ec29a8a9892cf17ec2d188850b0e2ab45a68185042a086c5618aeb1cea057c54548858bea25f42b5898084270bf42fd85f70bea29cc0c48a871bb6168c5428587110a15ac444400780823ab4140807f00de07ec323886f1cda01942fb82fd059e07d454b800714e6259c1268a790426292c75783c1079a2a146ed8a8692cf29cc02d828100fe17dc2fa85bf0b6a1ec47148a851bb603dc54380cf079e0f445418a8108ba14d421d8966800f17dc128800707720f041e687b1019e03dc0cd84a916951ec62fa87b30ad61ec254bc28100fe07ec2fb8a7f154e2a5c6ed8b1f07822bc45998a5c952f2a9c140807f03f62c941e68af114ba084c7528ae31c9239d40b680fb1d3a2a5a578c05b0062034c5784ea583f6084c7528ebb808a37ba003c07f04a2035c0034eb79c262cea756c06f0c8e21bc7368041160e29f475b82fd01ae01ec13e81fb1d5a0b3c55280071d5e095452d821315c13ade323886f1cda29f458380410bf617dc16782fd154a3aa40c48e75162206646ed84a90b462c3c1ec858707662c341c9885a80df191c4378e6d00ca01042e0806f160e29f413e807b01ae0bf41678aa515123ab475b8ea91c9239d40b68ec3002a009c162825503ba2b8275bc05b1d753ab62fb83c1079a2c3c6ed8b10951303ec0808e49157101be17e8eb700820a0403f864710de39b403285fb0bea0b3c0378a731512093453c8ec90b462a142c38ead1496083c49c823712213ab60778eac9d9317dc6ed8a87079a06247578a4b008e3772757c05b01ba083c06186330c6e1824308861f0c962d4e036800302612a2602d828100fe2d4c7148a8501ee3abc1078a8914953abe2fa87a111e2033c29a83cf15052a261048a8914f2116e023845a9c5303941e08eae85270a4c0614b538bf617dc0c48a871bb6168c5428587105901be140807f00ca17ec2fb85f504a2035c0378eb10f4223c44758b530ac612644798aaf0b4238a42d14eb180ca39dc10480ef15463ab6023807296a717d4478879d0ada398a037c0d704a20a0403f806500b62d4c09e81851d92083c03780f701de3ac41e08a6680df035c128828100fe17d475680cf002602243d9853500de2992756c101030a016c1dc8eba96a7035c0328ec31d92083c5a98a53156a03bc0238eac9d9317ec2fa87a111e2158c2b688f3000e16842d18e291cbd3b0e2e08e491cea05b400a802702be065c162806f03ba2a2c52b820f10092a2e06b803b15163b06047828d0c561cf43464eb780820a0403f864710de01942e08a7f05fa0b3c5538eb7164a3b0c1e682531d822b8c55d81a71c9239d40b68015058a077275bcaa700b60a0403f85fb0bee376c2d18b1f01b20f0475b8abb1d563b1e0808eba9d6f17047248e7502da00540138197058a01bc0ee8a5d15c6083475b4ec3954e0a0403f85c1164a0f347608abb1c9239d40b68015004e065c162806f03ba2974571820d10093b060c4805b02023b0c3258ec10c22059431b8a97018603440698a5d1d8b01140374ec38312072a03cc04501de01e2760c6490c96183430886530c6e0534061847701a2036458e8b1f1d7f02241e780ce9d7b3ad40614ebb9d4e030a75cc72d0c953ade2fa88170ac6206275ac64b1d671cb431b4ea78c72252e70181308f53083c536464782a21ea40d3804d010602dc0328041019e0bf416783b91d32252c1258a9b0c8e07ec0fc8ea71d5a3acc5838aa70502016c080807314ba04c432586110c6e01ac0614eb383f60ee403285bd0b6a3acc28b83d100e639dc02d820f1d613ace0fd80650a1601cc73b820f00b60ee42fb85f50b7e16d45308a5b1d620f3c1e98deb14ca11745358535087627e2758c27d152a299c757c0c30b0e0a4e31d82930c2b18543484ead83f62aec107807314a53a9e0fd8eab00e639dc0c28ea1841e294a73bc20f14a1191e2fd85f70bea191c7548eab1cbe376c1ec85a31cee06145568aab0b0e14d44f08147144139de2fa8ac31582161c29a8939042a2b2272fce5f158e062454f4e5f830a061c55746479cbe2aec55381010c8e0854593464780b6069c09886470c121a7c16c82b703c5397e54d83b9034e01942de85b5000e039406e8e5f14b62c3c109845b07a2145c0fc4e5f81ba397c109821514d9397e06e80650bee17d40398a53152a0f3c6f58a650a6a2492003c27d0bee17d41468e630d16001c02d805f0c122a94554867b1c2608ec29a8aaa9537))) (q (q (ReplayFast.packedGroup 6 0x79c13e81fb0ca60f1c29a85710e261844339871116021f7602e86468e2307ec2fd85f70bea1f9c2d085210fba1c4450d47e78bee17d43f38a210e23191c387c477156d194e128824d049601fc10985f50bee384c0f3827d15062b0457d8ae9168a0174323804d079a061c33886730c1a184432986370e26030c2b880e5046e1c3c5a0421387ba084a387c0830bea17dc70981e7158209f407683d1014a084c0af8b45079a061c061814b01c203fc56b8e5b153104fe0f3804100de09f40fd80070bf616f42da851d027e2c24041870f049609341278a39110a16842d180ed0c3a1c4429a8b3515d2013411080a914ca0ea41a58b2c8e233b3c03f8a8b0bea15c451887110e26183430886c50ce6191c57c8afb060a0dac578c3231bfd28e6126824b00fe2a2c13e81fb0bee17d42c38ed5051608dc50d8a390ace03b430e8af10186051c24c8ac71bef376c17e4af1810601fc54586350c6e183430886c50ce6191c57c8afb15be0c141b5804d1bed28e603f8a8b15fa2cdc561864707963b3433948858bea2bc451c470f961204fc03f8007151616d42de851d03ce0104037827d03f617ec3878ab7034a191c33786710c121834345867d047614d4560861d0b462b0c07285871c511c3e2fd813f110a2c2403f8007151616d42de851d008201bc13e81fb0e1e168c765858715fa069432386710c1a19f42b1823a9d97079c13e85f70bea237451c8a1d13ba025c769856d152a252a387c5fb027e08bc442827103762c2403f8007151616d42de851d03ce0104037827d03f603b430e8ecf0e1e3b2c57d81a50c8e19c4306867d0476158c46e8ed3114d3b2e2fb85f50a6a276c50d8a3105c605146ff88db0646028c4f6470f8bf608bc138827d03f616142d08221114e14d42b8870f0c123a7e345828e914f2bec532864701ba3832442cb09027e01fc00385b50b7a14740f3806f03f601042fd85f70bea25b44ab897b110a14d42b685a301da187457d8ac1028e051474b88a701c203747698deb15ad2c2609f807f000e2a2c2da85bd0a3a079c020806f04fa07ec4378e9f1d963b6412880d716113b6603f8a7b14ea29dc32380e102fe250a765c5f70bea0ee41e083cd07963b3c5408b37167602241c4825109520ffc4424e9f80de01042fb8e9f1d960f041e683cb166e376c59d4e9f83ce018c2fb85bf0b6a034407280dd01ae2a145258ddb1da601c46f8801509863a7a765c86f027e01fc0038a8b0b6a16f428e81e7008201bc13e81fb0bee3b2c0648b09033609442548ec89d9721bc09f80070b6a16f428e81e700de07ec02085fb1d96168c4428251150229d45428587069e23747698a4a910b17d44bd856311093b2e03f8a8b03ce09f42fb8ddb1d9209445844ec980fe29ec53a8a871d92191a584c27d0bee17d44b6895712f6158c4a5413f800e2a2c2da85bd0a3a079c020806f04fa07ec2fb813f1d3a2bcc55c8b0b14b60f2c06e8ed914fa00c41a7834b161e2c246eb8b0d1dba03dc6ed8ecb162211dc3e74edd94fa2ae454d85f70bea05e456881631db6236c1b288d29db705fc0b180c3012218cc39d86289db33b6409f80071d3a296c5858083069e0d2c5878b0901da0ea402780a89db301bc09f80071d3a296c06e804116160f2c5798a8b04fa07ec4378083069e2c3c0768eca9d3b17d404382451d3a21ba09fc0630bea04fc0438245049221bc00b8ed181ce01c209fc007151616d42de851d03ce0104037827d03f617ec54d8af315722c2c1e58ed101e63b4c09f88dd0b4208841388ae1034207b433786090d163b5c53e80d704aa0a4276bc0830086029209fc27d03f617ec2fb85f5162608841388ae1034207b433986110c6e3b5409f856311b504fe09f814501860a2c4b64ed58bea158c4ed48dd8bee28744ee814511b93b4e0318071008601140bd4ed180822c2c1e581e71536001c54585b50b7a1474037827d03f617ec2fb85a3161e03942c38a1d1296277230ec3cf0c393b3e1e383cb16693b3630881471d49185e06186170c793b2e0f38ab91536018c06783d303de2c44764c673030e3ab63088ea58c6e030a74ec0830bea091413182249297079c14a868b0c1218cc33780c303de252a714c5f51472277411b82909517017402f8af89297051c55b4647834a07b2037c007008201bc54580d11296018c6fc8646952f010c4bec06300e1191e57a8a97160e06940f38abb01a202bc041828303f617dc52e80db01be2b4c58f8ddb044a2c9402686470c1a19c44be46478106259c33e86c50c8e187458e853508ee08ec1b6824b1bef0e3c054461d810617dc2fa861c92972a2c058806f0082001c57a828300ba07ec5538a97160e06946fb8a5d01b62b4c74c8abb03d604044a586749bef01bc5458b3381a22c860308df895e308dc4ee42138bee084a545c00715ea01040378a97160e06940418a8b12ce0a0c02e81fb0bee17d42e085bd0b6a39c40a882d503d6033c0f386731576184431b80c3030e2c941ee83d90a3a2c6458e84f70a6a276c0a38a1a952f020c2fa824504c6092400b801d02a201c41124a8b8bea01f403f8abb160e3924539c027049125f602e85f503d639ac0cf8249160d1ec674c8ad284271144256406f800e01040378b1f15ea21bc7368b07034a0a0c0fd805d03d619cc30886370ce218343628a7f00f6) (ReplayFast.packedGroup 6 0x16f42da828d0d1e1cb4335867315ca3a547358ab71bf2146c07781fb04422b7c0d180711d7600bc5498e61857a07326fcc5f50b0637e41f08e609d2b2a2c0fd8af303d60684589822115c12b960fd828d0d1e1cb43398a8b15360a142fa822b15ca07bc73584ed14b62c2c2bd85911cdf0d3c5874ae5951617d455b8af914b22b942c2857f07720f847318e61830e2c02572c34f15fa03dc2c883d50f6a033a544c3e109510a5e142800d03f617d40fa82cf0af6160c2c28e430b220f7c1f0821504362a5473082970d1e1cb4307864b151209e47374a8980b62c445858a8903122b92737c05b0bea160c1f083df07b601fc6fc8e5f0312392459d8a6b15da2d1407d81a3006a0c140074e61955a2aa41a78a509c2f011403a46e587920f143724e0d81ce3b5a548c1091c9129c65488e0d14e2058453a4e0d82ce058c5474a9195222acc0b28a769bf317d42bd85830b0a0ee4149464784f601742fa8e970772160c2bf84ed0b0a38343234a0d95ae0604555424f849e2a7c0bf8aa08cfb2b440bf81811572079c55246138476030c309867c8cf71cec33d413f941a04fc53e4dd1808e385a562c5f70bea2c347098b0a948f017413e860c948b021c2fa824504963a5a521c1a509ee07c2516c05d1cd607bc27b8b0a94331cb43394a0d84aa094457049cf8cbe188e396862292df17dc2fa8a651c2629823e8c05d040a3a4a389c5f70bea0f1c1e586e595f6384c57c413780b6030c75a81368ca71d3c355462b861a0eda304c1a509e308ec33d86091d29093e0c08185156504fe1268a78801b00340038e44801b001c2fa8713001901be57d84f71669003609f81e70082001c54d800d049e13bc2788afb0ad601ba308c73d0c5508f6730829080df001c037861100822c0c2b2823c8c23039406b8afd0c3a29ea11ec041000e17d42fb8e1315f20f2c545806f04fa07ec2fd861105221a2c304823d12de2884437861d0b4518462fa85f71c262be4126825115be29ec110861d14b20d3c57e44f18082001c0f3813f049e13bc0068a9b00de09f40fd85f70bea01742788e130426194c5a38b45049a0f340c38ae90442299406e860d818613d631b84f38c2219cc73544f1808213dc0d2805d00de09f40fd8b3509e239bc2b5804089e3010427b8b3d00de09f40fd85fb049a09445738a81044218742d18b37152a0f042c3856b034a01742fb85f514423b44304868b052913be2fb85f5156e2b0427b8e13157d093e00681e7153604fc276806f000e01042fd85f70bea14d41278ab709ee2b2455f8213158e13bc1268ab50442294c2b284f10b46288424a848d141a28b422484c489e3018c1e88de106862af42248357158913be0d2805d139d093e020800d027e01bc00384f103ce2a6c29a84f51602084c57c84f309de2a2c5818a430a6a0f1c13e81fb0c1a3b34127823d0c12159474f460d8bf617dc2fa8a1903760934138896e89eb0f1c276806304fa17ec2fb85f50b7e061c23b85651442168c27a8af907a237841a18449085913d62fb85f50fa20c14198836f0d8a183431a86e50186126c06880e101ba12bc5678a591da637c211ec6330cf608ec11e81a3028e2b7c061822101ba2962278c041001a079c54d813f00de13d427b84f11bf2093c7668a450426291a392c5b30bf237443924ed18c6619ec0618147047d3b3676486049d97172c71f8ec98bf237443a64a198bf617dc2fa8565144216842928a231432172c2748e3f1d67055c37a4e9d966e084c5a54deb9bd629526fcc1a500ba14d44e7c27d03f639ba278c13f008213c400681a500ba14d40f38a9b00de09f40fd85fb0bee17d423b89cf0aca0b8c51085a10a4a288c50c85cb1bf239be11d867d0c1a19c40f54df9849a2a666fe84e88e8b1d142fc400d83ce2a6c09f804100de09f40fd80070bee17d45798ab900ba13dc5858e13042637e45868b11078e061c23b80c30c6a18dc30686110d8a19cc0f585f50bee13dc5858e13161a0f1c006856b06dd0a2e02680a4827f079c020806f04fa07ec00385f70bea04fc709821305162a645798b1115722c341e68b2d810237e402e82131622061c5968e629bf3018c06880dd01ae296c6fc8a7c965b084c5888187010201740f3824b165a030c06880dd01ae296c53e8e299da63b5a596c05d161318dc308867303dd2a662fa8713810e091474e886f00c6010c768428b827e084c0f3804100de09f40fd80070516194c29a8a39156e1c4c5804a3980fe01740d28647047619c4442c73d0cf91c4e020800703f601bc09f828b0ca614d41e3822f00fe09f42fd85f70bea16f42da818708ee1f4450d896f0a3209c41108e630bee17d43e9806301a22a54387c3d1019d194e03f82130bea17dc70981e700c62b0457d8b45030e0f3474b80d101ba035c5328df915050a2e03f82130bea17dc70981e704fa07ec125824d04a2194c2c2858705161c3c5608afb168a061c02e8647079a250a388ceb30ce51c3e0fd85f70bea0f1c29a87110e26017438787d08e2707ec1e385350e2201fc76480830e261844339864715fa2b7c07683d1009a102c05287e783320bf2389c0830bee17d431b80c3030e124c0c18499156a2b0c5098ab3009a03b40cc80a48e2301fc5438aed16022d2c041804d00ba03b40548647071e0ea43388b310c1a0c0c73746538426)) (q (ReplayFast.packedGroup 6 0x3adc5a24e7b80fa2bdc53d803702c602424a1c94303d9396e0f78e0b0529396606e87a69c871cb432581589c7f01641008e3b806a01b26f5c4b308762712289c5130b051b962fb85f50dc91e9e02c8b530dd219dc0f5800b000a1e9a5a9c0590c4e193c5a94de3879a3962566cad1139e2b32571c2670b3a0a9a551c4b3018639ec0c946838dd21a0a1b3c5f515c60d9c58349cf8352273a547c063088e04ea546c6b10d79098604185f504c20912520c635018528ce73a824e9463021c05b49cf8bea021c12f82469303273c0c642578b7a16d42fa82568efb188c3164159820204c2038c77b00e2056474c86088d4f3924084817c80e31a9c3be807102b20bec1078ae28d4f1dec042807103f617dc2e089811b8a1a9c0ee4981810a17dc00a815c8efb083403846ad8e861ab2399c05901b606040c681310d033ae432f46678e2a1a020acc77b010a01c40fd85f70b820bf454882c502b21ccc0be80eb0b8216d43bd81e71ce20b5403881fb1c92009c0fc8029002a02142fb815915220b1403485f5107e0b5c44585ef0a3e142c43e82a7038a028c19486668ef701c43be8abb1d421dec547807103f6385a3bec77b151e01c40fd877d00c2011407880728efb01c40fd8a5300b20bec7388ab3041a081c06d8ab5156e2b240d382cf03f22a7c127850b0a0e2afc56583cb0bee17d43be886d0efe02dc55c8281018618cc31b873b0e5a196c3258193026a12bc246897b886e129c56348f5869e2afa318c6830dd218c2145c08301d6099c14548f185f62aea30bc6170dad1dee08d88f100e207ec2da85f511ea0b5c15e877b11162ad42f78dd114a6081c55b81a703f2142c0f18abf00aa0d2c55e48f58bea20fa478c5c105891e762ca857e8e7f0bec2e08a911c923a641628027002a21bc0ee4733810a17dc0ae8159004e005408481dd04ce05f2355c7350e651a1631d80c28c130bec4374297953e2a44546407180e217d440b42178bf617d4067857f0b0603b429085a680e31a1410b86ab15760a5c55b827b00ba01c44378083001a17d47388151019e0f6c1ea8ac1158602040728609051a2ae434782490e5a067c33981ea852f01c44378083016e0a5a355c5fb0bea0214724802705fa092474c827310551a1610b85c10b6a17d434281e705aa0a6415181f5130215ec478897a8d0b085c2fa8299054639b44c08ab90d0a086456446858bea2adc13f8a3909da15942bd8b0484af146428d83df0afd085e10b825685d717ec1ff85a284af17d44264217849617042da85f505d61aac3a786851cda39c439f81e70f420b540fa8217001a1e74583857b04a6390c10a8ae2842f02142fb815902be07d41258e6d0f422a440f385f505f6084410b82a3054205f42bd808b008223d412b81c714621594519425785e22a8c12b8acd14ae016c0c0807f0466036c741473f85d61aac3a7873f05e229026eec5d9091e1812520ca410bf137160138e488d4f0b14084815c85d70bc417482eb055608cc3534a9d8f3e0bf2353c6a711ea294c4b28a7504a6094455a821d1575259602188f381ce37b2353c8f500b223cc17d8ab301b60b6435386a50dd21c54313867500da39ac01a8ab704222ad2479c24b1576094453a85c10bea0bf43cf88f291eb17042fa8a9111e70b1441f48f18aca01023cec79d14fd1e860f385c10b6a17d4142800d05aa07d417e857b1d32390c10a813e8f3f03a472d479d9d320bf23a6ce3b0d551c9e2fa83d50b2215fa149c74f0e9a38fa0dfce6d050a17dc2e085bd0b6a17ec2fa807105260104003827d0e4e239c47588f10f3e1e740df85630ada14744798e130b461e8447a88e91297079c16a48f5828e08f406e80e11bd523a655c853515811e8673885bf092e01cc022804908651c9e1428293000e01c4393449781de394a149c0710526125c393c2030412083c56f8a590dbb011c03a45379bc6294a258c3f306ca2d0224bce6d0b6a170414982d503ce2a6c6fc828505fa01c473885f70bea239c47587a10f3a12c42c1857f019e13b42c280d1032e066c4a5888f0952125c0a28ac689630ee41ed83d507c2126473180e516962d0423b8ac28933051c24c8ac6852701c47388e6d0bee16d42fa85bf059e12c42bd858303f216141dc83df07aa0f8401381a708ba392454d8e5f052623ac47488ef092a0cc459d4293859e0a1417e8eb1153a016c1048ae114f22bac13c80d9052512c614282fd0ac216d428985070bde2b9429b8eb1050a2b945aa87a90b7e16d422e85ef0ac217dc36e83d5096225c424a896889632d5459e8b4d1ca210ec22f84b1098a259236ec0ef0bf617d42bf80cf0b4e004c6ee453791ea172c2e986030ea21d0c36e87270a6d2b962fb85fb0bea376c1f085a70afd14de3cf85f511e217dc47588e7050a0bf42da85bf08ba23a424a8b1104f214dc5638e991d862a1a29bc411028a0b9444785b3033214dc6e288ec8d97040409b40719cda0a5c142800d1ce217042da85f505aa0bf436583df0b061414115822701de011c03846cb83ce2a6c6fc81fb15162b9406880b501ae039474f8eb501960f6c1ea83e1152a2bf45428ac316962d0459b8e6b008602a418284770cee0e3c37486cb06d13ad62de85b50bea160c2bf85210a353a7e53e8b0f01063a561ea80ce9bf309e413d8af295cb2a2c0f38a9b03f6) (ReplayFast.packedGroup 6 0x5246f1807d030e1b5403787bf00820a0402c80c30c6e1cb432586330e76196c4e28ea1059e39be0ac8aac8f7f01bc3df8b5381b6037406f8e97162b271417d8ad88f7f1b540a48041050217d42fb806f1c2602246f1818700fa016406186330c6e1cec39686290ce639bc5a9834f162a18746eb83cf07120e341c7801f019e1efc07b84f71cf62b3a5a9c04115f22d4c58c4e6f8292378c03e81870daa01041408059018618dc39686730c661cec32d85f50bee01bc70989c51cde3a862fa85f71c2612341a782fb03262b52737cb15166d271604485f70bea271258ac28100b2290c57e49c7879e085a4e2c3cf01f2237677e838c8dab17d42fb806f1c2605246f1818700fa16d42df80410daa28c476e80071cde0b3c17d8aa508ba2b44080843b0e6604dc0a2856f138d1b5658a8149008201bc044813d0bee17d47378245049200ac0d4838d079e1b5413e828315ea2b7c57e829904c20bec53d84c902f22b3c1068ea08dab17dc2fa8089049200ac1c5838f071a0f3c122824b0b6a384c2de851d1bc6061c03e80590bf6030c319873b0c521b545a489c504c2028c2d1848d11b623741fb8afd09ee2cda46dc5f50ac6159476a814511b52c562fa85f700de384c0a48de3030e01f402c8b1515e60a0c7378ead1dc719cc141820714593a5e413861d163d39be04485f501a2037406980df1dc6092400e80cf079e2c7c1308a84969300c404949c5950a0d3c540406f829211dc5a4806f161a0a046f1818700fa01644e280c31493036c06e8e6f15ad27160a48477169201bc5868281030e016431b872d0c9619cc4e2406f829211dc5a48de3030e01f474b8a4900dd3a5e06e80d3163a09845414b53840a291a037c0590bea021c05b824915f60074015819f03520a0c5748201128613b419f806e938b2d4c4e28afa96a701641038e6a9493032c0a484771692378c0c3807d00b217d405b824915f6067c0d4828315d2030c1008a4895d7188c33f4a7f81120f6c2fb85f5071a007c44cc8990afd052653f83d5029217d42bf859116a929fe0a48b4b14fe2baa58bc205052a382c7354aeb8bea160c0a4834f167614145aa4a7f82922d2c1ef834f1675271616781591dc1209e06e80d314fd1efe02c867306962bdc58b81a5040a07b20a4c4770bea05241ea857f0b222d1c10bc5f70bea2baa0a4c1490bee17ec2fa8b53138a1efc0448e1307120e34015801f00320c3406783b7013603ac10b81e11df60d3c1a58b2e8f7f17d44e285830afe05245a98477030e01f474b8b411dc2040441382fb1dd6132456b84b30f7d209e2fd85a7163a141c13c8afb034a209a775ce711c4127160a48b5308ee061c03e85b50b7e0ee41ef83db166a3a5c5a0845d1dc2037c080843b091a04dc4e28279099239be17d8b1c96a711dc0c3807d0bea2d4c2bf8eeb1dd239ba775c5f516822c3406f83bf010e02dc1228afb053e2c741028a4496a701f409e85f501960ee41ed8b41161a037c05b824504922bec0d48ae90402291458e826105f60a645418ad702f2058c4494aeb81120e3400f88988d2317d40438249003a1a4244cc5f70bea022477783888d2317ec2fa8087048a092406781a91dd505260a38145029222645758aaf00fa17d43998adb1c8a0bec5188b2516220374107827916a63abc37483b90d2215fc2c2829495d72bac1ea85f70bea15fc77a808907120e342018efd803e033a77acaeb07aa17d42bf859108ee2d1a575c5fb0bea3bd404485f707b60e241c6830d076e006400f802b1dd2384c23b80cf013603ac10b81e11cde3bec1a78aeb1df22c7a77dcae716323be612681be9cdf39bc5624ef588ee22640a48145028e01f47708b41077e1ccc56b8e4505f628c458e8b0d1ddb09e47574899828a051c02c85f500c622641678b01040e3bb41ea857f0b0616142ca84ed1dea2c92776c20700b217dc2fd85f51696037c77b8eed16893bde5a5807d07763bdc588827f0c193bde5a583bb06be01f409e85fb0bea021c1228a45164a098417d8299150e0ecc0bc8393112922662fb85f508ee226477887271c262d1a77ac0dd04f6396a44cc06308ee051c03e85f70bf617d444c8eed1d2f2d041df8ef491333a5c23b8145028e226476e83bf1dd22d0274bc32b1d2e3bc61ea85bd0b6a17d43938583059e146a74bc147028a11dc19583c91de217ec2fa807d028e11dc1e48ef5011217dc1ed8389071a0c341db80631d2d3bd602c8b4101be0b3c57d827f1de706941038a4901853bc603185f70bea22641ea8ee7161a02241c4857f1ddf100c067489980c617dc2fd85f511323bb604483db07120e3418683b71d2f033c0a8c0eb02a1226603e813d0bf617d45868b41010e02dc12280df15f6092c1038e97163a098414f82fb053205e41d9889d099222641f988949dd703b413b4ee9810e17d4124802b0bee0f6c1c64ee787aa16f42da85f5010e02dc2bf85830b22146a772c5f50afe144c58c8595166d3b8e5888a7d161e11dc30e8b0c9dc32abc23b8aaa9dbf2b141e38b149caf17dc2fa8e569dbb2b1423b8b109c7701640994aef80b207ec10882191c762bba76cc07111d323a45654ed78a6a0dba289c5f50a253b4621d81369d9f3b3c59f83c316913b0e31980c29d6f2a6c55c81a512853ad6593850516313ac61a78b1e9d43058c25988989d3f)))) (q (q (q (ReplayFast.packedGroup 6 0x50c4868141000e160c2838ae505f905064868147028217dc0378143095212b409e82fb126e03e477080830eca05e40a2875a926f2cdc22284ca921b051c0a085f700de122448689371bee01f42fb85f515fa2c7c59b8aff040a384c0c28b41078e291c5228b0e926f05042fb806f028612b409e85c10b6a0bec22380f91ce20b54067845101062b54540817902c61d6a486c147028217dc0378143095212b4020890d126a2bf458f827b042d24d62fb8df6921b17d457382fb088a15fc2ca84ca828f05040a181470d7a001c0a1806f0bee12b42548141028e1af402083c114620f9421b807d05f60b3c76a86cb899611145858aa905021b2a35ec5f50a26160c2838b3c828f0f940a0806f0286051c0208447001a1ae41098e448d730f942fd85a30b7a16d42fa8af9163214741028587126d111e2fb84a9095a17042da82fb0996111c16a414787ca05040a1806f0bf617d40a386b90afe160c2d385051d6a09ec57c46b980de050c0a383e50282085e02c85fb0bea15fc2c185850b4e13b42828eb515f2081472d414787ca17dc25484ad15ce111417d84ca8283050c0a08147000e0cac2fb806f095212b42da85fb0bea16fc2bf85830a0e169c25e8ef108b1051e1a781410656050c037807d00b217dc2de85b5042e010428e83cb126a3bbc35c872d0c6e030c0bf814715a6003435e8ddb159e13dc102890c8d7b16d419585bd0a3a17ec57e85a309ee277210bc34f02820cac2fb806f028612a42fa8aef0d7a0f0c1a58af701120e34186857f042e2cba577c5bd0b6a17d42bf85830a36164457e827b163d1af61a78141065601bc2fb8143095a10dc02c85bd0b6a17d42bf85830b0a13b428d859115de2bf458f8333040a1af414a86b10d252bbe17f830515262d020a0c32b0bee01bc0a184a9095a01f402c85b50b7e05045a1834f05f6250c0208ecf1cf60a0476a80c315de2d345a04ed5827a0b3c1274aef860a019421b80590c6618dc39d872d0c3e1ae419984ed15de07e40118ee101f211a42654e7b946217dc25484ad0b6a16fc5878b4d897a0b3c22c49438bea15fc2ca86b58b262d3224cc0eb1dc10506195814300de01f402c8ae700820f2c1a78943126a1ae43968637018605fc0a082fb162a2b5a0a0c32b02862b9c02083cb00fa0d3c4a1805900de24d435c872d0c6e030c0a0814702fe1ad439d8629027a17dc2fa835f09323b74045803101220d9473d88c51bb605e249ac5f7095224d417f830515ee2a4e2fb85f5145b02241c6494385020a0c5798afd010e03e449cce71019d24d61e585f7095a10dc254805906660d4427b8a92828701bc2de85b50bf617d41e983dd07c2010449a8ee702862c642d18007001a161c57c851d040a24de49b856b1271050e03783dd126a0f8402083b900fa016417d8ad502fe050c51882cf16163b54554414380de0f7449a82fb15aa05fc1f0804107b20ee403e805915f20a0c103814301861c44516493580de0f8402083dd07a616f42da85fb0bea0d3c4a18b1f0b46001c0068afd0a3a13dc10289350ac624da4a1c06f07a60d3c1f08041077201f402c82fb15b205fc4a18a31059e2c3c5568ed585023b1a4a1c34f00de0f4c17d8ad902fe0f8402083d9077201f402c8afd050613dc10381431286069458749e193ba15944f049dd9daa2772777c27d05062bd2773c3d307ba2cda770c065019d2b762fb8a851bb629da24cc32b0bee16f42da85f515ce14747708ddb15ae2b74567853509313b865a08b4f0a6a39ea569c5f715a6376c58f4edd8bee3ab46ed8ad104c229da756ca8504c22c3a573c5bd0b6a17d45734e7b865616f42da85f51cf62bf2750c5fb0bea0f941e08e5715d32ba42bf4b43811217dc2fa838d061a007c1c485fb138a033c07583b695ff3a745564af786a20d3c5a184bd16812ba62c185070b4d2b9e2bf85830b26146a3bec3d307c22d3a049c77d01252a4e57f84bd15f91b5604386350e7a182c03e80590bea09240cf81a915be00d400780ff06a20d2c5498aff08562bda0a1c08700fa0164061806f0bea273c13082450492092c00e819f028629e436a8b3494f317dc1ee84ad0952033c22280f901ea132a36ac6350e7a182c319873b0c5201f402c8ae7150200d436a414380fa016406186350e7a182c319873b0c5229e401a8ae915f629ec182814295d3016427b8201128529e631a873d0c1618cc39d862900fa01645748a79060a00c40a1c143011d3a5e74b8b3516160eec7738b369d2f0cac1e183bd161a3b9c5a04b318bf617d42bf85830a0a1a442d3414996ae0a041e5807d00b2030c31b872d0c96052458082cf0f7f0564557414985020f2c03e8059034a2d2427b8b31128501be03787bf02912cc61028b248f7f17d42fb8e1316760d2c1a78b311bae2d2a0a4c06f0292036c06e87be9cf7147424cc4f713b505260a4806f16ae2d141e3807d027a01645768b11050214d424c8b01059e397c7638ee0893305240378b5715da2c44140807d027a17d45a48b25001a08145238499121d2d2603e805905f62b6c0bf8ef295db01f402c85f5010e02dc7368b010492092c141819f03522bb410081eb0cee19bc374873b0c761a2c061828d02fe1efe59282fb15b51b565a4808f06c6050e0a1800e80df052403787bf0daa036c06f8b15000d1b560a487bf000e) (ReplayFast.packedGroup 6 0x85c1b6863504f218ec0a487271605052603e8afd059e1efc55681490d7a19be08081851da118ee1b6863504f2085c03e80590bea081473586770cde1ba439d863b0d16030c14a81870b0a1af42bf463586da085c09b80b707aa1c9c3488b12816f01642fa8b0f010e02dc736824915fa092c0cf820504f63a3227ac3cf0daa0c1457d436d842e04dc03785f70bea2c7c1b68b29000e003457a8367163213d41e88691160e14d4103892486cf001c57a800d165217dc2de85b50bf617d419584f70a3a286c4e6892304020d9c1178535046e2c744b6861d04e50db610b8137163e1c9c5934217826e0f941b683b901820ef41e083bb1cae3a8410b44f58bee17d442c436d87ca04dc03785f70bf613d42d18007160a003435a834f026e13d40038b05001a1ae434083e50bf6168c03e813d00b22bd41b680c3030e3aac1098b2486db01642fa86350c6e1cf439686c50ce60db4583808704920d9c0cf820103d50db62fa85f71c262c74037807d0a6a0db41f88a2089eb0d3c1f2813700fa04f42b684f514621efc16783e107be397c5548eed161513d609b856d09ea085c6fc827b16622be227ac07d00b20f841ef8af91676081413d8187148a030c27a8b0a8adb2c641ef8b310a26085c2b68b068f7f17ec2fa8ae88d9717dc2fa8a210ad6287235ac587041e249a340ceef1609165606585f5049209142b7c19f1d1d15b613f8af4826f01bc2fb85f5050a16540328137077215bc35a8ee500820f1c34080f9019e15b43e946b58ade0ee419583c30d0227143ce8ece8d032d0c5a0456f87720ef41e083bb1cae144c5a18b34826f165435a86810b2a28c4032828500de01f409e80590bee17d409b82fb059e15bc77280410d960a0406186370e5a192c3df80f9138a033c04187d302f214d43c88ad702c62a0a365cb0f15a22a9407c8101019e1ccc041816314f915be03e80590ade1b2c14080c30c6e1cb432587bf07a224da3dfc0591cdd1b2e0a48b4f07a22cfa2b7cb0f07a22c2a0a4c3d507be2cda09bc6810b2a28c4037807d0bee0cac16786cb128601043e581010ade05242568e7b086e0a0409b46cb8b2a0b3c17d8681146201bc03e80590d9601043e5856f02920f4c1ec8b0f16820a043df456f865616d42df848908ba15ba3e5c595059e1a04518806f00fa01645568aa5138a0a0455587bf8186270c0a386348adf01f42fb85f5020210ec4fc856f026d1b2e195807d0bee16d42fa85bf07c20f5435e84c908ba2c3c556891f020210ec4fc8239026d1af61f083d516951a062ca86810d6b0bec76a46818d020f942ca8a3100fa17dc17d82cf069e1ad435e80410f7e12b425484370d951efe03e805916221efc1408ebc8d6b0d3c2ca82cf05f61a041f28a3100de17dc2fa8489121a132402085130afe2b5477584b30f951a062ca8a3100fa016417d8ed5059e0d3c3408041121a1ad414080c30c6e1cb432587bf07ba24de0ac8aa88f7f01643df490d80fa016449b8281018618cc31b873b0e5a196c3258159121924de02c8937154a390c32f468180b20f841ef8b3b15522b5425981590d02064a4e1c3051dad05260a48b10921b2434550491f8bee272c24789c28d6b2c441ee8b0a8b2b17042da82d50d6a111e1dc8447123e2b9c1098594923f01046f183cb078e3a744e28ecf04262d12223c3b907ca0ef422381408d6b39c403785f70bea1ad4540891f15fa03e44e2879d019e2bec02080870fa614d4579491f95021ad473885b50b820b5417d806f0bee16f448f804115a605fc5238ad9095a114407c8ad50a3a033c27b87ce95a701bc35a891f15de010248fc5f70bea247a540c6b505f601bc2fb85f507ca111c2648a81159e2c042598a130f963bac2bf8a150ac60102540c2fb148e01bc2fb85f515a6010448fc57f1dd60a8c10387a28d6b0bec57b86b502fe291c1e98ad88d6b2bdc35a804100fa247c5768afd07a22be253dc05915c9247e57b86b50082032c17d806f027a17dc2fa891f15fa2b3c4e28afb060a2a041408af3139e09841228adf14f605e414c820d02c6225a48fc6b5123e010257bc0cb1ce20bec1a78af702fe291c53c8ad495ef0d3c1f286b5008216d42e082d505f601bc03e80590bee17d45778af9159e084c2648b010966284c0c9856f1cf92bbe03e8aed80b20a0c06186330c6e1cec396861f0ce62b96103806d000a07aa569c28300fa016406186370e5a19cc5668ad316922b765768b10959b0bec02c820703d639ac0d08acc95a701f402c828315452a0617d8acf0d6a010406480cb1ce201bc03e805901863a0c31a81630e7a29ec36282611dae2bca48fc07d00b20a0c27b820712d51ad606582fb00de01f409e80590bee17d41f083d5148e247c57e8ad9040e1ad44b5827f1d5a2c3c0458163048a05e414c889692d72c24061491f85f60f841ea84c907be032c03785f70bea0d3c59d8af915aa12cc10389cb1426247c14c824512d608dc5854a47830e05fc56d49dd84fe39aa49bcad1121b12cc0c9479d8bea1e7235bc5f7077212a47678b371bae12f45958357167116561dc85f70bea2b9c2bf8e130b2a2d2c1e28b408d6b17d427686b50af50e2635b81478e7a1b120a1c089071105062fb85f5077e0eec74f406f80de050406880db01ba034c06f8ad315ba0bec0418ad907a624e20a0c06f0bea)) (q (ReplayFast.packedGroup 6 0x3e4387413781f20f4c067413183f601ca05cc4b3142502de474877a80e3010c6f7406f80d229540718a6680d7095c2bd406980d201ac167806f00e20bec127813107b20d9a038c06f017201aa037c06b146201bc03882fd1d3221bc05b81bf0f421cfc09f40b780d601c4003806f010a019473a82fd032e033c1f082cf00d22a9c0c48b2480e301bc03582cf14620bec1b3813702620f84020406f80d60b3c51880690bee093c72f863b05f61ae2035c447016e02240378069016202f403585f70bea2adc55d8071157209240158595071901c6037806b15762adc10285f50bee02dc7098abf06be01c42de85b502ba0104006851d09de090c477886f0c3a191a0aec069016202f42fa83db0afe161435a40b7888e02da09bc06900d601c433e8535141904c62fb808502ba03ec73a815f03ce01a4098873303122b6a098caa103062aba05bc06f00d202c405e806b00b217d455b8abb040a02dc0438e6d0ade092205bc06b00d202c405e85f50c762ae435a8585065615fa037c069017a01ac2fb85c10b6a0bec03782d503ce2acc0c18ac704262afc04981ed086e0d3c27a84ac81270f84573406980d22d4c04980b701731a4400340b780d22d4c04982cf146202242fb82fb016e39d40ae84f306ce057c07d83db0c6a0a0402040b780d227142fa85f71c2601ac1004093888e01a403785f50bee384c03580590b7a16d455b8abf1576081413d86810082003428e83cb09ee3adc3d28a4480df17d42fb8e1300d617042da89c505aa079c100406980d601c42fb809314620b3c034836d149202e40428e7502ba19dc0af80fb05f6056431a8535008101a604982cf146201940348131010a39d409b800705fa065c0678217046a09e403780b6846b3ac42b641378bee04c4042815d01f639d40af8a9100d601c417d83670c6a05f41408239046a0104423881f02b20f84051829f0992211442784b1109104c603580710bea18ec55c8279047208d455d82fb02b204c42bf8eeb053e1eb2098cac315662a7c2da85bf07c20f7c563845d099237ac55f40698126019402c85f7078a021473a815d01f613cc17e8197019e0ee403480c300fe020409b406980b218cc31b873b0e5a187c3258131059e01ac02c8069052e2a9c73b8e9289e717dc042815d01f639d40af82cf1462019402c82fb06ce18d406483b900fe3a0c06186b715410f1604982cf146201ac560863b15362a7c1e28abb1d5e0ee41e18513157d0f1603580590bee0bec0ac8ab315860eec06186330c6e1cec396865b0c96064c09a84af096625ea049c5c10b6a024c4a580b981ba036c03588f11565024e2e085b5078a252c05c806b15822adc13d827f05062aec55c8acb139e09847368159156a29d41258ac3006a38fc1c98092878b0f14223c1e71c890f16223806b15762b0455b84f3078a0eec5638935158513ce102806b1582020402c80c3148a18dc2798ab8888f01ac02c85c10b6a0b540f38ac1156e020435d844701851aee31986370e761cb430f867314f51ae61f08ddb0f7d1ade02c8ea68d2301942fa83db11321efa340c5f50bee384c03583db152600a41868e49157a0d2c55f467781b603743d888268c8f0d3c561432b87aa0f7c100c8f5158507b61958ecf00d601645658ab7158218ec27b8305139e0ccc55a86bb03420804374867703d90d9e2fb83668c7701ac76c4635954a1ccc56844f5819601ac03885f70bea0f4c3be83d915862d040ae8535004e09245874367810a39d40ae801b02120d9c067436d80d6036c06980df15b22a1474c8ac286cf03ac07a817c80df01ac55c808507be0d3c037415987aa1e72037c06b0bee17d455f806f161504de03585f70bea2b04586806f94e60572035c5f70bea01bc09b80d101ba037c0ac8827163e020c30e8a49042e0104006836716320f443488b070a6a01ac492421787aa24e20acc13701be034c06d80b5016202cc068806f00fa016417d8b1515b22b5c53b808304c239c40678ad107a20f5456a804113861b1c396864b0ce62b3456782cf02b22a820a4c4f7143504de037813702920ee406082170082001c006863b0d020f2c38986911dbe081431a421782920ee410b813700de01a42fb85f50b0615fc2c2836d09ea1c9c53f86b700ca07d417e80f71bb6033c32387a90f451ade06089350c8e1ad43728b008d6b016458b4647963a0f1459244f5826e085c0a4836d0bea0ee42bf8583017e01bc03e85f70bf62c7c3df85a715fa14841028647121208dc492436d87720db427a80b714fe2c341e2893516211a060a48de3042e17dc2fa8b4f16960f2c1e386b71c262d0231dc967165113d61dc8ee916623a5a1b6cb1f0d222c1a0a4c13700de0db40a48041000e003434084f5041e18d602c80690bee16f42da85f5121224942b582370a6a158c49188a71c26147227ac1370292001c340800d00820db410b806f00fa04f402c85f70b7a16d42fa80b709ea1a445798205124a15ac491851d06562b145968ea912d513d610b836d016e04dc0a480070d02010403e805907a613d4061818715b913d610b836d016e0f4409b8149000e1a0402086370e5a18d42ca84f515f1165602c82050b2918d67718af282930db410b813700de01a42fb85f50c6a09e431d814907aa1c9c2c186b500ca07d417e87a90f4603dc06746b5826e) (ReplayFast.packedGroup 6 0x25aa284c0670a111c0e0228dec8d6b09ec35a470180a2383a09fc067027d1bee0c08e3a8df309fc51c453780d214da379c1e71da51bc61ac8e0680db0164036414b80fa052a0f5c05d03d508ee03f823a829b01f40a6408f80f6023a1b5c08106d50cce02f8332829f01f40a741ef80ba07ba099c05b026504d602d813486d302041b4409180f6024204ac07b01290afe2e782be847f01fc11f436f81020dba275c5cd09d5139e2e684e689d3173427446e980c63b12373c7350e051afe39a86be8dcb1cd437c46cf8e861b3a32bc7430cad003e396800e8d471cb4351466b8e5a19aa321c72d0c851ace39d8ec28d5f1acc357469d8d661a72344c6b30d11196635986588dc31bcc37846d98de61b8236bc6f30db11b4e37986d28d871bcc36146d58e421c32368c7210e091b3639086d08d831c8436046cb8e421bea362c74f0e0d1af63a787008d631ac438b46bb8d621b5a336c6e90cd91ae638a86e68d4b1c5435246618e2a1982305c73d0c1519a639e86688bf31d2c2fc46b78e9217e2348c7470bf116ce39585b28c1f1ca42d9400f8c1e003a305c60b001d0d9e06d805906cd1a0602e89dc8cfb040402d8e90852f05fc14b467781ce19ce0218e4e8367177c0d9466780a2385232ac0671ba9194607b8de8870b02241c240ad810602b2054c08301510e1e0448386871702241c5454b8bea152a0fcc06503f1092604382488483021c120464b810e373a123c087048d120e2fb84828a9f17d42a744858bee1212243c5f7090d12062fb8480867f019c19f407780c201da053c083014d029604180a48157020c055413b80c604ea2a6c5f50a9915462fa85508a9317d42a44117810a045a0aac08502a9056e042815a8683019c1a0434380ce0d0a19ec067067901061af804082830ef40a0464780d225ba22dc3131bf503ce079845a8c7b01246f7463b80d229ba31cc06914d518de0348a688c6b01a4533463380d2299230ec06914c116560348a5e8adf01a452e456d80d2296a289c06914b113d60348a5689e701a452a44ef80d22942260c069149d12c60348a4a888f01a452943c580d229b21d2c043071b05cc0ee424382fe090a1b6c0e9152d0d9e4c0806c868b310c2248c3a852f01f407f81610295098626f802c84af0ea4204424381ba05844c087d0842f15542fe421381ba1f420f8c3ab0bf907760748083014e372c052415d82ba058c0b08c1082bb30840b28c6c82b309441268c228293011c6f74131851a092c6b0822103b9030e2608df28173019c1a240b7840a3962049c4a90956106c24340738cce1952035c20300d501be0c287a680d7081c5e740418b8216d44a58e7100de03c402080871cda095c14c8072808301bc2da85c105aa39c417d85bd017205e405b877b00d6084c049851d008204c415180c2826317dc2fa8131029217d40a288db11c105262fa89e0818703c403b406b8ef60bec0bc80f11ce217d40358ec5018629c43cc406b8bee16f42da85f50546088c035851900822d5423b81318d96159450d40c385f61dec523817901e239c404085f70bea3b1453888d50f2e11dc5808adb16222a1c13f80d51d0502e62da85c105aa39c40ae80f100863a8a05bc5b50b820b5473882fb0bee16f42fd81790172084c049851d008202dc29a8af315a229f4585816309ee1e54469813706ca0ecc46640b985f605e403780f11ce217ec05c8ab3158e2ae405b8a7502b20ecc56184c909660e4c4dd88cb046e29c44af82991d8902e617d817900de03c473885f70bea02e406580c315b62b4423b85350f222c14538857f05463b12061c17901e217dc06184770f221ef40b18a7114fa3b1411b82990f5d030e06585f51622085c1b68a8681730bec523806f01e239c404080cf077202e45678adb15a229dc02e827f08ee14d4582815907be090c56c8ad501860e4c182863d06d21ac436640b980de16d473885bd017204c4151822300d6146402085630d9504c6738806f01e20bec0bc85f70bf604c47628a71117e08dc450824f04e904c62fb8af314fa058c44b81ff1626116c57040b981e2033c1dc82fb148e020423b836516022c4410b8a8700ba09fc0ac816301aa3b6c77b802f026101be73882fb00d217dc5298a5514b201bc04389cf04c239b452b817914960d9c14c829f053a07fc0b180cf112e227429b856307c229ba037c06914b2017452982fb14aa05fc738808114b609fc14b8367010603ac0f880cf00820ee405c813714f201bc53080c30e22290a05cc04100d2296417d85f70b7a16d42fa8537017204fc530851d029102e60348a6b14aa17dc2fa8a67099202e21b3c2fb00d2295452985fb0bea05e4525836702c614dc3cc813714ce0ecc1c988ce852f01a452d8a5314aa05fc2fa82970a6a020c0658a6f02f2292c1b6c57f02c60a7c3c7878c86cf01a452a877b0bee17d40bc8a4b02c62352195c73b0ca10a5e0348a5914b609fc29a81f114dd085e10b8b1084af17d4124406b8bea01aa127c0471bc907c6040805d00d217d40ac8a6700de0eec06186370e5a19cc12781f1033e06941248a5a849f01a42fa84ed0af6164c5364245834e0782121c24315b2036453b424381c6035454242398092376211ac25501ae398a10bc53516ad080604385fb0bea0e9412241ed8c72030a0aec0e71c5101ce00b8072827f))) (q (q (ReplayFast.packedGroup 6 0xfaa090c02f009601340368c791a0a188407f82bd017604820eecb0d0e260e340ee862118f2057c05d874e83e3001465a81f1185e37bc147c02f008a011c63c8d0501fe059412a82bd011e0474321862c842719f432681ee83e303bc03c8005040632d413d804303e2061403841f1961a0e9463c80ff008607c40f581a11a0a01d41108d60840b03cc6b041f181de19d470181cb00e325f464b400580f20694002825101ae01fc101870c800b01e40028203183a069403f807101c218a43868caf049601341028181030632246658213172a0a3c0f880ed198e1ec41f641f195820294054815f07da07c466343ed820e2a3c6648681096a19d43308194851f080c14742138c5232bc02688f2840b03841018629195e01340d2807f0e1a092c56087af172a084c631820501da331c3ce835900da332401b842b1971084e070827b00ba00cc10983670c3e1894313815f0d66198430a80a503260a5407683ed198d1ebe10181a501c201fc386824b0106017403080e70f5e3832038c005183a2b04656838d000a30746568079040601c45ca828f851e318a3e8c61f0f973a2c34043eb88a20d0a002c3eb00091ec60af87a887d7062c17e420580960814070827b00ba0294054815f1cba06341b383b90cbe198c01b8a190c2a1f7414a832f09da0fac0f88d971bbe368a3cec0e100fe09ec02e879c8f5f057c74d8e5c8f53041c09782b70f2f1e5c340463184a618c23d3c2ab05cd01e665980791a491e96076827f034a017401780371ade0ea4054824b04761be444284ed148237841978d728f470f44203471581d21c522cbc5970bf91e3674d83bd00ce35ca341c24b0d0514261858445067913c60158328888706ac0f0400580f2080c0024345984603cc623426d849602a20acc06d00621dec620810706b20d3c1a2813a800b00140ac80790886069413680dd00d21dec08382d3059a04ec34089510c4e01b401b8c37061e13c42158c4289e301a41ac8351188e310461d83d1089a1422221c00502b201e40d2826d18220a3e34089510c4e084a136c0dd04f201fc12884f0800b00140ac80dd00f20a3c13680ed19da1a044a886270f1909b612b8c8b020e09b466d80dd04f2018c026808300d2069409d82d3059a1a043388951110a189c11d806d049600dc0548ce507520c3c676802d06b20d3c0d58cef088633a23c6c06d006e0d64672842b19dd01ce0a58073047d0a3e002815900f2069413c828f18d900160ac800500f11cee0d581e4800b03a4034873b000a092c3cf878d12a2189c3a480dd042601b401b8c808f1b069413c81ea8e9f03fc019811e800b0374002473b84da01a40d28279071a31c4147c2130c3e3a2c0f5426d81ba09e4126878c82b301e439d80d101ae09b45b18159008e25f43bd4159834a09e40ac87a084db1cec068826d16422e6a136c0e501a201e4599863317e21e8c026826d049607c4054426d80f22ccc3d181a504f208ec442868d0c660a3c2fe826d0e9d1e8e0d28279174609343d043ab875602a239fc0d11bd91cee03c81a504f21cec39f87a318411cfe0d282790e7e2d8c3d1c2510f4308ec33f8a1903d51e5e33a86a505b11cfe07787170e7d1dee12b8c188e7f069403f86290e1a0944611473b80f21cec025873f11e62e6a39fc1a500fe1e7c125870c8e771cfc5cd867b18da1cec66d826d15ae17f23a5c25719151cfe03c807116ea1cec5d1874b0c6603a439f85fc8e972dd439d8ba30e96092c3a7c04d01d202940548633033217f41d5855517e20fd443a474b834a01fc38646d7804e044448142578d02193433e407980f2095c3a545b38dae16ca12bc2091a72374467e407980f2337c070877b17661d3c070817f0c5233f4026879518ea00141258797006e34b412b815f014a03b43c78d348f3b187c31286270d66198430a819307da0a5212bc05901c209e472e818d0772198c30a82950b0a1e3c12b479780b2038413c807f00da0d9c30f86250c4e057c35986610c2a02940c9829501da0fb469a400584f201fc146870d0d1e0014388479582fe058401983668f230ea4054478f86b210ac69b42579a6a03b412b46838d0608ea3c6c1a3006a08ec575806c8ef701e466f80e112ca1d3e614816304a209e403f8707000a1c3239ec55704e518c601d81a3011e18c411d467b82ee3832314c07f049a1d3a03cc2790e7a30a412880d70ef61d2c0fd80ef00f231d40b28039011e18a433d823b034633f43bec0471c9d1dee61480d704a21dec67e877d18ea059401c808f0c5a188c0a4806d17651df66148ebb176600c406b825104f20a34388868e8ef7035c128807f0e9f068c386474b841e2eca3a4c7490bf90c3e188830f0b911d26026826d075a02a23a1c26d0bf91cfe026826d015215642aa88888c8301b4320867c8e7b25945d9820f12ca2ecc57d873f0e7a33f40268afb03ba057c3a14747849607923a1c03301ba01b431080bb01fe047a39fcafb0e761cf61c68c748e7709e4126803f0cd7068c15e823b039a19ac33f47359d921802396c6e1096d07f613d81fd0e57035c01d82550e0d1ca64a8862700d91c8607b84068e2f011c6f6471583e210221c6c04b07191c4e06e8205042601b463c802f071904c615b81308e23188c036470f81c23a1a386c27909e11c1e03d8ec0846b01ec11a470580ba) (ReplayFast.packedGroup 6 0x1fc32e865b110a0a0435943eb81060a2c067815f1d0100fe12182fb173605fc1478b8500c600fc5b1816304d900fe0bf827f034a01fc02e8083096a033c1f5803e8ae31ac42c28570851f09fc0d2807f00ba061433e82570c92380c0fd8bf7110a07b4140c23b04960a9c2c9859d17f20f045f8424384fe090c17d82810b2218c430681fb0dd20a3c0bf824f19b50a3e13f8631049e07ec13f807f00ba336c63880391a2e0a3c047824b054e164c2ce8d191a2a06341e08e7c8c1b093c66d817f04da336a2c8c08b02be057402286e903f61ea22bacab11cf10a0617d827f050218c42c881fb00c215d40098e4e8aeb114413f807f00ba033c1dc86b30cb615d40c68c8a8b23093c195c25719210a06045816302ba322c022832a84870bec121859105f6090c610817f050209b674286808487018413f81a500fe017404180cf07721834121817f07da07b40af826c8c1b018404180cf077209fc306817f030e33c46fa83dd19ea33a427b86f90fba092c33c86b10ae21614153822319e518360308083019e0ee413f807f00ba18322c8c1ff049e308a121cad7048607fc66d457584fe01fc02e80cf07723b1a25ac27f00fe0174741445182fe061464543ed80c201fc0418e0d019e0fae12583b90c250f9e02283cb04fe0694129823b0cfe286418386808797093c657432b84ae0c1e0fd8e4e852f018c06742818e06057201fc15f1c1a02945cd804b02c22dd201ec0051966349401e8bb3007e30a40ee8cdf02fe0cac069803100b201f41b3818d03f6197433086111cfe34e4047809104960f2c0f68281046634ec14b859318ea0a9c18380f91a690f2e1c783b907ce34d407c859d08110e962cd85fc86db09a42fe432b82c60bec66f430786aa1e3c696403f807a2ecc57d800501d600fc0fd820d19fa013411f403f800a03ac01e8bb319662bec0ee8cdf007e0c1c01a803719fa1d24696430782fe0d9a01fc0eb02be058463a804b014a09ac57d85fc807b0014692803f185232cc17d8cdf02fe058c01e80d50076094c047828f8c5e09b6330818c84cf156c13a403f807e07ec00280f10ce500fe69281dd04ce001466f8c2901aa32cc0b180f1049e33f4318803f0e0631d2133c06b000900fe0d180ff007e0af4005863f0c8a0cac336829704660732121c04301e2087411fc267054e01e4054423989b2153a102c0f11bd9077617d8004823b00e40ee40c38aea033a03cc5590bf901ae0788b20807b093c67e4005800a32dc6a48d27007a2f3c035825719320474671817f00f204c4619407981b605fc03e827f00ba030c0768d790f2a31f4083813b00f21832061c08301b605fc031807d04fe01740618d731d361acc30f806d0f4a0d3c6bc40c38106036c0bf807d04fe01741028d790f4a01c40368d810c3e030c359420581b605fc03e827f00ba1e34306411d9a92095c64c81a500fa09fc02e8b1b023a034405a80df01a635e4619808300e236041028d7309ee1be43ee824b0ce219e43cf88850d6231f411f857101fe00cc17285850c16194418483071afa16342ff861b0c1d081604180711b02352413f8b1d07a2081427687dd0cf21ac42b885850e2908161e88de1068635bc22483571af5047608e8c3303fb00c40f8c7d100d907ae0b2811e823b018c0d2827f00ba020c074811d09da07ac6be8df5074a360427b8d7283d703a4041807d030e3a6c52086b3110a187c11d806d049600cc3cf8c7c823b09fc37c87dd049625443cf862718fa00cc03640c384fe02fc1e687a51afa01b41d2861f09da3a2c3ee407180c63a5201ec005007a338c6a4807101a203545908c3280e3349c65b8ce304fe25946198163018618c46848075044235fa01ec0051a4e03bc01e81fb03fe1df4684403d81de00146a48d2704fe04740388c3301b235e411c8d6f007a3aec6f68c7d008e34240eec2530cd504760028d491a4e32dc077827f00e230cc6f680c3808a011c63e8d0902ca18c203cc3bd077e35cc2288d7c80e300146a48d27196e095c1b68c98801700fc15e811c800b01e40028203196a002c670817f00e22f040618c2f026300c40b183668187017413d807d040603840bf806f192e090c63c81311ab604840614131820e0d646ae8a8f1abe0efc55140c381c203b4061815f031a0d9c33180370c2a353c14683a904d9030e07680a5014e092c1d4828d1a9e1a3c01b871080e3338465a817f01c2080c13d8071051e058c0c681fd0cbe198c68286a30c2a1c3c16c819f026102e63a682e680e32594617400b80f200141018cb504f6002c06880e501ae03746ad8c2f1782010c038867d0c9e25440f581a1040a3412005c079000a32d40f881dd185e02e40c38d5f04062f0413d806f192e002c00a83ca8017080c5e0803100da188405d86110c3e3a2c13d806f192e07ac0cf800b034234140618c79020e0f2e09d8a8f08a235741a88d5481872f040188165023a023c15b87468173017413d807d04062f04018806d0c3e1acc1dc8e8b065601bc64b81eb03de002c27683cb027600a408380b918f235540b283bd079205346ad8d5f08e6030a1e5c4ed17820f2c6af83bf0792356c6aa8de10892353c1ab8d5c879713b41dc84511aaa0ef41e58d5b1ac635842c8858083bb001403c8cb503e20772169c2d3059a17220eec203178204840ee43a587ba)) (q (ReplayFast.packedGroup 6 0x18fa05cc237017106d60da81b70b910e260d3821503f10cce1e1830506660e241b7463f8bae180a1d1c3a30bf918c61ef834284bf097c0d482408c5f18bc5eb82071a5118be101820f17710a4e149872e8c5b107422783170b9118ae2c586278c361cda310c5510aaa0e1230fc087019d183e2aa854a8c1b0154016460b89b617942e445ff819215fa2c9c3dd06850ea61eb83a88b231b643ab86df0daa158c29c85ab0c0104de17e8137099515c626784e88973133c2b284e909f612d635e86f488fb1bdc27444759bba114625c83ed8dc21d5a1f5c10902a90f9e2b186028797105421643ab8aa617f21d4c313067d0e8621685b90be10e6e0dd82c2868b014c194432f8742101218ac6910c361632184c5df0be10c1e20a842e8603105421942e58bee17f2171c5f50bf90a5e2f3845c851f0a8c2d04281882610c2136c68704b509ae209842e84c30dec240425785460bf2121c6590bf108fe0ea815884770c7c27341fd825210ca0eec4150901069614f82fc83430a7c2d1418f810201ec0ae418d810201fc09f415d87e60e6a09fc4d10a7904c62ab85fc8243020c07480ce823b3874067808302f1045e02780a681eb050c3158a2c81bf037c06980dd1869038e26c85488087010c05340b58946106c24040af821e0552039c55d076901c623e811680bb04240b68154807f077c0f082af058900f62708260806f138c2e4400b862e0c542e44005800a00dc005803d1782036c0c6403d801600dc00281dd19c2038c6ad80d5185e0344021803f161a17f2005c037000a002c06d80df01a600f46568cc7183a020c09f8cbf06960d446668cb9199216741d484c3080900f601b800b01a6036c002803d05f6308201ec0370016037c06d806901a2001401e804b05f601cc676403d806e002c01e8005040e020c06f80db034a02bc05980d100ba0bec6368ced01fe00cc3a58071027e33d467484f70fba1be4338824b0c160c04672804f0f2101ae1e8833e801700dc002800b172a01ac60e80d504d901ae56080d100860bec65680e300e6331a005c037007a001400580b500d6011439f40f3882610b205ac00b024218cc02580d105f62e6c0718bf100e717f401fc26b0755002e01f800b00d72d8c06a82fb1735002e05982fb02ba01ac039824f016a0354611800b0f9618fa05acc21023a336a039c073016a03540ff8344816b07fc66d80f319e501ce03980d501c63102039cc2101b233b201fc1a5016a02c405980d1010603d45318b7501fe0bec01f8b9b00e6038c17282e317e204c412b8b8500c601c409b813f17f22fd45f384f70fba19c433c8e7f151a053424a84750bfe0ccc1848724826307ec0ff8ba315c62fda07ac0d100860c1c05982fb034a03d433d412181a2012c6f6406b98da0354608403f96ea05845cd4037807e001401e806b196a081c01b8c2f05f6338405dc17f026100de0d080bb18f2081c65a8b0d010603ac090817319c2063c71f806d1a0a00dc3a48d4e831f05fc03e805d0c3e18943118ab10cc219f40c78c9700c60a5c1dc8ea50506358c0388df51ab612cc6af41a1996a057c0908c2f02c6063617d8ce08243081c65a8b0d01d60484052826b0bf902ee1038cb501fe00cc03686210176047c103803300da1884334815f02ca30bc075812105160294682824b03423982035c03f000a2f040358cb5185e07f407882fb19c205fc0b1818d0cbe190c75c867d192e1ba41278c79001634120fec2231ac107c61ef833e82b30ab4161406b80d62f02005c0ff001500fe01e8005007e05640f88c1d040e07f20f8c20701d6056403487cb0c3e38fc0368caf006e1d2465c4159840e05640bf81f105f607f461041f182b20bec0758083030e05fc2288cf100c60a5c09b83dd19da0d3c6744159840e08fc13f807f00ba0bec11d80f9048607c40188033188230441ac810718862a3c0ac8c450c3e0efc359424384fe1dec09882808477069413f82430476092c3e8806900da0a3c0188c47043e0a9c2cc85fc851f38fc0368031184508fe17d82070fa208fa140c06f191508fe1038e3f01d601a4036802f006e0a0411f828e865701e4153428f810609fc0d2807f00ba0cac66d8063019e12d41dc815f0d0a1a0c052428181d60a0410f80690e923662140c0eb01060cac66d8063096a057c14c80a4848709fc03f805d0cfe22143118a19148201b43ee83b9006e00c419784ed186e377c61d40bf8aaa153a01fc03d000a00fc5ca82810486322414780bf01e2018413f82fb195a060c66583e70dd20f2c0678df507ba333c65f84f70df21f7412586790ae20a9a1f3c22319990a3e078806104fe069402e82fb195a0a3c3748c63079612d40af816707da30721e5cc63195a020c60e817502ce1e2a147c2fb195a03c4030827f034a01fc02e821d053232bc14780cf096a0ee40af8a4107da221460e825304750a3e0418c1d04a61d82121c243050307fc1e5424384860604136c2fb1959090e12182fb04da32b2121c15f0486307407882fb195a059c1f38c62848709fc0d28e0d01eb092c3d0403f807e03c407580f516c62e6c0b1817f01e203e45f880f51736032413f807f00ba0a940c6865b0d662fdc1e083bd17f22f9c2828580807f09fc0d2807f00ba090c1478b8500c60bec5cd817f007e07ec0ff8ba317ee0fac5b18163031a) (ReplayFast.packedGroup 6 0x2ace238842c955f11944304aad863a00b22c8c30d070d0d961b285908e6b123c2ec873495570f542054aa9882611ac2164aa78aca1622552c51b0a322a8e1ef833c9543158c2ec8602953f0c341c549f5891a27d2476c1c7038a23b254dc5e509ba172254bc0eb0149281624a848d14092a4e17b82f511492a466e685ea91d7071c47549ff892a27fa1a2c41506892a362f185c8917f172c45f4345885a0c1c1868344950f0c7c08d8432950b105402a8a8380a210ca0d0c55b03411036206874c95030a6c13b4a7f85ea071c6ff4a7d879e0ffc0a14a7b8d221d1436586990b630afc2d884e89487117c5214a79891e18024c7c4d70ad6263a53bc467117d29d62478ecc94e7179416a4a718546168a537ce2105f929ae2f08a6a94db0ffc2624a698b9e0bd45344a5f94be1d12535c5250bdd29a60e38a5494cf1344335426d811a09b2026c04d014d299635882be94c70c6c2714a61845a010c13b49c5879e271252fc6e50b5929761e7838694b70fbc3754a59891e1d02189c31307ae0e1a52bc48d1d9929562688a988efb13443be4a538bba1472528c5e30a39293e233887293eb123c4fa41fd864e07f2385c70b0dca1d3a525c5cb0b9a26c2524c1990f1d291e00c81e2948b0a6413b48cb883a00b2383c8cb0e0d290e2f1845289f707fc27d4a418aca394251cc0f7081528861ed857e943b1aac3a64a1b899e19aa50cc3f50dd5284e3848a0d8e361622500c5d70aca18024a1c4d1128527e60ce82fc93db12343a049e18ac615ac4d949dd883e17224e7c4951401273608382d4852f107c09c829693970fec4e2c3db0b45270e16b881693770a7413b498f866213e24c0c33d0a3925f62b18e5092f71b543aa860291830bbc17b88c091970bbc17b88c4917f1864398874c917322e41798990916f0fd418a41af835e0922453c98b05e622ca383c98f05e622da037c20700dd1b5e08386d68aeb035c38340db81b615d205bc27b016d1ad606e86b483d70f94453416b85e605aa07fc0ff03d51de645f88ca8b23158c2c844558cc61152040c07d0bea17dc0408ac11c262afc03f8ab914622adc7748acb0b7a16d43bc48f38a0223ca2efc46b0bbd25be02a832892db355c6a8834b178525ae0a18387082a0c34219496782e210ca3bcc4f70a3a1de2284c3dd0a11257e1f984b692a3173c17786909297071c12d4943838a13a249cc58d03161ca614282fc8c9f11bc2f84621899e16b2291c5231c4907be19184ea839713442d640bd804e00540f140b18c42152a019c20701fa00cc32781cb017a02c439481ee8c9f00cc103864f1c06254431281ef016601b246dc5c705a903b607680aa914f0d3c46d46f1913a2ffc3788c04913b229c44e4937864627b2073ce510f0d010e0738042926b06a40f04927882a120a492c5c9061e248e26e802c923f174c6e48600921b0c2c32a49098a0a07c223fc47f1c8d240e07780768aeb06142ba867c91eb036c03648f38b6e16f42e1821911e306c40fc48ef809e0292474c0491bd91ec607887b091c30d1c5fe46eb8dd612ea22ac06300ce115406683070951236e6ca83551b5507ae01c81ea91ab11c4469c4130865189e31385888c2f185c1fb48cf8aca18fa444c88906b523362e385bb08b9232e6ca83571b5d22fe1a583511b3d229e1a8834f1b7119a6334868c9143156c2fe46339df215b2020c0410c650e565f8839516c922766d583591b5d22662e185b708b12226361873890b3178c42c484786f61522413c01f002215641944767838e13aa2edce31104e019c030846b110a1d9c423851f0bb618742fe4847904e17bc4238888912f133c27347678ede22141f785590ecd222603380611b620d3c60448858ede0fd43c045df8bbe2166033806308261162423c0cd0bbe12aa422c06700c601846018b8b08722fb2413ce31104e117c3b785d70e59209e3ee80cd018e019403087770a46147c3ae840b036612ac5fe82071a7d1cb6302872d0ead1f762f085ee8fa3004400e855d03c9176e3bb83310ed116ce0328063055a0b5221fc5db0b6610fa3d8c22300ed1ebe700833e8713142c1c447a98af2136428b47a58192160a3d0c30d07091a1602d81890d091e760858017055e04ba3cac37301691e460cd840109911e3e0bc878d82fa1e2e0848e468efb1a4436a85388ef7104c3b0c5e70b911d3e26884e68b5b0c8c2734591891a16442d785ad0a72392c3004591891a164423c474d8ba617aa3a5c17902ee012c05447498bce114a23cc48d08f11d1e2ae80a304e51cfe02780ac8473022404382388e4b15ac27d471f8a5617ba38ac1d504dd1c4e0e184ea8e230fc42c4470f81120214242470d87e638d2381c2a705f911b61f784b6861311b418446f982ae180a374c1bb1bfd1b7e2a785510aa6160235ec32908651ac6365869a8d0f020c043829f0ce11a0e04180850d05198e234826a82c3021c331816102c6059463541618cc6020c0438c0f02c2307a341c19902f119fe26884e88cf3022404286788cf7020c04281788cf310542434675806201b227ec4fd0b9119ce348861b0b1119c62ad82728cdb1c7c348466b8d221b2c27346638106021c0428c1b1956059c62f40b985e202e2330c40b0765196604480850ca3106c243464d819603142054649835e07e2322c04f01510f0e2b586190ea2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf2038c4c700e210ba645c20b00d931f673a844698f317f41d383a501f210222c8c3cf0b2105a6474818b099610ac63e84c90a12059c0b1815f183605a42ae8c8682d323a40c584cb085611bc63c8c7d02d20c7c645855511022b8c4454c7d82ce31f2645c85d011a20ba644c34f18a9321e0aa8c75802a31d2640c029002a15541944c7d898217f263cc18b099212240b48eca96df09045b74c65871e0ca260dcc6118ca0d3c5b542dd80fe01f460d40fd81fa0b7263ac029065123a60c58e5311d10b760c0816700720b740c94c7180fe09e41268e62821f043c09d4c6d808a3842635c1df048a318e156805105892b061868ac098bf25941124c478ab609c2622c37b090d159e2b384910c01310e02a81e48a37136c19c851a9533173471e85ab153131060958e329877170c241848706362b02611c5f5042d18b62b1862d0cfd307e54884ea94fb1b443aa4889911217aa509c383090125862b081a0923f233c7598570908b03941df8e628dab134436586d514fa13a2394c5630ba60f9c3aa861b0e5114e6509853888a72584229444f80aa2d02225c44f089606d2349c6bb0d2506de7328241036e1522399c5470afd13de03280610022007415181e5044911d614d81e4806711d401985e908e111d627b876e80670334255876f08ea00cc27bcc230f0d00ce3b4806300ce01942318c1f108a36b46a28ca7190e13dc01944758ed2247c3e485db019a12ac3c3801b002230ec3b1876f08c6018c653884508ea060416b873300060d9a23ac76f08c611d248fc0cd0956247c3b487630bb61dbc3c38845003600442318c3b082a120c0318ca700360044097816d02e233e4624818100620b5c1b34c3b82be04ba619c35f0a9130be61d8c33052630ba61dc76f185e179c2318768986f1ab461ac2ab05de0ba2619c5e7123f307c3b744f789ee247a617c7870bce30a63b78c23983e176a610c34b1b391f263b7848f091a1f2260fc48f0ed130762448292873713342e2839b09d13066032806315bf17142db82d494fb2b7c0dd822f04e116862ad829f0b4116ce2f285b281eb050c2ac8a7d01e912e62eb84b89823028c0394a4b8b9e292a607c107027530262e6861897f30a740674bf583aa0b0a5f3c0f71d292f5e17986189377025c4dd4bc187c629442534ba38a96192c28e4b39810602241da47798ef2301222bc13908b22ce422b4b9b82720b52595cb2116552e560cc82568f4f08dc3d3477188ce1dc2505c5d31415144628885c8970b06640be4b57816a033a598c5e50a35285e0cb82fc940b0ad472349fd940a27f450b46598cb22cc40164407818e03342034b53883a0c72567c5e7159d2d3e2e085fc969b0ab43054259846e096216ec2dd023d2d2e2b78b45096127762f189dc968302245a04b1987a612aa3b0c15316311a9e20d8760890b1a9c2fe4093812612125a4c5611ca12d1673681bf04a215b25a1c4a90e911a9e353817896830c34016495385ea0bbc4a94b3f853e09da319c5f51cca18ca18cc31907092cf62198b3b8b8e0b1259cc3dd067d0f0e2e783c2966f0ab43b04b3597a235c41a58d7480d701ac0f885a49663108c0a98b3116672b042434b318902120c1c381531c012cbe2f28b210b912abe2338aae965b0b54089c1130b9126de4c98237136d2cae2f389dc965309042a742b1855e0ac40164b2185662c82592c7a50b452c8615a802c963f160c2d249fd891e27f2515c9e30ad6277a20fc5e7083e0ad42e44a1f9b8e00b4092842e8c0f181c31f8a1f091a28aa58ec0a307652186232883490bf217c434849510c12c6e085810d0b912c662118482962f155c1714b158ac63862588c3b301ea0dc44b044c5864a0e9c70084ad098914f6117853c961f0e9c2654a0b8bb2175c505453d86be14f2586c3ad02f52c2e0e3882e96130c2c1a048dd87b62372583c22b0e2e089a28cc5e50a312c1657a82c28c57158c315874c941b157c2fe4985930a071c4dc462d8dee283227fc5c908b218b427f806a8db71b6c71c47298e52162a581c0c90959100676488ce87f310041fc80ce835306a47164b018bc61724491c4db12452bfe54d802c95fb0c942194afb80aa0ca401581e095ef046c57b4af9891a0a4e149874c95ef0c7c21a4af583a207640164af386761472577c559076d2bb620e860a8e171c2c56f47198bd6373433f46f98df21c62575c5cd15312b9e2b18ae70c0511ee2ec8411092a11ea46ec08911b923ae0e288ea8d871b0c37e445188a21812574c5630c022b9e759867e83df071c0f74a67863e299a572c31f1bfd1d5e30c87510c0d11ee23d86d90eae18124fdc48d091e27ea571c5cd14cd2b862b18ade90bf1234247885e92f725ec56fc4d10a752b7609d82d484b7071c12d8add0cfd2aee55d848694eb176453a4add8d121bfa56dc1c3100d2b66077817c86bb1bf4361835c95af0c3c1944a558b9a295256ac45708b20f742544ad387e20e62568c0c909552b2e56584b6959f10742e44acd879e050a36dc6db08f52b2e37087229273186438d89390dd52b1e55f8ac5809e05ea561c71902ae181a560c3d9070d2afe0bb817b01d202a2229ce1308a52af61fa82f505120c5255dc3d9095519860418089018a032c3304ab7956e0eda55cc06100ca08aa4cdc48f091a266a55bc37108152ad641c84631069) (ReplayFast.packedGroup 6 0x2f841a78d9a89370d1c1a58bfa88eb1d44129c6030ba6181a126c47504a6093460b447598260944647444b8a5a167a220cd03041a2ee221ec4a90126033a08ac11502a90b8e2a982e288770d3c1a38be4873f104c5464267887a1edc17887aa84b3099c21d839e82eb0fcc25d4161810602140ba879b04b2058221ec2ef05ea1eb2133c083010e099a21dc013004611d40f14243848605aa21cc083010e1cf2049c5f70196022404280928473155c11c43d18b9a1df21e7c1f504550e7e04180870ce10dce065867908de11ac25243678106004c043802303c609ba1b2c7bd046e1f4a1b1c0cb088212aa1b0c7e30faa1f843e783650f890cb60658089010e1b7a182cbab0a6a2eea143c41308d2116212cc7b50fd208dc3e1423582aa121a119ca910e9d08c61b9849f0901082e28e845b0a9107b60fa8526839b147429341c19b9a15c20d1c27b0529067e47f89a7038625120cac8ed12e60704494419185ae204a0c1c199098d05fe155823705d905a614286d482cf147416585c8829f2c6c016414d85aa2cb43bd813a82970fac243413585e20962099c01709e1048e02580ac80bf2cac016405980b2016c02f8b82823f06140bf8b808217037413c81a3006a0934105828d0cd20732082c66308d20406029842c81ff0f842bf40fd87fe0eba07dc57301c502e60438be681230f441a1408f811e07fc1048d28811f34341018d02807707d411340398a4a17ca018c0351915000e01d818b007204d406a88e9011612bc0ca865f0cba3ae43088031011e02e400180910ade21bc5a24091817217f2001c42b099603e426383d301f610241c78091000617f431b8a3309de187421c813281f7132c2ce80db878a17f205cc18b007210ac26584c707a617ec6484095804a0ca2047c18b007210ac26584c707a6022c04a4031811e0c2c01c805301aa04d425781950cba18440188c650121023e09a808f0d061d6a047c18b007210ac26384cb121a127421b830b07a63814257813501aa065432e86110cbe3ae401d842911d21e2c04780fb021602e40c08132817313bc27f8b8c811f062c0458179121a0c2c1e98e0500ce014c06a802d0172060404740b98616019c029802d1bc20f4c70284ef0f3a2492047c4370266000c080808f18fa112c0d58b9304a62e4204ac12502f23924648406d963604ba01dc18b007223a421584cb007610ac2658c97098d00ee2fb8dd7059e010417e403981aa23a409a808b170a00ec01c84af01fa01b433181950cbe190c08f80ff01f604ec0aa8b7e80db12bc06a803b0072022c5c28135032a197c311864300da048c16b880300e311bc718403b831623a4331813500e2132c237803b03161324265850901162e1401880b901aa12bc0c8865d0c22025404740b982fe060460d810f1912316204ac18b0996117c18f836710061d3439886f70e261ffa01dc8e9026a198c0c5807109961324257809500762da204acb770a122dcc1de805f01aa01ec0878a8f1836009c00a802901f605fc0c8865d0cb639fc30886b3029602e463280948173092c1198b6e807703544748135031601c4265846f099214245b98b7716fa0ef402f807b095e06040c8865d0cb6199430886b30d7602e41fb8091012a161401d82870a622db410f8b708173022c5c2875b0eb22ddc264839307e22dd440083d914dd01c60c588e901162e143318135095e02e4087807108be11bc21284bd01b60e7c0828b6902ce2dea082c0db0ff2130419681ec81b7043c48683e5063e315464287f9100610f444440b98cc6243406a88e901162e1409a807b095e05a40bf81910cbe197432d861101722dcc0188091011e036c4938c851bae060c64140db84960e3c02c817f097a0f4c11a842f060e315418c810119061fec1b18361001e1acc0cf8231048231da05cc0d5026a12bc474866302d205fc0c8865d0c22051c73f808b170a036c05c84bd046a10ea05cca4d124e2dec6eb83c916ea0c1423b836f029a053c00181050172023a06dc135095e23a4331816901162e1424d89271bae036c1e78c5b0306315a24dc663097a0f4c18384ac88772de45b484390ff108d633184bd085e106409d418388ee1fea0b4c90d01162e145b58c6106a2319c25e8c69079e31340b3c43b0ff104d60c5815f02c6059c0b48c990cc62434371813500e2319c1a88c60826b1b8c0b48c990cc62434474816302ce12bc21284bd046a31846348183079e313421d8134879f018c09d8021002a00a41fc8328846b059c0878235073f060c0c08c5a846b043c486815f02c631f40b381ed046a316c1e48c54846b00c4486816702be03540c9865f0c463ae4036839f0df603ec0aa41ed821e00c448680d503da08d40c9865f0c4601b41cfce7309020e7c1e7830d18f225bc24d843b18f6082c637449b98fe082c639423580b239cc240839f079e0c342c88c7912de314c627820b046a31c42a341ed821e016406a807b026a316c73984730902126c1cf83cf0b221ae463c81ed18a609e42a3c27d18a2151c62e413581aa064c32f8eb902691b8e0b48c990cc624340c580d511d2057c0b18167095e2dcc5b5810f16d2060403884bd16f60f2421d81930cbe196c75c86e30266126c07d847302b532b61288279051932ae0da82409933062c21584c702be05a4474816318fa325e1e98c9198f2)) (q (ReplayFast.packedGroup 6 0x1e02008c01b002200cc0cc8787003e39c4066845f04a203cc63c84ca80671dbc3c3801f00c20a8c1428781110a119c2c68a1d0e39006e60c80c680230044033806500c60d2460c85e7018e117c22c40118022006c019812f00ca018c1a48c19018e117c21740c780ca018400f82a300ce2b142f2851d0ac2039a019c1590b6606ec019801f00c20a8c3f687d9123e1f92019c5b304a2007c03082a31589007e3b1875d003e05ac0198e71019a031c3f3840b080e372c27b401f82d61d8c00d8011025e007a0b5c03300c239c455c8597159101863b1875c80671d8c019801f80c20194031875d1c66089400f83490865007e738801f00220ca43e885fc80671d8c3ae87871ce20194030803308be17f4115816b04a311943b4416b90b203cc41385268067046c019806500c2006c00884550376094473384c9025e199c0c5822b00ca018c00d82d50b6605542e88527124e17ac17187310fbe195c3e087cd02d61e4a128c0331ce2019c0328061003600443f3822b025e0bf42fe84bf04a2209c564c5b30a4d11560328061044900ce033806315921e1c019841308aa117c5894033959211c40198aff05892b263c3876f00ce018c564841308ce2c4e6178c1d08b92b260638033025627e23b1c78716261da416b8c1915921d8a589c1fb08ca0b5c3b181590b660074562c7870f0229043bb42c7958a0b1a57fc5c7085d00767388011003a22840f04acf841a081c68048cd80ce018c46646db85e61b6a564ce7100ca018c1a48b36958b171c219465b8146196a561c5df00652a4e1018b9e95031df42e18260937f014c56248b38b9a286a34eca93128e0be445941658dea1bfc32986890d3a05923efc5eb0e621bdc38c85710fbd226617882f3115507ae0f58bff184236aa0e6c215039910ee1918c1e83d707ac21d8bee8f370fbc1fa89be833f2c6c214849a832b06540cf479993362a044d1466f81de0bf209ac68902690f061e083cd078e36d2211c7990ac61e6a02fc5e708b222642df85c700bd10866e3843280bf2b3c02f407d80fa19ba1dec423084200b21ddc3bd07820eec6d348f5841a23d2556c9ad1112276254dc2f305de22ea0c0c4710689047e08f8b8f03022dfa548c1d505912a360438df4950312544ce4a799b42354c29a8d98829f0184022814e94df137c1c185508a87170c2a1848691df03e4205448b876623bc1d7443f88c21044245843e94bf0fcc2c640318c4a00c2526cb21005a13843bd409580260252342c08304dd185630a86848ceb073c0eb802c81a7034c33a463f82ae18fa51fc1151c46055251ec50105a928ee10c88c7835e09ba45cc8b905de0bdc4634a338b7617042e384ee9183230445888c105e6262250bc2ef0c31135e2eb84d691bb176453c426381ae32b20d4c26303511eae4378b4a8933020c24c40fd8ab203f2399c29f188d146e2f1851a88ef0f6c39943658ab62cfa16ec1730f5504260b6810881f7154c07d407b80f60b72082c413020902e62fa80f70bee23743938e711d2a2d1c0428ac91bb62d5423b82fb164e020c2fd80b904e606fc1b28b128cdf0f243374a15856a2cb24e5c553165126062ee89808daf005436b46a78bee1a9a46dc2b3153519062ac89ca822f03a408b449b80a238ba109c12f00a60f2a059c2070c8202cc10943498b72236a128c25109360d441a6834917bd09461288a1506ae0d4c5f44a159b220d645ed425184a2364a508c5b70b8a16f43c549f78252049449149738b961d1471e86e50b5616b2361c6c31b85252e30d86de8e5b123c39642e78542285a03fc07f05cd0d762d6832306b924962b28254921b156417241b983ee06e2484c7b105f923b626684e68db7051436d48e98c860ca2313c6270bd5232e2e684cf14bd09461288da88d6313a435888888e4b1c9451e856b147d1c962b185651475135e26b87248df32d5c1c080ce8c2716042a442558df2162203fc07f0c25093612a824d1829222615582ef057d211e47882d4902711bc2f946978aca204a2d8c1c70dee1a5c2d848139586162a400c12908562ab23fdc64309c6387c00b812e8fa711842458e34881b10541bd814b08650fa623383e9092210323e2c2f905e625721c9cbdf07262f7212ac08b049a323412a8c94867b002c19e47c381d202aa3decdb91b3e0d54602410d821a232a3dbc2ad169a2bfa3d6c55b05c9090e1798242821304240ad47ab81d21e7602580a68f17002c1a044418882081c0ff8ba88efb155442347598056090237dc4e10b211b8e013801503c11b7e1f985888dab0c6c1c546b98ab6075c54046718ab60a7c2d34669864e10ca332cc6302b1197602381e48cb7157413b464380520064097462381120f64067461193ee123c508460d93f62852303c2d71081180e70484aa84a3126c1aa8bea847b01ec13c8251047905fe1ee84aa82cb0aac17b81c702fe08dc4a58165057d09b617c826c8c030a6417e459f85e226222c8c37b017d151e0ed812d058d14960168dc715f914562ae8b1c8a2327f4300450f8af616041ed854e8a1b372c20440f181e201da284c30b1211140e16885c889ff143c28a85c889fb00d432044f18a1a1442277c1b5049100c606e8030897b142c0fc44ad9c161a02089c90907be009406741118222044a252c30f0c19127628184fc812f025c0be449b8936) (ReplayFast.packedGroup 6 0x2c441a68b61179a098c5df4b1198022fc429a8bc2960b2fdc5e3853518192c065c0867d171d2bfe1fa8aca95fb03e41534a978abe2a5c1d84af5869e36f23e4cdb31b4a14d46ac461d8c6a16541a3861c8f3f1c5c6f6812d059102963cf87c901492bbe43c846110cd1936202864d00cb2444216842f064a049c157806493f7385c36e82c88e07032470487028c1b27ec30648fd82b20ab447e46d782b2074456b45c58b8a0c7226dc5c509b61b5a576c3f106b927ce1f789f2940723bc51c82fc8c1b280c24a860c95972b2c2c64ae18e2a14c256cce0914712b5e3ee85e1055a19940ac81e1042a233244dc89b05e6243a564c4650ed52b16232886295870ffc5888a6c95731054529830d090d182e30586570b6504ae277812a9523054c0164a7783762b9a533c5630e21294e20a8b33124d267e23288528ff311943fc495980ee259470b8ad891eb0fd44f344d3863e134a157c5c7055d0a962ac82a4842f17dc10b45b185ea16c2030c4dd00c123161ff8aee806b00d447a48ad882e2bf232cc4270cb108f606b823c9153172c53b453d9cda32aa12dc2f504b5134e095853d18210c8619084d309cd0e4e62083930e2a1fda442c88505f20bc446247f791520be417887f691531fcc179881e910b256417988a88faf11944324387939a0e1c1f5899e87270e4c38ac1d515220b0c14c88ad14661c5416e82fc8fa3259413b43d587aa1bc22a3c54715ad0e4e1c985211c660a8c12b8ebb079d13c62908e09033a03bc07b84f104551b5e26e8a5287271f442f282ad03ea0b540ac86d7055a17940fa82d5110a172c55c8469072603cc3f48a670fad2ae645f82ad0bca07d416a888508be1dc41c947d1855a17940fa82d502b21b5c45f815903760ab42f281f505aa22142e9845f07261dfc5738774872705640e886651c66043433285e503ea1f4432b83390e9203fc52842b1855a17940fa82d502722bb41c942af855e1fb433482b0943f35a43cb8d4687cf1d441f349118b8e106420b8064920b2414177891093ff0bc417a899092ab0bd44a6c2ef103d24f60b9826e914b229446182f912a9229617882f311491bfe37f899105e22532456c55d03aa0a645fa8a3304e1227e49e889f05e222b24fac3d50afd273e4fa89fe8d73027435c45a18ab6168439946118c2212344e7488f85ee0bd4447498b822a0fac1624391886a19141c84947943e262c1788946927b0be4179893c92b71684138495792ae256a555c9cd060d2a363318643100129761588a538fda0b12526c9650459287e17782f512a9211e2e28846943b0a643f3495b92920bc44c6495785ea0bbc4ab46ff85ea0bbc4ad46718bfe2aaa22bc5e708ad168602682728807168437f867087f7100c1fd80ce9427387c20f4019805600640f040a9802a02a24ffc9ff141d267e49383d9139924a64d382d71251239e48d82d7133d06de0db854c91cb239417a82ef11cd27de1808c87124d273620a814a91fb31ac46648e591ee0bc447248eb91d623f2027c04f02f906460c8883a924717dc20a85c88f7f05ac2d944f18b4a1efc27848cd85aa2216156813b020e0b1242cc46510191fb609687ec904f170c26d8101065210b2400c10510010406080842e90030ca4079444d8b86113459847e5882a1f9236dc10f02ed104620884950db51d8e2fa87628fdb049c016449f893e12041188e6706fa0e0452e47e58bee2a1439d47d1855a38cc4e687d08fbf285456e47d9891e11423e8c39302b1187e20e861e8f9b066c3e4c2a105f91f062b186de851f15cc14747b788d203ca3d4c2f118111e4e11b8ae08ee70a6462f8a4483071dcc05183908223158c088413783321a0c09b81828af315e406747878af21ea41eb80e2836b06d412342a5854a38aa140c31f02360a023c0c471060d0e5615080ce82330464334802c858f10cc1638419082e076c0e9802c87230c1c217841902f5006e00d839507220e5c5b1417b9c8e05ea3b9c307085e10d420c84171c8e1dca3bbce4702f11dce4df83288cd71334335476f868a0772102c229040a089a0cfc1ed04590046008819e88430044210476980222a3202fc01100bd0ef600883bc8ec70044526449b8022126a33ac0110ce91d7600889f68df3004437c46ff80222f9a09bc011026d196600888008c470044311410d8022043232bc0111245187e0088b008bbf00443db40c38022030a089c0110225176e0088ebe894b0044252444f8022113a292c0110a4916ce0088b2e887b004421e459780222fe228cc0110cb113de0088b5688ab00445a044378022287a158c01105610fe600883f8880f0044590439380222bd213ac0110c3d04860088120823b004408e4251802237d2067c011019d00b6008802c82d700446e34169855a0cf209ac4d91745039e073867e8257157405182748223186c0b4858a81cf04d437f40cd80220ef4509802c818f00f42e440678cf230ec01ec011007901960088b0480c70c94216406183ee146201cc0f91dc100ce088813a803b13642ab85510c96294a00dc39316bd004600d85e10021006e00d864f0021006e008801d00360b0c2ed8489119a0b240958115124e00443e485da803b2b0c008401b80361da42ef8010803710dc008801b08de30a200dc0110be217740dd801b0072007200fc34b1a5d006e3bb8773123e))) (q (q (ReplayFast.packedGroup 6 0x34c588801b13d60fdc4e0896301ca039a069c28301a60c12084c03f08de02440378c6b00322334296834103d60ffc58e4091812238cc214812700de00fc02a81091c6202b40ad81d1089e08d41e285fd098a157a0b1c1f51199056e0378091021238c40568afb18d623341e28b090bfa0e9c37840918122036e21685b90be2170c2df8b3d0582049c09687df034e05ac19e80ad01771de456487888123056c59e806f02a202440f5845b0762157c06d409180de056c01f845f167a05441608127095e0adc1f284c305fa0a1407c8e65131627d42ed82a7027607ec10882d5119a01042e88091165202ec2f587370c3616343e487e882b700fc23780ac81af0b846008bd104c62e1c1e680d70c2905461458a9c815b14c40ad8526807f00fc0ac407d952e2a7201fc151007e11c4218863700f2058c12b82a31c121c840ce80c5122201f42d2842f0b060b04278407d82c608540a881d103b2095c0ce80c514ba06b4185830d005204ec01f8471086218dc03c8e090e4201bc05682a31c66273403e41ad82c6054412b819d018a244401f8ab282c7054401f8471086218dc03c806f15f6058c01f847100de108c14e812d048a078400c81ad154a16e4216416382a200fc23884310c6e01e4037801912de00fc296806f08e2108c0968264807f0544535815100de00fc2f885b50b76006403c82c5025a0ca41d0403f82a201bc01f85ef0b6a16ec03c82c5085617f400c81631c4e2cba0b1c59b05fa3824390403f82a2389c03780190682054403786e302c6045c2f6861d15ae005c0d58427007d058e713859d05fa382409d87211caa391403c415182c609a4163843106da19342938151180a2c2444e436d84d20b1c0b1806f056e14bc14e80550a5e10c449a8245180a351c1038a1e858f38c4134c26908e201bc36b426988e201bc3818a0302c614ac08b85ef0b760b1409681e100562cba0b1c16304d20f3c0b1815b842a233203ec15b094e01f2134c2111199058e037816300aa099612288cc83b70314153416382c601bc6f38423025a10b42dc85c3082e14c41228aa482c711c4291806f0bba23f208bc055085600fa037c1590e2a045c0b1806f0ab606942fe84030b6a193c296406f82c6045c38a82b70a56204c1e285fd0e8609941348e550c5e076c50f82fd09860424295806f08b607aa0edc859103504262158e3280df0bf459e8c0f00de0d24216406f981e14ac31784bf0986077440b810903d618c45828a7901be0d546c38d4119a6328c13d806e82c7045c0b1829f0ab606940ce80f71649058e08b81db03a61c5429582c7053a2c2437884050aba058a163c7dd08e10a762f9815082c70c943308a5c82a310c45964117822e02240a88163053e156c0d289c50336033a0b1c1db03a6022452e8029061a05ac216846f15c20f142ef4151822e074c0ed808914ba0c340b1829f051605420b1c1d303b6022452e830d06da0bf42fd82c682a3074c0ed808902d610cc14e826903a602243f68ab7080a0d7c2fe86470b2a0d1c31a411783b6074c0b181170d0e156c0d2816b080605442fe819b0b8209244ad82c5096203f20a8c55b1c12067409080f704e618242d18a330939045e0b181db03a6054408b85fb0aba025463a816b0bbd12f61f783f510b5045e0e985fd05fa170430482c50106045c258c3250fd905a619286610fd905460b181db03a61c540a885fb0aba0bf41638b3d024e0b040b483a1085a209c29885b9082e0cf4700857f0a2d05a659e82fd0bf611bc2618531024e17940b481ea858f076c0e9819d018a136c163816b058210b42e485dd08e105460b181d3096217f417e85bf0c120544124842d12b6130c1d744b182c6074c1b6c2fd1c120484124827282c7058c1e2836c88632abc5774423967610c20b1c269053e1c5429885dd0be2058c2158b4f0589058e145829f04d21c5429881d30bba17c4172829f1c662334093842711e612f4283815b0bfa0c74223860909e612c431d87ed02c6108a221c5571489035622d8aa30aa102ee06a8443069633ac66280bb187d02de318855080fb197c2a580b7172e2fac5b38bd31712300c06b827b00f902de1a78cc1193a36b46bb8187016d152e6c18bfb194236a46688db704f6037c03e450f8a1e152a470cbe311c22fb2566c86d0b02143c26f8e0090db152c2a6808900790b2675d82c88887339c65e8c3901762f92201c68708050ffe1ff859b0bfa17dc566804086a301442214283840e1e5c16c86a50c4a034c6168355186109fe13f828317910d361a88bb5069a2ec21a8c35106b234c232fcbb71a660d3c69e401f803e197a24ac865092a21b2597c34103d52cb66cf8c050ef20d540488db88cab0d5432a8db8965718940694b298bfa0fe42af47c9960a29e41a587c8964f17a429383930a61233615685e511990cf60058e01067905a6156816900163802590c20f041a081c67d4afd95fa2c7626182fc8cbf197c5da4b019802350c66a8ca501be01ba32fcbaf068e2ec229acbd90a6a2ef200fc01f06aa0d3c695401f803e34c2182cc2b06aa309a170cb5f16ca0d1c5b04193978a301c29a8bf2823f0c145d940d59642197c08f82e10d3e2ac45808b1d01aa064a590c6a305c1014e029805505912c765ad867d16b9098e4b68b3504c62d92589cb1306a20d640698c3c9627) (ReplayFast.packedGroup 6 0x1e74090857705d5006602885c105860b14005803f061200640a887ab00ce007a028c00b007e019402880790bce0ab423487b7061e2002032c5e7055a372c2a387b680a3056401f85e7055a002c028806505aa069c719866518d607d43db8127050e0c3c3d74065807e0bf40cd81590376179c1568665061204e416784130f6e06ac18f84a5012a07846118b07164e0422028c2fb001600fc23487b700a22c3c2fe405188d203e2005c03f0366002c01f805100320a7c0d2886f01d2067200cc5c105860b140a887ab00ca170416182c502a217dc2da85fb0bea16fc00c8c6b0082271c1c58453022e0eda028c00b003e002c2e082c50586014411f80a50f56019e10f83c480cb170416282c300a2075405282a30f55007e29883c4801700fc0d9800b00f20564032823f0a62074c005855d037600fc15686651c66104c3bd812702d22ce40b1842d09b6007c2bd845f14c60ed414581a903f218bc3e4889b12622a6449d4065807e38cc0ac800b00ce01e4096852702b207440fd803f055a1994719800b071e1dec093816314c6138c01282ff064a0c5c032807d08be091c5018ad907720bf44c58211030a15ec3e44185856e2214002836b0d8e1a8c45f82da82c71554330803c825b002c03c800b055a19940ac803f025a09140f0853114e6113446d412d82b206ec156803f0562020c04480c50196102c1d8811f063e0e4c084c7db1bfe22643e288c881b70324477409b9b662bd4606407381fe017a00fc03f003e0ea403c812d024e01cc19f87af03a61c0a039c32500320cd403e80730136143203ec3af076215742aa807c803f0ce426d82af073d002e01f81b3007e19947198159003e101406d8163055a179c0058413024e06ac24d87af012a14c427f8a73089204220b1c2ad007e179c00586651c6605640e88163024e1eba06dc1851c66007c202853101b5061600f81630a4e38cc00f840501b5058e0ac81bb055a00fc158811f07261fbc3f587db13d218b207ac0bb01ea08341038cfe81b7036c0f5410d85420cec06740f5974a07fc5da406b818a27e200fc03f036600fc00f82a3053e056471980678bce104c1a8405f8bc6195c28e401f85fa161401f8e09033a048439080c500be117c20981591c66199415685e70ef606ac215805d024e136c01e8c3b0daa138c18b88a101ea399400c821500ce007c035834f06aa353435a8d6c80d725b435a8b3480cf006c033839b0d961cdc3a6885c80cf229445f89ea80bf0bf40ce80c51c1200fc0ac8e330cca0ab42f3805d00be04e41678413029a126c18b80671685017e2f382d5034e017c0868389001613fc03540f98996131c07c83a507a610220adc44506260772064c0c9054d05264ee861f005904d61e483bf17d1047e2fa84d9073d04263de810906ae0d4c5ff410997ca0d646ce40f585c62c7a06fc81b08ce204206cc1490591035e43f869710f500fe620803e80f7222c6dd888c80df15cc09a40539b3e1de432a8c04807f00fc3cf89fb054219ba01fc03f05c6056406b803f00a6308c04a405380f601bc06b81d101be03641158053007e297401485f5055a0b4425240df80a602241868a5c81b710ac37840d980f608440e880d700a601bc01f8e33119a049c2158b0904be2b342aa8095007a15441ea858081af0564037807b007e17d40ec80d90456037c71982ad01ae049c04480f481af08ac084802501060314065834101ae036a084ce33024e0ab42fa80f5922200f428140df80f601bc1e780d980f607440ec806f007e0a8406c808908b629741bf837901b710240f540d980f608440e881d9007e38cc466812704be04ec15682d5069216dc19680b7063a297206bc5550769034e2bc851c817712f443b83f110a901be0378158815b150428e406f815a01bc0ac40b788b602da037c06f007d01ee0ac803f05c601ea048c403034901ee01f8e3300de14c403d842b162e19946358afb03c224d446685550df61384584854f1bae1bc203dc03f00de14c403d801918d623341a0809101b62bf40f5409188e20a7203dcb17007d01be71985f51c62178421381ab162e2b5a01fc03f02b101661be80ce807f02442c281bb007e01bc15b8e330cca0ab4093815100f610a42158e31017604cc57d8329012a091c22781fb05461f34188830b02aa303c3d585c9019e17f416883b907fa08ac2c780d700b21f5c445405980b2197c0698b97178a2d9c5e980c11711035e06b85cb01b20d344cf87f91c9a1e5c13640d98cbe064c069c0df01a60b6206bc0d705b61a8c352868f0c4a2c4a06bc65f0326037c16d80d38d3e1a8c745868f0d02068c6a540bb8ab20b94561407b80de38cc09382ad0cca01ec2168e310b7216fc2e187df11fa069c10a8911067a02ea03dc091007e042412b82a302c6130c03d85a50c6207aa03dc03f012204240378e3302a20a8c3d585fd04ae12fc4c58927024e04ec26181d1048e058c0fd846f03760adc2c7821500f503060c2823c80f701ec4628585095e030422d80f500b2007c1dc828305c2238413f80d701b2034c35986170d160e5c14a8bca81a7061c0c48b7e8183034c1dc80c107820d0c1dd8b0081a7117c069811f092a0a4a08fc15b1622006c08f827f035a039414a869307ed06b629a8bce82b70b6414186a516560c12069c88b05b61aa435286bb0c4a)) (q (ReplayFast.packedGroup 6 0x97612e846712e50976055808d102107be4ca82d71229072e26786e50dce13ec2b8412386462152046c08d00160dac0558365011b072c23380ab10aa09740f780ab0ffa0bdc04682990246172c30c871b10ee07d41128a670086110c43a425d811a17a4091852705320e2c11682270086231a0f7c08d0246072c233800b015626ac460800b132a172c35b86190da61c6c12e8a670116110c41f408d8396002c05582c30396119c05588550b961d1437280ab011a07bc412408d824602ac0e5800b0586119c00580ab0b961adc36989950ffa25144d5808d04bb265419182da824702ac13a81cb001602ac16181cb08ce048c05588548247072c23380ab02460ed446589748247172c34886cb03de002c055825d0246265212ec1cb001602ac12e883f15c60c7c22f800b01e62ad212ec5530156174c00585cb05ca295c16041238016172c34886cb024602ac005828f119626a20e5c8bf03960bdc17788bd015622fc0e582f70ffa1d3439c86e10e6e1b0439886cf0dee03b20e5c74d0e62002c2e58387074e1d3439c86e10e5e055c39b861b0e621b3c2e988bf001607ec05585cb056e092c0e5853304ba110c4608389011605d44af8a5f07e6159c2b4815d073a0384246828d06060dbc0a3868c856f1d3439c86e10e6e1b0439886cf0dee002c07682b6874f02ac13a87f7117d0a3e2a98521051d0e2e14c855714c10d9652788be84eb1ccc13a836484bb002c45c40ab82b20eec055825d0b96174c1c582d70fe2206417b861907ce2c5c4e1438b82b202ac2e983bb04ba172c4208b17107e0f9c1c5861884bb064412e82d7111e20141d3880a84bb06442e58841058a207440388330fea17e414481c3011a1a2412e40ab877617a40cf8159058a0edc05583c083db104443540ab82b20ef416280ab076e0eec0f688be877f104441141ed88be17a43fc899f1c9a0b8404681c70b7216fc2e185c7184a07b40a643bd82b20b140ac83b7077908ee37b823a87770eec0ac83b7058a0efc1e0cac5117d0efe1de88bf133e0e9c72643bd90c222fa1ddc6870e660d940d2819b019e029c1fe80170342030c12443b782b20ea2024c14f00920c020cfc2990f9a0edc0cf8224876f0a640218ded088609bc00b8248876b0a8c290803a875311a454643a7838e2bc21b5c36b114d0e962fb83070796084c18f88ed16350b86217810111d210b201fc95305c10096012803e8213105408441b989ba06e2031c41700c507360e68530874339d451f4119915a04621cfc1250cb10e6e005873a87330a7c2d040cd8e1e033200ec01d01c50e5e10a8a3a87271764396438b8fea0bcc41843898e621cdc4a58387915e2f5c4c3438385ee0bbc449437d863e10821b6c12500790b26341849f019d09d60d28e0901d209d20ecc4150592076419a436b85ee0bbc461433b8bea13643df80e306fe033a047c6490a52023a0e5c6f70247072c41f40ed8c420cca055c73f01da1f0c09180ab06020cea1adc5650e210cce233846d07de0c8c0e5848d091e0e64199835a86af1a9c20d835686b31c44569856118650d5e166845c85172ad416b828a86a71054180805d00a10d462e185bd108d0d364e1883e868b2c2454f83e285631054158892286830054094817a815302a4524433f83321d2a19ec8e505ae207219dc4c9099611a4581433585920c020dcc2b3037105260a4802d0b8e0ce422e431789562c641f085a2861b104c13581010619069e7048721034d0c3e3318105082611a4186c64308ae04ba184c60710310c16233883885f320fc177890e85d70a6400642e18b3e251216dc3f107390b660cd80c28593190c1c342c78ba60f9a162c89f05ee0bd43f942c388ce0ade15b88a305ea22c215bc2f9056d0b0623389a2856f0bdc4a242b1822a0142037c55300dd031e2fa80c6855f0c3c01b42ad80460094271420b852a20ba0d5c4d9041500de0d58036853b15c44ed429588ce2092145c81108c6203211fca0b047e21e2143c3bd06ee121c240817116320eca141c3f111e909fe2ec85d7140d074e19881d283b3076463a823484db11c42188dbe81b307cc06c4193832600b2134c5c309be1af2132c25d12b9098e4c18ae312f1097e2f587310dee13ac38c8571126d093e3b888be83270ef40c94059807a01640164247899e220a122c527040906262668188847f173452b8870847b0d14555421d8f2a0dec30942118912158454040b7942202da103cc9b17160d2c64f41a78b06168a096c3a9025a00ac0d341f188be03cc218406589c201920f5c4cd15d505a60b4843280cb00f4032808710d9076654f8ac113ed07567238abe83a7133c27c84b509d1074653e88ce835b171c2e241a989be01663ac805880cb15ec2a2853f00c9069e26f89ca83470e0c544419387060c720c4c241017d06164568109046a0df44b541698b860cb40b541638abe0b920a8c4cf15d504b60f883a9036d049e05d8db8822f293c440410980520e0c11a40f99416144206cc2410a1d02961eb855080fb175c49240678bea15ec006821f043a0f12032c4df10da38042c0405986f202fa028cabb090500fe02c84f6803f09bc13b855709dd002e0ac800b049e036417e400b9882002a002c36b000900664f58a671469002e01f800b061201442e082c5003208fc00f829f034a0244437819b0a5a) (ReplayFast.packedGroup 6 0xc7c0f84037814e00dc02f809101e60c2410085d50aca023c2ab82fd069a25f44bd845f051608bc49e826a811f00dc02f809101e6080418485e904e2023c06f833281e700dc02f81cd045a1f442ab824912ca09ba053c05f0122029c14282990612080426785650b161c6c38e86f70d56139c3a6831f08be03cc14540a780be02440538309040207040c2833283830a2c19940a7806e010c2ae827700be293201bc05f0122029c14c8036814f06ec184891f040100de02f8221006e06ec05385fb0aae0bf40e085e708260814135842d02da2ae456a82cd055d081622f874d04be1cc42d5847c838306ec2e98204814f017c0534127880a2abc093403783820a6401b805f038208862ae80a78122019c2fe403780be07040eb81cf014e17ec2ab82fd033a0314077816b04560b4416585c9006e1fec1888420838306ec38082010382117c135828a8403205416b883c814f029c17e418588be0c32036c1d7037613a40c284cd00d9029e0eb80a701d309cc10085fc814f03a40534205955e097a0d6c371066e06b2034c1f50a36081420380690ce907360f981cf044d068e37c80250a31061e04e8340830b06ec0e781d706fa13aa0b9c5d30f062b9c3bf405f80be061c0c281730d0e06940cd80cf07fa15dc0d04187801605cc02f8687034a061c14f85e908261eb429681a3034203dc45085bd07f61e8c0038a50834715842828a89148639420c3c28b05261eb442f41858bd214b20b9c05f0bd214c204bc0230026078a02fc00b02e6017c04b855b04b21f3406783fd094229c415b8561022606bc14b87730cea107416d8748826b130403c409780be05cc00585e90a4e07d414c87e7012e15743b981d70cc617f47088e44812f0a643f3800b075101a609c8a7280bf017c2ad80690e661dcc51888a080d3017c0b98413034a1a1c2ad85850532179c0fd824b039e075c10a822100d204e416680c7049222842b7851305d615b405c8a951bf212b414840699c8a17f202fc1730bd2149c0fa8299082602040e781d700d2157433081350e8e0d1c04b84490272017c32b852508ee0e7a09ac55d0cc2149c209808103ae073c0058185027219d4072c12f115901a62f4852702e6104c04081bb00d21dc411c85d30e3210ec3e3408183ea0a643b982250bf6155c4b288db049209ba034c40502e6104c2f4852703ea13b414c85e703f6073c0eb8221070e025c09c86570cea0ce40e681a305a617d403486350ade144c7248447010218e4124813501ca37e40c3870483472a242fb82d2812f075c0e784130a4e07d42f38a7315be170415a84070346052419c8455039a11641cf8251032e025a1c3c22103ae073c20985e90a4e0a642f381850272195c33a8339039a0b34169811f0f5617fc02641858826149c0fa85e714e62b7c2e082b5080e199c0a48339030a2a240e641a38a4e075c33a8149067207345a981a301fd0d0e2038b9a82e70d0c50e8aaf068605cc1c385e908e218dc6e541738686287414c85e908e20d0c1cb81a5030622840b9886e872f0d0c2f48471155e149c2f281f5030604a46078adf06922acc194830b169214721c3c2230442196a1a1c343070e05062ae81f50ee608842f280bf04ba13b414c81fb162e17f473a800d0e4e020463e86350ade144c12480ff01ca05046fc8705030e18e21c4c55d03ea1dcc12e84710cc2018c2f280bf03ea075c0b58407085e303c53943878aba17a4293868707f629c431880098aba29c4343829903f6092c3d68dcb184639cc43780810f4a06bc4b28251151631f431a86390ade144c0c3800886870d0c12e83868357155c11c857903550e1e005804303ae073c58b834f08be2b24170c16b05c10d3e02181bb153222e44be87068687010c11085e90a4e06942ad8043039e0a643d68343162e1f341248398868717a45578471062e382442f83430e4236b4601834f1b6d06be10a81af0e650dee3388a2107610dbe0b9839686cb021c34240bf804e0acc0f98adc813315541d98549017e02643b440cd8ec203321a3c063086d0cce3a687370c361b4439886f70ba6133c44b8aa70aca0d1c27c425b846e096a146c795072908762aa821c84fb18cc2b7427b875a259a0c7c02b093505762598194805700ac523400984f62112000c95f02ea297c0c787c10dbe123424980e104fa0a34731868d000200240a3857506de0572164c415059102a619f80a91c8d0cbe4c480ed130d07060e08e4086070dec55542f38bf21abc0a282e885b7117c7284203840612e216cc2c5117d084672882110525062620a837b081a08d418f80270312139a161ca7108950b062b8863f0de90ade34381a105b206920b2c1650cfd09d60998c4284bb148404841ef86be11e2055c4d90b65010e046804302b20642021c08d03de056402180ab05ae20ca055c8f905ee2252021c0ab03de09d415b815905ae0b1416088b907e60b0c179825d00862632161c1ef02b20adc16b80ab04ea0b1416088b907e6097445a804380861c6c38e87230dee1b3c35f86e10665010e45c83f30f821b7c52f87070ac20a14104820f0aae038c13b832f00862e9212ec5d3154e159412e42c182b2230215bc1ef011a0e0c0ac889105e623da13ac15903de02ac13a82c484bb072c38e41ef915207bc16b8159015620e20f7c08d0156056412e88a903dd)))) (q (q (q (ReplayFast.packedGroup 6 0x54c3ae82d300b1038e20a85f708e210c408388db0af61c942938dc080bb10540ad83cb020204cc1858518804b179c00587e502c60ed412b82e7019e00942518a5306ae01742718133060101ee20a847108622acc3b78307157201742558b1904ae0f8405d807a813315543f38e1b072a0fe41ba80991ccd01962aa820500ca038a115c1c70581089e0f28275004e04bc1804221962e308c054403d85ce37b40d985e1017e05ac0058b1703ca308c7188225044209041ca8433016e049401e802d06fe0e7a110c42b18ea075206fc0cd0b2612ac1f0819301be0ca210ec2fb0449084e171820b8a4e11c42188405027e36e2054c2e7059202a2100c4d906720de410042058aaa0874032cc4502a60192100c325063907ce2f085c30b8e1f7a0f8c301082a07f4092802d06ee0a1c0ee848704f62c641d84193860204a4092803d0325078e2308e36811f0c7c04741e18b9a3b320e6c3230d8618820e4c4150f020c0c07181fd06d9041e0318437064e04a421a409d856a041c04e41c1802a04042e38adc82cb071c0b241bd9536264c17b88c8830b06144a782f11325061617a82ef12b901ce1fa818480b301640168149067201ca0d4c3f50725063e0e3891e831b14841e741858b9a1594339418187ea18b2053c1f50016029c11241738ab20fec0b987a5058505ce2ac83fb019e1904245417198d219f462d41598af6101429387251b7a04fe4f489f3145d029e0dd8a55014e20fa071c2610efa16445688768811f2b8c0478262803f038c00f85cd0d221b2c0718571027e0c8c4b140e38b9a038c50d897e827f071c27285ad133102b62f2841505ca157c26c823508b602b2093c41500a104464d0847b134904164e889a504b6288a073c9d1134a1e9c51140e593b226b415582e8815720fc4da89b70155038e2e68a7f143626d200fc32313dd003e00f800f01ce004c01181e102b2038c0078679002600842e68683025e198c07240e781c6003c00586830b9a19e405080e58ed61db43b284110eb5038e007800b003e099c127405f850a039a007c00b001d010e0a28c34801f003c00f80e500be117c09b81df0086038c16280f314aa308c1a6405f801e007c072845f026e028408182c50b9a03b402f881f10420efc3f94103826e17dc20a83cb060e2aac0808213004e07941d1804281e7071c56d40e58e9a1cc400f85cd0c32255407240ed906220d43fa8411106d003e005800e81cb207441882f1117d01de14080a6801f003c03b801f052901de007830508be01a617a805f838e29fc57b80a6801f003c00f805f10462be4412405f801e01a43a6805f0e6101a63a687310bd201dc03440e3903a0b5c402409d83ea29ca007c00f003e17a4105800f08be0f2c18f8a7f0609023e53f883e801f003c3a68731082a007c047833d117d023e04e805f8f5220c2007c01f05b2038c20a85f7003e017c2f3808f051a1f940da890d001e20ac4be882c801f24343a68731071e105404e883f12fa1c240c68415013a27fc4c887b9046e134423986f70d5a1c24274874f064214ec09f81c9037a0c7c1af83c707960c040ee865106d20494547813d02e21b1c12682ed0206003a02fc0e3003e017c3a6872f02ae20946ee882080bf1d3439886f70ba610540fe85f70bd211c45598347063e07cc46d84eb00be06ec171824481c7007c3a687310e6e1ce437b86cf0d821b8445f803f01c62534076893e81c71d3439c86e10e6e1b0439886cf0dee0bd4178832e81bf090453740bd838e029a055c56b0e15029e2e68a7a8143179c0828663025e0ad409c82d503ea0c3a04ec6f70b622a1c3b3408f882607f462281a902a61d8a03bc6f70b621d9c08d831f11aa09aa034c85f0525017e2f587310dee08cc3b3883e80ab0cc4689404781f6116c037403b93c220fa00fc00b003d00de2fa80aa803f017c048801f006e0c2401d87e7026e1a0c22f859712fa29041a682010aae17943c3403b80be024401b8309003e2c5c1a6803b0aba010c0dd867f0dee0b1a01dcb17069a024418485fd078a1ca40cd8076806f007c14c87e7006e157402181bb0aae017c0488173003e00dc2ab805f0122157414c87e7069e117c02181d7039a0b8201bc05f05320bf42fe83c512ca182200fc01f0532017c0488309050a17a458b834d09a2158c315858b03e208ec38d401f8076174c02f8091061200dc2f280470bf6155c17e834d12fa2b9c22f828b037609ac209838d003d011e047803b06ce017c01b80470826015413882771376027433b83c511b609242bc833a80ab104c2f280bd0dba0f1446d818f03c6015421940478076017c0488309006e17942f4828b0e9a1cdc088834d0f0e029c255841503ba09840c0403b806e017c01d83cf008e031438b404780760f3c02380910bd201a42388389024d023e01b805f0122023c18485d3014215742ab804314ee0d32050c05f006e023c1b380df0826038c021827104ee028433b83c511b6039426c824881cb104c20f80e50b65038e20985d30bca06ec015870104d61b7422f83c50e32236c1a681e30f0e2a1433483851692038a06fc05f006e023c2e980910612179414585eb0e6e04441a684d90562029e2f4885f094e11c46df408f879e37c417e4037806e0a6410084cf00be024418482850bd215942c5871b0e3a1bdc35584e70e9a) (ReplayFast.packedGroup 6 0x27416f8e890cf902766618cbb06962e62031c037004a148c0d985e1017e1f7400581fb001e17340258e7309c6027414c821f0446023c607885f00c61344123408f9ce6129c047803310be18e204ec52314d638c42f081b3017e39cc04082fc811f129c16f885f01da1a7c5588171057a0172040c00b009615ec17d8e09147204840068a2d076201ec19384250856101c08c407b8276387c0194037984600da031c4a70b9a0b7c34f8ab100ba0164076405d996219f464940598b9a071c15c8821104a208c21f8828806f00dc01285e1036602fc3ee8a6b0a46016402d82fd1c12067409080ef00ba110c0dd806315d616ac0f040638c22247c306405d8b02129c00581fb001e090402e8c0f0c8602c456f82150063217c01840619b0a346c3148d648063101416f80bb0d4a361468d803117f90176030805d086501862e18417016101762e6831f0f4219ac2a8405b8562049c1f58155002a09a202cc1fb001e0bec10c821f0446013c01a405185be02ec34f8d650f9634fa01ac4a7080a217c16f80bb0d4a33dc68d8bfd0c4a00d2027c051056100de01285e1036602fc718845f0fba148c2e68c2305ce2c5c12080b7005a0bf40c58037008200f420785c310be1d0402785610aa20d7c6e98868809f17343ab403d8bc2148c2198129024a00f416580c6808331d4322842b02f500de2fa800b0b9a10541a987e5063e18f410e82cb0cd61722016c0bf05f607c410c810f05aa281406f81930252013a012c037001e00b401280410ab20a8c02283fb02e6168c2d3858307be0022025c6431159010601282a300160114020801e808b0a8c0fa8521031a125c5834041834a156c0d340258546002c17380cf004a15641fd86410a2a023c1d7402585ce033c02280250082042445082eb0ac20392012c2e7019e1eb405a83130049011617380cf0772095c15181fb00f627f4253858508e210c46c58b51114239940f383911ace329c0b682dd00b6335c0608c4880830a8c005825d0a420ed40c6857700c21972016c037001e0104016804b001600b429387250af62d64509888b15c6295418f81bb11a61fec097877b008a0b2c114404b801e173439286190ea203e420a878102960d7c1e8888a805b0174016841303ea1794040806314e62b7c2e082b3056a016419386690236012c022837b014e043428e40638b9a1d1434c802d082607d42f2800b027202bc469842d023604bc636804b089204c4053837b050a14742668aeb116e2612016c5e5017e07d42388063038205ac016809d085d01760ac805d0826020402e813f080a02bc2af8413001610cc04e812f008a18d42fe40af8016023a02ec20100160cd455c80af022a0562020c00f006e173430c875100ba0104071872504a503e639280f88083038c083804102021d1c0a9865a820f179405f8471020d017601b800f02b200dc00785cd0e8a1b9402e8201082604fc0a48081810206ec0dbca551115052620281f50bca157c0a481b5969e0b520a4c4131cd204e416682050c1618d417386f280bb10540a4805d004a02040dd8a5509d60c8c4f8414983ea06d40df4037984600da098c9ad12ee071c55640498a4e09b201bc037001e012409840e58b9a186423a40c38aa6033c06189c5036d012602484130bce17d42e681f5051e136407282d3027e2b5422f82fd03161bac43c4049809208fa032ca0b0c0901261478200806f019401b800f0b9a01242f382e30e8a1b9408485f50016149c036838a8213002c00f404988e208f201bc4150bea17940fa84d911b6042450a8037046a2a141c08049072a0892032cc23001e019417181490263003c2fa800b0262007a0a4c5f50bca07d426c8a15029a391c2e382b3059a10141008205029212a41ec8a8907ba2f02102c129137e10ca100c4a713fa101409f843108e236da0f8c29905420bec3a541e79cd204ec6078419158e10ca072c4d905420e542bc8af280cb0b8c2fa841501ca15540fe8065006e236c4568201050d03962e68e390ca603940f3821281cb17d42f281f509b2053415480e503cf0b9c37c40e58016049c0df813d0ac203941748735139104560fa811514e506fe0fa80510bca05fc28e40518b862b7c087805082ff116c0bf8162836b15fc1f083db02c712043b0813b0691028600580a082b722b43348e0081ff003c04d84150016076411887cd019d026e5ca87e705ce0a641648a49072a02a41fc89651cce03fc1ee815b0e4a149c04d415b8bca07d428e85c31c361d741d68432813f10642128427013d03766058d21195233646c680dd09f904ae0d985e1115a101c16a82fb0db5041620a81fd03e201441928a90813f108404f817a8203104c0fa80410202041c21688db1b8a38740068b07151214243a4410183ea104c0fe85e7001604042e082e705aa37b400687ab0272079c547856f1442022c29b8105037d04060fa8100808307d420981fd054237b402088db0202041a020c5bd0082384c0954101882607f446d810108561d742d98339063a04ae5108a508203104c0fe85e7115a0d0c29240e3882a17dc48680e30bce0a34080812b0e8e054e0e7824882030a342f3890d02be10542fb800b03f606d43f281010af61c942938d8f045a348c6b5827912ca1cac6254101851a179c20a81fd121a17dc0fa88db044a25946f7817902fa)) (q (ReplayFast.packedGroup 6 0x5461187dd0bc20014283850b003a00cc06484991dc2065c0bc847f02cd00ce2f08405000a077c17e81970596188c491885f004200d2017cb2115262e72014c20903fe08345d64025922a2964489402181e600ea00fc0090bea136400a8029036617d42f0801f0c9607cc29e401f8bc2136400285f505620324255803302aa1f743d880db09da077c00785cd003e308c01f812f005e217c0108024807f03d40474029836600a201dc805038a2072014ce3100121364002845f0bc20ac438182fd184628e40c584a703be217c01480358176346a014c5cd0e820652012cba7192634040598cb08043173407680f3038a201200fc4d90bea141c285860f0aa2059c3818318802b009c00a80290f7d00263ee852b000b003c00287890bc2193c00280090016099c5358299087200d2004ce3108de00142918a6b019600242be801f053200941b2809306c206ec0a8401f800a29ac0658523001215f4156800b003e19ec01082fb000a004c005802303ca03146f68e310a461784535808303f61eac11281e9059e0b2c2e483630e1e00ec3dd87e30f6a15ac115403b810a158c06e803b0faa12343e7403b83a2135a010c7e90fc21ecc0c7883e803f0014009800b14d6002406280210b9a04bc0ce8161003e0a143bf85630cd9007e035800480130014041808700120a6439e4009800a004c005802303ca29ac06580c51bda148c0428089010e07ec0078581065a15342aa8543087a02540048aa903e200c2004c0870112032c2c0854d0aaa02540108013004604bc0b44005801e00140048a6b00160a8c12b8185037a065c12e80910ab6066435c801f035e1b243b980a30376073c01d867f0dea055c01d81850ab6033c4e281bd007e068c1298a2b0ad60bbc4da403f862e058c4fe8064807720fc17789e2803f17d44504009800a002c0078009003e01c4004401f830a0a643f381bc80130014005800f0012007c01a8843000a002400f8035001e0aec17789d913c606044f240358532002c2918e310af6180422f80250316101401a883f09a200fc4d58997136600ec2eb83ef06ba0b046c4810b12f500fe01f89a9132a0fc403e403f87ea12ec377861b0076162201ac2bb05de00d437e86e1007e275c3cd84ba807f00d437e86e1123e27540ba89bc806b19fc14e401f962e002600280090a46002c4ab86ff007e175c2b283f504a90026005800f03090016002801f05462e5401a825d012206942ad8b170bfa1f3436481af001a02e43b981130012013201ac005003e2e54535800f006a0b8c02282bd105e010c5358037911605944014035800a007c1518b95006a02442ad87cd019e0ff44e285a3056e09440d786c90ee6259402680fd14da10ac09a4035803e29ac005800f1086003c002801f006a29ac5ca85cd014203fc01b8043038e0162022cb95001629ac4a782a3008a05cc4cc83230155010e5ca8a6b0142272453585d9008a28ac0e989de806f29ac02188890d361a543658653186a01145ca82a3001605cc01b81d9028a039c4b8404394d62c2a01bc57111bd00d600f800505461f34061401f800a002c00785cd00a2007c0cc87e70c020a1471c85f90ca61b14344803502362e140bb808b027a00dc15e8c3504c900d60cc86010b9a002c71c86c5006a00de1108036806b066430085cd1c72194c01a80bd12b900d617381990c0230d409e833f0132026a00fc051000a002c00785cd003e22340508b170c3238e407f87510ca600d40218993022205144d2404390a2010c438403591c62a84468401f80a2003c2e6801f0069016602e8970803f0144007800500161734031801f0e8a1b9402c82bd1085007e08d801f063e22cc443401f8bea002c219801f0b72170c2e3855501b20532031c5f500a2003c002800b0b9a028403185e503ea136450a87450d321b9403988bb13262684208806d134901ce2fa81f5014213642f287df055228542e682bf038e01744b8806d831202b2031c051001e002c611801e80bb22ac4ae841112d101662fa85e503ea13640a685c7142a028405f800b09d60c7c21986430936053c11282a104820354069405180e2001201ace390d8a00d201bc83f1372264c3c9894e806b222c428888d0f2620ba012c2eb1b950016012852314d617840d980bf006e09240028035082a049c1d082e50abe0a6417e835302de0c7c374826e806b001401281b3006e17843ee8a6b006a014417e82990432157c0f381b480a300942918a6b000a10140d984a7006e15ec01a82e7019e0d142f080bf04921f7400581fb001e0bec00685fd0abe061c210811b024a0b741b78add04de0aa40dd80510c221e64532857080a310140284035800a00943ee8059121206cc53587dd03f6003c17e821f0069016601281b3006e29ac00285230af6178405f82490016173417d8e090242003402c826f1bfa01b202cc57b05f600345064005804a06cc01b85e1017e148c0028415020a0e840934005871e00942f081b3017e00dc12487dd1c6229ac291800b03f6003c03182e7013e033c0fe83b9014e0bf414c8219043e04ac0928c0f1c8e380417f837110be129c16f86a10d3e051c558800500ba134402c8839108201cc41e40a785ce07f46f684a70af602fc12481fb001e0bec006874700f60e6c10e82cb0b921e2c70f84e31c8e0c4404ec85f040e) (ReplayFast.packedGroup 6 0x20bc0e2885111121ac434d84cf0d96221c38985e501f601bc18f87b708b500460028009001e004440d81c510a20bbc010401180060014004800f1036071443c8011105d006e01b885080230bd42e680110d6e29a453f8aeb02361b64445831f0b5e133c180888710e207bc07d401185ea02f2001c009001e210c00d8009001e004c0e28011026e200c17b800300432c5c0db40038012004c007800500220714001888c8023003c0048013038a006c42882ef002201dc6ff4011801e0024009888d10f2001400d80230066221c2f281c510a20bbc43385d9091e2ba444585f509b200d429884310042060c01586dd0022014a01ac5cd10061a4420886cb074a21c2011c009001e01a441740218a6210c468f401b801e0024421800f0012004c00d8469111a00140e2886700062c5c022888a800714c40ef882f0512343407880c91752110424c8ee1007230940cd8d1d19ba0d540018d108037117c004800f08e2004c43c888d00360024007884304960fd4004800f0b9a07143c281810066222c443811f10a20aa41778e350bf21bac339831515d6124c24886af01c215a426a807e8037003c004801310f21734421888d157a20ba009c009000a003c40d400980161784327804d000a006c04b80c50026393c01187dd00121a1c28f81f9006a00a2004c1b3003638c433c80c506e6013400280970026393c00481db10be008401d404d803600143af401b8bc2193c00d40458bb20f9c37b8942807f178438f40338bae15940e5871d0b160824101401b8016006c0198005034a240c0d987ad094e217c31c88a08067006c004c03f10ee00fc00280091c62117c01980451081012e051855d1b9618242424045838a0114177884e807f00140048e3108be06cc019803f0096013458b8051133a20fc2ec8ae680a30bbc424404d94aa37fc43a8c230245012e0d985cd03760714104820d133a176402588c1162e20fc26883e715da1bdc384899509a61d3a025c1b3133a176430c831507ce0fc441f8c23132900fe0d98005001238c422f8033007e01140258181162e20fa025c2ef03022c5c42640458366173452a8dff14ea21941918c2310a500fe0e28209007e155c41f83f509a2158c29c8acb06be12240ee8798807f0b944cd8afe806706cc2e68033125a24744828a74806700fc01988ff12160bbc52a8dff12560c8c6118914806706cc2e6803311f6060453a8b1705f100ce2e680330aae01140c082f880670b94253803305de0e0c48385fd030e123c03a8638807f06cc2e6803f11fe246448585d912a2285c366861b07ce24ac2ab8c2309b224541918358807f06cc01f404587ea24e201fc033057606a447d40338b9a00cc0c582fd050a22da019c5cd1431006e00587dd000a00cc00d82fd0f6216642ce82e5036600760ef84a70bfa13cc31a84f502ba18e200dc033003600740d98e310fba00144818e2703be178401f804509ea01e42fe807b0b320d4401481f90596009c00b81b11246109c0ea4045832a070c0e28949107e25042eb856b03961d4c46e403f9206389c0ef802109ea01e4408880d102a073440540278bc2009c0fc8a148067006c00e800503be1f740d9852b00660bf473281b9054e007c075878e806700cc3ee80051c6214ac00d81b3003a077c2f0890305f6001e01481f70a0e142c2808007003e059c2fe809f0abd00ce3ee80050a56006c0d9801d03be00cc73287b1019206e400f802109ea17f42af82fb06560474075878c806723943ee8e310a5606cc0ef845f05fa062c0cb89031cca033c0dc801f006613d42fe855f013e07f401f80430c16056c700842b0359010e3ee85e1056a28f400a403f981e043c5868432803f0b94082855e8037007c00d80358fba166400281df00421f743d88042803f00fc002801b019200743ee87b11cca077c2f081b30a5606e4012802109ea12ac477885f006a007c0258501093228b43df8327076100fe00d800501921f740ef85e1036614ac2558025008a39cc01f4045800a008200dc01b05f900fe42f87f11012203c0a28cb08077342c1078ba6806b129c42f8034804b013c28082b08037007401d8e271c1238c4002890303160b140ef845f0bc206cc2c18603033a04843d580f7054a01ec1a882b10286006c014804d03f204cc42f803f1a360d545d3401b83be1734012802115ca217c00d8d1b06aa343a01dc7dd000a14ac704801d1c62240c0c582c503be117c2f081b3008a00a42bf804f02421eac01d85fd0abe012c0f58980808b00140ef801d1cca1f7429581b91c1238c448185e10a0e142c28080450bf6157c02581670f7e0484213842500ad01160d980051c62240c0c582c503be117c0228043009b17340ca81c3038a29644a040458bc206cc3ee80050a5614041588e311206062c0ef845f0076010e27a85fc807f341c1078ba080770b14019c5cd032a27b4475401f959e2e9a00ec5f5075606cc71885f50fba001400f82c50a56136400a801d05fa0324017c4ab054e03ac0be81790252109c72388db019900763ee8005003e2394162852b03be065c481857905f60074014c029005d007626c8c230fba142c019801c803f06cc2fa800909b2007c2f0803b03e6053446d853d007e065c56882fd01d605f40bc8129019a281201fc4d90af2033c052851c807717d400f800909b2))) (q (q (ReplayFast.packedGroup 5 0x12243c8401b8ba621f44c7887a802f003c00280030ba6005c09b845f128e38f200bc0030b961a7441d87ff10d6212c15582f2802329ac008400f800a000c0388880800b003c00189471152001200ac9cf0525004e49982d7135d0016002801180062202007c00310e5001e25b83ed140100160028523001e25640018e3108be00142918e2710e6251c235800f0026077c008800701b60bec73281b9003e0a9c00e801b01d617ec0218776800f38c42358e270fba17840034011801e38c423580051c4e148c2fa84d9002a004406482fb005d0046718846b0bc2001426c8e270006117c2918873128e004c0ef82fd0052062c165892310be0042009c9011266246c2e783f5091e17643e9870d162a248448b82171261003e718800508d61f74004c5e1000600940044005800a003c53581de801f00140ef80050fba019c10a8e310bc211ac05f81f303ca310c5414005800a29ac71887dd001e0bf42cc859d0f620b94235801c801f001400981971c6229ac481818b0006251c43985e108be0b8c17d802100f2003c20a88f10052240448b85cf14b5003e17d80210bc211ac03d8351004e000c4a380411c8e003c00b8029084e23c2009c005000638c43ee846b00260bf42cc82e50011004e001800514d638c4235869d0bc20bec481860300460b8c007807b00260d44158885e80470bec481802184fa13d200bc433157e07cc00b81f8802700ec106820917a9001601f8e3108d61f742f080bf000a08640098021003e04140bf802c80430a1400189cf01ad006e7348c0f02ed004e2f0804f00060022002c5e1017e000c718845f05fa062c00282e7019e004c20a8127003e04f41c08481091209fc302801b0ea2269c61b89d2803709fc22840138bc238c422f82fd000a02fc0fd85e9094e004c2bd800d0bfa01ec2af809f03fa37bc11282cb0f1617242718e1f064a391c04e4013894e1784718845f05fa001417381fb0fba17a42fa8c23008200f40f9821b006100463a085a908a100160c580bf048207ec00186031c1206742c08a3901a203bc11282cf10fe001420a82e50562049c1a984810636138c6408154800b251c739885f01ba158c03085871646342c3a08004801f240449883c3125d002641d87ff10c6212c43585cf082100164d388d7141e274c2e782bd0485000e0058009001e1e240018009001e210a001c011000600140048013034a02440cd80cf07fa06842bb852c80270044004800f00260714010882f1116006c428805f0fcd0086008800300260714004800f0042046c331800f0012219c00281df0046179402340238aa6221c096852d00a9006e00d882e8043) (ReplayFast.packedGroup 4 0xc00381b31101001e0028007001e003400188630f9a033c2328e5107fa2582007c00d000e29ac0028003034a174c0c5887308621f64431400d8022001e003800500060a643e687e700e221fc006819f039e075c00785e503ea06ac1708a4b06d6117c30c88bf0e360062007c2990fce01c4001887f06d6220400b887a801b001400387cd05321f9c00681f502822c1a006c55d05322c5c2fe857b0019001e0078003000e10c400d801d003e39441498561037e217a00fca29141204fc1c9401d880a10c423885271b720a0c43f40078006006c439887f10ae0fcc001887310c6118443f848f000e148c43d401b800a003c051855d053203a200ac8630bb21f64439400f801e00140018015155e0dac45f4015800600542918880802b0a64001820b0bc238c417e845f0316005420a812700b60e8200ac85f04fe18142288755144e28944f3861b06b5003e002801d0006003c2f48aaf10c61d3423887370da2006c0e48014801f001400e855d05ca003a00ec5230711003e253800f1c6227f4024400f8aba0a6423885e10bfa308c05f82fd1cea0202002c003001e00140c840178b961002002c005002e02a400b800f003a02345428226803b003c00b80050752172c0018863109607b43ff4017801e005c0028415020608c422f8293019e)) (q (ReplayFast.packedGroup 3 0xc0d9800983222202003c0010006001c494801311ce123c2e986ec800f001c0018a09000628a424788d913620bdc51b8a4b03c5001e00087dd001214aa000c001000e2e5400780078022003400280010ab60a6c5358007000606940cb80cf10e6045c14989c5091a13dc4354011801a00140008a6b000606940ce811701ee25847284001800a000450e8001001f02840034001801a000c43f8003001e00140fd824b0bd221cc42b85d3022e17ac00883e90e621cdc39c815f0d9e186c370800080230dac454400f8006174c007887d0ac617a4439811707ea189a007c0030bd221cc2e981170dda1234108886a801b) (ReplayFast.packedGroup 2 0x100061dd2000c00b0002000c0048071001e00040018009000e001400680031c4e2c5c43988630bb2123c025887f05062c5443e400d8002001400180090fba14ac0d2818b0021001e000800d000e001400181a5031600040048011800638c422f8014800f001c007c001001b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28686 : (runProg 6 (evenMask 217) (s28686,get4 s28686 0) p28686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h87 h93 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R (R u95 (R (R (R Z1603 u79 79) u87 87) u93 93) 95) u127 127)
  have u91 := (R (R u95 (R (R (R Z1605 u79 79) u87 87) u93 93) 95) u127 127)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u27 := (R u91 Z1341 91)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4748 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5797,Z973,Z973⟩,⟨Z2071,Z6877,Z2071,Z2071⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6076,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u110 110),Z7146,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3522⟩,⟨⟨(R u1 Z398 1),(R Z5082 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z6440,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,Z7498,Z2643,Z2643⟩,Z3784⟩,⟨⟨(R u7 Z710 7),Z5307,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1911,Z6749,Z1911,Z1911⟩,⟨(R (R Z2876 u87 87) u127 127),Z7722,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4775 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1012,Z5832,Z1012,Z1012⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨Z292,Z4929,Z292,Z292⟩,⟨(R u96 Z1225 96),Z6176,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2432,Z7283,Z2432,Z2432⟩,Z3582⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z5166 u114 114),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u36 Z1715 36),Z6520,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2699,Z7565,Z2699,Z2699⟩,Z3830⟩,⟨⟨(R u1 Z814 1),Z5388,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z6798,Z1954,Z1954⟩,⟨(R Z2926 u128 128),(R Z7817 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4796 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5890,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2216,Z7022,Z2216,Z2216⟩,Z3413⟩,⟨⟨(R u7 Z316 7),(R Z4972 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1322,Z6272,Z1322,Z1322⟩,⟨Z2489,Z7379,Z2489,Z2489⟩,Z3656⟩,⟨⟨Z603,Z5199,Z603,Z603⟩,⟨(R Z1815 u100 100),Z6656,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2748,(R Z7625 u52 52),Z2748,Z2748⟩,Z3874⟩,⟨⟨Z875,(R Z5540 u93 93),Z875,Z875⟩,⟨(R u7 Z1987 7),Z6823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z7851 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4398 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4869 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z6004,Z1105,Z1105⟩,⟨(R u36 Z2247 36),Z7061,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3472⟩,⟨⟨(R u7 Z342 7),Z5051,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z6356,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R u121 Z2551 121),Z7428,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩,⟨⟨Z653,Z5264,Z653,Z653⟩,⟨Z1873,Z6724,Z1873,Z1873⟩,⟨Z2825,(R Z7676 u52 52),Z2825,Z2825⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),(R Z5581 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2023 71),Z6859,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u91 Z3048 91) 121),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4754 u12 12) u76 76) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z981 28),(R Z5805 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2079 u100 100),(R Z6881 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4898 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,(R Z6096 u52 52),Z1195,Z1195⟩,⟨Z2401,Z7182,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R Z5107 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1675 1),Z6464,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,Z7516,Z2647,Z2647⟩,Z3803⟩,⟨⟨(R u7 Z723 7),(R Z5333 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1921,Z6760,Z1921,Z1921⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7726,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4779 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1020 u92 92),(R Z5841 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u106 Z2171 106),Z6965,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3372⟩,⟨⟨Z296,Z4933,Z296,Z296⟩,⟨Z1235,Z6208,Z1235,Z1235⟩,⟨(R (R Z2451 u79 79) u127 127),Z7291,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3587⟩,⟨⟨(R u106 Z484 106),(R Z5172 u114 114),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6532,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2714 u114 114),(R Z7586 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3839⟩,⟨⟨(R u65 Z843 65),Z5398,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z6804 u52 52),Z1963,Z1963⟩,⟨(R u57 Z2933 57),Z7823,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5950,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2224,Z7031,Z2224,Z2224⟩,Z3424⟩,⟨⟨(R u71 Z322 71),(R Z4977 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6288 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7384,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3666⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨(R u36 Z1820 36),Z6672,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2766,Z7637,Z2766,Z2766⟩,Z3878⟩,⟨⟨Z883,(R Z5557 u93 93),Z883,Z883⟩,⟨(R u7 Z1995 7),Z6828,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u121 Z2964 121) u122 122),Z4590⟩⟩,⟨⟨⟨Z141,(R (R Z4876 u12 12) u76 76),Z141,Z141⟩,⟨Z1115,Z6016,Z1115,Z1115⟩,⟨(R u106 Z2269 106),Z7065,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3489⟩,⟨⟨(R u71 Z362 71),Z5064,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6380,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7468,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3756⟩,⟨⟨Z666,Z5283,Z666,Z666⟩,⟨Z1893,Z6731,Z1893,Z1893⟩,⟨(R u63 Z2834 63),(R Z7683 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z917,Z5736,Z917,Z917⟩,⟨(R u36 Z2035 36),Z6864,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3071,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5818,Z997,Z997⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨Z269,Z4905,Z269,Z269⟩,⟨Z1205,Z6112,Z1205,Z1205⟩,⟨(R u63 Z2409 63),Z7209,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R Z5112 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),Z6484,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z7544 u52 52),Z2657,Z2657⟩,Z3820⟩,⟨⟨(R Z782 u32 32),(R Z5337 u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1925,Z6765,Z1925,Z1925⟩,⟨Z2910,Z7798,Z2910,Z2910⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,(R Z5853 u114 114),Z1024,Z1024⟩,⟨(R (R u106 Z2186 106) u122 122),Z6977,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3378⟩,⟨⟨(R u7 Z304 7),Z4945,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z6232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2459,Z7317,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5179 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u36 Z1773 36),Z6620,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7613,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R Z5406 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1972 u110 110),Z6811,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2946 57),(R Z7830 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5964,Z1079,Z1079⟩,⟨Z2233,Z7041,Z2233,Z2233⟩,Z3441⟩,⟨⟨Z334,Z5027,Z334,Z334⟩,⟨(R u95 (R u91 Z1385 91) 95),Z6304,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R u57 Z2512 57),Z7388,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨Z624,(R Z5226 u93 93),Z624,Z624⟩,⟨(R u36 Z1827 36),Z6692,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2771,Z7662,Z2771,Z2771⟩,Z3882⟩,⟨⟨Z892,(R Z5564 u93 93),Z892,Z892⟩,⟨(R u71 Z2010 71),Z6834,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018,Z4633⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4881 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u94 94),Z6032,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7089,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3500⟩,⟨⟨(R u71 Z366 71),Z5069,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),Z6400,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2626,Z7476,Z2626,Z2626⟩,Z3762⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨Z1898,Z6737,Z1898,Z1898⟩,⟨Z2848,Z7707,Z2848,Z2848⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z943 u27 27),Z5748,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z2042 36),Z6869,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4733 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4765 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z5824 u114 114),Z1003,Z1003⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6911,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3331⟩,⟨⟨Z288,Z4914,Z288,Z288⟩,⟨(R u96 Z1219 96),Z6148,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u63 Z2417 63),Z7242,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3566⟩,⟨⟨Z436,Z5158,Z436,Z436⟩,⟨(R u65 Z1703 65),Z6508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z7556,Z2661,Z2661⟩,Z3826⟩,⟨⟨(R u96 Z800 96),Z5371,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6776,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2917,(R Z7806 u52 52),Z2917,Z2917⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4792 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z5863,Z1038,Z1038⟩,⟨Z2198,(R Z7014 u52 52),Z2198,Z2198⟩,Z3386⟩,⟨⟨(R u7 Z309 7),Z4949,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1290 28),Z6248,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7371,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u91 Z535 91),Z5187,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1805,Z6640,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7621 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩,⟨⟨Z859,Z5415,Z859,Z859⟩,⟨Z1977,(R Z6816 u52 52),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7844 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4301⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4855 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u54 54),Z5980,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2239,Z7048,Z2239,Z2239⟩,Z3458⟩,⟨⟨(R u7 Z338 7),(R Z5045 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u27 27) 28) u32 32),Z6332,(R (R u28 (R (R Z1415 u12 12) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u27 27) 28) u32 32)⟩,⟨(R u121 Z2544 121),Z7396,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5231 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u36 Z1836 36),(R Z6712 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2812 126),(R Z7671 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5570 u93 93),Z904,Z904⟩,⟨(R u71 Z2018 71),Z6838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4887 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),Z6048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7112,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R u71 Z370 71),Z5077,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z6424,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2634 u52 52),Z7483,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5301 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1903,Z6744,Z1903,Z1903⟩,⟨Z2863,Z7718,Z2863,Z2863⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z966 u87 87),Z5792,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2058,Z6873,Z2058,Z2058⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4742 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z975 28),Z5799,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2072,Z6878,Z2072,Z2072⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4894 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z6080,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u110 110),Z7152,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3524⟩,⟨⟨(R u1 Z401 1),Z5084,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1666 1),(R Z6444 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,(R Z7499 u52 52),Z2644,Z2644⟩,Z3787⟩,⟨⟨(R u7 Z714 7),Z5308,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,Z6757,Z1914,Z1914⟩,⟨(R (R Z2877 u87 87) u127 127),Z7723,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4776 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z5833,Z1015,Z1015⟩,⟨(R u121 Z2128 121),Z6953,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨Z293,Z4930,Z293,Z293⟩,⟨(R u96 Z1226 96),Z6180,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2438,(R Z7285 u52 52),Z2438,Z2438⟩,Z3583⟩,⟨⟨(R (R Z466 u12 12) u42 42),Z5167,(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,⟨(R u36 Z1724 36),Z6521,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2701,(R Z7566 u52 52),Z2701,Z2701⟩,Z3831⟩,⟨⟨(R u1 Z817 1),Z5390,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,⟨(R Z2928 u128 128),Z7818,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1071 u87 87) u93 93),Z5902,(R (R Z1071 u87 87) u93 93),(R (R Z1071 u87 87) u93 93)⟩,⟨Z2217,Z7023,Z2217,Z2217⟩,Z3415⟩,⟨⟨(R u7 Z317 7),(R (R Z4973 u93 93) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6276,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2498,Z7380,Z2498,Z2498⟩,Z3658⟩,⟨⟨Z606,Z5200,Z606,Z606⟩,⟨(R Z1816 u100 100),Z6660,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2751,Z7626,Z2751,Z2751⟩,Z3875⟩,⟨⟨Z877,(R Z5551 u93 93),Z877,Z877⟩,⟨(R u7 Z1990 7),Z6824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z6005,Z1108,Z1108⟩,⟨Z2248,Z7062,Z2248,Z2248⟩,Z3473⟩,⟨⟨(R u7 Z343 7),Z5052,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1455,Z6360,Z1455,Z1455⟩,⟨(R Z2556 u114 114),Z7438,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3750⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨Z1876,Z6725,Z1876,Z1876⟩,⟨(R u63 Z2827 63),Z7677,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),(R Z5582 u93 93),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2024,Z6860,Z2024,Z2024⟩,(R u121 Z3058 121),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4757 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5809,Z982,Z982⟩,⟨(R Z2081 u100 100),Z6882,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3319⟩,⟨⟨Z247,(R (R Z4899 u12 12) u76 76),Z247,Z247⟩,⟨Z1198,Z6100,Z1198,Z1198⟩,⟨Z2402,Z7196,Z2402,Z2402⟩,Z3545⟩,⟨⟨(R u65 Z421 65),(R Z5108 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),Z6468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7519,Z2649,Z2649⟩,Z3805⟩,⟨⟨Z758,(R (R Z5334 u93 93) u114 114),Z758,Z758⟩,⟨Z1922,Z6761,Z1922,Z1922⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7727,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4780 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1021 u92 92),Z5845,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u106 Z2177 106),Z6966,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3373⟩,⟨⟨Z297,Z4935,Z297,Z297⟩,⟨(R u57 Z1242 57),Z6212,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7295,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3589⟩,⟨⟨(R u106 Z485 106),Z5174,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1765,Z6604,Z1765,Z1765⟩,⟨(R (R Z2715 u100 100) u114 114),Z7605,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3840⟩,⟨⟨(R u65 Z845 65),Z5400,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,Z6806,Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R Z7825 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5956,Z1076,Z1076⟩,⟨Z2226,(R Z7036 u52 52),Z2226,Z2226⟩,Z3425⟩,⟨⟨(R u71 Z326 71),Z5005,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z6292,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7385,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3668⟩,⟨⟨Z620,Z5204,Z620,Z620⟩,⟨(R u36 Z1822 36),Z6680,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2767,Z7639,Z2767,Z2767⟩,Z3879⟩,⟨⟨Z884,(R Z5559 u93 93),Z884,Z884⟩,⟨(R u7 Z1996 7),Z6831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4624⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1118,Z6020,Z1118,Z1118⟩,⟨(R u106 Z2271 106),Z7070,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3491⟩,⟨⟨(R u71 Z363 71),Z5065,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6384,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7472 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3759⟩,⟨⟨(R Z675 u46 46),Z5285,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,⟨(R u63 Z2836 63),(R Z7687 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R Z938 u27 27),(R Z5741 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u36 Z2036 36),Z6865,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R Z3092 u52 52) u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5819,Z999,Z999⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6903,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3324⟩,⟨⟨Z270,(R Z4907 u93 93),Z270,Z270⟩,⟨(R Z1206 u32 32),Z6120,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u63 Z2411 63),Z7212,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3551⟩,⟨⟨(R u65 Z428 65),Z5139,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),(R Z6488 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z7550 u52 52),Z2658,Z2658⟩,Z3821⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5338 u93 93),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1928,Z6767,Z1928,Z1928⟩,⟨Z2911,Z7799,Z2911,Z2911⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5857 u114 114),Z1025,Z1025⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6986,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R u7 Z305 7),(R Z4946 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6236,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2463,Z7326,Z2463,Z2463⟩,Z3620⟩,⟨⟨(R Z515 u12 12),(R Z5180 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1791,Z6628,Z1791,Z1791⟩,⟨Z2719,Z7614,Z2719,Z2719⟩,Z3860⟩,⟨⟨(R u65 Z853 65),Z5409,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u110 110),Z6812,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7832 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4850 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5968,Z1082,Z1082⟩,⟨Z2236,Z7042,Z2236,Z2236⟩,Z3443⟩,⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z6308,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u57 Z2515 57),(R Z7390 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3677⟩,⟨⟨Z632,(R Z5228 u93 93),Z632,Z632⟩,⟨(R u36 Z1829 36),Z6700,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2800 126),(R Z7665 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩,⟨⟨Z895,(R (R Z5566 u93 93) u114 114),Z895,Z895⟩,⟨(R u71 Z2012 71),Z6835,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4636⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1126 u94 94),Z6036,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2295,Z7092,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u71 Z367 71),Z5070,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),Z6404,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2630,(R Z7477 u52 52),Z2630,Z2630⟩,Z3763⟩,⟨⟨Z689,(R Z5292 u114 114),Z689,Z689⟩,⟨Z1899,Z6741,Z1899,Z1899⟩,⟨Z2852,Z7712,Z2852,Z2852⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨(R u91 Z945 91),Z5750,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z2044,Z6870,Z2044,Z2044⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4766 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z5828,Z1006,Z1006⟩,⟨(R u121 Z2121 121),Z6920,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335⟩,⟨⟨Z289,Z4917,Z289,Z289⟩,⟨Z1221,Z6152,Z1221,Z1221⟩,⟨Z2423,Z7269,Z2423,Z2423⟩,Z3568⟩,⟨⟨Z440,(R Z5159 u114 114),Z440,Z440⟩,⟨(R u65 Z1704 65),Z6509,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z7558,Z2663,Z2663⟩,Z3827⟩,⟨⟨(R u96 Z804 96),Z5382,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6787,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2920,Z7808,Z2920,Z2920⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5864,Z1046,Z1046⟩,⟨Z2207,Z7016,Z2207,Z2207⟩,Z3388⟩,⟨⟨(R u7 Z311 7),Z4950,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z1299 28),Z6252,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7374,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5188,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1808,Z6644,Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z7622,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z864,(R Z5535 u93 93),Z864,Z864⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7845,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4856 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u54 54),Z5984,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2240,Z7050,Z2240,Z2240⟩,Z3469⟩,⟨⟨(R u7 Z339 7),Z5047,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u32 32),Z6340,(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R u28 (R Z1416 u27 27) 28) u32 32)⟩,⟨(R u121 Z2547 121),Z7405,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨(R Z650 u93 93),(R Z5232 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6714,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 Z2813 126),Z7673,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5577 u93 93),Z907,Z907⟩,⟨(R u71 Z2019 71),Z6856,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7121,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z387,Z5079,Z387,Z387⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6428,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2635 u52 52),Z7490,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5303,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1905,Z6745,Z1905,Z1905⟩,⟨(R (R Z2873 u87 87) u127 127),Z7719,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z970,Z5793,Z970,Z970⟩,⟨Z2059,Z6874,Z2059,Z2059⟩,(R u126 Z3197 126),(R (R Z4743 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4751 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z5800,Z976,Z976⟩,⟨(R Z2077 u100 100),(R Z6879 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4895 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6084,Z1182,Z1182⟩,⟨(R Z2345 u110 110),Z7155,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3527⟩,⟨⟨(R u1 Z404 1),Z5085,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1672 1),Z6448,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z7506,Z2645,Z2645⟩,Z3789⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,Z6758,Z1919,Z1919⟩,⟨Z2878,Z7724,Z2878,Z2878⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4777 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1017 u92 92),(R Z5838 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u106 Z2164 106),(R Z6957 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3355⟩,⟨⟨Z294,(R Z4931 u114 114),Z294,Z294⟩,⟨(R u96 Z1228 96),Z6188,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2449 u79 79),Z7286,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3585⟩,⟨⟨(R u106 Z473 106),Z5168,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u106 Z1743 106),Z6524,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2710,Z7572,Z2710,Z2710⟩,Z3833⟩,⟨⟨(R u1 Z823 1),Z5395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z6801,Z1957,Z1957⟩,⟨(R Z2929 u128 128),(R Z7821 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5926,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2220,Z7024,Z2220,Z2220⟩,Z3418⟩,⟨⟨(R u71 Z318 71),(R Z4975 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6280,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7381 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3663⟩,⟨⟨Z609,Z5201,Z609,Z609⟩,⟨Z1817,Z6664,Z1817,Z1817⟩,⟨Z2758,Z7627,Z2758,Z2758⟩,Z3876⟩,⟨⟨Z879,(R Z5552 u93 93),Z879,Z879⟩,⟨(R u7 Z1992 7),Z6825,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4872 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z6008,Z1109,Z1109⟩,⟨(R u36 Z2250 36),Z7063,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3475⟩,⟨⟨(R u7 Z344 7),Z5057,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1464,Z6372,Z1464,Z1464⟩,⟨Z2570,Z7462,Z2570,Z2570⟩,Z3752⟩,⟨⟨Z657,Z5278,Z657,Z657⟩,⟨Z1879,Z6726,Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z7679,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z915 u114 114),(R Z5584 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2030,(R Z6861 u52 52),Z2030,Z2030⟩,(R u121 (R u91 Z3059 91) 121),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4759 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z984 28),Z5811,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2082 u100 100),(R Z6883 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3320⟩,⟨⟨Z267,(R (R Z4901 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1203 u32 32),Z6104,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u63 Z2404 63),Z7203,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3546⟩,⟨⟨(R u65 Z422 65),(R Z5110 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),Z6472,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z7520 u52 52),Z2652,Z2652⟩,Z3806⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5335 u93 93),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1923,(R Z6762 u52 52),Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7731,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4781 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1022 u92 92),Z5847,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6974,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3375⟩,⟨⟨Z298,(R Z4938 u93 93),Z298,Z298⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6216,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7301,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3591⟩,⟨⟨(R u106 Z486 106),Z5175,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u36 Z1770 36),Z6608,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7606,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3854⟩,⟨⟨(R u65 Z847 65),Z5401,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z7827,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5957,Z1077,Z1077⟩,⟨Z2230,Z7037,Z2230,Z2230⟩,Z3427⟩,⟨⟨(R u71 Z329 71),Z5007,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z6296,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2507,(R Z7386 u52 52),Z2507,Z2507⟩,Z3670⟩,⟨⟨Z621,Z5205,Z621,Z621⟩,⟨(R u36 Z1823 36),(R Z6684 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2769,Z7660,Z2769,Z2769⟩,Z3880⟩,⟨⟨Z885,(R Z5561 u93 93),Z885,Z885⟩,⟨(R u7 Z1997 7),Z6832,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4879 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,(R Z6024 u52 52),Z1121,Z1121⟩,⟨Z2274,Z7076,Z2274,Z2274⟩,Z3495⟩,⟨⟨(R u71 Z364 71),Z5066,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u61 61),Z6392,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,Z3760⟩,⟨⟨Z679,Z5287,Z679,Z679⟩,⟨Z1895,Z6734,Z1895,Z1895⟩,⟨(R u63 Z2839 63),Z7705,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z940,Z5743,Z940,Z940⟩,⟨Z2038,Z6866,Z2038,Z2038⟩,Z3105,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4763 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z5820,Z1000,Z1000⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6905,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3326⟩,⟨⟨Z271,Z4910,Z271,Z271⟩,⟨(R Z1207 u32 32),Z6124,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u63 Z2413 63),Z7227,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),Z5141,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z6492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z7552,Z2659,Z2659⟩,Z3823⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5366,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨Z2914,(R Z7801 u52 52),Z2914,Z2914⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4790 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R Z5858 u114 114),Z1027,Z1027⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6987,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R u7 Z306 7),Z4947,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6240,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3642⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5183,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1802,Z6632,Z1802,Z1802⟩,⟨Z2735,Z7618,Z2735,Z2735⟩,Z3861⟩,⟨⟨(R u65 Z854 65),Z5410,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u110 110),Z6813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z7834,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4852 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5972,Z1088,Z1088⟩,⟨Z2237,Z7046,Z2237,Z2237⟩,Z3446⟩,⟨⟨(R u7 Z336 7),Z5032,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6324,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u57 Z2516 57),Z7391,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3689⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5229 u93 93) u114 114),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u36 Z1831 36),(R Z6704 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2806 126),Z7667,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3884⟩,⟨⟨Z901,(R Z5567 u93 93),Z901,Z901⟩,⟨(R u71 Z2013 71),Z6836,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57),Z4656⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4885 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1127 u94 94),Z6040,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2308,Z7101,Z2308,Z2308⟩,Z3503⟩,⟨⟨(R u71 Z368 71),Z5071,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1518 62),Z6408,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2631,Z7478,Z2631,Z2631⟩,Z3775⟩,⟨⟨(R Z699 u94 94),Z5293,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1900,Z6742,Z1900,Z1900⟩,⟨Z2854,Z7713,Z2854,Z2854⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u91 Z952 91),(R Z5790 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u36 Z2047 36),Z6871,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4768 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z5829,Z1008,Z1008⟩,⟨(R u121 Z2123 121),Z6926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341⟩,⟨⟨Z290,Z4918,Z290,Z290⟩,⟨(R u96 Z1222 96),Z6168,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2428,Z7274,Z2428,Z2428⟩,Z3570⟩,⟨⟨(R Z461 u12 12),Z5162,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1706,Z6512,Z1706,Z1706⟩,⟨Z2665,(R Z7559 u52 52),Z2665,Z2665⟩,Z3828⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5383,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6793,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2923,(R Z7810 u52 52),Z2923,Z2923⟩,Z4121⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4794 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,Z5866,Z1047,Z1047⟩,⟨Z2208,Z7017,Z2208,Z2208⟩,Z3390⟩,⟨⟨(R u7 Z314 7),(R Z4968 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1302 28),Z6264,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2485,(R Z7375 u52 52),Z2485,Z2485⟩,Z3651⟩,⟨⟨Z599,(R Z5194 u93 93),Z599,Z599⟩,⟨(R Z1813 u100 100),(R Z6648 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7623,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z871,(R Z5537 u93 93),Z871,Z871⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R Z7848 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4857 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u54 54),Z5988,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2241,Z7052,Z2241,Z2241⟩,Z3470⟩,⟨⟨(R u7 Z340 7),Z5048,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u27 27) 28) u32 32),Z6348,(R (R u28 (R (R Z1417 u12 12) u27 27) 28) u32 32),(R (R u28 (R (R Z1417 u12 12) u27 27) 28) u32 32)⟩,⟨(R u121 Z2548 121),(R Z7409 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5233 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6715,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2818 126),Z7674,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3978 u12 12) u76 76)⟩,⟨⟨Z911,(R Z5578 u93 93),Z911,Z911⟩,⟨(R u71 Z2021 71),Z6857,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121),Z4693⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z6056,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,Z7122,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u1 Z389 1),Z5080,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z6432,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2640,Z7495,Z2640,Z2640⟩,Z3782⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5304,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1908,(R Z6746 u52 52),Z1908,Z1908⟩,⟨(R Z2874 u87 87),Z7720,(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z971,Z5794,Z971,Z971⟩,⟨Z2064,Z6875,Z2064,Z2064⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4752 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z978 28),(R Z5802 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2078 u100 100),Z6880,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4896 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1186,Z6092,Z1186,Z1186⟩,⟨(R Z2346 u110 110),Z7167,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3531⟩,⟨⟨(R u65 Z415 65),(R Z5106 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1674 1),Z6452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z7514,Z2646,Z2646⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R Z5329 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1920,Z6759,Z1920,Z1920⟩,⟨Z2888,(R Z7725 u52 52),Z2888,Z2888⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1018 u92 92),(R Z5840 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u106 Z2166 106),Z6963,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3357⟩,⟨⟨Z295,Z4932,Z295,Z295⟩,⟨(R Z1231 u87 87),Z6192,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7287,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3586⟩,⟨⟨(R u106 Z476 106),Z5169,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u106 Z1756 106),(R Z6528 u52 52),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7582,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R Z5397 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,Z6803,Z1962,Z1962⟩,⟨(R Z2930 u128 128),Z7822,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4189⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),Z5942,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2222,(R Z7025 u52 52),Z2222,Z2222⟩,Z3422⟩,⟨⟨(R u71 Z319 71),(R Z4976 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6284,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7383,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3665⟩,⟨⟨Z615,(R Z5202 u114 114),Z615,Z615⟩,⟨(R u36 Z1819 36),(R Z6668 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2761,(R Z7628 u52 52),Z2761,Z2761⟩,Z3877⟩,⟨⟨Z882,(R Z5555 u93 93),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z6827 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121),Z4540⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4874 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z6012,Z1114,Z1114⟩,⟨(R u36 Z2259 36),Z7064,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3488⟩,⟨⟨(R u71 Z361 71),(R Z5059 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6376,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7466 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3754⟩,⟨⟨Z663,Z5281,Z663,Z663⟩,⟨Z1888,Z6727,Z1888,Z1888⟩,⟨(R u63 Z2833 63),Z7682,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),(R Z5732 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z2031 36),Z6863,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u121 (R u91 Z3060 91) 121),Z4709⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4760 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),(R Z5817 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z3321⟩,⟨⟨Z268,Z4904,Z268,Z268⟩,⟨(R Z1204 u32 32),Z6108,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u63 Z2407 63),Z7204,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R Z5111 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7543,Z2655,Z2655⟩,Z3818⟩,⟨⟨(R Z780 u12 12),(R Z5336 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1924,Z6764,Z1924,Z1924⟩,⟨Z2905,(R Z7732 u52 52),Z2905,Z2905⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4782 u12 12) u76 76),Z35,Z35⟩,⟨Z1023,Z5850,Z1023,Z1023⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6976,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3376⟩,⟨⟨(R u7 Z302 7),Z4941,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),Z6224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,Z7314,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R Z487 u76 76),(R Z5178 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u36 Z1771 36),Z6612,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2717 u100 100),Z7607,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3858⟩,⟨⟨(R u65 Z849 65),(R Z5405 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u110 110),Z6810,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2945 57),(R Z7828 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,Z5960,Z1078,Z1078⟩,⟨Z2232,Z7039,Z2232,Z2232⟩,Z3428⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5008,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z6300,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u57 Z2509 57),Z7387,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨Z623,Z5206,Z623,Z623⟩,⟨(R u36 Z1825 36),Z6688,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2770,Z7661,Z2770,Z2770⟩,Z3881⟩,⟨⟨Z891,(R Z5562 u93 93),Z891,Z891⟩,⟨(R u71 Z2007 71),Z6833,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2972 57) 62),Z4632⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4880 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1123 u94 94),Z6028,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2280 106),Z7088,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3498⟩,⟨⟨(R u71 Z365 71),Z5068,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1507 62),(R Z6396 u52 52),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2625,Z7475,Z2625,Z2625⟩,Z3761⟩,⟨⟨Z680,Z5288,Z680,Z680⟩,⟨Z1897,Z6736,Z1897,Z1897⟩,⟨(R u63 Z2840 63),Z7706,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z942 u27 27),Z5745,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z2041 36),(R Z6867 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4764 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5821,Z1002,Z1002⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6906,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3328⟩,⟨⟨Z287,Z4913,Z287,Z287⟩,⟨(R Z1208 u32 32),Z6128,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u63 Z2415 63),Z7232,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R Z5142 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z6504,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,(R Z7555 u52 52),Z2660,Z2660⟩,Z3825⟩,⟨⟨(R u96 Z798 96),Z5370,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1937,Z6775,Z1937,Z1937⟩,⟨Z2916,Z7803,Z2916,Z2916⟩,Z4105⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4791 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z5860 u114 114),Z1032,Z1032⟩,⟨Z2189,Z7010,Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u7 Z308 7),Z4948,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1288,Z6244,Z1288,Z1288⟩,⟨(R (R Z2475 u46 46) u64 64),Z7347,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R Z519 u27 27),Z5184,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1803,Z6636,Z1803,Z1803⟩,⟨Z2738,Z7619,Z2738,Z2738⟩,Z3862⟩,⟨⟨(R u65 Z856 65),Z5413,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u110 110),Z6814,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2955 121),Z7843,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4853 u12 12) u76 76) u114 114),Z87,Z87⟩,⟨Z1097,Z5976,Z1097,Z1097⟩,⟨Z2238,Z7047,Z2238,Z2238⟩,Z3452⟩,⟨⟨(R u7 Z337 7),(R Z5036 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1409 28),Z6328,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2518 57),Z7392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨(R Z647 u79 79),(R Z5230 u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u36 Z1833 36),Z6708,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2807 126),Z7668,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩,⟨⟨Z902,(R Z5569 u93 93),Z902,Z902⟩,⟨(R u71 Z2016 71),(R Z6837 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4886 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1128 u94 94),Z6044,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,Z7111,Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u71 Z369 71),(R Z5074 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1519 62),Z6420,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2632,Z7480,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5296,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1902,Z6743,Z1902,Z1902⟩,⟨Z2857,Z7714,Z2857,Z2857⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u91 Z958 91),Z5791,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2054,(R Z6872 u52 52),Z2054,Z2054⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5830,Z1009,Z1009⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z291,Z4921,Z291,Z291⟩,⟨(R u96 Z1223 96),Z6172,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2429,Z7275,Z2429,Z2429⟩,Z3581⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5165,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1712,Z6516,Z1712,Z1712⟩,⟨Z2697,(R Z7562 u52 52),Z2697,Z2697⟩,Z3829⟩,⟨⟨Z811,(R Z5384 u114 114),Z811,Z811⟩,⟨Z1951,Z6795,Z1951,Z1951⟩,⟨(R Z2925 u128 128),(R Z7813 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,Z5869,Z1049,Z1049⟩,⟨Z2210,(R Z7020 u52 52),Z2210,Z2210⟩,Z3412⟩,⟨⟨(R u7 Z315 7),(R Z4971 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1313,Z6268,Z1313,Z1313⟩,⟨Z2487,Z7377,Z2487,Z2487⟩,Z3654⟩,⟨⟨Z602,Z5197,Z602,Z602⟩,⟨(R Z1814 u100 100),Z6652,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2746,Z7624,Z2746,Z2746⟩,Z3873⟩,⟨⟨Z873,(R Z5539 u93 93),Z873,Z873⟩,⟨(R u7 Z1986 7),Z6822,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z7849 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4868 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z6000,Z1103,Z1103⟩,⟨Z2242,Z7056,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u7 Z341 7),Z5049,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u27 27) 28) u32 32),Z6352,(R (R u28 (R (R Z1419 u12 12) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u27 27) 28) u32 32)⟩,⟨(R u121 Z2550 121),Z7417,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩,⟨⟨Z652,Z5261,Z652,Z652⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨(R Z2821 u114 114),Z7675,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z3980 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),(R Z5579 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u71 Z2022 71),Z6858,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3047 121),Z4694⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z6060,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2339,Z7125,Z2339,Z2339⟩,Z3521⟩,⟨⟨(R u1 Z392 1),Z5081,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z6436,Z1659,Z1659⟩,⟨Z2642,Z7496,Z2642,Z2642⟩,Z3783⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,Z6748,Z1909,Z1909⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7721 u52 52),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R Z5796 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2070,(R Z6876 u52 52),Z2070,Z2070⟩,(R u63 Z3228 63),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28686 ok28686)
