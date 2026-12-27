import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 119852807651368) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485877768) (lf 5534689829625983565832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805189808295) (lf 936849887898239002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960827576452) (lf 109960223064104) (lf 109960827576452) (lf 109960827576452)) (node (lf 1351106279510409228) (lf 8486421102795223040044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 792708307113869320) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1035933474257109003) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461588500) (lf 954873077803057206) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14161600663) (lf 828752500785184780) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 8191291225207982391364) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 954848888546983964) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 8781397857995132813332) (lf 53332689952801) (lf 53332689952801)) (lf 3309887))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 8781316786604770230280) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196222757367775272) (lf 792721501253402656) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 109955995058228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 7453376393276635529224) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 828759099868315690) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1117002668079775816) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563498) (lf 1117009263874179126) (lf 104466222563498) (lf 104466222563498)) (node (lf 66526963769417) (lf 7453376395475658784780) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 121506572230805) (lf 85769020932124) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953868503918762827780) (lf 8265123241897275113548) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 9445746397716005126304) (lf 909808494495481876) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 126455045701766) (lf 119853881704488) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 6051252706886319079432) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8560226086891635212320) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 126452897726516) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 981894675969933364) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 6124985642184786214924) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708339384) (lf 909823887658270768) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 116558702747794) (lf 1117009265149542484) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867210) (lf 8781325800401094754324) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490077)) (node (node (lf 6375612447) (lf 8265042150715703230492) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 9150593983432754987092) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709701) (lf 8781397859094644441110) (lf 15906709701) (lf 15906709701)) (lf 3375445))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 1008900880973873196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 8781388844198808289288) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944113) (lf 7674737337554715590692) (lf 7449944113) (lf 7449944113))) (node (node (lf 1433759) (lf 126453166161974) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 1008926169741606964) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 675616915825278988) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 114361558040656) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972959253) (lf 123152416636939) (lf 5972959253) (lf 5972959253)) (node (lf 106115557171377) (lf 8486511185782886891584) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826911) (lf 7010501419716539875348) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 1318945) (lf 1035913683316555804) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 693631316280950796) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 891795195497594902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 136347495333928) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 6124985639985762959368) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076843046387410583718) (lf 6493992592248802672672) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 352267) (lf 119856096297000) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 891813890416492552) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 109958276907062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104774) (lf 828755799320117260) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227913) (lf 8560226107782356140102) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1116978477548240924) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 9150566955237920948296) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 792714904183635988) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473729))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1117002666804314152) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 6272568599774962565128) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 936849888300892192) (lf 16712016073) (lf 16712016073))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 123151745204276) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 8781541966586139164680) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 882798991359115306) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1008918475777507404) (lf 14161240211) (lf 14161240211)) (node (lf 104465551409306) (lf 1117012562409111606) (lf 104465551409306) (lf 104465551409306)) (node (lf 1794139) (lf 936825694213242892) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 121506840682637) (lf 981870486713974812) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747322053) (lf 8486511192379956658252) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 999880487445659668) (lf 7181492323) (lf 7181492323)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 126450951569448) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 7231844327605877866504) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449960495) (lf 828753601907441700) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590002182) (lf 9329000500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1117002666804314164) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 1071953475720118320) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 8486421113790339317824) (lf 175926223028272) (lf 175926223028272)) (node (lf 999919527894007962) (lf 8781343814799604269076) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941)) (node (node (lf 4228112407) (lf 918820093004709916) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 8486511200076538052698) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129757943185604) (lf 7305703369191469744150) (lf 129757943185604) (lf 129757943185604)) (lf 3490133))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 7379562415175108132908) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 7231871349203642138632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522337840) (lf 1071946878650351652) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1187857) (lf 136347495350283) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 1035951066443415604) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623764) (lf 6272586616372495335436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248821441) (lf 127555697705048) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323008520) (lf 1117015862219309152) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 141300197695665) (lf 9150620994035402981440) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 8560027921910960783380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375413)) (node (node (lf 53330676293661) (lf 94561624227880) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 1044931878425788464) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726957799) (lf 936831191771381782) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 119852807667752) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 7010429355525432049672) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 828753601639006240) (lf 8121032807) (lf 8121032807))) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1071957875511640072) (lf 16040714443) (lf 16040714443)) (node (lf 135255098540210) (lf 8781532975879558823974) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 981894679258415176) (lf 14027202705) (lf 14027202705)) (node (lf 2031801) (lf 1008918473160097846) (lf 2031801) (lf 2031801)) (node (lf 135254830006422) (lf 792710506137124876) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244301) (lf 999913472794493008) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635348) (lf 774704904928591900) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 1035937872572366920) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 101165002588180) (lf 141302345490641) (lf 141302345490641)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 112157300195368) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 7231799291609604079624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 7305793446681575456800) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 109960491499572) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 918839882200645684) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 8781587002582412951560) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 101166881636400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3557007381) (lf 112157300195339) (lf 3557007381) (lf 3557007381)) (node (lf 12953559213) (lf 126450951569462) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 6124994653782087483412) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 1116978477548355612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111478853765) (lf 9150621000632472748108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859779) (lf 828750302432985110) (lf 1859779) (lf 1859779)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 85771235426332) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 954857684640104492) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 8560009900915381501960) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960527) (lf 8781397866791225835556) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 109955995058183) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1035940071326974004) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 7674512144379207122956) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 936856486981271620) (lf 1810621) (lf 1810621))) (node (node (lf 86871553228934) (lf 119856096428122) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926222913568) (lf 8265096213702441074752) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853149) (lf 7674566191972782178324) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 12819112095) (lf 8486457122796149047324) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 9150621008329054142554) (lf 15503777987) (lf 15503777987)) (node (lf 129757942939812) (lf 936849887629803542) (lf 129757942939812) (lf 129757942939812)) (lf 3440987))) (node (node (node (lf 2751602697) (lf 1116978478823964700) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 864785693569187884) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 747672310840082440) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 7305703377987562766374) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 918839882200645643) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 1117019159478976564) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330671253) (lf 6051252709085342334988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 891817185730150462) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1117019159478976523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602264933595545776) (lf 8265060189303468556360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321423) (lf 7010510426915794632724) (lf 15101321423) (lf 15101321423)) (lf 3506485)) (node (node (lf 123705863954589) (lf 981879282806915112) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745221) (lf 130849736343640) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805324288167) (lf 1071939182068957206) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 954868679756480552) (lf 11476983971) (lf 11476983971)) (node (lf 1044945627757707400) (lf 7674512142180183867400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500754985) (lf 828759099197227040) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217805837) (lf 136348770959400) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1008900881645305900) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 8781505937789120135176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 8781587019075087368230) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1035937872303685643) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 981901273039798326) (lf 12819259563) (lf 12819259563)) (node (lf 6510288981) (lf 101164465717260) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 8781695128555888640080) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 900805692213329948) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412128261) (lf 8265096220299510841420) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 7674728321559367811092) (lf 141302345375905) (lf 141302345375905)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 116555346772008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 675614716802023432) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 7674737335355692335136) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 119852807651339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 105560230330420) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 5534689831825006821388) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 882802289893998640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 1035944469373550603) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 122610379350171) (lf 7010438369321756573716) (lf 122610379350171) (lf 122610379350171)) (lf 3375389)) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 981901274113589332) (lf 13758931077) (lf 13758931077)) (node (lf 15906709731) (lf 738672808166719510) (lf 15906709731) (lf 15906709731)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 1116987273641361452) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301381) (lf 828752500516749320) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040706222) (lf 792723700276658212) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 116553870131207) (lf 1695883) (lf 1695883)) (node (lf 3288703017) (lf 1008922871206674484) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 8781316788803793485836) (lf 1728707) (lf 1728707)) (node (lf 7986733119) (lf 108863999901766) (lf 7986733119) (lf 7986733119))) (node (node (lf 2214780937) (lf 1117012563684425818) (lf 2214780937) (lf 2214780937)) (node (lf 141300197744825) (lf 8265123235300205346880) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 8781370836397368541204) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1117015860944126048) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 855766398478565398) (lf 57731273252903) (lf 57731273252903)) (lf 3211615))) (node (node (node (lf 900799099506311300) (lf 3489988619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8043681230626878980140) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7305676339897124077576) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 981890281211904064) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 981890277923356726) (lf 1466515) (lf 1466515)) (node (lf 990909030104334484) (lf 7453205258689818394636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 891820484265033796) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 85765396955164) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602263833815416992) (lf 8043735289215570313288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1008928926708908190) (lf 7674593213570546450452) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567)) (node (node (lf 864779649745649808) (lf 3624304680) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852041) (lf 6051162634893771505672) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 720660608680460314) (lf 127008828350631) (lf 127008828350631)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 123151745187880) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99135754527527676485861384) (lf 5682263782215928414216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266394310) (lf 999900282681540634) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 109960491499560) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8560081958509419560968) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 101166210547750) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 1035933476740448320) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 981894675969933366) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 738667310608580620) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 999906875724726340) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 981870486713860124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8265123239698251857992) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 6494019607249497178132) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 954873077803057192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 5903633718300100444168) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016103) (lf 8560081971703559094304) (lf 16712016103) (lf 16712016103))) (node (node (lf 86321394720901) (lf 1035922479140667403) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 112155286749236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 7674737322161552801800) (lf 5436448841) (lf 5436448841)) (node (lf 974903) (lf 792726998811541546) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 981896878013235276) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563482) (lf 1008926169741606966) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510288969) (lf 909804096448970764) (lf 6510288969) (lf 6510288969)) (lf 3227927)) (node (node (lf 88521223348365) (lf 1116978477548339228) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495683) (lf 8486484170782192386124) (lf 13490495683) (lf 13490495683)) (node (lf 1153045214564843680) (lf 936830092259754004) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424585))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504774) (lf 1117012562409111592) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495239061920104516) (lf 6125039683181291503624) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 999887084515426336) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 126450682724363) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 1008916274136809524) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 6272559594774731063308) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200363192) (lf 936845485422542896) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 116558232961156) (lf 1008926169741606919) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565935485086) (lf 7822338327135587500096) (lf 105565935485086) (lf 105565935485086)) (node (lf 999920078253867162) (lf 6051225691885624573972) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845)) (node (node (lf 2080595991) (lf 900805694495195164) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 1035944469642133588) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906709669) (lf 6494019608349008805910) (lf 15906709669) (lf 15906709669)) (lf 3391829))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1035922479140749356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 6272640657369000624136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 891802892078989348) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695903) (lf 7113981963) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1035947767908483124) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 5903651734897633214476) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014103650366) (lf 999913478834339920) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972860937) (lf 1117015860944044039) (lf 5972860937) (lf 5972860937)) (node (lf 106115557171361) (lf 1008911876761583680) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338139) (lf 7674584206371291693076) (lf 6510338139) (lf 6510338139)) (lf 3391789)) (node (node (lf 2214830097) (lf 9150620974244193681436) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 720660610626617370) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777123) (lf 8191246163922941165590) (lf 131407277777123) (lf 131407277777123)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 109955995058216) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 6272559592575707807752) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 828752502127362080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 614411) (lf 123154362794024) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 954857686116761644) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 936849886690279432) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7305793449980110340134) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 1117002666804314166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122059885166742) (lf 7453250294686092181516) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326217) (lf 999907975236354118) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 774704901304713244) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8486511190180933402696) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 8560081965106489327636) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506497))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 10773096719422698307588) (lf 954875276826345512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410282221763) (lf 6493929528659879837704) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 101165807894560) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552868493) (lf 9060139060) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 7113982004) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 909801897425715208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 909820589123387434) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581245) (lf 1035951066443415606) (lf 1581245) (lf 1581245)) (node (lf 52232909840411) (lf 999876089399148556) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 103914386137229) (lf 1008892084880850972) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758963909) (lf 1008918473831350348) (lf 13758963909) (lf 13758963909)) (node (lf 7181459523) (lf 1044916484390453268) (lf 7181459523) (lf 7181459523)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1117019159478976552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920055308) (lf 7305631303900850290696) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 909415) (lf 7305658340891777351716) (lf 909415) (lf 909415))) (node (node (lf 1187979) (lf 136348502523956) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 954875276826345524) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 7231790286609372577804) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 8781695110963702595632) (lf 2105533) (lf 2105533))) (node (node (lf 3691241495) (lf 1035947767908483083) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028256) (lf 918839884214009920) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 6051252713483388846100) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129757943185572) (lf 7674638250666331865110) (lf 129757943185572) (lf 129757943185572)) (lf 3539285))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 7822284272944942678060) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 7305658325498614562824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522141232) (lf 8781695104366632828964) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1140957193) (lf 136348770959414) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 123152416636980) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308434414017740820) (lf 7453178237092054122508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303889002688) (lf 130854232637528) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1269787) (lf 126450951569419) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 1116998268758081600) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321435) (lf 8781388850795878055956) (lf 15101321435) (lf 15101321435)) (lf 3391797)) (node (node (lf 6510092321) (lf 864785690750451752) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852101) (lf 1071953476190060592) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777095) (lf 8781587010278994346006) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 123151745204264) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 7231790284410349322248) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274569) (lf 747685504979615776) (lf 7047274569) (lf 7047274569))) (node (node (lf 1663115) (lf 9329000488) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 981879283881033772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 7305766411889671651336) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 7674737338654227218470) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 1008916276754251848) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 1035940071326974006) (lf 16644571321) (lf 16644571321)) (node (lf 1108007568218308758) (lf 882806691430170636) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 1044949469739286608) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 9150359765465805717532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 9150620998433449492552) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1071957876316946452) (lf 123710025113761) (lf 123710025113761)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300426) (lf 7305586267904576503816) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630363545429098570) (lf 7674728328156437577760) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 112159514787892) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 954868679756480564) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1044909887320686600) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583256) (lf 999900284157935664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5704491029) (lf 112159515033676) (lf 5704491029) (lf 5704491029)) (node (lf 12953559197) (lf 1117019159478976566) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224209946) (lf 6272568606372032331796) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 8043645193033766928412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490495621) (lf 1117004865827848268) (lf 13490495621) (lf 13490495621)) (node (lf 1859747) (lf 720658409657204758) (lf 1859747) (lf 1859747)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 981879282806980652) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 6125057697579801018376) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902862) (lf 828755800930730020) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 109960223064118) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 112157300195380) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 666609716570521612) (lf 14295916739) (lf 14295916739)) (node (lf 140753327849660) (lf 107764488273988) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 2214780949) (lf 1117012562409111559) (lf 2214780949) (lf 2214780949)) (node (lf 106115691421857) (lf 8486457142587358347328) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 720657310145576980) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 14966595743) (lf 954848890023739420) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 1117012562409242714) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 101165136805910) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 4899282953) (lf 94567060045864) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8560036922513145774088) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 792724799788285990) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 954868683447631936) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 136347495776308) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 6125039685380314759180) (lf 120960574963908) (lf 120960574963908)) (node (lf 3252619) (lf 936853182003937342) (lf 3252619) (lf 3252619))) (node (node (lf 10671595675) (lf 1117019160754192486) (lf 10671595675) (lf 10671595675)) (node (lf 9445602264933595545760) (lf 8486421118188385828936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321375) (lf 7231871355800711905300) (lf 15101321375) (lf 15101321375)) (lf 3522869)) (node (node (lf 106113677893777) (lf 1008900880973791272) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608413863) (lf 8781695096670051434518) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 981890277923356712) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747592) (lf 666607517547266056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121032777) (lf 7231916398394055458848) (lf 8121032777) (lf 8121032777))) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 999890383050309670) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 109960223342664) (lf 10403094675) (lf 10403094675)) (node (lf 12819259547) (lf 1008922871206674486) (lf 12819259547) (lf 12819259547)) (node (lf 66526426865737) (lf 999900281742016524) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 1044957166320730200) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 981870486713958428) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926090784102505085681668) (lf 8486457149184428113996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 882786896731209748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1117009263874179112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 8781325793804024987656) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 891800693055733792) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 119856096297012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 1116998268757737524) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 5682263784414951669772) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200477928) (lf 7674737344151785357360) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 117108525670547) (lf 116555346771979) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309039) (lf 8043681241621995257920) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 7305586274501646270484) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 2214846491) (lf 7527172387765978988572) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 9150566961834990714964) (lf 14295801989) (lf 14295801989)) (node (lf 15638225093) (lf 6494001593950499291158) (lf 15638225093) (lf 15638225093)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929636) (lf 900814488306368556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323589) (lf 7305649318299359805448) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 8560081973902582349860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 119855827861558) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 1035944469373550644) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 6051207673089068548108) (lf 1728659) (lf 1728659)) (node (lf 7449862207) (lf 1044943977549987910) (lf 7449862207) (lf 7449862207))) (node (node (lf 5972959255) (lf 1035951068658057312) (lf 5972959255) (lf 5972959255)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832803997) (lf 6125057704176870785044) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 7305793441184017317910) (lf 61029808136231) (lf 61029808136231)) (lf 3244383))) (node (node (node (lf 900799099506311300) (lf 9328558120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 8265042159511796252716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 765686709349597192) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1008911878707740736) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 1008911876090232886) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120960574849172) (lf 720652912099065868) (lf 120960574849172) (lf 120960574849172)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251))) (node (node (lf 14698127515) (lf 85765531172892) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 8265096218100487585864) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 747678907909849108) (lf 1843297) (lf 1843297)) (lf 3473719)) (node (node (lf 1008894837821505680) (lf 109955995041832) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874249) (lf 6272523563778688778248) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 8191075029336124031002) (lf 135805726941383) (lf 135805726941383)) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 126450682724392) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 5903624711100845686792) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394278) (lf 8781559990880253329434) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 112159514787880) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8781442887394336833544) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 999900283486847014) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 105560230330379) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 1008916274136809526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14966907031) (lf 828753600296828940) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 936857580050448454) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8486484168583169130568) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 765693306419363860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1008916274136809512) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 6051207670890045292552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257865) (lf 882806692772347936) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 94565113888779) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 116553870131252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 891787498916200456) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 101166478983210) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 14161207443) (lf 14161207443)) (node (lf 104466222497946) (lf 1035947767908483126) (lf 104466222497946) (lf 104466222497946)) (node (lf 8120967257) (lf 8191264172823892541452) (lf 8120967257) (lf 8120967257)) (lf 3277079)) (node (node (lf 103914654638229) (lf 900805692213346332) (lf 103914654638229) (lf 103914654638229)) (node (lf 13758931139) (lf 981896876067078220) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214430625952) (lf 8191291198819703324692) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 6493974564656153624584) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960551) (lf 1044923081460219936) (lf 7449960551) (lf 7449960551))) (node (node (lf 385055) (lf 9060565044) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1035937872303685684) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 6493920523659648335884) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3113076) (lf 8781587024572645507120) (lf 3113076) (lf 3113076))) (node (node (lf 954848892909928580) (lf 1008926172358901850) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 8043699256020504772672) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 6125012668180596998164) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277089)) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 9150621005030519259220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15637979301) (lf 765694405930991638) (lf 15637979301) (lf 15637979301)) (lf 3424597))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 581639) (lf 581639)) (node (lf 10994736873683535806474) (lf 94565113970732) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8117504253868195217548) (lf 6494001586253917896712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 936838888352776228) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695919) (lf 136347495350279) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 119853881704500) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 6051225687487578062860) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1044949475108126800) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959241) (lf 1117015861950873696) (lf 5972959241) (lf 5972959241)) (node (lf 106115557105825) (lf 9150593972437638709312) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510338127) (lf 738671708655091732) (lf 6510338127) (lf 6510338127)) (lf 3457325)) (node (node (lf 4362346525) (lf 1116978477548781596) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 1071941381562155034) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643271) (lf 8560181045397803286550) (lf 128108608643271) (lf 128108608643271)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 112155286749224) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147913) (lf 6493920521460625080328) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870067985174806694) (lf 738678305724858400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 123154631229480) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 101164197281800) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7674728331454972461094) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 954873081225707592) (lf 11879587985) (lf 11879587985)) (node (lf 1573049) (lf 954875276826345526) (lf 1573049) (lf 1573049)) (node (lf 135254830104726) (lf 765688908372852748) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178765) (lf 1044943972181147718) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1008916274808094792) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 891813891221798932) (lf 123710025212113) (lf 123710025212113)) (lf 3522881))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 981896874993221672) (lf 11611185315) (lf 11611185315)) (node (lf 120410416439491) (lf 828744803935240200) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 1044936279357980704) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 105557411659787) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 136347495350324) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 936823495189987336) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 882806693846089776) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1035940071326973963) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 123152416636982) (lf 1548461) (lf 1548461)) (node (lf 50033349713947) (lf 5903633724897170210836) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 6936696433977169445004) (lf 1035913683047727132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 112713432342661) (lf 9150593979034708475980) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459491) (lf 1071938082557329428) (lf 7181459491) (lf 7181459491)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 7674566185375712411656) (lf 114912724082885) (lf 114912724082885)) (node (lf 909359) (lf 747687704002871332) (lf 909359) (lf 909359))) (node (node (lf 1187975) (lf 136347495333899) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 981896874993221684) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 7305577262904345001996) (lf 5704933395) (lf 5704933395)) (node (lf 1941725) (lf 891820490707484740) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 119855827992666) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047604256) (lf 9150503900445091135552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 6125039689778361270292) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 10805829787) (lf 8043735265026314502172) (lf 10805829787) (lf 10805829787)) (node (lf 13893181639) (lf 9150593986731289870426) (lf 13893181639) (lf 13893181639)) (node (lf 127558517031076) (lf 792716003695263766) (lf 127558517031076) (lf 127558517031076)) (lf 3359067))) (node (node (node (lf 1630343) (lf 1035913685531148316) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 8043645201829859950636) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 7453232278088559411208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385142991847472) (lf 828755801064947750) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486509076) (lf 693631314334793740) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3187075) (lf 1071984267011932264) (lf 3187075) (lf 3187075))) (node (node (lf 10404098780955983101962) (lf 126453166194790) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197630113) (lf 7822338331533634011208) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025195727) (lf 6494001592850987663380) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 87046201075363972919820304) (lf 918828887084204072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 114357061746768) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 999881586957287446) (lf 131407277777063) (lf 131407277777063)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 126450682740776) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249747652) (lf 7305577260705321746440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274537) (lf 8560036935707285307424) (lf 7047274537) (lf 7047274537))) (node (node (lf 1155085) (lf 136348502523944) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 7674701293364533772296) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 891803991590617126) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1008916277022687304) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 112157300195382) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 909828289194442764) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 1071971067906162768) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 85765531271196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412128323) (lf 1117002666804592712) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345490593) (lf 855765298966937620) (lf 141302345490593) (lf 141302345490593)) (lf 3342661))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 7453160220494521352200) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630363545429098538) (lf 882793493800976416) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 116557292929076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 981890277923356724) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 1071931485487562760) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988130267224) (lf 1044936280431722544) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704687637) (lf 1117004865827602443) (lf 5704687637) (lf 5704687637)) (node (lf 12684992669) (lf 136347495776310) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 6493929535256949604372) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293467)) (node (node (lf 8117414155484147122316) (lf 8486367050803601473564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295867589) (lf 8265123246295321624660) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 6272631657866327261206) (lf 15504007363) (lf 15504007363)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 85770967089180) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1008900880973856812) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 6272631650169745866760) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902830) (lf 765702102512386084) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 109955995058187) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 1117004865827602484) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 8191020978444014092300) (lf 14295916691) (lf 14295916691)) (node (lf 7986864223) (lf 1044942878038360132) (lf 7986864223) (lf 7986864223))) (node (node (lf 1543675913) (lf 1117012563415990362) (lf 1543675913) (lf 1543675913)) (node (lf 106115691389105) (lf 954868681233039424) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 8191075026037589147668) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 1035951066711900256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 1044936278686892054) (lf 61029942616135) (lf 61029942616135)) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 94560953106443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8781397851398063046664) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8560081975002093977638) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 981890277923356679) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 900825483422728246) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963860) (lf 6493974566855176880140) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260675) (lf 8781587032269226901566) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 136347495776267) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595480224) (lf 918844282260521032) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967070927) (lf 7305658332095684329492) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 123705863938193) (lf 94565113888808) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 5682227753418909384712) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 6051252716781923729434) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1008911876090232872) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 8191020976244990836744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121032745) (lf 7305703374689027883040) (lf 8121032745) (lf 8121032745))) (node (node (lf 81000833945388945089052676) (lf 900814492534374444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 9150620983040286703660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 7674728314962298044424) (lf 5436465229) (lf 5436465229)) (node (lf 8121147495) (lf 1071947978161979430) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 109958276907019) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 1035944469373550646) (lf 12819194011) (lf 12819194011)) (node (lf 5973385289) (lf 7453340366678639755276) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 1071978764487606360) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 1008892084880834588) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953832472922519257092) (lf 954875278302806092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714698912) (lf 891794095985967124) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 95668720124038) (lf 1008926169741606952) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921869) (lf 5903651732698609958920) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 8560181050895361425440) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980775231620) (lf 123154362794036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 918844280247222324) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 5903624713299868942348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315186360) (lf 891809489148756016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893667069982) (lf 8486403099391829803072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 7453160227091591118868) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 2214846487) (lf 7822320292945868685340) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 8486511196778003169364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638225061) (lf 828753600967917590) (lf 15638225061) (lf 15638225061)) (lf 3260753))) (node (node (node (lf 1105927) (lf 900805696709787676) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 954857684640120876) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724033677) (lf 738665111585325064) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 101166076330020) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 123154362794038) (lf 1433735) (lf 1433735)) (node (lf 3288702993) (lf 116555346772020) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 6272568601973985820684) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652382) (lf 936859785516154954) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972877321) (lf 1035951066443415563) (lf 5972877321) (lf 5972877321)) (node (lf 141300197744817) (lf 981890278997311552) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832738461) (lf 6272631656766815633428) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 14966579351) (lf 1008892085552283676) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 747672312786239496) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 882787996242837526) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277151))) (node (node (node (lf 109960357789828) (lf 105562176487464) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351106279510458380) (lf 900814490588217388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 828759097586614280) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1008911876090232843) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 1116998268757737526) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005383) (lf 8191075021639542636556) (lf 14967005383) (lf 14967005383)) (node (lf 3482023) (lf 909834882774548548) (lf 3482023) (lf 3482023))) (node (node (lf 10671579283) (lf 864776894657396764) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 8486457146985404858440) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 8191102047635353419796) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 1008911880453079196) (lf 112155286732840) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745161) (lf 6493884492663606050824) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 828753601236353050) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 7113965608) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 6051198663690790535176) (lf 128106595147973) (lf 128106595147973)) (node (lf 8781695141208057757862) (lf 6125057710773940551712) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 221195) (lf 116557561364520) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 8043735273822407524396) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 882806691161735176) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1044936279760633894) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1116998269764829248) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1035937872303685686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716375) (lf 7453232280287582666764) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 8191291226307494019142) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1035913683047612444) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 981894677043822664) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 828759098391920660) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 29140078338083) (lf 1035937872303685672) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 6124994647185017716744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 909828290536620064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 1116987273641295883) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 119852807667764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 8560181037701221892104) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 999900283755282474) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 981896878281670732) (lf 12013756563) (lf 12013756563)) (node (lf 103366039781530) (lf 119853881704502) (lf 103366039781530) (lf 103366039781530)) (node (lf 8120901705) (lf 8781559983183671934988) (lf 8120901705) (lf 8120901705)) (lf 3408153)) (node (node (lf 121506840682645) (lf 954848888547098652) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295802051) (lf 9150566957436944203852) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 8560226080294565445652) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 123152416636968) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 828750301493461000) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 909419) (lf 6494001601647080685604) (lf 909419) (lf 909419))) (node (node (lf 647215) (lf 7113965579) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 109958276907060) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 999895880608448560) (lf 2105581) (lf 2105581))) (node (node (lf 116558702747780) (lf 1008926169741606923) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356162593) (lf 8265060184905422045248) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 693635712381304852) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 6375596059) (lf 8486421093999130017820) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 1117009263874359380) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906414757) (lf 7231916392896497319958) (lf 15906414757) (lf 15906414757)) (lf 3473749))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 1116987273641377836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707800064226900869260) (lf 828753600028393480) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522337872) (lf 999889283538681892) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7600842271574581133446) (lf 136348502523958) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1117012562409111604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 6125012663782550487052) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018049) (lf 1071971072872398928) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056276323024916) (lf 1117015860944044043) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115288670369) (lf 1035933474525855808) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338079) (lf 8191093040436098662420) (lf 6510338079) (lf 6510338079)) (lf 3522861)) (node (node (lf 6509830173) (lf 94561490010152) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 101166881873968) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643239) (lf 909809594007109654) (lf 128108608643239) (lf 128108608643239)) (lf 3473761)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 116553870131240) (lf 6644129827) (lf 6644129827)) (node (lf 114912455598217) (lf 828743704423596040) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 6494001599448057430048) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 126450682626059) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 8265123224305089069100) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1044936277747367944) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 882796792335859750) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 981894678989979720) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 981896874993221686) (lf 16644571321) (lf 16644571321)) (node (lf 135254024700054) (lf 828759097855049740) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195149) (lf 936859779073704010) (lf 3195149) (lf 3195149))) (node (node (lf 10477894764999764770828) (lf 8486276978811053899804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 9150593976835685220424) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 936849887495585812) (lf 123710025212065) (lf 123710025212065)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 1008918473160097832) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 7010438362724686807048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 1071957877122252832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 109960223064116) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 900825483422728244) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 8560226073697495678984) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 891813893100847152) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122323) (lf 112159246598220) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548445) (lf 1117015860944044086) (lf 1548445) (lf 1548445)) (node (lf 1558297154224275530) (lf 6051207677487115059220) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195163)) (node (node (lf 8117288054694580748428) (lf 85769020948508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295834821) (lf 1035940071595622476) (lf 14295834821) (lf 14295834821)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 105562176487435) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 900814488306352172) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 720650713075810312) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960551) (lf 8560036937906308562980) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 136348770959412) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1008918473160097844) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 7453151215494289850380) (lf 1745107) (lf 1745107)) (node (lf 1941693) (lf 909834889216999492) (lf 1941693) (lf 1941693))) (node (node (lf 10671546515) (lf 119853881704459) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047604256) (lf 8043735284817523802176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853197) (lf 828750302298767380) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 10805829783) (lf 8265096193911231774748) (lf 10805829783) (lf 10805829783)) (node (lf 15503794375) (lf 1035947768177016922) (lf 15503794375) (lf 15503794375)) (node (lf 129757540286628) (lf 8781442895090918227990) (lf 129757540286628) (lf 129757540286628)) (lf 3391835))) (node (node (node (lf 1122313) (lf 85769020735499) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 8265006130714777223212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 7674593206973476683784) (lf 1695823) (lf 1695823)) (node (lf 202317119488048) (lf 828759099599880230) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 126450951569460) (lf 105564995960976) (lf 105564995960976)) (node (lf 117112149942421) (lf 8781343810401557757964) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7674737351848366751806) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7121298999747529801888) (lf 8043699260418551283784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025195679) (lf 828753600833699860) (lf 123710025195679) (lf 123710025195679)) (lf 3473717)) (node (node (lf 106113677910173) (lf 954857684640038952) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 1044949470611832912) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 1044917583902081046) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 136347495350312) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 7453151213295266594824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755017) (lf 8781397864592202580000) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217707533) (lf 136347495235595) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 855758701897170952) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 936839987864404006) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 1035937874518523976) (lf 1812127763) (lf 1812127763)) (node (lf 12819341483) (lf 1117004865827602486) (lf 12819341483) (lf 12819341483)) (node (lf 66526963769429) (lf 936849886958714892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 8781650092559614853200) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 864776894657495068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 8043735291414593568844) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 7453367392674450538516) (lf 123709890896033) (lf 123709890896033)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1035944469373550632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 7674521149379438624776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545428901930) (lf 8191237162221244547104) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 116557561364532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1008911876090232884) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 8781695088973470040072) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 1071957878195994672) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 828744804740546580) (lf 122610379350219) (lf 122610379350219)) (lf 3326235)) (node (node (lf 8117414157133615890572) (lf 864776897476165660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747289221) (lf 8486484175180238897236) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 6493992586751244533782) (lf 15504007331) (lf 15504007331)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 94565113954348) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 828759099465662500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 112155286749195) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 981901273039798324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 8559955859918876213260) (lf 1794259) (lf 1794259)) (node (lf 7986864191) (lf 1071964475802632260) (lf 7986864191) (lf 7986864191))) (node (node (lf 5972877333) (lf 1117012562409111563) (lf 5972877333) (lf 5972877333)) (node (lf 106115691389089) (lf 9150539929242110165056) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304989) (lf 8560009907512451268628) (lf 15101304989) (lf 15101304989)) (lf 3408169)) (node (node (lf 12819095707) (lf 981870487788011548) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 9150621011627589025888) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 1071957876451164182) (lf 61029942616103) (lf 61029942616103)) (lf 3539291))) (node (node (node (lf 79174032212100) (lf 94567328481320) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 7822320301741961707564) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 6494019600652427411464) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 8781442903887011250214) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 981890277923356683) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 954868679756480566) (lf 1466531) (lf 1466531)) (node (lf 117112082825364) (lf 828750301761896460) (lf 117112082825364) (lf 117112082825364)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 136348770959466) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933327044768) (lf 9150503904843137646664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14967070879) (lf 7453232284685629177876) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 123708011454621) (lf 1116987273641295912) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333810761) (lf 5903588682303826657288) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 6125039693076896153626) (lf 131407143526567) (lf 131407143526567)) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 1035933474257109032) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8559955857719852957704) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 7674638256163890004000) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 900814492802809900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 882780299661443080) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 8781695105466144456742) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1117002667811340360) (lf 14161191059) (lf 14161191059)) (node (lf 12013887643) (lf 116555346772022) (lf 12013887643) (lf 12013887643)) (node (lf 8120901717) (lf 882782498684698636) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 1071984262045827160) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186389) (lf 1035913683047710748) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868501719538221060) (lf 9150539935839179931724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214564941984) (lf 7674755343157132083220) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1035947767908483112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 6493947543058389352456) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 936836689329520672) (lf 1941677) (lf 1941677))) (node (node (lf 253969) (lf 123154631229492) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 954873077803057204) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 6051198665889813790732) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477880) (lf 8191246178216592326704) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85771907383428) (lf 1117009263874179083) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 900825485704495168) (lf 12953575599) (lf 12953575599)) (node (lf 120410684874907) (lf 675621313871790100) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)) (node (node (lf 4228128799) (lf 8043681221830785957916) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1008922871877861460) (lf 1630279) (lf 1630279)) (node (lf 15235326117) (lf 747680007421476886) (lf 15235326117) (lf 15235326117)) (lf 3342673))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 981879282806997036) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8560027915313891016712) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 1044936279626416164) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695879) (lf 123151745204235) (lf 1695879) (lf 1695879)) (node (lf 4362477609) (lf 1117009263874179124) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 6493929530858903093260) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 999910180299456586) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214764553) (lf 123154362876000) (lf 2214764553) (lf 2214764553)) (node (lf 141300197744801) (lf 9150566950839874437184) (lf 141300197744801) (lf 141300197744801)) (node (lf 8265136760400524181660) (lf 6493992585651732906004) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309867)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 891787500862357512) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 7674737329858134196246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163))) (node (node (node (lf 109960827576454) (lf 105562444922920) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351104630041640972) (lf 9150485875051465343020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1035933476472012864) (lf 9731940489) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 918844280247222326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 8781370831999322030092) (lf 14967005335) (lf 14967005335)) (node (lf 3514795) (lf 936856480538820676) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 900805692213231644) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 954873079279550536) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8560036929110215540756) (lf 53332690018337) (lf 53332690018337)) (lf 3277119)) (node (node (lf 8265006124671624773776) (lf 116553870114856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99135754527527676485877828) (lf 630578720528236552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p27842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea63c187a88e5b1c34417872c8e93207c3a4822aa0db0a9408182eea0d7073c0a8471d839e039a064c0c90e3a20243ee85689f3701347cd506985921972833c067009a01ea832c52d1031418e38e80c89fe701240338ff2a0c301347b9505f8222122407346f98df2027a7edc15100323f6a040c04f010141763cb8704902f205c3c7878d06a1416e08890588f4f20c43d3505981220af40734433812610ca38bc05f01921c5c417870500ea001440d5057821a07ea21bc093086d415603582bf01cd414e1f784aaa09b0714043904ca0a3034c07282eaa09f125c82747ff8ffe20dc42286dca09f0b3432c504d822e0c0c7a0504b806e027a824c0d305dd4116238805f07024112823c05f208b0f8c1e2471b8e360322821c4910cb1410616486588e371c6c38480748e431c84064503f819e40f607082ea8de7017c379503b874a173a81cc7170191206e7f382368d0720dc40d8682a06f015c09f477f90121dfa81ac0cf01c20bba7fac01301923fd4377475f8fbe1d7a3c9c81f0f2540ce08c90088f3f1e0c3cf503186aa0bba7c9c1a31f251be637c80c8a05f014c144902d842608c238cc719019140ae384871084c3022413050158d264052814c2c1053d409e033804b1fb5403e033900ea04b043417750238f7e1e0c38a47138ebe1f7c38950218d363fee2b1877c8523023408182911ff5407e4128786a03b406c56e81331341406e098813513a5406635890178d8a208c41b88348eb31dbc40987588d671a4c264851f0d651bfe37f87c8898b13142c350158d361ac23e7c8370f9d404e31185caa0230b7c1a44825904e209238fc71f01911f0e41b87c2a01f042403b500d89161962805c2cf0cb13f9606780d51fc9402603481db02a13ff63238a488e9f207c3a74709903e1c227a0c0611ff901e602580788e1f20c438748198d061b147a08818a0071c0c3704ffb80a602d2131c08900c6082c80182630e9a1d6e418875a8ea7018c801474b83760624064809d0df31c5c417870c8def1e7c06486f90e411bb63a587530dda1bdc382879d1ff51e6e38d80c88de7032438b871b0dda1bcc382879b1ff73fec03a5007903e1e6a802c7530fbe1e72801c20b046d40060268f6e80ef012c03b4fff812612140734723903e1c8a7fec0c90e361bcc391814c9ff7001c1e24ff98422014c118423d80d608f2399c8090e653fbe7f7874a8e5f20c43974797905e1e5a7fbc0c90e5e3fd641887189fe703fc03b4ff1823205427f7c82f0e093fb637b87529fd721147f4c8370ffd3f9e3a980c90dee1c7a7f2c05101693f8e03582cb042208f203ec06700f9204633486fd8dfa20427f0c69b0dbe3cb679686ae9fbf007401882309ea3013c7a84fdd8d42210636f870390821c0c419c8330d893f6e08380769fb30ebc2794f2f8d363cba7d5c4930b351df629084a90c363eaa1d4c3a90ab213ca380c7010ef93f5e10d821d0d213ed6199855d1f693f5631386ba8d6713a43e486b30dff1bfc4154fd3895216123b5c8370ed51db636285890eda20d27e8c78b06953f3e10b80329f9b1a8c370477590861dd27e5c5851f931f0c3b6c8370fc51bee3b6834b0df61e1a7e3c2fd1f031b147c0876c9f8b1a4c359481d903a1a0a3e2c8270f893f0e08783788e571bfc39547cd90861f327e0c1f70b493efe37d877906113ef6191832505ee09ba7ddc8270ed93ee62ae80a903ea06ca7dbc221059209ba7dac1f3015206ca7d9c3330da53ec6162826e9f5f156431e83b508c53eb636e86671082210c4054fab8d5e3ea62c284c5904a209c3f244bb8976034c2624fa78b923e9636684f29f471a8c19c83069f43006401783bc9f3f085410983269f3b0c8c193809104260b1c137412b8a0a13f40954f9b80ce042403b4f998d921b442a981fd03f607441b84f97823a04fa7aec38b1eb93e56049848d071610da7c9c119027d3e167c28cad07c232927c8c6e50d853e167c28caf07ca328a7c7c32d064d3e3606780d30af13e2e35486c09f130cc43694f8781a6038c0fd4f8587ee0f7c653472580da1aac1ea407980ce041c03c45ef90121c922f2c3d50bca17bc3484f8381b2037c0194f81904e20e210bc215042e1a42285c6ab0a1601b424683d49eff1aa435d4f7d892e039a7bdc6850d1614327bcc5630b113dde0838f75839e07ea7b9c1071ee3019c03b42038aaa11b20fec203019e07f27b7c067082601ea7b6c6410da53dae2c98f698912130a7b3c2ef01c207fa7b2c067021201ea7b1c067082201ea7b0c10d06ce0bba7afc2c30cb53d76049848d085d144628886870a153d6e2cc85970da53d662c8858d0da53d5e24484c3019e15e22c7c1d303f207ec374858f0da53d56286850b0d5610127a7c093070a3d3a202c48700da10141c183d49ea7019c243840b07a93d46033810b081e01e27a7c44d090a10ba7a6c6c5069220d441b87849e971a7c29286b29e93157419a86d29e8f15743694f45884614bc7a1c6c50f9a3d0642188329e7f108c31b4f3d84f63cee3628765102620ea79cc6411e6f15543694f35884614d2799c4b10972039a798c6930d361824306860f0c863cbe35886df1e5b2084795c84310813ca609481829e4f1a4c34f86b289ab134c26a80329e4b0b6c337424584320b141224f2385b609ea357c6930d5d3c8625184a91759) (ReplayFast.packedGroup 6 0x12841cb84449fa71f3c3f185150ac63f4a8b3c087011602148b0894b228e15642a9892d12ba128489687d322cb1ec422351638ac6161a8b0c54d09a213d28afcfe92279457626884f8a2b70214044910ea2b3022c044913ca2af021c04290f7032945560bd81b4a2a70ed427c51518116022431e892d12d643fc89bd1370c6d453e1d784f7899e13da8a6c3af09f5452e374859aa2930ce41845147899e13d28a2c3b50b9d450e349914181160224419913f8fde44f64b586378c8e18da89dc1f706e544c62a89130a2731d0441d51378fde1eaa89ad12b09ae252a899c7e30b0944c60bd85429f4f0ebc7d3512f8b6600ca896c5630a6544ae043808b21e61324894c7d1224f1f142745125904a13a433c8fc4a24707ac2c55121827a13e2868c5b321a1447e28b84e909ce04b41c981b708da078424d858aa23b05ec88dc4d70a85446613e82d9111d445e04580890c6d445619686d2a2270cb4451501fa03e0d2a888c1f503e2039a887c2db04f9443609b8194a2171ff441c5107810e022c2a58553220d4426043808b0ab61544883c94b21e624e2882c8c30eca09fc114888ea20720f487f5101842609ba87fc08b010a43ea87ed0171f8943ee2528446a1f3021c04281e9032543d687a87d0a1ef04dc46150f5904a3f12879c4c90a6943c63d8873ea1df018c3ce90071fda1e6c0058236a1db023408080e6a1d7006411850e98aba3ed419980e7011a06ca873c6cf0da2118a872c54f0a8d438e02a80b6840710cc21b8385040541761e2905d00e90dde1578347067b1c7c1bb833ca1c3155c0db4eb987ba0f9c75c4d219a4e176c69050df809202da86ec57509ae150286dc64108d514ee29d8f28a1b3034c2d1c0d10cb116762d186c90b39435e16082eaa1ab04247b1c04f1ec5434e0ea8150a1a316c401950cf89ae152c2b58540a19b03c40208441013d432e0e7835b040117ee36d866a8beb17d42fd8690852b0a5436950c98ab61b4a7f7cfef046d431e1608355217943161b683650da5430e24383d4a183050c2ad81b2a17f133c27950bd82220bba85dc40707a942e623a878ea16f164c10050b5902642ce016813ea1630d8436950af83ba0542856d009215700647b8471d80d21c72854c35b05824092853c1d103f1429629481708e8f1564369422b8e0e1d1c11550a38682039a850c2c103be417a7bec1df1ef9427e26783a8a13b160c255509b86fa0f0a7bec2cf1ef94266220809ca12f05846914f6f82163dba84ac41100f90a6e17d876b0f0a0d2214cc29b05321b4a849c5bd0d2142462f5865aa11f0e0c1de4007800e0f0a846c23721171d543cf83c6a1133e7c1185087830a0512842c2cf0cb51c8e0e181170e45379e01182309a7b34f40aa8de69b431c2403a4d3d9a7a05746d0508387060f52840c04d1ee141fe7ad820085431e34362429d85421b3c14e50538f6e12aa826c4070bc9412e082845d01710e26362878d06950e1e1c483870d21411e0e3878ea0730b3c1a1500585f60c1c3ba87689f331c0c36e4f8580963dc27b3c83b10871fa42c2483f8c5201f241ec7b3107517be264839709cd05363a885ef02991c8e391814c8eff40141e2475d8eba1dfc19e46f9810a1be240dc06310351d2e076874a8bcb01b42f246ed80ca1bb2285c50b0a1920de07b9052906b0adc82648318c1e3e12417c55b1f31209e0868f66903f11cc823481d810a412a131c2b304c5204e02b823080eb017c03a416d810e05b211ac0630469027e042809e84cb0224132416f810e05ba0b8c08702e10f1e03283c6878b01941e2409b810a026a213c08b084d0f0e03283c2879701941e543c980ca0f2211dc063047508de03182368473018c11c414d80c20532212c08b08490276042809c814302140504809894a110a17fc69705fd0bf634b82fc86031a5c18044ed8d2a13b2275c69509d513a634a84e885f71a5c17d42678112099a358c6930d611ad634986b489cf1a54273407780d201da401c82710391fce41387f28f47209c3d14779904e1de2394c8270e511fee41b88348f5b20dc3d64763906e1d8a39dc8370e751bc640f86f08fd7207c3fd478f905e40e23c6c78f0f191dce3c787728ecf1e3c3b347438f1e1d0a3f4c7eb0fd11f563f587d48f931fac3e447b38fd61eca3a0c7eb0e811ff640988028feb204c3fa47b190261ec23d2c8130f491fbe42187fc8f7f210c3f747838f061efa3cac7830f291f7640487dc8e8b20243a246ef90621bba3c8c8310f211d1e41887468d8b20fc362483b907a1b1241ac8350d8920e641d86c48deb20e436240138dea004a378c6f100251bbe3778012a0fb1aa435f4fb781223eda7d8c0911f6141ee02b8f969ed7043c7b5442f812610ba05ec08d017902e604680b88863024c2184435812610d2120c06b048108fe035823e848701ac121426f812209ba1eac06d07a90546034815080ff019c03f40b7811a02da05ac08d016902ee04680ba80f7019c03d4f29811e3ca20c1c08f03053d960268f64a003042c800424580d6091283cc1cf1fe301a47f8476590261d92835c63d0da506be034906a835b06bc36881aca0ef190414f4fdb80d2073c7ed50758dd23ce61988f38a0e7034432d5071804200bc1ea4de782c6379a837c5790fbf135c2a34781821e12fa1bbc7df0f010dbe1bb86cb06dd)) (q (ReplayFast.packedGroup 6 0x20228e7c6450b5218ca8e6c3350c8202cc15151cb87460ecc01951c986720d2a8e3c2331d0d47164b986151131470e3738f7ea38316bc1e78608a37f1b9c35e4fef9fde01d28dec6250b9146ee35285a91031342613c8d08a373128c33351b78126023c2a88544a36b00a411e51b39bfe161a8d8c6e720f9192631a86ef0c921c628d7cf2b0dbd46b609684eaa35702340138017011e46a60a181b4a34f15742344e038ac6380a8d2c2fd0ee620b47e25125825a44928d1c08d012218fc15151a185ea04c417e519f85ea0bf28c9c333011a023c8c9519d8aa6451a8cdcd4b031232fa755ceab0d89466634f91978d26405c8cac61d0d61464e2ab81f703654496349851710761bd43e49124a323108c319518f826a0bf43e5918b8a32413626484e8916f133c35484f70a1e413435d48658126023c2a6918a90b321640998131116d216642c813510c9463627482fd0f971dcc3e550c1811a009c00b808f218206b28c5c4d10a8d178e2f18690a31320e437e86669023204441c51878546461606b80cb05dd460e8858634a30320e437e866a9f7f3efc423517f898611a28bec5630a611f7e049808f0fbd45ee01380d502a145e6168866aa2ef035c06582eaa2eb1bf441c5127a24e1bd28b9d16b09cd45be3688378a2d3062c67d516780aa02e27eec64f1fb9087e10f82210d21457e04482ab0e3d456608884c0a1770e0c85d51578bb60f228a8c431086e153c88d5143811611ec3c74e37a28615f42c18e36a2873c0c2c08e34a2831a8436f513f821a0744073513d86ce0ba289ac10d03a6039a895c2bd05d544662648530a14301a48504df1887a10ec66546bf8d7e0c4a6e2c693202e3c9a6c2c2db1e9935063348d3d8dfa20a235fc6a903a21afa699cd3d1a6605540b18df10c5e3712699cd8502ba34cc3178d409b0b36143178daca227334c0ae8cb88d7f080437286bea20f1b9487bc6a90d7f0c3435f50a180da1442185c10f02023342182c3050cf60c2a389c2750e253f4e02b81428e27026c38982609c0b070c08b816c9bff1fa441d4d2981220b1c0734c3b85820d0a61acc3b0c5e30d23c0c48d0f01348e31a8be5866e097c19042f18faa212c3e987fd0c8e18cc33b86dc85d30bc406882e8834f0dcc0d386d292e3157405981b6911f223c1bc495d892e3d7a4a5cf2b0db924e632588a389523eb2447d0a10b4921ae37386d2828f154c2794141828e00640a042858c8e1b7a13fd159100a201c3a18087010a09fc4358195025a1f543fe828512ba441c451888e850b1d04043808504fe21ac0ca812d0faa022c142912d127245844a5428584fe455c435427f850a25748a189710dca09fa142c2851296021c0458089225a348c3e9427f84fe2f863148f7e92d713cc480c68b0b91228e8a6827e850b450c4b88551065e228c36986e512ba24041428087010a05ec5f09140925b0b1c1a148a3810a022431f91591146201c3b39118923313442794901811602244b586370ffa4584447c939088b1a5441c4285810e022c044819d12d618dc32388050ffa1ecc87f892d050a10a43298be510710a166ff8e050592195213fc08b011209fc8af87e284ff450c4b8827f0dca25742228939050a04b448c85152256252c25491350dce240436480850b1616140f4856110d6150c2a0819d0d5234a428484850f030e2c1ea444584fe1b243c090be84ff0a140968919010e022c042827f12ba223c22289390ab61534435894b225a1f5c755c7430329223e44788a311870cb4760488f8f023f4c755427f84fe223c451427f9232230c13f8ec18c7e1b4a447c08b010a022444782d904fa44fc3b048c38aa6111449c427f850a04b40428089111e230c760876f0eca0cb4451822904fd3b06180822922253aae85f89389a471ff489e478192320a1409683930f020ed449c8d2312ba1a548a1897122d613ac26491691295348e34a851522d613b23c0c393010a022c49684490f62230c228c69710710a16142891922ce24e43c0895d0a2a02142289105095234a422684ba88a30a1448c916712721e044ae85150116348c49684a109763c3a142c91922ce24e43c0895d22de0cb428a8445228625c4045808922e60e5c496915108a23aac86d86d3050a1b9c760890105be223a228c91922ce24e4222878112ba14548b7832d22e645442548397125a450c4b8808508a211b436984850dce2404261810f036e33ec0f4886a88a302cc228886b21ee368a8b9c91922ce24e43c0895d0a2a022c0428efd1a3e12a477f8451097545c641c86fd0cdd45be48c916712723f4c4514d2381160214691845d09523c3a8b6c1050171441602a8457070a0ef27e9c695010a022488288388f6b0bd43b982fa8f03450c4b886e51232459c49c84450116021c7e990f312961e0436987b522d224b28b5c7c9107545a635484d70ad6433c284842b08520f523dac445228625c43728087011602141cb84490f6a1d0c197886b0ad6064c884c1e10b3d1e0648c91671272111404580871fa643cc4a5914312e21b9431e856b219e166c2cf84850f013f4e3e987fd22b11116222895d220e15542a585570fa224b44a5886b0f8a0e5c26490f709d51116043808b010a14547e990f32212252c435854f125a12841cb84450f5e1f1487b84ec9fa7022c04287d30f623f4c4a5854f125a) (ReplayFast.packedGroup 6 0x4fa918c021002a496a624c59300da01a40338c491866056c625522986c242f2624c06900ce0f6c618815b189147f612391fca063008400a80230c7a204c7ac8335028a3d3e26781469e1b48d418a4f0980d6019c15682ab18c53a4e3a5845b0c16428401080151eb20cbc1da81449ccb09d413c8c549cc3009400a845909e20ef269dc6d317ef116c25f496f84ea1be2227c0df019a113c25f48e7804a005431e83bc8c17182c473922712ca49644ad86171d25182e69d88e7244e25941eb80df019a019c49b851b0c1625bc64f83d924a925be473922712ca24dc28d80670c160f5c036839323fe20c44b786b48c17239c9138965126e146c69d83d701be03341f183e91cc2182c06f80cd00d617142618e9717ee3992730c3dd07c60f5c06f80cd09863bfa69dc8e7244e25941eb80df019a01b40338d3b1cc224dc28d8ca51df20fbc92b4e619a7601b40338e61194a326c1f88e929cc334ec1eb80df019a01b47308ef907de3c1425e8e638ab242fa730c3fd1d2534ee4738e631a760ed424d922712ca01b403389370a3639846b14d3b91ce037c06683d7098634ea749c8e7244e259445e901511ba208c3b5919e9a7701b403580671d2634ec6514e6387ae037c0668025002a12f41de8d6324621aac9144e61994a34ee60185c517ee34ea6b1c06d00d63a549208e929a77398c1fc8e609807300c1fc83fb1e19300e78283fd1e1125be41187c309d91d2e3a5806700da30540348d3b02ba36723a5c74b07d20f9c6d5874b11ce0f5c4b791ff07ba0f8c6cc8c030b8a358a601c06b1af22fde124888a92df1d2c1f383e31b52368c03485931a7e05646a9474b80ce303c60e896f244e1aa43728c1b0d760f7c1ed903118321d2c609496f80ce30744738067181e49741ef83e507b6306460f8c1320621d2c29389648e97019c1eb805d004a00542b5919d12de16447a785c50b820ef46028c17180e10e422e8bf7011611e45f9874b180549760338c1aa063019c0358c0901ba033415b82ad182240c4606496f8b26306c1ef8c1891cf15ec47384a907ae037c066806d00ce25bc2618ca2a4b70ccc09f5255898632b24b7c8e707ae037c06684c312dd494e2d785ca8e9700fc3a54c838d161a142874c73990631ca4b7c4a9244e037c06e806b00ce31bc656852124b625bc2ed865b1961487631585af0b9d3ea629e857891cf494c30784a911ce0f9c7d488e707ce0f7492984a907ae489c06f80cd00d6130c74b8eff0b8a3994124889491cf489c92e92550a4214544b7893d2462232c34c88e7233e48743b4525589520f5c92a525d89520f5c913925524b7148428a893d24b31aac918525581be03340369256a4a712a41eb80df019a01b4929925507fa495e2618f04a4ab0f5c06f80cd00da130c784525387ce0fa425483d701be0334305c4c31e25181e30586850c0d494606d80cd04013ea67d486b4835706ac05a524f8b821b4a14ac4610529454e267855922a5493634d86dca4971904059846c987b0e042124bf781b600847a3818297eb2fd46028bf30312300a5facbf517ee062c61e4bf5831a061c5fa505d89522372002c011000a41726f2cde502b238f290cc32f2431492638287970785491e35486bca48b04d4276429b85ea0a6a921c76b0f0a39c616f83509c9701b4035806718d6392c1298e70a48301b4035806707be0fe4635523f85be23b291ec24704923202917d231245d48ae06f80db00da01a4915523b9b7231740ac8e0ca47309340b18d5ea46f30ac0ab8c0ca46b1aa49184e1380d601a40338c711b7e0564709522d81be0334916523380d601a40339233184e058c698523380d6019c0ae8157181148c60368069099e143a917d22f0a3a1464489522f926e148c486522d8c52130a915c50f09ae15e2763d0bd1d8d48a646e895b0466222a913d0a101be036c03680690af21aa426b850ea447488c0348067244b32340ad8c2ca447019c6234d4f9a9e05640af8d369a9f353c0aa8db0829b053411d5221804200540a1521f81b603344a5c201066607ea421c94b0fc11b8642186e0a43b3cac90dc64b0db9210e421884a909b0d243c6884c9907091c6414971866a25c290cc55102f606c290bc91303d623b290ac55d03f5484e621824f1889484606e80cd05dd483e12882591c1d48361958374a41715443694d8b9b1630341288d6ca41309341248e56a40f22044698233122d481600883caa40701b403592018b5e18228ffc0df019a130a8fec2ad10351bb63768236a3f71a2c34782228e5b0cb4191411581e2071c0c5852b21321cb408a51f986fa0f6c1e151f7857208da8fac143027e47ce2ad84f29b4312ac6d087baa3cb01248f251f19f060f52711c49507a93856711824d1c2947be07180d3040141ce069907282df0e142174115822a062c0b751ed9fae08f27a3c32f1e8d47ae29581708e270aac38951e989b20e4434851e78a9e10a486e51e581fe01ea8f1c3bb00ae173a8f0c491072210c28efd1110b4121863fe87d290ab477c42a813510c1477e09981311169477634e86ae9f131ba47c451db809601f28c6c6790cf646322d0c5570b4147660e88d28a3af158c8eb867d0cf21ffc31951d78ac60bc429751d58d9e1b348e9c1b30362014405c51bd8b5e46f28e8c099107b20e43d8844a8a5f158c2974809907a))) (q (q (ReplayFast.packedGroup 6 0xdfc21d84249bbf0d0c19583268bd717ac7114ddd84323ec2023c04707da0e726edc48f1f5136ce09090088cab1aac30146538ca6039432a4d6380aa02d21cdc3eb08820104078847306fa47e43cc90070f221eec1cd8519095530de043811703863fd237bc08700ca071c37b91f898070df423990cd0e22165e80383c285db0bd440c414b8bb647da08ac06907ae052c60181150b2e0f9c1f18de923fe01a408a8c030296165c1f383e31bd20bb46f685931863057c6d9459780d2019c0968c3907be0f6c61b8c310b2e428403480671872164c611c161184534ee2ae81b68e931d243884d2b81be037432c4d1f8992139a676c20723f932be2ae906a994f04b48ce4c499bfe162a29ec53d03052fde11885ce91cf09843af915e90fb06340c38cec822b04540aa814a8b2f0f5c06f80db00da01a401280150a22165c1de91610af104560a581570229165e8a9922710fa145428d896486d70d442c587e90f1504560338c0302960f5c06d80cd02a6313c08a8c9f07b232b41b58c4904010dae09691ff0b2e13ec42a411580ce052c0a98c4f00d631c465783d701b603346538cad022a08041ab8c970606417208ac3d7029604b4657806702a6313c08a8bf706d60d8c47386d297ef0f5c08a8067029604b40a98c4f01b603340fc832f17ee239e8a388e697ef2fdc3694caf8296019c657815502ae3232657cc0300d2019c61683e71ba5329e62491fe9807052c601815500da01a40b18de08e97156c3a54c5b85b60d42624c593214121560fb8854986700546f34c039806052a076c18d01da0272601c06d00ce3294033806d00d2055c6194bf78b2a42824b7c55b228d21f649b85211279045601280150aa63992022c045022921ce2e4884f8d1613e2418c5590e97133c27c46ff80da01ac35586088c1734f433345dd84f2027a2c8c5af0b910da61b490b0893f192c2ee445b80da01a434586850a25113e3b9830087831bfc273414b82960bb62b090a0837b0f8c6d1414b87ae03743a5860b093e164422d83e307ba0f9c0de814b05da3b847b085a485db0f5c1f183dd07ce06f42c880dd019a008400a844f12de1b4c1e0925b05d9113e06f80dd019a3b4c85e8c49097d06f67498f030b1a3bfa0a5c49f08b61d2c3058591037a052c78485a482971d2c305849f08b606f41f383dd00d23c240a58e3502b237720d5c20b1035052e3a5860b093e116c1f381bd1e120fa4034814b1c8a05646f7414b8e96182c24f845b07ce06f40358069029637346df85c5049a36e41e081ab19c209e443943c180420054920414b8e96127c22d83e71e12052c0ac8e2082971d2c24f845b07ce3c24709849f08b6113c1e0845d04e2052a1e0c49f049a1d2c1e0923110f9113e1eb8bf687830934439414b87ce10e40a5815919f5052e156824d01ea0f9c02e8037013e1c443a781590b8a383410383c1029608d20dec59110620f9c1ee83d701be0374066806b00d2017401186d312de3c0c6ee8e8f1d72164c22780f5055a38d425f8efd037a10e4320845f08f209bc68f884f1d5120c61f383e907ba0f8c789924f1dfd116e3a5860b093e1644036806908b620c41fc815d1bbd20c60368c0307ae3c141f792231df1116e3a5860b093e20c403680690b26116c6f081591c751d4e159875297ef037c06684be88b7127c1fe860b0e9620c42c9806d00d2116c6f2496f81be03345fb445b893e0fcc305874b1062164c036845b12de38c2624c3611eda0baa4b7c06d00d205646ed484f806e25ba22dc0cd07ae037c25f860b0e96127c418858d0b22171422d86d3109e48c46248c5b066a21cc43ec2db10f9316e3a58021002a04fa624c2d1049a392a427c6d30042005492d806d00d248440ae8dc8906316441eb80df019a01b478583f307f23bec7838e610b3e3c2469d459181ba01b43748831109e31242c890bd1d7d312603692111d760fe475e484f8dd203741f183e7109e16449088ec2909f3b1c788483187ae037c066806b00d2017407a883107c60f741f483e7109e09346248f031e2237b478d85c50b3212fc7338e430872117401c81bd078234aa624c0690b2a164471f81591bd1213e74d85911d2d20c6427806d02ba0564418484f80da01a46f08de307f216446ef48319e16165471d449f8c161d2c1eb806d00d2019c8508c49106232bc6528d63194630cc65383eb1936171462d820724461ba437285952422312c63f80fb048e3f9c24f884e9fcf019c036921118fe2f7c44a86631e5d32be0368067106242841eb8caf195a32cc1ec8473193e3a4c2e28c5d206201ac0338c71040e01a461c80dd01b61ba42ca9211189e320407d8247109e0d0c64b484f855a06f402e8303068e08d44278fe6995f01b4033883121420f5c03483df07b630dc6578c9d244616540ad8c4ca4473a4c818c5a5249e3c260108015034a04fa749c025002a13c4732c5550779312630590a10b26488c1eb80df019a12fc305874b21423a4c62443c1855a081c13c83c08357033400a81aa87831be404f83c10e221d3c11b4c49a06210e42c985910b1a0f5c06e80cd00da01a4033805d004631246528c39189e317464f81bd008e48a4369844f0c82117c65582eb04de2ffc23c8c811e1203b473286f8a453019c62e806b18e20374010801524523204123923110fa0b6c4399241866a) (ReplayFast.packedGroup 6 0x4c0e2628fc4a60304b48cf5157a55e1bd433d9156a5fb20ec04c87410f664bf297fc09925fb11240ca8393025a13e27e8c7411fa14bee8e78bd6a5f303e467652f78d2e1ed297ac3391e993fae32791cf1fd64502979c6890c114bc634b87faa5df473c7f592eca4c31a54549926115314ba634a8bab24c22e9287ac69521ea49aa96fc23d0c1118ee26486950b52193c35091cf0c762004422880325d21b7a96ec7cd0fde4b7231dc5a909921a543e78fe90d0643cc96f863aa5db193c35086dca5d713248b952e9866e0bcc19052e7826a463296fc25f25bd4b960b58324a5c7040405a52e18db63d3296fc16b05e60c9a96dc18325b54b768e78ae324522ba296dc34306494b6633f8632a25f17442e583b9225d1fae3f5879aa5af1a6c95752d5909a4a128ecc1eb189146a6197854f256210a40bd8ea90a861a2c3478f9d0646173c1638457077209bc0d991a900464762969c68d1f3945ce34a9172a35302a48d452b38d2a2f6495986c4a5a3193c57852cf8d560f3c28452cd8c9e2ba2965c64325094b2617a82fa9d5315441978ea8889f113c36252c7a02e20e2962c32b10d51ed63da86c4a587026441d87b308914b0628b813723194afe02980b6a4df0ce41c4518da31a49ba37dc3390df54af616882a2a57704dc95cc83b1f020bf43e492b78d0213aa8fbc83b0f9247da95ac22505f535266a48d5903123362959c743213205ac88d52b189be06042a152af8d2e43f2956c38b091a10c2955c415009e106a954c33916314a9e2d792a58d561a42094c38f02523e0c21b44d38ab2113424284f309a6134421b52a3890a130a950c09309aa13cc27a8385027600ca94fcaf31fc22bba94ec437090a11b2890c0e306850ede2ac83b722414a6e198886a923f045448f48ed822a23b2793c3391e4d246e08a891aa53348742e852978d523e54284851109b2136c21b80e302a14a56017801d02854a4e28b86b4a5232d5c5a792891f622d42947c4a90c3e199a946c13505ea0bfa25ac4b501cd4a2e09a82fc8d671a6c3595281804a4a02944c6e50da54a1e26c80328d6704d43595269a4d22bb2942c6a306721b7a941d0f3025a05ac0da528181be10da88fc391086d1f46264855d24521f443e787c50fc6447a93fc6ab0c1949f67a190f28443088410985caa4b32b5c92c8adca1eb1a6c28b90f5245149ee308921b22bf457c42352798a2e146c5c652778c22477293ac68b0d0a1422357c61b0d5d49ce1d591bc9fc3192c3088fe0a4e307540908182a4df3f144118f018ed61f0c780526d821e130a37dc6fb233d49ae9308bd2a4d33ec45735267a33e2cd2932c6230b5e493a2c8c6230b21498e8b584eaa4c33d0c914525f82d60cdc40182f30e5949767f4880d0ccd496e2548666a4af188c92b521b8d42486a92ccfb115b1495e11e8606a4ab1aa42844da78952369a927c6a70c052d9e3258b669b27364c3318d8ea497192c5e15241871e00bc354851382a2144a918c56309523c5a914c4c90a5d488e01982f9241f136c34851ff9e563c2a7f3cbd5165a2f647f38a46a3fb281c5778aab1fce2bca8fbc51709d947ae17a91ba869b0a841a6463b8b52193c31d51d78c8e3f828e3c4b522d30eb4236501f8c6e191c3fe88490dbd3c9e80f8f26a2cb0ee48b0c22f0b9d457e4129014a2af3eec17e51518d261a5456f513f8c96450288ec3b908d9442e3fd88232029437e34d9196a1a7145428b8b94a1970b7c8b850b18d521a42856c2bd05dd243608a890ca13307a40c850178ffa473a6d4cd531b4616046d44f0189d23aae34082fc9c6f1a5409b8eaa9c671a6c87e4da5a02e1ad22bfc57f0afa160c71b84e51aa915fe6d28f010afe38ca82ec5150a2e2b226d2c4e51b4a15fc6a84da181ee3682818c49122a11bde23f86f6893f1a8424f4ff5820e01fa389c0ef0e2538569078e149fcf18648e34e3b8d1a38ea7dbc10d2195177601f85dc9f63191c8eb4fa9838e47aa7b6c48122ad3d2e07890989e770b0489f4f2f8d263cba75cc5511d713a4e2a68e928437086c120442588e210926edc1d91bb53cb60ec853c81db00f40764f1b8aba492a789c2c31ec13c2e19c8fcc9e13077c81c4f078aa24472781c12121a53bf608490ac903b03ac40e4efb8d263d2a763c6e520f914ee0ec853a9d7f229475f80b89d870e1427c4ebf8036007413780e508613af62ed80049d7305ec2a24ea982f639862a18e458d1e0c9a452c0d101a609bc018843090f321e47548e61010e022c4528e450d2e1b34363808521fe111c4b0849b0b4a07840fb886f0d8a1d0c0c948a58c7e3ae47308697114a3aee79d915a9d7339844824ea98f62114274dc0870116131c2688535128d3a4e0bd8de49cc3022c0448e610c6d399e3e685349ccb084411e4e618d2e442a725d1651071391634b808b011218f449888c7a21618da43cc8c70c7e226c16c8878918f231c31f889b01160214044827d0ec21fbc31b4e43857e090a71dc32306520cb47db4e3584220902718c00d0785388e34686088d7f0d5c35f43c786fa0f1a376c49120d1001600286ec9bf3077c2bc487d90fa45a46fc4d4f9a9e32326ffcd4f185a353c0ad8c469bdf192c3238b90944f184430e8a269bdb0c9c1418f9c9bcf03fc86f4de589a2150a6f1c691070e16de2db80329bc31a6c79686dc884b)) (q (ReplayFast.packedGroup 6 0x3d1e32586110ccd26be79592ec90d70fdc22142ff865e024c17f848f1bb615e41dbc0e103be3ef21a6c34d083e0bfc78383b7150e3ec454443b7869a0bfc1db886b1f2a0cbc34b841f0a5e191c4e98b4f0dce1f444d784330062039424892571072405c5db49d396320b6c95492d490d70d3417f83b7065e1a5c20f852f1776191c43585af13a62de43128ec3135e00c400e838504621732761c63d24e5274e25489918c36182c80a486b976e184488547d18c7a3d1a1dbc32f0d2e107c32387d10c7a15741db886b0d5a4a4416d8b1b250a0ce442647d18c8e2ed4049841f08662e64072883910661ff479587cd0c661acc33e833726123cd21dbcbc10c8e1a5c31e8b1b05ea4b1c5de927316f6186c80a882310521dac7f486fd05f618dc139866885ff3a4c7ca931905fe1f4474992810ab60cbc1a68991152a274c323841f0c7a0ed41db85c90c1e405441188291fd21bf48e78667152212a48de8a789323107c7d842ff869a3a4c2ad8697083e20e436287fd0dfa1dcc32388c7132218cc21a85a70cfe0e3c1c284f9025a0bfc11282730b9a2e4630786688a5f20cc3e688390ffa158c896852f02d619f433c8639200629f612f93049323156c98a47d19d260d3434b88330f9a3cac362877310721ff42ad832f083e264417a87d105ea18f41da83b7256a173a4c8c99116450ede34583b693a710d4018801d2541264632386370d6618cc12f83370cfa0c940b585348fa30bf421a812d071e3b0a359c6470c6619dc36f45fb9e461d943c4834888a704b40f081b0869b1f443598385072629f434b841f069a10d42298b91083e1a5c97e813723ee2642229ca9913ba4b0c5d5434d8fa21acc1c98a7d0c7a114c1d59021069a146434b86f50f8a0e4c80d84ec869b1a5c54589d316fe12a441d87fb0fd2203487a8bc721321a5c0f482db069a17ec2c450f58a42186c6d250218d2e2efc95d89dc9c972cd45268b4b84524b22404c69f255d1f46359838514fa26bc31e91a910120e1421b84911f2a18f47a3845707560cbc34b841f13862d2c37390d324d61f446d2861b170d2d2e1c2843709223e5431e8f47089a0eac20f86eb24ca34ec5a592609a772d7459f8b6724612d2e22b83930d2e107c16d8b4b025a1bd441987c50f9a13b49148515170d2d2e1978d3b03c21a5c4e4c7fb0f0a0d424e1cb7f265240845dc480994fa1acc1c289af0d2e20224d7cf07086920265df832f0726107c31e845308ae46a45e584c90dea20cc3e287cd250613aa359c6b314fa1a5c20f864d101226bc5c88e3713234ab434b841f10761ecc4c889c321ea135c92a49c393ca272497e86e7072e2f844e149918d2e1fec406883b0f661d0437a8fbb255a107c4c88137169607a48cf819714ca026458a4b4b94e2392c5a550f5953e2ecc725c4a50132111a4c8c991136e27944e482db094a19ac321864b24ca278271bc51725ad2e465458b9d13a6129404c8e4a935f29f4359864d1012153c31e8b911c6e1a5c41d8741135e0cac43589e5026e4ba24d7c80914fa1acc326854f172238dc34b883b0e8220cc79590f5203626bc974d11b02d64c4a959c64b252f0b6c33549af8c7a16444db89e10c964a144d750f593ca2dac09b92b29c6f18f42a78697178e20ec3a08e3721334b145aa4e37a23605ac4e9901b213120263598a7d21e919363598a7d083e3e5494b8433086a034c2428491005e007405a81450c9a4c5c404464d8d2e2efc5e58a9913ba2eac264813701321bd46658e3719a2335466c8ccd0f8a129c32686f709d14a5e31e90f51f2a1a5c20f8b9125d24a5c93552e9978e4ca42c88652a1eb1a5c5df89dd0dea3eec09b919f16591ace7838a7d083e3e54359932321ea10cc2488809a64e1a5c99492e9106649ac40487cd0dce0e5c9148be1170d4ca634b870326514c9e7ca841f0d2e20cc795932924d649949935329978e499499250f58d660cbc31e855d0da6107c99486e7178e43d45e953299f2a107c3758591264f1a5c41987fb1e561f34406932524c248a45e78b5d0c960b6c3358669093612a43078415170d4c965dc931b17854c8e53e86b317224c5e7ca8433090a1a5c719910b0a2e1484307841516fd2e4634b863d221638cc3088b910a2e49cc5e146b39f2a0cbc34b841f177e2f2c41987cd21e605ac98b86b324aa2f62359c6b317954c5e345868f071e3e7421a92ff8c7a173a6f1c03305ee378a97ec809139129f653e93171d26153426885430d2e107c97e92ff07260ed4956880924aa2eca990c27906014bf60b5854d09a21a5c20f931d25f94c7e1148a4694fb4c5c749854d09a2150c0b58697083e4c7c97e92ff07260ebc53e88090a422dd297fd3171233153448c4a7d9b4a20ec30d87410f662dd453e92ff13852e46307861b0c2217242d78b90a63f1534268931d876a13ca98dc56324354c662679254a62f398c21a8031003a0e3c1c883851f4a2fda98ac3b5217d0ede2ac83b509f218f4940868d0b660e4416384370236038c24283b70305398e1da8e62a627079c0c851398d2e44e297ecbab13ba4bf454c46fb8262079437d4e679066399c98653118ac63c2a987cfeb17ad4c367f58bd0a61701cc0b4530982d63ef21dbc55901260edc019838508da067427c42c7864e0c8c163826ea2af1a4c8ab53078d2643f2982c3370649) (ReplayFast.packedGroup 6 0x3cac41586b5155a116c579449995ba475c56f420581520e94996808f075618ac355830902ee249c3e8835f06b2081434b84c7072605dc0b9855d065e45cc24c81b7025a498a24cc19d23ca05446ff445b8d460a121e0c3c108b649e21e0c3c10d69116e3238f2e840b02a43e8932d06ba0d7c1ac831d067e0cdc1a683a5011e0eac31586ab061205dc49385c50c1e05cc0bd855d0c7a0bfc0c2890d254208148fd85ed0be6116c24c84691ea215fc991864d0a4218ea326ca23045229da24cc90d011e06748f2849909fe37fa22dc3ab121a18f40c2845b08ba3d442bf93231386475c31dca3b04522a322bfce571ca6340462c80370e25116e047855d08d206748f2849909fe353a1a6cddb069902a6054830982ee05cc0bd808f0b6616c47c1845b254102a6996833f02e605ec047855d0c7a173c11282311fc6008c01891d901520674073901b06120f4c93f43098c1e18ac1e684ad0c7a15742318ddb083e1f44996835f063a05ec17f832f1cce14440a4830924b215fc5748ae10c762baa184cddb083e0cdc0bd816b0c9a0d342bf930f0d361ac441188210f9e3fa43ba90f3129a0c245914e67883e0cdc0bd8e67253e475c9344e679bb6107c19b817b02d61a5c326834d1fc24c342648e669fc31ad4411876b0f9e43cc9468fe11649406e31e901b2086118a996c6eb0fa14cae83c8f54a6531a342d982c68c2f185c5de864f177d4c8e51a822915114c5e348922b253922ee1978323064a3a4c17b88baa62b157431e869112520be47c1843708d2023494e80db25d303741a151f7828647da30bcbbd16f6185c79752c3979a13245e0528189d62f0282ed05d15922bb428a8adea0bb4a0482e8521157d4a06561851b15b146a62908b00876f03541db517f8852118a7fdc63d23523ae2787c08d0126032c06c917e893302a4882845d0932039a749c08f003e4aea6f1c22111752fde94e83208447008c111826d01cd249e4948de31f0601ac03680dd0cb2183245dd2e9254122ce06680df2502130c23148b1806200742d88bf685ff3ef41da83af1d2612ec1d38927086a0eec17f84cf246a1aa449492a1117e232445988b111764c9c29184231e1d3a4e7de89271ff522fe45f88bd2541249e2ad84d11d2605ec2a3848f124d3fee17f8fbd076a0ebc305d2c30c160cbc7fd93230a424c52305d3170c154c9e25284a915794c8e2928ad4a63f158c57253178a4e2b0a98acac9158e2b043498954a613129449953058b52191431a52c78c36184c578460b95da4b1c3054ffb9ff64b4c963861b157a248c5604ffb8c163fec32386b51bc220a42b186fd159a4bf625286669ff71a6c5638ffb15c9182e5678aeb1586191c35a84a30c15116e2bc845aa5d3037413751f7865e47dc19181d103614b9630d861d13f54b4e30d8ac6a58f186c56152c395e62b9c56a842324d136963498da4a5770c8c192809125394abe047809106494aa606580d504024302950c32f253a00cc0bb82c6a53b0bdc17c8032a523023c04681b4a50708040d94fc78d2e3f1a930c4a91e4947de0d881b5020208028ecd29d08d53ebe235810509853e5615e826e9ecf2a646c28b629d572c8c588895190661f3479a494d8cfe0bd4319864516550bfe2ad82ff09a23a4c0bd8547091e249c27949498d2e2ecc497c4a51ecd249e1da8911870a10c2487c64724990bfe17f890f1222158434b832f1f7a0ebc4978927129a49ac4a88eab094a25245c44eab8d2e2556211852e92a31a5c5bb8f211291253634b926b17662e5425289498a463d9a493c90f1f7a24bc1d78561202e249c5e68b830c8e149c30d8de0924f405c17f890f12223ef449783af07263e54493492f87760e9c267855b0d52489c27a813b125200cc7c180d50af124a617b85b30d21249e34b8bad12922e3a491c4231f6124467d7909f1ead243e7de83af076a24a434b9283125e12ec4a68923075e148c5c4890f122247da491c923094a248c41c86fd07760e9c1c9855b065e20f4624809503c206cc0db808f02ee13bc32386671e2a183c32989270d4e480c6f1492792aa1aac6f14923876a2e9c491892723ed253634b8563065e20e441987fd1e561f3493049338a464762497d2831f7a24a44978bd3129a25448fb492f87261a5c2ad832f0ac61b1441987730f9a24bc252883d0eda02540f081b3036e05ac0968eab0a6124be1da8933125e47dc5d95283a4d624a2939c5a90c9e348c8a0526b8d361a5c37a88250a4a3f12930c6470dba1b8c33b8679066e18d4298825f25c9495e31186c0a4631c0c926499183e60dd24a4c83908461ec44a2c4a3088524a680b8929129225143238fbd076a0ebc5d08b83094626448fb8bcc9257213436f49299f7a0ed480b8f950d2e0cbc41c88330ffa3cac3e69099175a24a449591f787760ebc1d3855b099e4c648a3813b23ee1aa401982f70d2147de2d985af23e1426632384231e7e1acc319825f066e19f4192816b1e692d1e5a39285162140862e492d30ba1406e24586531d86130a7cacfbd07260ed41d7832f0d2e3e54211901b118e20e4362910b05e61ec43b9861b05f6112413b8a7a9f2b1a5c7ca8b70a037108c46388391066097c3fe8f2b06420cdc3594d419a82405280bc69715321b143b98b2d05ea4c7c17d500385f21a427dec55b217d3e5630d85271b49)))) (q (q (q (ReplayFast.packedGroup 6 0x114c3b6457f973a2c344878847104a3bea271c57f00261a5c17f8bbf09c63c1a229c4531f8d18863fd87e302f615441978c490b0a07842b081b31cc23afc2a245ad891e10c2271c6470ac248c2113c561121d04be192825f0c69004e05482ff002604bc1138acd15ae2b84573851715ca0cbc25285ad15c616bc31286ab079e182432a8ddd059a196424b84e301c60c9c34782f90a25138e31285af079e195424b86ab065e05cc0bb84e3066e475c30e8a008b5b3d1c69e9276844f04bc2d68af301522b542118aed05fe454411344cd8b5e13322d6c0a9025e0bfc8a885ad0c42158c377c6472461188656e85171c6516b6197839889c70c84347851287332bac567816d907620cc3ea8f2b0fde426209cc135231504be0548013027205b45d38bcd05fe2eec28c812e872b1954166823c825f0f5c5e98a950d2e2ca409782f510761f2492284e31f8d04be35182f50d2e20e437e883b0f92255c4a9917309d246ec40c8399072a04bc2d686ef0ff21294323866b0cce0b6431047eb8fd618822d5c3cf0835132e17a8fc682db16ac32484c90d2e20cc795883b0faa0cbc26584991bfe05b2265c2ff10661fbc41d87d5065e2eb45bf84231e8a05ac97d85610995192634b86f51f76392c54f45ab85fe270a09cc1390b55182e2248b5a8bdf11245d145aba4d60bfc2bf8bb4827302a42bf81388a4316bc2e6451b8c861894266c3cf0ca9132e9948625079e1aac30485091bba3912224cfdd0c9e16a469143f1866e3d9a09cd26b0271089e197852e82730bfc34b8b99107620cc3ea8f2b0fde0bfc5df832f2131004e05480130c15025e26483970942025c68f84230f864c7c89940138152004a04bc3970942139c22187b10f8d004e17f832f07e2004c34b832f1c6e20ec36288330f661f243f487730fde11245c48b2917a6254c4ab8a95174e14541cb84a105ea45cc276883d0b0a110c33e84cb099a04e404b847b0ace0bec11382770c91112634b88331e5620ec3ea849902da112428a8dda889337fc5ca416d8d2e2ecc58b852f0d46158c17a90650c5a1b72009c32f05fe0fc40c2869710761ecc3e487d50a362cbc5d68b8f12ce258c9618bcd17b22dfc17a83970d463d1440c842308924a040e385ad0b5600f4097816d0e66004a28dc69710661fbc795883b0faa148428d927916e242645c145218d2e20ec3e4880916222c142f78b2287e31a5c1f8852116f243d45dd45218d2e255434b852087e31a5c5cc8bc116362dec5da8bbf08461a7c87e883b22161ecc1f8886a9ccf3d0c88c4dff884648a26edc39725d5353e5658ad7178b2b74211925896ff2eb49618bcd1e6a2f6253dc397248928960d881b5020202e24e1c697065e2eec5e08955978e25545cf49278c8e199a486c01b00620ef23b1cb3b072e2d12326d3291f3a172a290ce330a422db45bc895516fd185e362877305f619ec87e457f8d2e147c7194499899245f21e0c5b30b624a821aecba5072e2e1a1acc32f265218f42e485cb074a3e7c950420595b2496c55f40a9865e02a4994855d0c7a08141d585cf211202bc02b81b4840b4cb40548fb5065e4ca42ae863d0fa20bfc10284d723ce151c261842b04f6422445d85cf06be44140d9427b8aba18f4057911c840b18f42ae932d1e1e02a419793290fa20bfc4a690890b9e172c1c983a50c1e18ac45d86ab06be06c4096827b098e08141ac869524c50d663268ade840b157431e832f01524ca4787894d2112173c1d285cb0c561aac13d84c711760cdc3078393078218f419780a92652253484485cf265a0e942e582050c5509ee8018926840b1f444a688bb06be0d0419f83370d5618f42ae8f0f065e4ca417f890d21d24a741e983271bba3cc2054d32d0c7a05ec4a680a9061217241d583930b961f4417f832f08b63f8c19b833f06b20d744e18653040a47f413d8ac91412296496892c705b23b2a13dd05d25ca1d8c24c42058c7a4cb40bd894d061202a42e485cb065e116c7f1833f13860cdc1d5839305fe1a5c30b827b0afe081426491730a2a434c7ee8b9284f728ec5c0861f04f5185e31e932d02f6253418480a90b92172c197845b1fc60cfc4e187d106b20cdc1d586170d2e1a6c512851721f928967f38a250c3a18445224a258ca6191c77646178b9608940bd82ff0c2e270e35586090c0a0f4c32c46178d36185c4e18845108e1dac41282fb1f8a0bd48d449c3850a4c924a6c55d0c7a007405783b923b11d8e35a882310521f0c37e8d1f15c22b0457184a91e8d15fe34b8b2f17ae4b0c8f58bd884f72f145e08bbb178e2e04350864f0ac6228a054c0a9011e0c242bf83a507560e4c307817702f60bfc31586ab124e131c13d905d0ec6139c3e387c90dfa20ac35a8ac914122bb457987cf8c8e4a3a3b1cad715ba2b7c56c86470ac6378213dc309011e0e943558177124e131c1d5839305fe09ec32691730e27146428e8b8e8c9b1a5c51d8bc117022a3425482d922e109ee184832f011e0e943558177124e1a3c190825f07560bfc96b827b0a2e146c93c8a2514f6191c31d427ba02a208c3b1852504f518ee16c8d4084f728d4544932305b209ea2bfc63d065e173c22dd02d04620bdc19042058d2e2f4c7ee8bd0815302a41d583a507260cdc184860f02ee023c17f862b0d56249c263820520ba126427387c10f92) (ReplayFast.packedGroup 6 0x1fec41d880d108a1f549928499179e2d745c38a931033184c46e435d8d2e20ec3ea87fb108a1f3c24c8ba516ba2e1c5498b2706ba128419c92f7107a09e47a647cf97722d549888b1e877310c400e8143144909f605483b904fa188c314860f025e1a5c3fd880d0c8e199c25284a9166e237453a43b9815218a417f832f0c7a15743e88f0f0d6e0ee40bd8ffb26521f3c84485cf074a135c98b47cf8aba02bc13d8f6b03651946193892d06450ee605487d10d6e1574314863d1e1e09f4311860f025e0bfc197894d0ca205ac1dc868f0d1a0bdc11885cf074a4a7498b90a08ca3253405487d10d6e1574314863d1e1e0bfc19793292112173c1d288bb0ca21a3c94e922d262919462ae832f0ca10ee634b88190ff620ec40687d50772126453c87cf13e10ee634b83b891bb0b6c7928669095237ba1dcc8330fde20ec3ea87fb101a112424c8a3f0c16191c1dc48198d2e1fec406881914d627bc32382df0cd1206641987ef0ff62034224864716a61fe616d866884fb02a4311869704fa3c1c2b0881884fb02a4314827d0976188c307812f0d2e1fec42287f90ca615fc3718561067234ea13ec0a90d2e0bfc13e8ffb10d7158431188198ff621142bfc57f0d463c2c5b386dc8aff486c598427d825e0bfc05486230fa21ae413e863d0c52183c34b832f129a15fc0b593292112173c1d288bb066e1fec3fcc8450ff22a4c538931114c91fe6422880d0dc61a8c36f8b6724c237ba371cb2726362cc2328c2c7005a47da2bfc6970ff620ec40687d509322f3c5208b8709d7192c947427d8ca60ba45aa8a8b17860b6c3258eb6844f3f4c2e6412f865e0bfc054822704fa1b9c3e890170d2e1fec41d8833108a1f543f7864709d642642bf8f070ac204ba2bfc69710661fbc41d87d50ff62114435857e89d70cbc17f80a9044e09f437387d1202e191c34b87fb108a2e6458886a30eda1b7c2b083371e0e0c945d0825f0ff214ac46343f18f7e202a1a6c2f525920d4417e822503c204b42e586cd036109f61a682270d2e0cbc13e87fb107620cc42287d50fde0fc478385610c8e04be36e86e30cee0cdc09743f1865e191c5a3909910310ee616b866884fb0d34113869701522a645d58b630ff61b1437a88450ece1f1416d83b904fa3c1c2b08f0b165909f654c8b6305b60bfc5df832f26521a5c5e584c907e2097c79e827d044a02542e585cd0d9a0e4c8d681b487e31a5c1f883248773183c314917109462e321a6c0a90d2e089c1dc87fb108a0bfc1a68ffb0ac2489c97683590c8e188c36e86a316550d36197863d044e25341a684e3a0420d641d280db01ba0d0c45d434d929a02a4113869707720cbc2ae863d0ff6203432886f50f8a1b143b388450fa24ca431190890c8e173c2718393074a132427588bb025a0cdc0da914108ae2d841a68a968ca30bfc49b8a8916a20d6432382db17210ee654c895f16c60b6c1ac860f0c461fec5ea880d0c9619a21acc55d0c7a0cbc81083ab07723c3c1ac451b94de0b7c4f9422781520bfc197817b044e1b9c3e8851b0ca205ac3fc886b85da2c8a3fcc69710761f5437384c91e6a3aac17a91bb17521b5635486230d75194634b87fb107620cc42287d50fde15fa28dcbbf165a0bb617a81351f8d089e0bd816b0d2e0bfc19782270ff620ec41988450faa1fbc28d82ed0afd18b636386ba85db1a5c36287730ff621143c2877705da251c5ac8b2305ea0ce494292c91e1647247d18fdd1e9a19440e092f885db1a5c41d87d50ff6211426490f31e6a14c47558b470daa0bb22bfcbb521322e6228dc69710761f545df8bcb099243cc2988b6315321a5c37a87c517962eac16d84c90ff6203428d866b087615fa28dc6db1ecd089e0bd869701521f44113851b0ff62114323862d0ff220665ac928516451fe6323869702f60cbc31e883b0faa1b143b387fb108a20344a6816b011e43cc20f87f915f623ec35183c10dbe172c19b845a8ff3157494288dd14c20f041a6c2db069918b634b883b0faa1bd43e287fb101a05ac27184c921e6107c31646ef8c8e1574197844905b60d342d7895b078118b62ae863d0c1e199c24d8463072615fe09a84ea85db18b4176451b8aba05ec4a6816b011e1a5c5e58a9912be2d8c26483c105b61fec362883b101a1d9c3ea85350a62107c970834d8c7a19ac334849b0c1e11a42e58095044a0a02113c69705fe2a245df8b51069a0b6c3239175044d138e5478b5905b6188c35c82e90ca63ada113c2ff0aba18f41134453901a202c7f48f2b0dba1b8c33b8d22844f19ac334849b08c60eac5bd861f146902a600980a906ee089c5768ad5094a2bcc52c8f070c8e1584556876d10921bf433582d91411089e11382ff065e004c0bd837722a21544783856108a615fc22985172365114e3778adc844f0bfc1bb91510ff62114009837715d6089c783437781520bfc0098f070ac2114c3fc8697065e05ec99484e30ff6211428d83770edb191c35186dc86ef20cc3f787fb108a203458b88e514ce23a425286470eda1b8c36e866b037e19dc16e8377084218ca28dcb351292486c35190d317b6146c36e44e3978e138c59047f98d2e2f6459784e38d46191c7cc445380263c1c2b080a909c60cbc0bd86970aa20bfc2298517236615fe0f091250361114e34b857f0dde1a5c58f84a505ea)) (q (ReplayFast.packedGroup 6 0x12d640b866e895b041c0db44438b521a9432283b98466177a1aec4ad09690d6687988610c650bfe2118442840b143428784930af104be16691ec81530bd48c7401386ba004c0bd812f05fe02a445a8add1e0e0ee42b083590c8e183c3118629040a2b6c4d7880a86bb004c0bd812f0d2a0d740548aeb117a0ee43e883590dce188c5548ab715d20ce47ee435d8d2a004c0bd812f05fe0d7405488c509c61f447fd83590dce21aa1aec01302f604bc05484e30fa21b9c91383590c1e1ae431186290ca60d7428a86471dd5138e00983b985fe3c1c054832f02f64ca42a886a909ae15d4348854705f20ee225ec5231701126637e878888b7038c25e44538a3a2b0a184c61d1415089e16d82d91431025e3498e32802704bc1138aeb044e004c04b8629025e4c7c8e1812f05fe2b7434a8ab90ff621147858aaa844f04bc1138ae1012e0c24113801305fe025c097862915ae2b3434a8647094a470c52983c115690e6616d82d91435089e04b812f044e0e644a680130c7a0eac31485c90b6616c445f4399844e0bfc097832f15b21a541cc43778c52470a113c097044e0c261d5894d0c7a004c197862906124082113c12f05fe353c34a84c90ac620cc7a28f2b0eda2a8a04bc097002505b616c8668812f04bc17f816d0c1e188c1bb86e70fa212ec6a78097159e2bac5708ac308464b3425192dd1016199a04bc097263e2b4c563822715c9025e3298097159a2b045298ae314022a9c250864705b208cc7628e431d31025e323856308a6025c56886a11145114e4918abc86ef05b4311860f025e0bfc1bb8aeb156e2b6452a92cd0d2a112616d881086ef0ba432983771566294456e8abf0c8e12a416d8beb22e10dde174865306ee2b0455a8ae514a6145432382db1d910dde17486530ac60ddc52b8ac715722bbc28a82db0c963b221bbc6530c8e0d7428a8f1d1eae12a478a435d8d2a293c557917511b905b609782ff238605b42ae894d0c7a3c3c31683a506ba2bac55b8ad914aa22f4570869506b24a7441987fb0d8a05ac3e687ef101a1d9c879841f0ddd0d768e1816d129a18f42ae832f1e1e18b41d2812f05fe0d745288add157e2b5c45a8ab30952191c16d8563253a114c335435da38605b431e855d1e1e18b41c9812f0d2a0d745728a5315822ad4254837687830b6c8c0435d89920d7428a84e70f821f3424c922702d60d621aec695025e22bc1ac856302d6399a0b6c16d025e2b3c17f816d025e2b2c0b6812f159a1a540b691c3025e2ac42b188331e563c2c551416da38604bc17f832f06ba2bac56c8ae10d2a05b21aec35d15ca294c56b8ac1156a1a5425083778ff62034224435d978a025c1ae8ac6812f145404b435d88461a542974227872e128428a8fcb1a3d04be1bb8227025e470a1a6c6a70d7504be05482270dce1f44097869705fe183c3148623069a3c1c2b0835d07821fec406845a87831294271917114720b64545435d8d2e0f043fd880d108a0d7427184a925da2dca271c7fb101a188433385151bdd0f065ba8baf162a1a8c49c434d85fe1b9c3e886290c46183c34b87fb101a21141a683c108b7129449343c18d2e1bd43e287fb108a203499284a50cce37bc28a8a7a869b0d341e084a9124d0f065b78aff0ac61db21aec64714564a3c5b6434d96ea28c42758bae86770b7c4f8427d80aa06d2113c0a905fe0cbc13e833b0aa205ec7839329076e489c1ac86510d1e0be42a3848f086200741c2822714490cee13e812f01520bfc1a683c10ba616bc353845b0d2e20cc3f787fb108a2034356835d0afe191c88b85ef07ae138c5368af9168a23d4351876d094a1b7c2b385650cce19ac19d82dd05b21faa2f7c64710661fbc3fd8845101a138c5368b3b168a1d8c28a84a9107a45cc335867d04ea18d2271d28514be138c587457f950e2d3c32389d286bb1a5c41d87d50ff62114197857f06b90f061a6827d025e02a41e0869710661fbc3fd8845101a0cbc30585ef0d1e1a3417b82f90f9e1a8432785a925da1b7c31a8561066e097c192808f0c9a49547bf806d0d8e20668e585c88c9b1f3c25d864c8f9f2c945ad86e38c8e4a12326c6530c9e193459d8b45094a184c78c464da50a297c40c8b028c1714bc2b1842325da2d247858b128bdf17bc30592731522191c271c4a5252d1126323929687830d3413e812f065e18f44a684e3011e05cc22483ab116217246f1868d07824ba4190444985fe2534271816b011e18b432683a502ee05cc31e84490d1a4a742e588db044a4bda224c69710661fbc31e894d1bc60cbc190834301ba44bc11292f708922c92326c6970ff620ec42287d50ac612649768647163a4a145a9462d929a157431e88b3078217221aec52f0932158c2118b431e162c321a6c27d025e02a417f834d0b5e1a9c22d835d0d2e20ec3ea87fb108a1a9c2d7857f0f9e12641e78b5d164e4b2c32a435d86ba15fe0b586970d8a1dcc197862d0c9a172c17992b488b702a435392030b5e0cbc31e855d129a3b0c1ac85cb0b923c3c0b983a52542116c10890390c090d3617f869711761fec362883b0f0a203442287730faa4c94197892d0dc615fc0b58b5d15264ca416d834c8aff158c2bf48bb85fe18f44a684e302d6239445d44e38c7a0cbc271492d89322e945e78b5d1526129495948e587560c2618485c89177) (ReplayFast.packedGroup 6 0x46d40734e4b849a36fa722c63f1f11374e6e99224985730ac0b281591b9930ae7258c2a915739140b288aa9c97056c6404e4598ba056c6124dd382ca05646e94e33866606ca6ffc059027d37962f386909bc7258c09f4bab819e038c25f49db890a24424e0c41f0a81232e4658bab18191e563ca8714936b276c0f589b4937f27042b189be9bbb042c20984c323ca12ec242846a9bb726ac4c2823313b537662d79012858b0864162823c9b9f399402680d11ee136e60258142801b43bc1e2800d0022206a6cac4cf0a19213689f82df109936461ef909c9a9f0e142d64d41859a090a69fc32b0a86151c2478385117a4aea69ec6e51efd34ee34585430a8e0e442d64d2b891e10ba54dca8d0a322a6a691c5250a3e2a2268cc43b0ccd34463fa88489a1b136c287475d8d26442a106c20d0eba0982684d25d0c65321602d8b1498ff1b9435d4a3980de239451c496580d24aec090803292bf1a8c7df8fcc8e37017c38d495b9fae0902023c43b008d255623f91f8927b11cc8fc491388f20e041e148fb82423cb2469c35f06a61b4a465c15f02b234d2460c54d1bc922d63e187a0915705646dc488b8f260e72410c17b0d1e0c8a3e0c6a9120d1a760bd8635865e0c8a2f7c137233d131626285ef0d52037c06d869d123d17be26286ab0c6a1a1c3e0811511a617bc06f80db0a9a15e485047c181be036c34ed0a10af218ee1d789188c6b017446088ab1df6208479590a10ac2486a262c6a90d3201740348067004200548508561098a232c45a851702862bec0f085172605131602e86352142158434c806900ce008400a852502863f142628afa8c6b037c06d90a10af21aa4344805d019a01a4033893d244204d428c8afb1b22487c35f87c103f501764458d2b00b918b62d7806d00d6255202ec8fb00ba259408a83771225017663f895b0d3a46544108f2b10521bf43fa88231fd2187490d864b227e072c31d805c88f718fc42785ce80bb01744af864b0d3a473c2d486351e8e350423d85df041618b231dc61d0c7518b607e862c91f723ec63fc06b00da181c08a8625122523ee47d80cd01ba0bbc4ad8c85244e259434e9195105a1e3463f4c8592b623ec16f80cd01ba0bbc035864b1ced31fe16f806d00d2019c6428c7f1b9249440ac8e1c990b01a403385db1b9e32140ac835094cb0ebc8de45ff8bfe29924a9c0b312a522be2a888ae9a0719048b24b9d8c7a45122eec0ef0bb92dfe2a58b7e91cf154447344678c7e2e720d3c333034d11961249238873f119c36684648087010c1f2837d09ca0e7a3bfc5db0efe052a62cc7fb0dea1e147dd932106a1312617282e301cd0ef602c83bc98730b0c89a4c319b2232340aa8dd297d7013c03e4b67811e02345b34bd5811a024c2354bcf811e024c2a34bc58a1e2a642864bc38d120812391c7230e612ee619780d501ae0d0c7494bb581fe02e25d7c5b1074e17224a4c55112912eae0af8153185524562928527122917f62fe8690974b0ccc0fb90e0974715842cf49499292151c86e81d901cd2e762d9822d0b952e460db81b302363f4a5c6c03302ee4aea22dc45b0af12e1e2928b9897071584884834a96ff15ac88d4b798d56483a5bac08f01220c9a5b8c6cb036d2dbe7508d091ca52db67528eb104ea34625b3c0cb01aa4a0a58ac09316292d3e0ef832296932d247518d1104ee39625a4cb4904e609e46864b499a0609d472a48e782f2239a5a3d06f0a89116e067845a968b397468c82791d612cee02d85c8966f01047a54b2f805a43aa58ac38500652c3e217848f0a212bee5658d531836056469f4acd946a08cc5de4acb958230c461c4ac182a605546274abd8d2e4542558d22b21412a7e165823e9533124c1ea4a978856118a548c55109be05e45488a938b5a151a548c5511292150c21881791f0505d60ba854295171a24901929c944b28946ca4a7b870647c24e9c9d318b24824724425b8452096a53cc1df0a2129d67588e5d04e63a9202ac0552095298607183d493a729844e94a6f822a2202532c2cd047d1c4e28f852516f512f638984bd17812986129824718cd294e25084029483323c51cceb5049a3a1a27ac55b09aa00cc09d84f4946302cc8d34a259bb2055464b49d39cde482463e49c380b2050a4d7c5572511258e08e811f0d21255631186a70c1123964728e6f04a231f24a9c55d21b525262a88540927308cc7d149378d22048c287492d894645c246dc4a111b523d605381b291cf137c2a148e5849e096463348dd895212945b748db872e145477f481185be204245fd15f249922f619f90a29177191c7d648b38a1e42bc28448b188364aac7b8489d822a2272457c17b0a8d228e06880cf06851af618686bc90d7005c0a1929090c315ac78348438d460ce44214531a25214c21dbc32f02e60eda421c64705b624aa41ec7a70f71205e35386e51fa912de19c8703227d12be25b84af01cd200e2ad84f48bdf0bd42f747eb825a132a3e7cbe5069113160f084c48bdf17bc27a45b78d561a442dac5b50b6d1f060bd83228ec70bd435188028ddf191c31a466f879e105212ec2d904b9195681184aa8c9b1a3432a462d8556239a310d1af1015182e19c864725a917be0968fc68b0f0bd4945457f8c4e3dfa2b3c4a5189115960aa8dcc8a5f210c2c344eb8a461612271c1eb06d5))) (q (q (ReplayFast.packedGroup 6 0x4dc95b8fc68c63133c952452d894a162a107c1371f8d007e00f820f0c610d6e31e835a84cb21f46a3420f841e007c2968265002e009c0a1808d011e06b442c915684cb007c30d86110a5a09948ab813110ba21b41d7875fa37a1b3485f47358262455a2eac3af1202051a296c01f0c3a14b428f88868a5b007c013801704ca04fc8a38553229e24521adc559076a2f52132c20f065e4302107c20f003e187430d88830c7a03540658c59075612cc90a8bd4841f007c31885d503c2007c06a80cb04ca07e42ab820f025a4a4419a861b0a5a0d6c477813506a623ca296c12d113e04d41a988a086b70b6c296420f803e083c1ad87630ebe007c21187348ec7007c30e88888ebf1874442435b84ca007c1ad87358c3a224a1adc01f03c218741ad852d10fd0d6e00f86930cc220e47e387fd25b109962ea81f704ca005c013813f003e21641a9861b026221721a9c5532299099600f86ad0622032c00b8f71004e17540fb813f181e32a41a9835b2346361c12c82648c63187443d45d5803e175430e888c8bab149404b452d8d262722132c017004e04fc046887b10a2221443b81310132331a107c0d50196083c0478b7f03f5083e2a887de803f035406580270baa2ff44b4801f12b22194132820f03f61544199886a841f21944a08519011a023c29681ad041e079c438452d90ca009c00b814284cb25a443289410a3203540658027002e242c10081eb0286083e046808f035a354c0998870803f2ff42ea896901aa032c046808f18c621c400f820f121608040f581ad17c6338c09688cf17ba22a2107cbfd18c621c4199801f0a5217544b480d901aa023c8608ca906ae15e4701401f97fa175463188710a5225a406c80d5003e024c046802b002e0244047832f119e2dd495d92a921821a5c47582f3066e0d6c1ab85790ac63f344af8eb31dbe346c75388471c0a09d429687630e6a083c318875f04c9318e2948bfd0baa25a406c80d5019602340138017011e06140f381fb0af2158c67e8dfb031604fc6aa4c59812602341d5839e968f036406a8093011e2d1a61fc4cf1fb12ff606b80d50c1e009c7bf86e718c6024436585d525b61b9c5b3c6c90d962d9a5fdc25104b235b251cc60f2385226613b82751abd17563078d3d0ba919763208f488bab47142ea83cf1242187c44c45d58baa197451c48e1a336350a448ccf11bea062c6a5465d8cba0c3406a80d70cba183c1a19247003e00ac00b808f0d964aea32ec01f01aa036406580d70c1e394c0468027002e0244014808f19520cac6ef86891c4646fc1aa83570cba430409f88e104622fe4449889110f6214432781311a912fe6128825904ae391a51cc5d51132094412b8bf901b2035c06a801f0196183c729830f05de28e25fcc8cf195223ac19b82f50d4640125efc63d1e1e0eac5ea4bdd866a43024b6c18b19e517563078f2f0baa45dc2ea8c590122023c3078bdd18ee3e3c1aa896d0d1246fc4b94bdda30a175662c85d491c30234048863f1c7517565ee88e101b2035c06a808d0122023c30783431bbe42144b6832b0d1231e44b985d5237e0d5c44890c1049e21b45fe8c3f031231125eec8e101ae00a4307823d01ae0354048808f1c46377a481cbfb12062fe41398bfc920709d413b8c5691c3183c62c88e11206035c048808f064a31b43678f30920723ac06b80910052023c3078973047e2f741948325119e1a3436785cb0f6b08943da48e198b232a430788e117be25b44814bdf81ae00a42d786a725bd2f765ef85d917b9238662c8f4511c225b606b80d90cba00a411f8f431941238606b80d90cba23844b68647067232627a2c0d901ae19649324f438bb21752798ce6524a53cbe065801f01aa036406b8e530cb2181a71dc32d0545388e3448e2298db181c048808f065238ec9794c6381b20354049808f0d5231fc35d86c9168d316606580171ee122a662c88a88bab035c06c865b01ae00a411f809318da02446318c750baa25b261acc351851318e631862f18e906fe3cf81be995302440478c5498ef0244047832d06493156195832497f72fec62a827918ed328665485d718d531e60488c7901263284654862f12ee49944b64f2d8c7a44ba792c63d0b91213e2ac83b5109e2e720c0c32d030209ac5fb41818066060495d4f1d8c7e0eec8b04f19854a3c5608180b69df716cc1168b9c89a70ed478d84d312a53bb67cd83789d9707dc2cf49d588ba438a3acc9d5026a268a1dcc6a50771096e3ac825a9d8b1efc3b44d198c8a34648e74ebd866a432275bc26b1f1d39d631f85ca9cb7041c0fd4e4f8ab24c7261cc49718712d3e0ec8b4e98e7158498c4c5f9c9e31cc62f4e4f9c9e09341248e5a9c9f393c1298e749d6b0b7c4f741ed8b0207b2755c0310052008c00d832f17ed2ed62a686d2809301245da4ea5a33a154c02c84f29d47125c8054ea18c7a1742749c55b09f1339e0c6818719cd1c862408ebc8e0703ac03a41bf837e03ec39046b39d261ff431986b30ce61c0a749c849107219c436f4e5f9d26397c75a82471d0d3a4e7498255049639ba749ce57049e392273bc59b021e167a733c6950ff5397672e8cc09cc3007403d4d4799a6351c0c48d529cbb35140c48d4c8eff332c6608ccd0902081c1be83db0efd39561ed837d041612043bf4749807e09e43a485dc9ca7) (ReplayFast.packedGroup 6 0x160c66c81d503a2333411b8cd10bfe330403181b9008e0dfc831878f0fba1edc25584391eba14a42bb856919a90dfe0e88ccd071617fc66082b71992075c0ef9030808f08dc66885ff1982018c0dc80e1199e22141bf84ab0f761edc3c9878f008e0acc1568cbf19863314109828304dd08e60e88ccd01c6033c73083d483ab02240458cc30dda333a0e8c5ff1982074465c81db19920adc0dc81d51976021c11b8cd1039e32f407d8063078e2fcc1f184730f36401c07180e104710f1e1e3847e87930f6484d43c7846e334423981d11972075465d8087037217fc6608063039e32f407d81db19920adc3cd900701c603841eb823987923db42e9865b19b106b60d6865f19b10746669823719a211cc2ff8cc102b632f400781cd03a22fcc65d8cc901ee20d211bc5ff1982109c5f9877f19ae08e4662890b084e2fcc0058cbd19a608dc0ad8cb8846f08e4662842717e60f1c3bf8cd70bfe330406781db1f36332465f8f71056e081c00e8969046d0f1e3aa879f122a1dfc66b842717e617fc66083d70816103c6668ccb0bb20f1a11cc77f19ae109c5f9800b197a17fc66081b9049e0ab407c891507ae102c2078ccd199617641be800d211608e24b4c5d30bb23d4c6664915884e11fc5f9477f884e2fcc209847f819e01fa001c2510572000a11cc0c70bfe33042ec847f047233540ee81df19720c0c664474fa14a10da38ec0f901ea1bde65e800b17e517fe06780e1084e2fcc7b8801b0479092e2138bf283c7076c53c41ad819e03842138bf31ee2006c0d6823d198106b6669842717e6002c65e815b1972075465d8087035a033c7b8804d197e013c0dc82b7040e17fc66b824b0dee206c0f18521130d1bde2138bf3019e334c0058cbd02b632e40ea8cbb056e17fc66b807f01c6174c2ec8ccd081633443328f5f1989197e0ee8cd503b61b6c66445ff82ca2fcc7b18ccb00fe10342098ccd19a203ec37b442799a6444c0b281cf1979105607b871a87cb056c669423b821a1c720a6c47106fe109a030c40d19ad00d623987bb200e47e2005cf730036002c66b8035199a10546688f5120c2003c2908240806b00d403040fd881639847a9406181fa33640058cd7029a003c07e806119b103f600780fd0bfd0536243865f19a101860058cd7003e041c82a8661198900d6007810701c203f411f83cf00fd003e660800b19ae041c0078cd9006a33147cd807f1ee232fc027824b19a6197c3bf840b19a100d6005897c801f33040058cd7020e003c6628035199a01fc205866519a100d60058cd7049e334c20a8cd11ea2332c1be83e50bb20ab48308cbf040e4232007c2c3020e276c177400b801e333448a8cd9001600d47ed8cb8801f10347fa400b998e3c4c66240098392018418180090f363d043a7800f04750026004800b029924f6668830b021632f45f9816519a523ae033810901cd1e761f38cd284ab0ab41598cc520b6330a11ac3d91996013c1eb807c843b0f142ec8cd68433198c662420986aa331a07ec211197e03f400d807b081a087410440fd843a086411280d3020e042c0848cc5053a03f420682098812173207ec219198609cc6698cd1197a160c01883d511d617cc2ce8cd704aa27ca01ac96919820ab408380651ec6334c665837d20c23dcc03f8cbf006a104c103824719a211cc07e893d186e1e643ce8cbb0eb63fb411a83031992082418e8cc292d3245466c82cd0bda08fc00d8f72922b190c4b48cb9122a267c6624915a1aa332c2408cd323f21e747f68f9b197e245415f8a1c922b330415c85db040e08ec66383031229267e083807f0826198c6684969820e25a4668841300fd25a666c81071ec6073c1df8969198a3e6c7b98cd3197e005c4cf80e5143b40944edc367198d267e033905520b233043bf81bf198501d607b8074882b183c08383bf0936267c20a807e933f013c7b9498d87be334a0d5c0890355262e800897d8cc2335a4afc24f048e093466b8cbf17e6198c8008cd090fb176c24090070e9e0f14008814a889b11344ed40038bae21f4001800b1fdd1afe35f8cc69283076c0a8801919a60f7c1f383e519a22fcc7b78cd68d7f257c65e81af0242250465d8cc5038e071466a8cc906ae1afc784830b12d3198c66c495f83763c0c65d49419e0632ec0dd81c5197a2456664810d0d7d06fe0df8cd71217092c7cd8cbe837f1f7c2068ccd21aa332c08480890572018c2ed848106fa3f6c65e8efd199201fc1eb8413078a06fc66842618bb60df424083ca8413082413982608bc717a42f148ef880e17aa389c713193e0f8c77f471387b20f7465644bd897a149c38948eb89fa140c7eb48e59c56311c0ae8db0915305740b181651a59228660581571851227e44f827704e6337a44fccdb04ea36da449cb57137204dc55d488d9a462a6a444c889131a04d44c54889826204cc52841758aa205d2443cdf11b3122164428d9f087e3342442c4410876333a441c01d07a921fe028814490fb0ae4128871690f738446de815918cd21de4e88135133d21c64728a4090db38549098c5090d7092c1288c6090cb21940f581e712f9219650e81e5130921762bc8b4701cd21466c58851183e09346bf485197f6093c604484798be21445fc884718be21445fc8c5690a3317c12a825704963192423c24f18a51f7e084807e8ec7)) (q (ReplayFast.packedGroup 6 0x12fa0eac42305e214ca0e8c61115dd06fe0888f688377374c47241b98c7e173a0d5c6850d0e3e9a0a5cf81169504ae36486c708c611ac092c1050169048619790c88227190451840fd898a2ac207bc47503961e3a079c33306e9031e3648b70818703ec85c407588ae459a01dc03b07de01d2060c5390305003625f800d098619047c440bf87c601d2030c249040e00e411580748007000c0308bf2808f013c7b8400b821603f2001c00b197a000c0234071882606b2004c04f2129000e001800902a10186001800902a2444a007c38311dd003625f8555098500160e091428007000c65c8cd3000a002c007400597e6444c001c005000633641648121059e048c194400380c21d340028003198a0afc6608063024232ec15e8cc30416003404380c1046a1c6405f8ccd029606fc0388bf2817f00140018cc502420b046648123025608da030c121197600140018cc5057a330c15f8cc10416003407280c1022600bc3ad872f04ce05c431782ac80070494091802d000633040308ccd03aa0902030c00319821c740308bf3005a048c09280bf024232ec0918125018200b40618240817f096466b82410be23792030c00501a242aa001c95f0e3a003400280e5024232ec043802f017e3354241800317e6031c66680f30ba6175c03083d481e7031c666871d01a233b465f866100c2419a063c71d0bb633b465f866313163342001c00d00c6048465d808701821e6c803871f1fda000c66685db240a052a001c00d024232ec04380c1000a03940928123005e000c1eb85e519ae0ff466940038e2e1c6c00185d30076335c85d8cca817f08d438e8019017e2fcc330866319ae3dbc66840bf801a018c0908cbb010e03043cd8505199a1e7443e400d800a03940688121197603040108027017e071c0dd81c519aa32f46648f7d00163cec1658cd917e63314660824d0a0a33343ce8720800b009c010800901e6039c0028cbd0616003466c823b043100160068cd9046a048465d81bb000a333c0138021001203cc07380e9018e330403180870182044c01790630e661d3a07ac529086d00160068cd908fa009c010800901e6039c07480c71982018c0908cbb010e048c0608113000a33340958cd5038e3fdc7d44005801a33640638cc10bb60012006c0f30cb1001607a80270042002407980e701d206ac66480c71982048465d80c108f200340dd8cbd00160c2c4c6800517e500364a0800c81eb009c010800901e6039c0d58cc9018e330407a8cd912be33146638355114503d601380c7198203cc1498cd7024a048c2f1865a81e708240d58cc9018e33040908cbb024a03dc12a8cd119b2121c2448485199a33542a48ccf0bb614ac11c81d117e603d40798cc5197a334c1f381b9170a12c47db41d1997603dc6688485199e122466a852b090e33640058cbd01f2331412581d10c0d092e66080f719a2121c66685db147d08e64af8cc5218e331a104c6bf08de034c0d58cc9018e330403181211976021c060801920c61c7c3cd87331fda401c11c8cd904c212342428ccd19a2176c12580110296257c662820905dd092e23780d3078a207c1254261824232ec04380c108de031c660806320c61ccc11c8cd90f36401c06981130032333c7d48cd5092612246668cd10bb60e0482283c504972fcc1eb807a8473044c12541ab824232ec089823904c21ccc0d5824b892e124466a8fa9199d06ae1308733047209540908cbb066e031c66081250246009c016828f0ba617d42f18ccd19ae0a4c12581c50182044c01781ab02e211e4156c529086e333a149c009049e094466288eb17e50a3e32d823884c710dc218854f0a85098611c8255024232ec0e280c71982018c04380c10042009c004906308de039c1308cd504c611cc2828ccc84c7048c11c81211976071404380c1018e3304031825520c6009c010800908de039c1308cd50ea20cdc0168cd120be042c6628bf3049a196c2e987530495098623a893c84ab0084013800901d203dc073848b19a108e601080270012336411c80e901ee039c6688489046d092e10e8cc2847333640908cbb038a031c6608063010e030411a879b200e08e466685db04c23db41e58ccb07ae004440d8beb00e62fca11cc505046f1b6c66a423582460484241848119aa04ac666421d8e5a09ba0eac5f90c021a42061c0c319b212042e980870d561a442f38cd707d21afc37940c181820aa4063c02d0479030e2fb85fc81830aa466082b919b2196466082b919b212446678495199a0e0424b8cd50042075466882b319860ab466282b71992031c06180c1022600bc00c8027253a0c7418b8cbb0a563ea43988737200e1ea42128ccb1bda32fc10386f100722fcc86a82350439075615c8cd90012122c12a41d18826044403f41b980162fcc0888009198206e41248cc7197e44f41b38293051e41fa0dcccc10ba6331c7b0913d057a09c466182631caa18bc665844d199d06b6085807e8013109c5f9800907ae11fa004ccd3046e3344004847519aa077465c81d3001f056c65e4009801e32f40048cc903b6011e1f28cb8801308dc66880f7008e002465c81dd035a3352004c5ff198208dc66880f7056e0022007c5ff001e092a07bc0f701f61bda023c5d303a2333411b8cd10bfe33042138bf3001632f411c840d0812335c6658cd30bae) (ReplayFast.packedGroup 6 0x76408d81a101810b2616491008417082c38983e707be0f6c64e420b841612d41f983eb194512d677b83f91935082e1058ef888030b2c121434f83ce07ac4db41d18a5a13ac1a78af3096a2bac2008add0a2e074455c85ed105220ac41686fd0fd21e342c28a0705be19b436d83488bdb13ac1a78af3096a2bac200929315b914b625a8aeb0a5a2bbc25284a915a63b0c563452d896a2bac1a78af308022b7428b84eb0bea4772275c34f0cb1100625a834f03a21bac5798aeb157207ac29285f10d6a20ac41687e90f1a14b462d8ad314ae15642fe434f869e100456386290c4e2bbc329864b140e185478f4401869e12d457584a908022bbc32986130c962fc48c44401880212d457584a90d8e074455c859109d62b7434a893289d70d3c1da84ea880310041a786bf09d712d45758ad3094a074455c83d709762fb498444018fa20d3c25a8aeb03a22ae44d081e917c22b1c254858b0fda1e342ff863d069e23144648401076a393c77d88310d16478c26a4401896a07440fe8ab915d626840f48add028204cc6a9434f896a2bac2918ac70a322b7484f8ad3094a133c0e88ab903d6100457285631ef21f9c3f087ed140e1bf4795878d05be486c1a7866b15de1b5c27592ce880312d457584010a3218ec56e4401896a2bac2918ac684c30b7c4e441d188022b7413084cf0dee2b1c25a8aeb0bda2bcc349909f15a6129436092cf15de0744300c64b231117b613086f706ee2b1a200c5ed04c310041308af30c0209846d28af284c309844d084010bf31b9c2ae833320d5100620085610e2e13aa200cad3012e2bcc37384b515d612942008ae50ac616143f08f2b24362bbc2bf84bb1e21100604b8af304c2268475c84d7255a4952130c26115e6180c2fc426184c2192c57784b515d61b9c51c857f0bf22b1c3f284a90f461002130c4b515d617e43f187e70fc21bf4795860315e628e497e8ad304c21c5e3518aaa84c31cec25a8aeb03ce098436e8ae50ac2153c88d816b032204b4099915315b9180e3f288250be21ad22fcc4b515d6079c0c2858b095212945638ad3213e2b740a081330bf22bcc34d86030beb20942fa45f98dce15fc2fc46e18ac61b8237bc4b50a462baa379c6a70de5189e31386a7079e15fc36386f3a4a6499490082cd1cc91b062b0869b09d51abe33183508c071abc93b8ac71d862bba29dc643117d13f629d850e89d712d457584eb15e6180c30786c115de189427e46c1896a1b04575460389d62bcc25a8aeb0c062bbc0e886c18c9614946f0460389d62bcc35586c10b5e480482786028d8312d457583cf09fb1df456344eb896a2bac27e8aef2436212c3f4865f0c522b1c25484ea8cbf1aa435d86c10dce0c3227ec6a91192188c2d7865f07a213f435d86c71bb21644348805b1515197e2d786232402413c92745ed896a146457544b58cbe2bcc37b84b5158e18a463f44b59556197c5798d3d140e1a8c25a864b0de512d625a85610dba212437e85ed0cbe2bcc3728fad0cd2128c16f82d915a62ae479c8a568def197c3548af28bdb197c57985ed0cbe2bcc3078c7e8de7188c57746f18dd2155c199888f043119862ab8fc08cbf1a6c8cb8a06896b12d450386e521be2bca2fbcb91054d1006321864b15de281c0398401077e499225ac4b51572181c4d085f70cbe2bcc330855315ba050409986f10bf2188c6d546f18a3a1afe5f08ac68cc312d455c865f15e6181c4d08e770bb62b740a081331a7a198428e8629158d198650385f9102e2b1c03f80731835176e85f85db228d197e3ae85f78bee19662f88af28c0f155c76545f78c1e1aec2f6c6a7140e185457744b5868a12d430785f115e60c347c844b58bda17dc25a45ed83c207942cf8557134112d62f684b48c034b4c76181d08bb7133c2ed45f7893617dc56e85530b3517fe62d8a568bfb190488a45f789361a542cd85570aaa152c4d08ad315ca04cc2518ac722d617da2fccaef0ca6192c6d645f7a09a147c5f08af28beb1a5437a45f18c3a281a2f6c2df140d082e1058f04891b2b145578aa1091a27ea2f3c6470c962f6a0acce2f1bae056464845e58a9e18f421583a508d5122e24584c28bc71aac28745df8b52193c2ef41758aee05d2285c6210ccd0f161e2889f19b91136268919d0ad6433c1c2844d0a1641e42ce45db8b364cac2cf45d9821a08022ebc50f023222ca2c1c64b227e34442ef45398c2a110a297c6e70699131609884ca892b1a54893448d86722132240c6932031109e28c8426860f1a94183447f901e11f63f983b8884f148c53b86290af622321fec6470ffd0f960ac815b17fd0f2e2f68d40878f0eac75043c5812a227c6da82791b850dfe04a827516dd0ca601680311e5a243218bc877026604c456d430b9eba105c242842e85e306cc02881b0859f015c02981b48567047c94342ad890e1442149d069210a0c820c1c11b0305073608d81cd03050a3e080826780a202da130c5630a5d096612c8261188a0924707426184a6091c62142599c1231041268e0684af013403e425584aa3a7c7358249196d09564358c7504ae3942125c6c908d908ee26c83d10a1d08e6017801d027d08de11b89cd02622b5a11bc133026a266a11ac1cd1cb508ae618822b1a6e058c616422b82ba055c60742198dd20ccc89d420b8e260fbc65242098c82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c0ba43b18762107402584fa92830cb415244f9896a13e249ec4d90b6d24ce2528b72923f12948e8491ba60246722edc5530bb5245e2aa85a4922b02cc2ae81b292171ba40fb80f28de307dc8c986f10c0d07e606980e303f1241e483890b087a10ec689490b9d9e110468a49079a2e3b7421f8ed091ff30ac71041a3866a068a277d06d053d02ee08180ba802b0054277484d802a2132425c0151095231600a88c4896b005425a47cb802a1f2a38fc0150e3d1bc600a86f08653005419442b3802a0aca2dac0150b6916de00a85b691eb00547ff48cb802a32120c0c015030122f600a90d090bb005442e48ab802a488a44ec01517ed225600a8c489103005469f486d802a30e230bc0150c2d180e00a860290ab005458a4847802a22f227ac01509e912be00a84ae86bb00541ae4835802a4a72410c0152575204e00a8f2c8f8300548e5462d802a41622b2c015226914ee00a8d2889ab005479d4499802a43b220dc01522210ea600a905e81cf00540734351802a3cca019c01500650bbe00a84d485cf3fa43f8426f83ca0d42115c01501c62eac8ef4201a2e619e498341a58c824a6a0d1c64101660a9208fc123201104561978821115d03f631585ca81bb0cbc8aa406b8b761a42034cc5b09321fe2033c0151d5244c4135883480470a3c0d1813f0282047c1d44021821a42b200ac0dd022a0054010862d122d0086011837701b9005600a80dd00461b9c2e98be10349005600a802301ba008491a814301fa01a4033806b2466215456541a5822a481a06ec0dd01f9037e6b68c0d0492357a06ec3110046005403480670456008406e81ba80d701ac9198d7a81bb07dc09f40db8a9a4572066c5651b1101b66138247184900960b1815d1a69008e01182ef004a069202ec259185605940ad88ab048e309a012c6290629008e036811501b6033403480670046080490b8025189e2bec70987c104923832012c05d245e1494354891e8047484401180db019a00940fc8557066a42842ca8ec0804b01b403380250a7601a416f8c2b18890096011806d034a008401280dd02aa09bc06f8d89206e23ac18a426f80da045491f40dd80d601a47258dcc804b008c036853b05be05740b281a500d236bc20d8314804701b429d80dd019a01a403382e7113a0b5c6158023188a36bc0ae8e20804701b429d889d05ae033406e82e701b6019c01181f9004a204c0d180df04de240a06fc06d00d6037c0ae8e59049239ca06fc06b00d236dc1248dba804b036c06681f9065e30cc0d2889d019a037417380df00d2019c012801500460c5431689af0c7a02e4218826f0cae246c699890285df008c00a82ef00da01ac03380cd01ba0b9c11888468f8306940108f0d1fa50bbe035806700da037406682ef034a14ec03482df062a106c43687c11195106e06d80cd040223ac0fc44198c7e3af2036c8f5022a01b44408629112901b647a889514de01b403384190756106c06680df1a7a130247ac1a50d5a0c52477c64503a123b619a80b30c820a9a475c3350c7e26ba472c553187d069603480670376036c06681f900d2019c1158199034a01b4328868f0d12143a3e0d23524411c0632286668c9b1c04182453b8c9a01b403490a119061584915853b0f811bfe1298c708c9b23b403680692142320c2b0853b120e18a469e453b8a7649ec47f453b80da01ac37f927f0c1e14ea304c1f311e909f602c827c825f1a34344868f0c1204bc32648738c7a0ed42ac887291c318a41d786bb0d8e1b244b548c98a720fc433448c59252488a277c96309de12d245fc5b11fbe0e9c2e742118b6608442e5489f887a2072448c8e1112206340c38ce491331ba42cf488f84e63402446c32d054d21f6042808b19d500162c080048d67191c3594877865a0c820a6c62f029921ae238843d0956408c04f484d89aa13e2151c2a30d8e1692425c691106b137c26e803290633bac3318eb0905327dc16d8a208f5342f407287a88e33152c37284d70d5215ac38c850c904b1184871481b8d2e04dc22748198c523e2a40bc49108611ffe0439046800b11c407d800520a51f9e06780e309851f8619583208e431c847bd47dd9132000a3e5d29d0ca11e6e04482ab0f351ea608884c2884f109c544479f9426285c28b8a0e8f3b490c521477f8f964132229c77f08a62b623bfc5230a322afa3bec52326150dae29181eb05be12a41b5475b87062a623accf511bb91d560f48e708ea71894929471d81e21c721dcc5a907711d462b8859e8e9f07940c8474d9822057469c473782b63002399c6d10d96121c7d547318c4634f2397c64723111c8654c8c828e33167c0e787188e3f119c40c471d887a11c437c47199cee07e42cf4147899e3d540a3471782d201cc52147138eb204cc0988ade8e071a5434b89fe8def147c5c346d7856e0ad4736434f869e2d8c0f289dc8bbf1a842ef46c18666264235fc1d3216d17c601685f088f311e461e414d88760532303c6e90c0d0f2623983c88d6b00dc381466d8922410229fc02b0a7d0a3e0d1828e839b06640e64659899e3a92313c10513a9088e17b822287b30f646014617865e2e32301c4d7129117fe34b86168beb0e2c92045f180322a422f6c157158114fe00b8bb88a5b153c54b41298a7e04a2052c0a5238d13ae349869715cd12d602b8fce8183) (ReplayFast.packedGroup 6 0x171478d402191da00840d143958c4a0e52256c07f23ca476c2564513909e2e7427dc13d027622f227ccf1b10aa044a266c07314a512e6254870089630f746474463826604d44cc420183ca0802115c0e1045505f6013817c889716bc4b44067a36e019a194c3310c110ad6014832881f703ec15a41ed81f607b2223c3cd102510a6374866081bb154406e41ab8c5206aa210c10f0d7d103e01785f0879b16c451343b1810e21f21bfcbcf11010d4e37286bc844700a411142dd8c461bca166c2d106fd030e0e080c2856b11cc6c841ed838207b2106c2b5041909ce9578964830331dc0c0424fa55e2272100c1eb1339025e01783d114ed007e8308eec8017184430e824f142a093c00580970c3a183c472801f141e08044fc401f8016025c472801e8017184430e824f142a002c349824f059a025c76182dd04e60ec449785610dea1f141e786ab0a260d4c5938b1f027207421d8cb0d1c6e2a8a1a9c60f012e133432186ab079e1a4c166824f05ba002c139892f0ac2144c34988330fde1fec411860f1f8a19dc3198423154e080458c42dd84e62aa49738b1a859b025c166800a849f025c127860f07620b741ca8012849f183c04b86110c3a0ec44ea824f06a50ec6005809707622a4400f8dc48763002c2ab861d012e0ec461f89dc876328fc4ea401f8c3a025c307801f0a3e27721a9c69f09f64c1a166c55b187d007e26683cf059a4364458400b803e275416e800b012e183c2d783cd0aa60d4c0d583b11bc50f3600f861d13f227fc28f8dc4803f007c04b860f0c221874127801f05ba025c2a98a8a803f007c30e89dd0c3a1844207401f8c3a007c26282ed1301007e30e86930c1e25ec507916b003d0b7616e83cd13a90b7616e861d0c22025c307824f079b025c16e8a650d9a30fc04b43c78a9e19042368463016202ac21483c685bb0b741e682dd0c3a280c28b89fe879b18746e289f8878f211c0c042dd93160b74761809685bb262c30e800b012e183c16e82f5101219bc1ca8393078e28d41078984878f1a4c28b898113de247c51542dd8d5a25ec3cf873484e7149454b424f875e09cc50a401f903629043b1400b812e007c1d5860f1e4a16cc1e3863d0016093c2ac84f8849f025c00f84b3049d007e04b801f0c76184404b83af0c1e0b7413981d1059a3d3c4f98ae885bb184404b83af0c1e0b347a78b2516562cc44918b1284e71a4c36282f50ee6272417d401f812e183c00f82cd13a9007e30e86110016126c04b86930c1e0b3400f883b10721b1440484cb0f661bf43b992c904e627844e389d1131e191c272866b04f2112a139c5ef146d007e3078097059a007c308800b093626b41398b30859b133452b82cd201909ce34d869310721bf441d87c90f6620cc3f78f2b0af618443078647121e0a14335911703960abc1398a5d11b22c3416e8099088e108421180c884e7206c1078763044a19fc1c986ef0a4209cc531401f933e403404b860f099a262a005c097079a183c31f85d5001612c425c86110c3a007c1ca8a37081f261c30d8a14803f1874308863f012e007c3078a050b5e1c7c423817c879b002c19880970d5a183c1ca898b099e427c8a78c3f062206ac2eb86c9079a25f2128c1e70b15093e761898a8017025c3078ab10016190425989011315002e5588653012e1ab4307800b136e0c3c233863f048217544cf81fd0c3242f47178e111c32093c4d0400b9562275450e863f0c1e119c196801f00160e4c2e485d10d1a16c41178f5900662aac7bd400b812e2ac431f832d0c1e0944005840f0b923d6493a42518d5a2ac404b860f08ce090431f830f065a007c7ac82510f82101426d85090a221a24555c14f1e062aaa128c6531dae321c73d825113412ac604b860f072b0f3c23385af072a295a555c32d0ca12a6e0bb803282fb0cb40178019113a2084134817d01cd25b672e8ce712da37da54bc51f163513e627c82309523156c545c6ab079e133c2eb91468a2705d426b88e70a2529e60178a7789b222ca537c33303de078c1ba4a578d56470204bc0971321186e17a820e8bff154c7c443098c8e074204bc6930d8a1dcc1848097044a4b2497240978c1e025c2d7801f0a420eec1d385fe8613186c1844a518c821d1a524c5af0d56133c32c8f4f074e231210cc3110431281e2d78a068bff2a2c3184097812e186c30e8a22812f147c04b4201840217fa520c22514810806112820094830e4c29042018a420e4c10047758ed21dd47d14a3f8d3e0bd409a851f234928e60fb80128c0b16d430244f5874e13d2518c3351d81289e1d28f24943f040c13342bf848a0afa30cc8650c3226324eac61d13a9287627d861d25ce27724dbc61d136d262e30e898a940f0ed479249c9844a27224fbc5570dd23eca4f9cad112462b8a4e0c561138127763088a3693b7152c76049d58c2228124e4c5cd0ba21a2c7d244fb8c3a184427d8a44936f184450f49a18c8e184452442bf847e0afc14f498b8c22262c522499f81a2039426049918c36289a4bed1591f861302245d0d9091513e600c83bb12fa183c5d7801f0b921a2c34284f8881310246e79200931b07944da498b940a261c9608a3692fb007c30785d10b960eec45e496b84ae2fac2e84901876a240472749698b621c824afc0d301c607fa4a4c54b0da513ee28b8a3682eb)) (q (ReplayFast.packedGroup 6 0x2cca057cac7153a02bc171890b17ae09a48e68bb106620c940bd8bd112462f6a057cac7153a0cc432980af019e038c0b981ef15462f5c48a8bb10982129425740af958e2f6c10c80af0d1e04545eb8a4b083e22ba057c115158e2a74198897306420c8c34e826b02ee2f440578bb1084607543748a4a815f19041ae80af09f10756563869d17a22a74198832302d604544b9842303aa292c2b081f706a2168208acac717260454071817315462f5c3f384a90cae12be54e8ac702e631541228aa317ae1cb43478b330bce3a6477a83031bd607748988f170ac62f4208acbdb172604542578a4b958e2a744b98bd71f622f442a8869d02f61a3c19491310aea039a257cac7043104565638a9d166625cc20f811517b62f442118bb10226126c2578bd714962b2e35185631175292e30f8a4a958f0cdc2f38ac6915f2a744b988af17a2248c5d8835d02252b1e59986a315e21a5c42049d583ce2752560c69715e12a7654e8af10d2e2ccc37a8fbb1696292a55cc67f0ddd2ac62ab86e914612a8e0fb85570666242c0d9810305e21ba47608a5d01712a16284851109b606ba43ec9b1026e2c82426ca3315aa08a454247dd909a1f7443e475d803642ca097c94d154500ae015812f0eb92aae3539256954718f445e903b0c2d2a7e134826b129a12bc27c49d58a3227522d2c4cf0d523ef440183a70b4a175a12dc61505b208cc12d8b4a952f36145f28f3c837b06f46ce445b9eb2116a465c22f045a00ca093c691042e049c4654a9382024afa125c6c704952a460db81b3023636e2545c50f0a22135c7c649b58dce03ca497c9b5125e079c5b04409881246f2316c6cb0d8e0ba481a862d054923163118e74889f1a5c114844e9153133c1d383bb1189226634b844e907b14e4762919e879f0f3c35585d6887715ac2a58898884b10ec41e84248e6f112c97f447192c63f4a21dc471087620da232c16308ca057469845ed95f622a439b85ed18451cde4548737180929de16f82d914d5298e5318dc91b96337c1cd8dc694c7056c70f8cf51c360e6c70e405d80ba1982512c0e520911d36512874d02c6055c61748778bb20384812429d858a390c14e42c1858221da481cff3120601fa52ec63d1e6d295e6c98d8694a70ed4750482f905e2906364916e947f192c18b4a278b2607ea2fbc3350bed28761228a9f064127ce2338033045e111a4f7c3bb2531278631f85b3045a173a177c68b1e3a0bba4efc5631f9641324c5c217131506962a781a493ab27548b149dd8ac23eb24eacfc92099160e350858288f70ed423d491f8c26247a4e8cbe922e1162e1da858a936f12a44db49c98c2a192c4e3d17502d926de3098600935b279409b8bc6934304dc51d4993951a04dc4c941398f8a04e2423c84709751f7600187dd04f2360a4cec16b1c65266625d8da2931f1b1c3678378931b156c09e827d1d25188631087f89317087c38d497d84d63aaa4b4c0b3066a15744b88969036502be2ae80af22d125b60bb832692d3046c4e14965a52a270c8ec495f81ce0d748bf49499e06054417c8634927b40cc6d981b091c34b240e8442d8a523d72208c02b0859084e2a68212835706ac470440988221022497c3451319008e0288022846f061411b44cd872e133248fc64b237114b619a852c90d703c443544fb8d1613ec749490f874e47ca27acf1d09e911ee2ad81b909f611ea290c6250a41240e08482a692034bc441148ff89464c9c56148d98c7e0a9a45ac6ab115522c63748948913b3e541aa8320905335c460882491ac10b9e41482df05cd224672180f2910f19145964885975a14645cf42e785b229ca159d1cf05ce14e205fc033056604642864039807202fa43ec7dd1ab91efe3df88328cdf19bc43e81eb13bd220619381d7030521f633789b8909f2e545bb84231711075e19081d7064d21361e2815512050f961f2923b04f223fa425c95f24d9211e951846a90373ba4716815b1ba9204e07291209013136485847c98c8e492a3d9c01d0062024c42584328e373c6414f46f39e421bca337c1e703ca2d92321cf0320660c8a301c1651c5910b60ba842d0c05169654c83d507a31c6c286412f87a204ba2cfc66f0c8512262d2859f0222122425f479f9bde194c12a41d983b2144235ec6bd17e91d8e1c187248ebb2de449e80328e6b22144438d968e3f301c1238c08855b3dac15684be8e37038c7f847018952128c51746ff89e61b342e741599bde05621f2cce107ca33ea379cb77094a2e3a35fc75d14511af6448824912d910b621680e68d3f3a0c0ae8dbc8d2731ac1ed8c6881d7105438d80eb1a2d19be3378c6f07e63a32337c3f907d631a2330c661247a31741268e588cc339cc37f8e4c819b198412680cc8cc335ec0aa8dbe8c8731c474783ef1d2d18ee6388e8f07ba3a52317d03d03f50fd663d8cb50c5e32aa1f6c3f50c760fec1f68c868c77323c1f78ed48c3b18f43a3461b8946186a1facee519160fd4768447f88fe4bf230dc3970266100c45a84ec8a5b1544760421389a214b41c28546812323b48e68f1b0226084c048805b070a185a30cc091011a461a308c55102f634ea304c84f076a3bec117884c8be3024404682a4889b11347a745ef8c56119a2eac6472371162e31e921d1d4114b62688a9311811496005875c8a3f18f41d2852c8a2f) (ReplayFast.packedGroup 6 0x39ec34f839b057d00d607d80cb01a600ec06880351c2215940038c671d060954740869f02c635bc08c85070a0a13fc1c384b5007239f207dc439051200ea01ac35f000f001c73e8e83020e384401d815b0a0a36f2003c0ff1a0a3a0c01d82551d0200d473d8007087210f46a78e7e800f09547408473020e3844741803b06a203ec3dd87b9200e1e9c387800701db03fc68281071c2203b46b780e9019e027408d8185031214a4145c1831bf900d60838e1101fe341412a8e81088200d407d40399cde392401c902b0bb90a2612a8e81087a39fc2208d4f1cf5046e07480cf01da027423c811a807709547408e85007601962be8e82807709547408e8508ea0d441608e7d007634140328e11020e04346338e6f006e02ac73f843d06ba21ac1698da08157041c6338037021a39bc05582551d0211d41a880e9051212ac6d087b913a61c3c40e827104ea09ea144c2551d02034c21c844105150196042806504aa3a0423a835101d2034c14480c30f6e12ac21c843d08820a2c73f428981560954740847506a208b463381091cde0abc1558e791cda0a243dd87b9200e1c3c16489131cfd0b2612a8e8101d2034414985dd1c924404138831d088e0282149c4390882205c1c28e7a85130d4412a8e8101d2034c2558665087210f474382c91cfd02ae744834f084100ee1608e7d1d0a00ec7428e7f0702040470881c1020639bc03282551d0211d41a880e9015639b42cb879a815739fc08180ff04aa3a0406880ab00720a24880403998ce274c01c8e4881570e0412a8e8108ea0d44924403b820639bc12a8e8108ea0d44074803b0e0a1c2c3cb8783015612ac331837b0872205c744403b820238440e081031cde019412a8e8108ea0d4407480d3007612ac332866308723a1c74482c91cda1e6c149900701550b268f088170dda17a43d9429381a60df4145c9111cf502ae1a882551d0211d41e1403b8202384403282551d0211d41a887bb0f6e401c01d8e31018500ee0818e6f01fe319c12a8e8101a60ac41558e891cda00ec21888a506f60a2c40f85d3052500ee0818e6f055639b41588e8901fe319c12a8e810156115c1648e7b13a600ea160c2c10841111e0c48dfc884339bc0868109074b38441afc22d18cd0b0612a8e810cc6199474482c11d0d0d76633803700be39bc04282551d0211d41a880e9087a21ac25582750f6e39b43ff80f71bfa0c7473c435184aa3a0474183f907d60f7c1fb8c671cf639f47438109001e39bc3318e88823735bc08d8e7e869f09543318e808583034c0689090857f141473e411b830a06246fe811b0a7909ee1648e6c84ab042c633810f1c2208b60b28e8282bf3844633887b02be3fc46b741a38d4a0ce4325892a8253278423386291219044e05682a680c300840968873079a01841178467022616bc42c88b4822704b443980210c7e297409481130b9105f623189bd02622afa089d01d062e191432986850d76044a094c021025a21cc18b817d203a191431f83cd10b227cc030896b0b7e04a432984db0d22048c65b81551be505f630a861308c60242094c021025a21cc52e901d062e191432986a9022712f438989911e3d018631f896b08ce00849298ea114a6018418b901d065a1b4c15f8461054a097c3298a3f260a09543fe8703107102464c0813113fd01860108a53028239d42d38ea10c7e494c4b5846704e2044c19886d314ba17c404882bf08b2118422382e5054a097c0d1870302fa0184116897f130a04a46d3422d83ce291c101c647230505f68548f8702f9068e3cf861f1ad2307c1248d7e8227008452981411cea1a34750863f24a625ac2338271065a445450e8a5d012211644138113144a01847af8865069e191412a412992fe184c4c34113828207f418b892f00c3352c6a88d4d180a355c1fd806081231b4c23082a6804319740108971066a245408d80910346134c7e94091812200844b88335122a046c047811311960e944a9831f23d1044e0108971066a245408d808f0226253445e81b9074a09ac0194113866a00840bd8914812300844b88335122a046c04786870d121a146818091088e06e435b83ab0b6e18aa048c02112e20cd448a811b011e232c1e686b701661794048812902e62a7c37540918d0a340c344802112e20cd448a811b0252068c8e6822d09f20b0485e402180420cd431f8f5b016618fc8d3802104f6044c07281f1025228941a1809082270cd431f820324161654033402182524cb409491ef022600841e683508227044c087835c86a315745ef835f025247bc1a88436804304a4314926d0a2e00821afc129119600821a8c1290166157419a817909be239c0da842103a604743548f1b0bb21a442df88ec825312bc1a8835f0b8a254c78d8485025207cc0f7889501ce09a48e6412986be0d442e28953045a08bc19a8971122a046c09491f486bf12bc2ae88ed08f60d7c4b88335122a046c059855d0c7e05ec4b2435f8c7e43121a8c4af0aba0cd431f8467079a27cc1a8801908f61744369861706be25a2257c093019603648c9835c86a30f3419a89f306a225c408d891486a30f3411784670aba18fc1a8435d8226254c1d584c286a3234c30b40af95822f6c0578b6910663cac3718b328433108c35941d58d2a4ae208ac5590c1102be57886971f0202bc4f18af12342))) (q (q (ReplayFast.packedGroup 6 0x177a055c6950d2e2a92050c13302622a9204fc1b305e20046082801080930124548409b865609a419f832480cb08cc00040619ace35f41248c1c80bf155494440518946180200bcad900a22a2431f8b1b146a005c566805f00ca1b9c1988be116f601cc04d81290482018404ec2571205026e51a8b1b00a22a245df8017177a00844e78131107901865cc8b7b0976128c63740178136017c0288a89002e18fc2c88dd905ba016c8474017946a026c5bd861f00ca017c3538051151219042c88dd90c46017c3738051151219045bd8331146a01cc030896b002e307a04dc06500be1b9c2bf4065963628d45a882df06722b640288a890c7e017c14d82f5044a0d246ec8787177a2b343bc830680bf14945e0405196362b6451a804f8d2e052a025c64505be2322023c3391255011636786c7131e435c1b94043865a236201fc525015d00f63258ffc80773fcc2928039815e00044838a3304662c5a01bc8cb002500d657c853916b9005e2df84708023117c104916c800f0bd43ba919e8003001c708801700223a040038e110002164c7428e831ea239ec01a841308163a1c73e89550f321e4481390611ade010c7244001800e384400090271add000674180111d023d4473d80071c22000409681571b7a073c7bb874b00721b242ae80371cfe267c47a40379d0600dc682843f0dee41f44424039825a001c7088e8302ae36f47bb8001039e252c01b8f03036900de0038e111fe600da008c0111fe600440038e11006f319c0328d6f0d3e01447c94011800e384400080111cf6011c00bcc671d06058c6b790790d3d0046000801107ae0fbc03f8c66802334140038e110022005c01b80d7215232a48124037800e384401e8c6700be1104854803704e2433438a8783106e15ec43b803920ae073c34f4039800e38441b2836d04e243343868e79007a07bc44a80390dae0aec1438e890da6069c4368491033635bc7428e7f008a37f201cce7901e2021401c4037800e38448548e79007a319c02f80f1010a000401b8185166e1c3417582a9007300ec3c74037800e38448548e79007a319c02f844101e2021400080370f721edc3d382eb05520af4161878f01ee39b474481c9038a3a140a68dbd1bfa23ec73f4037906e15ec31740178022319c7378d05002e1104388881d0bba198c13882751c9209ec744401798ce0e4c80387090d6a274c01c8d6f00ae005c1e48e7d0d3e14048fa40179ade046434f40119a0a11040208037002e01340258e491ade00fc0278e6f1cbe17743a487110022222a027c4410082001c708803d009e1e4c1d084e51d05013e22080f1000e384438887bb166e12ac0c2818b0af608d46fe403f800201fc2068e83073639f201ec47708ea3a244368e84800f00041168c67000e36f40a98f851add00de0008f70800f001c6b781611d0500d6000807e800f08b463380770003046c0278e85000e384412a8e810b0211d41a880e9010a026c25587b90f6e1ef43878745006a07b404e8001007e00dc0618e4918ce3e6c73782d5014100d601e8d6f000e384401a80cf030a0624145409b84aa3a04220809b1cf500f612a8e81009e3a140038e110b0211d41a880e9007a06340768e7b0136195404e409b806a095474080d3087210f40b78e7e800f001c6b7810700cb319c01cc1631d05001e06780d101a61264682810718ce00dc0868035009e3a1400386890d1e0d4412a8e81019604740e68dfd038e00e40328215096a0dec04d8871046217141388e7b088243343ca839c8137001c06780d101a612646828085020e319c01b810d1cde0954740804f1d0a11d41a880eb055e0aac73c83191cd9019606780d101a612646828085020e319c01b810d1cde0954740804f1d0a11d41a880e913a6392435a80eb04f21c1c158870f1d12227c04f82931cfd00e60868e6f019e034406984991a0a041c633835104aa3a0402b805913a6392473d86b504f240ac8664035809e001c34782551d0214a401a80391bfa150c36686d10a9e01946828189031638446b78107021a39bc04d805700b2274c72482a71cf609e422089ec8137001c2948035007237f40328d05031635bc08e804f1182421a032c04f000e14a401c88c11bfa00d40c281011c22061c6b7811d10fd00e606780391a0a03fc080815e807310840038035030a0c7c7368089063639e436b804f1d0a072c16882750072319c0838e11031a35bc0258f9680730954740804f1d0a11d4003868d0d121a3c1a880e900de017c01b84150e3a1be44e98e7f0882049c73d403584aa3a040278e8500ca00e4708810d020e00d4682804f1d0a026c062835d015639fa04dc0e904aa3a041a8804f1d0a11d401a8d05007238440838c67021a39bc2b480370fb61f64384870f0d6a0b6404d40ed8882195459b404f81f6041c708804f1cfa1414741815b1b79013e0278e7b01fe341402082551d0211041e487990f4e1c3c07640fb809e39ec12a8e8118ce03ec73e8e830736046e01a8d0481f7141434f404f9d06013c63381650d3e058c70890791add013e00386890d1e032c02780fb0a1e0e0c41a40fb800e1a2434781230a0a22ca01dc1c5039237f47818dbc80733a0c067816102b635bc7f88dbc806b03fc08083a4800f3a0c0038c67006a341408081651c2100d60038c671d0600ec12a8e81006a) (ReplayFast.packedGroup 6 0x174c37386a90d7628c42d2802102520904199863f013a03cc28681a903de076c4da41a98c7e3fc40a881230d2216f4153866101be06a40e9c16104b103ce19985d30dce1aa435d852d004218fc04e88eb09761694094824101e6038c2498497040a22cc2eb81231f421a4410585bd027237bc33080df0466058c63a40f38a5a37e42bc81d301e50c6e6bc80031aea0f646b9430782321c844b141f38d520c6a026c04d03a1061e199855703ee10a40d880711e0617b20c2c0f31c2e0cf40b0900f1b0101362e983070dce1aa435d860f2362194c3228185066e0d5c1aa804d030e08cc1dc8e170fee056c32641878c1e1a840b7819b0a4618a4550404d9d3a3b24123824d1cd232d4026883e830b19142e98653060e1b9c35486bb0c1e061407982d103e63a7411986a102de061c0cd880d10163fa479591cf2436107c2b085631d722a9a0f9c6e7030a03cc16886a90d76183c0f986070852158424d86a111750cf670b816518e907ce322860f033614640f9431b9f7a133c401840705a907ce2d48669101e202c3f98f2b093e110c90d83bf18e62a920c2d1b10c8a174c329830706661b9c1b381ef03e607dc0c28e9d1d92091c1268e6920c232d20c2c949033614642e98653030a1f2455282331b822a9411985d30f92194c0ab815d06363e146c041858d52156c7de84cf228e08140cc818524150c6e2e986530f922a941198c74860f1b9c35486bb0796091412084010486390c00d802d0062034407289b512163dc40d7895b0336135c2678437028607446998c3507ea055c28c87c918410b8631d869307e60f9c74540cd8802390c1b84025804a48dc6404025804a0332129c071021e17b2036c0df08ca0b840ab806c81bf037c38f8253049a356a170c465246d0b7616c82df14e10b5626785d682a7298c7108dcd02a63622169c6e71efe06ac5828b110c4612ec5098b2b094601cc35485a5099e26ac09882c9183208e42eb85eb110e32c2164c00923b613da161ccad23b6368a0eac13503a90b062f98e34857f1b94314830d0d85012e30a804a857b188c01541338a46147400b4091812204cc09a897882ab32b46f481551b450aee02c813f0b76258a0e3c7fb108a1e1437a877906724bd41a582e1038d0ace8a386c920f90ac62ab8a30855b06ac2d242ab8efe467a154c13313a90a762048752853738d414e42938c2612e2145c5af118904561ad81148513148c266428786c2227213dc61508fd09d608782ac84c3147430d422b81aa08aa12ac131262508d6264822d013e14740b5853081f7155c1998f4f0de20c4469e85c1251100ae2d7863f08ce03ec01588b4845b282c4fd82f5045a3f1c176812d12de288a118c7df0d8201fa116ca0b13f613144bf4209a28e1b247bf400b9452002c35f41ed865e2dd454d82c683972d0416d8a7e829b0cbc19041398272053457f8a0b0c1e2354468869721be1fec585880d108a188c583864b0c0244fc90d8669094e127415781cb05be0cf20a6c60f14161a5c0a689a50412188c583864b045a296c0f6881115e908b634b89c683db1b9c198861d160204dc0f642098c1e2c2c4809014829b00842ae863d0a4a05345854139941604e4585869b120246520f6c1a506622c0c5288a5d16022754582413994161a5c09c86e70dca2bd458281eb04c104e65058697027226940988fc70dea1fec41c82f31f7621143fe8301044a08a452d8b090c7e0cb49398dd9160d04e609c8d3d002504e634b852d1606106447586f5160204e458241c785ea4a1478592f71f46120c0e08cec836b16a48c8419b83a2280c0cd8aed23322aa20cdc1c70dce08b4501834d15d2191411681ed036a066c0948aa9046618541208208845b07b40da819b02522b3c55486230c522ba412088ff0976280c32282330ca63a620cdc1ed002e1a540e38aa9036a06945708a03099208b4307862303362ba43f885a90d4a08cc7f48683260a0bcc12f87e1066e160a116c1b5140618fc5548467045a164457482410c8a08cc30a8208845b06d423381c714062aa41d58ac30c3e14bc57482410c8a08cc104c6531d3d07b60e386e7036a18fc19881ed0e8e2b3a0f6c1b50c7e071c19886e7176a2b840d58ac30946108c0f6839305fe1ebc3f98f7f03372aa4311819a83db06d431f8aa90b222ba41598a028337066c50141c7956e2aa450181c585be182c0e841b58a4a2bb450181c5036a2adc19581c70a4a2bb4373830914aa280c16c8669101a399c00b81ab0c3a188c5618acf0976128c5f7892c838f280c57486150612074452a8aa90a721fcc407816c836b0c2452a8a03036a2ba430a8069002608020daca030a4a2bb40da81c58c3e057c56141b594aa0c24501852515da188c1a282e905b22fa44e341a7874646f20cdc53915d1063631f85ff065a29440c683af09761bcc2f3865306223b9a0c6c32d0c7e2ed42ff85f113c2173c94c82ef0d1a1a148a786430a1a2d3c102412b825629720c5c3cd13e506260af8b8a830f191c334418589a215342a38455042505be2148607093627720afc6290cbd053619792890025049e3339189101e19cc23e411b87e214e2082c057216903fe5dd851d171103ee59d85ca81ef03b47ef90c281e321f455640eda18610141c685ce81d716c42e740e986824832062ca830c9e2a02061d2ed1a22)) (q (ReplayFast.packedGroup 6 0xc94191868f024622cc05e912a80b346c4021835506c21aa431f894100b23c0c13583230d1e1a3409188b30372018c53d4059a36204b43ef81428087010c029812d00ba01b47fa832b00ba016402986e7241a0c7418c80df00fa006c16340df825a01b202ec6e700ba0cac781802d02460b1a02cc0591e06037a035c4db00d613da06fc32b064e047c1924059825a1aa402c88891692055c1e2406189ae3ca202cc4cf09ee143c3ad850c80a704b437382450436090471a82431c86006c016803101a20384072807d004a054414d88b70fba2222002c005048a086c20087e0804b02d405b832d20ed001637386a90d760044079800502f2016401280610b86014c45980ef0a1d014e029829123621aa40bc84db01be0d8c19880b5019e03b206fc6e701be06bc804837481bf46c435481790a2217b408080e880c300948d886a902f2016406f836700c222cc34585ed01be46c41b086e702a2038408182eb1d8218fc41285ce80c3040c8d88367011a1aa40bc86e70032136c6868f15016a14240a7864105c60ea414a895d041637bc6ac8c2102ca36b2012d1b10d5205e402c8025024a0d541b38361025218fc17282e3054a04ac45980ed09ae133c071800d00c21af493881d880c317b40ee80610b3a26fc6ed81331b5104ae0168d0d02463c0c10e4129a3621aa40bc8059004a04941b083670dce1aec828903f01da006426d8d0d017e142478185bb0b721af41b4812b0a6e10ec87281bf025104ae88f857902561634094c20b0e6a26ea092d1b106c20d5495783670d5205e453c86e70d7616f405f88cb207e03b60a885ec817f136c49b40258d5205e402c86e70d76037c01285c301da049428885090d1e02fa092c6a902f2049459790af0bd9049637386a90d7616f42e28a79065a468c4f0822f115503b635491b1150a03a61b1858e817f1aa437386bb2126136c02ec151035e03a2012c17901be033c012815109b603ba012c0df000617140128253049a304c60a8c1b0736306202cc7df17d6479403f807d04ae06b40678107003205440a982470083352c6b2815b1a5d00163548011005e04a4002402f847205041ea8a99099e0f42002c01100b203cc35484f700821404282805d065a00148d886e70d76017405e80631e061e042a480bf005a00bc09186910b7a037c1aa8272817f1b9c0a881af01c60034760839f0b3a157a02ec6e7017e05440d7805c817f00bc59783d520a2037a05ec0cf01a641c40a84005a362018c28080590f021b9c35486bb017e001405a80bd024a040c873817480c7006400e8a6102a100168d880bf1e061e0428085050a92016427b80630dce1aa435d832d02ea0d54148829700c220a40768369056e194c2ce855f0872001412480731bde35aa002cc1b182e301460c8133000905d606f8375201203be0919092817f0d9c0e781af0202037c0fd8019165e41d405b40418022016427b80f300c61b9c8d883450bda0d5c1b3874d01be0094157824d1836300418181c90082014c9718a93205e09c414c81a511421554106813308a62c14580918f160501063c08c171826000c0778041087e02fc7ef90c3073e30641f58afe817f09c437c871d08de3064087800c80b31b9c35486bb236242ec1c180d901c6124c02c80bf02a2171406f814386ce17b205fc4db0a1a048c03540598eba016405f40f38d52004407981750706050c1838dfe828746c45f586e70d52050c35d4175a3622fac37386a90d7605e40a1cc091af605946a683670b8a037a079c6a9002203cc0a18179181235ec0ba816502ba353469881cf150a043c513417985aa05020bac6e70d521aec8d88d73181235ec6bc8d7502ca0e6c6a6800306ce0d8c542810101be170c2c741438fbe47948ed8257035a35b4001831b04f2356a079c0f3025301fc03e80d3110503ce3c080f321860f5454c80e3025205047f88d94825335cc6048d7b1af235dc6be815d0afa34c42128f030a563512079c02f047230246bd816502ba35340d78d30814735e46bd83eb1ae502760f3877c80230134008406d80da198202ed03f01d1004600883770dce16942fc809d00ba12ec07981290146044e29680128147028c09a8112825312a449941138a320b0c03989df1709028e3738b7d17362c745db84a500e6148c35186e1195a0cdc118405d866607dc2ab86e7085217e41bb86070ae212fc08886c1127a10ec05184ad0d521aec22d85c300b903ce5d481890976005c2518073026a04cc161409d8dce0ccc0268be10d521aec3078ac500e6169456d851d195e2b44251839708061e843d687c3128a347c27384ed083e2b8c263812d02ea15442a390cf02f2054425684bb02a9013637386d480230ddc02685d30d52169404e80f30bf2004494a85d702262a647f8850c81e701341bb809d1472174c07991b10dce1aa426d868f0d161694051812923b611c40a1801b050e0172094c6e7066632bc008c0130022181a051c401112100462b883330aae10a49448ba5097e028c00841138dce038c81f83d514dd03ce26d86e70a02054481f8a6e813b03cc8d8835506ce174c2d2802102520904199863f013a23ac25d8653022601cc0998cad196a31c411984a90c8e2cb2089c5d30dce04e46f78233030a3a72079c5d3004216940948333234603cc31f84d909b6232c089803281e7) (ReplayFast.packedGroup 6 0x204c45181e3097e14ec61d82a280a314443b1850c804f133c40184cf23e604ec1968027131a156c028832906fe014c410806320660d048c98bc316e9014e267890e80a30cb429f8063070622cc344863503c6194201dc3290136104201ccfbd0ab6451c26786a90bae0e0c09d800511861b945b384b505160ab2013c55b099e023c781896f027a04ec0ce80270d523ef42878383118600cc25a86c700b9009e013808f12de04f409d85b50c62023c09e86ab012e20d2013c96f0002476c0138039062225bc0cc8f030002014401d40399e9e0c444b78199033a156c000832d097600e48e68a51063a014a028c001004e18ac18883ec8077194c0ac4039822212ec3208846804f3c0c0478001089617bc27a402382ba3b82000c3af0001007e014802700a1000600f84f70002015c48c8fbd213e133c11c91f50232008c01c8f5d161d00e685f86c921ee0c4c7a78fbd03fa06ec3af8e35217e1b2487b8313213e00ea011cfbd000213dc267805723ea046400f90bf0d9243dc1898f4f03fa06ec0859080803f001401c8fbd09ee000483d90bf0d921d7c2678919213e0cb411c8311019a290400f882f00460c2c087841d120e183c2de86910d3201ac3b9882d0d620194057406b890201c201cc4f700023ef483d8919065a0a0c4404001a17e1b2403b90f70ebe42fc366909f09ee3ef40368a1f128209147a78077123208e40008f5d1a5610bc185806b0a21000650f8525007200040888f8480ef149485f86c90ebe00140c6406d865a42fc3668fbd213e13dc36482a71bce099c14780cf1fe206ec0368005062206ea038c9cb15aa468458b406da1ee0c4a01cc30f007101965198065162d01ae069807680c700cc41a8eb680bb087c4a040599f7a04fa029c36f0dd5014601992a9027d01360cd820103ce265a000c52503fa0c5433780011c4a382c6238e2719ee092421f8a32808725f4009404184520972012c6ab012d00660028310801b0b14721829e8013148c0214005800a1b9c35486bb0012003400c802522a60244314863d045a01044c08a0f233e1dc43f4804d002e04cc021404d8aaa4b12021c4a904a1010637386a90d7618a41168019004a454c048851d0082010c2aa854f0a3a01345088a3d233e12a43b887e904a1013615582a91425010e31e92c4808318f44bd82ab1306153c96240259cc6050200cc0190dce1aa435d86290c460094116402f805e05e2012c025130e131450a40258d2e26da00cc6970dce1aa435d860f003218a4311822d004a01045158051146d01063548f4f05764672012c6e70d521aec314822d0c46006400b898505a628bc5228131233e1dbc37e891e803313840a081350dce1aa435d8629045a00641768a0c8033147427084a3072e368c6cd807117563e840a882750bd900360048005001a17e400c81350dce1aa435d802503ee181c0c3843b0ae63fc40fb842900e227dc30385610dce155c3a88187066618a472285c3045a08d4244809f0a3a27c40ce83e4804b00641768a1280331b9c00886a90d76005c50787eb030d004635486bb03e6188c2d2400d8dce1aa435d86290af6002434b86e70d521aec3078005045a00342fc86230b4a28dc3808600801b0ccc00280090dce32bc0068a0d0af61b9c08980a91459003609a84e1045a148c2bd86e70d521aec307843909420e5c92287c70f4a0ffc1df8a79001a0ef44cc400d845a10e42bd84bb11b50026002800d0dce1aa435d800913fa00440cd89f90c1e129436a8a050d46192c7d685610ac63c1c500401180120ccc4fc86e70d521aec307855703ee181c214818708761d442b0812d01f62804351816f13fe192c4fb8a050afe08d2006c0050bf2002637386a90d7618a437386a90d7600240bc8623005d0026116800912f21b9c35486bb001a004400c89ff0122147460d8da3037a003c6d6802523621b9c2548663033636241b38916804b08b425189fc803308b43549153233a27f40cd84a103ce148c0aa8e3f00b206ba008c00d0c4e08b44bc86e70d521aec00c8011004a27fc28e82651ed62a12012c4cf1166016428740198c461012006c22d00121b9c35486bb09ee27fc048851d1836366c1cb83ef07ba27f46d18d9d0c4618f424380f7001a02f412940098dce1aa435d837700e200247f9806f12f2183c11687df00fe476c03e825705923fd406880cf003600644ff8091047a054428e8261000601040518d89040e1d22002c04d06ee0012008cf0309fa1442002c0110dce1aa435d8005025a014c01282570b8a13dc18b817d008608cc2cf82e1090e430c7ef901d001a19148398e9d18ea0fcc74840438142269c09a8994804b04b437386a90d76183c021802505a2040c02e8317203a1914334880d101e1fcc29c80ab0ff501768a3882509ed0096021812d0dce1aa435d805d004a451c27b8825019e054402cc12300d5009602e805300863fcc3308059062e05f4012851d0142269a012c1490dce1aa435d8ff3065a183c11986a5004a0dd419b9009060a136c091877b0d221fd42d385e10b760efc1704025865a04040d78f750032009405b828d00bd01760218ff300a6037a02cc0431fe6014c09680590cc201b40e992e3003206ba02cc103017602d46b180190e6e40fc0a84043825a46c402183670fbe17b402c91b100860d541b086a91e06)))) (q (q (q (ReplayFast.packedGroup 6 0x2e114800a81570cbc2ae81b70362486404a8177221e0a0412f82251d5604ba019c033138a2b24054c6970d8a1dcc8d08b0a80672e540548013004202a400980ab00663c1a055c0a9171e2ddc4918b8881531ba405482b114fd02a65858ac9009e002a019cac90d2e24842b084d70ad615d42bb80a9138a1fec36288450ee6486c05792a70b5e1aac179820f05fa00cc5c040a982f6154404d832910b902962ab91aa81471c04116406d96de01b44478d0e812305040488a56814304e4550409f8d7232ca02fc0a316a6028459c805f1686247c37e84511565017e0518b5300be29ac57b8a1904b62aca02fc63d013e2d5c57b80a316a6028459c832d00be2d5400b80851431027e356809e8147027c0508b390146005c2548a190c3e188c479802b05d229dc4e840a38c461a9c1a940a18a4a057c5ab409f8a4a2d5a04bcfc70d021252047c3a701d5000e00181c68117000c06440899daa12c476d400d9c6a0032043c2330185021608d8292810718540b6407f87320cec53640778952138a038c1351e0101b65b782cd04ee395a035c38b07221832033c9a1141101960f5801680bb16a432286151a11014e307802a80a30bcc0a64033825a22a406d401d95aa268c04c8a588007149402e8003003a00cc09888ac8067000c0438085032a017400e91391159007600e8033113600cc001801d010e02140f28131031e1d043c58e7110e900ce001808501120b6c88787650f1209ba001c00310ae000c02e885b0d2e007475d8852803b00cc00e805100ba021c045806700ca23f44a3806b002e014c39e87390ef21f3429985351d36158433c86810d52143446f81492291014e019806500ce017402988fc80d7251c043808b010a43cc3eb8743221a066a032c01d00ce0194403874300ba01ac02988f680d7019440287d50fde021c04585350cea20ca032c0510dca0074045808900ca18dc043808b129e43cc299893b0ac2176a032c7cd00a21b9431f806b222a154c032893a80cf00cc001808b011221a403387d30ffa18dc437406780a21b9400e800310ce021c04590f310c6154c46140338006019c4378003003a00cc4334067803a021c045806721f21ce43a187cd225a22e434b86c480cf007402e8087011622b447b912d0fae1d0c12a403381163ec200ec05100060cb40198067003a01b44b0854b10f24a22036c32d00a2000c04580890c6e201c3a1805310d21b944ed4053810e02140f28192803b01b4029801d10bd01b6437893121f243c487f401d8116022487c873f0e861ff400e40678066017448288f100ba000c02880530e3223f2019c05d0116022401989050c6e1ff422888ac8067135c03680330ac201442a7832d0c824a24001808b011201c41fe8636806701442a78003065a190494485410a8605fc033806d006601c6437896103d243e439c87430e823cac3f6878b0dba1abc2c4406d811219c433b86a30406238a033c54f00060cb402886412512022c03386d90d6621bc4b081e91fa243e2033c54f0a8605fc2a0805100060cb43209289006621bc4b090f90e861fb40af8009123900ce215854f065a1904041808b011218dc80f86471fd20cdc4068181016200cc1d680a508da257c24d8269257a19aa019c05100060cb4320928901620174042911d0936212c245866b068e33fa001c0330ec21fbc001806c8067000c01988a700ba456c48440338006021c0428089006605ec4ba806719d20ec4336864719dd019e001805d006625d403587fd1092242405680670ac23c2c47440338006255c01987d30ffa01b64ba806b8116022431b40658d2a20ca019c06500060174043808b21e600cc49f4065800623a400188cd0006259c03288a700061a5c010910312690196001805d12120214044806500da1dba001c05d00d6000a01cc2db0345000e0018012803b18e433986c48007008401c807100ee021400e80030116023c8f7807f19f1023e03b808501160ec40448d0b063a34740b98039011d01fe0458085212d007601c807701160214044807f1a160ec418e81731a3a0074047c0850116022468590410af2349c36d8d24803b01dc1d881a10116021401c81cd0112342c18e817704d209ac18f8083003a185c09e8879144a17da00ec0850116020c00e88090b6a0e3413f86531a4208fc683407f807201c621980e3091e01c201cc077066a15440bd81b323de00e4010808301ba05ec1d88879252a16b42a8833502f606cc06e88e70a863f4c34782a709aa1cb203bc08f0166021c045808900fe022c03b89251f6224c2047c08f015a02cc0338561012e23c40298904812f022c04480971262235c3518339203d025e87f80530f5647fc471408f8116022447e89610c8e18dc3fe88df10924a12046c4dd00c501fe4b089470c6e20143ea90f30072005a03bc07700a6253a03bc087011644b43e987b121fd01c62fa843480d70cbc035406d8eca443a035c879135d01965a5889680bb0014028405381160214044913721f50146466869701160224463897480673d3c8ce80270002133c01980530b3a41e402840538066398c000919d17563fc40a340338aa60cb47318f4f0002113476083a70c7e19648ce8027099e15cc2ca818300a62a6428185af1316258c30c803280a70cb402e80531041017604687ca80a307e40284053865a) (ReplayFast.packedGroup 6 0x149455d40f78a4a2ab2079c52515bd03be2928b6a81db149457e40eb8a4a2c82074c525151903862928a7281bf149453340dd8a4a26e206dc525146503362928a58819314944d140c38a4a2822057c5251441027e2928a16811b14944d840698a4a28ea01dc52501922ecc01d8007018602345588bd903a212940348027178d023629281d113ca1314042c525166900ee29280c3066225dc31f88b1019202142a8817b0c22103c04681b90076027a046c55102f60ca4198827d011a0dfa042c525018602bc0e883310c7e032434b86f51f7616bc59a84cb259204b44d68225010a3c74047871b063a0602057c52501860cc431f88b117b203245268bb3094a02bc2f386150cce1bf422881d08193149406181d101921a5c37a8fbb24cd03262928021025a04544d640c383a2149432440b791ce001a054c563002d027e2a8840f168e232a04ac29d0b55024619782cf2111022e460800681133c1c00340858426036a03fc20b082e002a03bc9d3012101a628c813513bd011e00585c907da02242d885af218500e63318c908023153c003c011000e011c5ad803916b22be4061800b143602145ae40478186002c003801100722d6429180470daa2aac3638dd904ae286c30f8073013d00e60239107002300140234007868a011c88380c30016001c0cd836b1401001e003857b016e004201ac6130015001e0088047006a001c2ad8039164606ac372800b0daa2c9403f864b0c26202c0348f2b03c22e8c90d4039806a001c2ad8011008e01dc01c86e5012a246a01cc039179101de008807705b6182c5e540778e62011a003c077000e2c8a03fcb250c2602a203bc0470dca0d1487b40718a46002a008c047006a01c437282b1008e01c437280350aae297c0088a87012a161a008c0470dca004401a4007800e0ce434b81eb0711001e19c8943002e161c09a87690ed6001c7958785250a3c2c1a4834b0572070424180f9011501c603b80c3001600d4010807117421a5c51e82df0c3e24b2038c035004e00d401080c311ba002c34b81eb0a46448c2b387e300e22e5a03bc04700ee057c0054077951e0d1403f80768187057c02340b784e2004c01a405384520b5c34b8a96808f1494061803517a602dc5d3863f008e27dc5e684a512b2290c0298927101e1e8c0138bbb019a02bc0648289001503360618035016e2e9c31f804713ee2f342528bd300a6249c40787f3148614e459440c98c4a00aa029ca43018625643078615005602ba023cb5f17a6191c59486a300a6011a061ca9516522b9c0278a42816f030c1d5800b016e00d401080c30c7a0ed400989f716be2eec34a8bd30c8e112454a40c3806a253401080c30d1a16c42d981ec818718f42e4860f17a6191c01a8021152a004c4fb8b5f0ff2202c79586e3165102de30f8a428133128c005409586721da43b58f2b0f0a2e0c78540358a4a025400580350132030c15f409995ce030c5af89d90df62ca204ac0c9019a030c2928b5f03ca02dc0988095044a1e7418040958186033429280c916be079405b813101ba13ac06f8ba72272065c04a8099152a18fc1968bd3054a20cc7e3825f0fde2ae206fc3d70b1502de06e80b7025a467401a40b7819a2b9c34d852701862ad47e2882b0e5603240f280b702d1037606480cd018608dc06e8ab515ce079434d85271f8a208c4158f270e761cac3a781670386045c391817081bb032411b80cd07ae030c2928b5f01fe2eec0f280710e4e1c5a064c0cd1336276429380dd019246344e640dd806a03344ec869b0a4e3f14411876b13364674096919f1351033601a80c3220d01de291807680a70b7c5214035819a014c06e80c301be1a5c37d8a1b009e29b40708b5b0f7e00d2070c0c311f20af206fc0c3156a07145004053819a030c5538af91646284434b805281bb030c27580cd0a4a2ca45af8bcd03d249ba066c0c31366260c16f89a90c16275a064c131026a2732061c0050a4a2b9c59484eb01862a540a58a428187001429280c9174e18fc5738b2905ea276427586f510723eec3f986fd018604dc5dd8a4305f608945e98539015e2994929800b0c1e1752064c0050a4a276457380c3025a04dc08a8bba818700142928b2909962b9a05ec3ab001502ee2ac83b51df60bbc27940b780e6280205ac4fb0b6216cc1dd81ec8167285c05a8a2106721a8c0598840816b191c52640b38d2e2822058c017026a066a056c3eb001502863238bc680a70a843aa400b801600140508aaf0d2e2bd4056805300161ed46ec40a1814202b411683390016014c16f90110c161e143b58dd9044a2382056c00b000a02b45838b3d00662b12056c00b000a174c246822d01420bd497887770fe224e429c8b3e81571a5c40840a98c961fe2029c0a903a202a45508053155e1b3c36686c71d82210c52740a981421b34367805301561b1c76080a914d102ae01980a08153013c1164053800a002a028d3270335002e292800b159100ce34b84b70005002e34b8033168220e437e87fd001602ac4908b9500a2213c8e780af045a0b7c32380530cd1014605489c5001600cc29686eb015221844e2400b8066072c53f800b015227140198b410d2e1b146c28f3d0ee60cdc12f805105f502ae05489c500662d0434b89210d8a1e343b3802114fe072c6c28c5b066e0784055812d1132)) (q (ReplayFast.packedGroup 6 0x133c00f802f05aa47cc84183a701c63fc45e2401f800a0c3415940158d52001436a86230b5e009436386cb0dca08248f185c90b96007c00a406b8276066a031c02100262394025803b0136021c0108abd00d605ac077805312a2108c264818500c501ae02586cd0042024403582e902520cbc00980a50136029c01d830f0ca2395c34682f905ee05c409887c1088a17342908ead0ffa1bf43078d19007d01d6211844f00c749f403440538226036c02781108097018c0298021002627dc34a804b01da1b143b9808701f22d2c057404b8096018c029803b0d2a20cc79580870c8e1b8c22483c100ea00fc4e4809e80eb126c30785af0d5617241c992eb012a05b2031c063044a008403a80830b96183c043801313ee028407b830901f202a4351862081430084031801313ee021c11480b281071a3405a40638042018c73181210dd602dc8ce869701f2008403a8675027a020c45f8834810704440258087065e020c0b580a10fae3cd401d40a185b61e343b380a0816f04843758087233a04b444c80f901523612055c19b0a3203ca054c0f7067203e2053c0cf03e205cc8ea40a18f9e3c8a04dc6c70fa1021e010806b01c2037c01980cc80d701ac18886f081070b6c193832304be0cdc2fd405380d2008407482d900a600fc04189f700be068c075405380d2014c0a9802101d22af405089c6810b054c04c8abd2195014e03589f700be0084074806900ea0cbc0d391bd076620d402980f28107005c0258563004203a4325921b10921bf40418068809703bc02540758a7e018e4fb8012809702ec02580930196035406b80d90a7e03ec4fb885c8097008419793290176012c044814a809701ac02589f7065e02ec369802100ea001c1db859503660bc4042832700c620d40688149017102161978ebf1f72052429d882080eb01ac02580bb00420cbc34780bd064e3e74163843104da3ee420d81b300ea173a025c0bb028e012a035c0210025012e04480068043012c042853f007600841978647001218fc03584230d2e1bd441d88331f761f543f786331e7e19f433f825f1e6a0bec0b58225064a40a4277406b8216036c0a080aa80c70cbc19281df0685012e042853f00760cbc07780bb016e3b042b086eb0286051c2ca82f10366029c073826900960c9c19280630d1e1a2475182cb0296107c0358086810b2ac404280ef017602dc04d8329023604e442e4087a5de00fa042c02702ea174c0918ab100121a5c01d8021010a03fc06d81130ac6185404340858846021405492ee82eb2ac4010803f02ea0e540954175872a2ac401084bb062212f4770414d897604ac0c38edc816f02ec077832f01f602dc00380930d160e3c31f8063119609f42e740fb81de02ec0a6406780ce03ea00ccca7003200140924103866607dc2ab86e90622040a0b8c0f301d208a4034401980321bc2081c3790da6040c14b80448017002c71c8e4102e23132005c17502f6002c6284175989605d471e41879dc614ac700408181023d446478ee90c06164c2cc85da81033b940408c8f02b23ba2040cee50102041c774859d103605fc2828eda830b03cc075804f01d1007600480c9030a00743628743032e04b48ce8124830b060407c85552296060407c85550dd212cc37a86c50f8a1d0c2ed80c901e604940b484e9209a0644263816b000d060e4198f2b01ee1a8c18486de8303002406680c90d8a1e340f28c5a80170f84005417f87be002a0bec3dd001505ee1f1800a82f30f9c005417787de002a0bac3fb001505c61f4800a82df0fcc005416d87ee002a039c073001505a628e800a82cf12a4005415f87b6002a0acc3f90015055628a800a82a7187c005414f8a5215e2003c543000d05362a280068297151c00341498856001a0a3c56d000d050e2b78006827315d4003411b8aee001a08ac56b000d03be0bd8006817b137400340bb8aa2001a04ec54d000d022626b800680bb1aac11d404b865e03ba015c76d01ed002602e804b061203dc08d802b0d4600ec19681110c7e183c312800b094646e4285880d1016205419c87ad1e561fa407c809d0336022400480c8813b22c42ff800701e60e5c17f404b807e0cb402e81110c7e192c01d80c3009602740cd88b10bfe001c55e808501e5027601f85a90c9609ec07b404b818603e402580f6810b16a435081b508461324400835924be3faa02ec30900ba41d407c811b01ee1a8c19c884101762af202ec0210192066c02e909f022a002c09680090fca1ca404e80c280bb0c2401d808501f2066c09c800709ae03cc2a7811b017a050c82e8ec3007e030c350805d0282270445d40bd893612a428f80bd078d050e09c80070a9e046c73387e3101a161433385610c1e4ac40c541418c1e1854015803e810b066c09c8007068a021209dc4a5022104e601d81391246044484f800b095203dc565860f140e4b1a09ccabd0ac6191c7cc86a301ed022636e85610ac60222099c6ef17ca0a12077c2f912d90216375854f0bf900ee01d80ef03a200cc04240a18a4a0282059c52501650076292801c81e3149407840678a4a019a098c525109904be29289928257149437941298a4a0b9a092c5250e25048e29285e6823f1494449411b8a4a233a08bc525173d044e2928b168223149456a410b8a4a2d3207fc525175903ee292898881f3) (ReplayFast.packedGroup 6 0x3bac0568ed68037006c0568159190d006e7698177191900660bf817b1919004602a801e8017002c644816f1d99002e0af8179190d001e0038c8d02ee05ec76990831db1001e056815902fe321c8418c88800b00c400d8029106a002c018800707aa039454c80e3006a011c002801b00f616cc01686910a0200440218145007617b2008c0e300921ccc2cd85570021001e00d85b3005a00a40228023000e1b1c36582110b960884302821506421b2c0eb80528017006400580450046480200cc005003601ec03f890d0c7a0844011800b8036001403d800b0056100400c86cb0092018c018801b005220d401688bd008e078c4948223006e004200cc0050036009403d800b0056243401687d1028a01d401389170031002e012890d0c7a0cdc0058005003601ec018802d0d9601241278043044205140258018809b007c0ac8c7c80570134015815902fe324a026cc951dde05e4779402b992e05ec7784025800a006c03d807e800b001400d807c800b00b4067800502a2009c0dd4019803e00640b380b0802705640bf8c888017009c02b400581a6168c01880d3000a0f54011803101a6001439283d5005a00a400d802b0c0a1b1c1084005820e043c080800b008e013c00086c90d8e01fc15a890d04220014234400b8016011c545802d035d002e01180d301a2043c083807f0002196c2e2810d03ea090c0138076800b01fc1c2805b012617142df8001008e009405f9105009e215446582170066022407a89c300ba002c063805f009a001409a8850800b00140094011800a004203cc0050a3501d600290a6800f1b540034073800a0b72026c005009901c6002862c80d7001451240699f16001a033caab000d019600287a880c7001440940619032001a02fc00510c9017600291ee80b300141134057a0fa001a029c0052071013e35d800680971ae400340498dca001a023c6a9000d01163538006807f001402f403b800a07fa01ac005068500ce00282e8805f00144f5402b9efe001a013c0050619009669e80068047188c003402182d201c400b401f8042007c6454021804238a4770815b02c237446c78119000236e2010d0271fb6363c6e881571dc1007e010801f1c5100860b28ee0803f008c6e89079004e363a002c005000d007676380068033303c0bd8d8c802b3ebc25d401380ca017a008c0610ca100266468ed302fa3b62003c001000e002400a869710721ff43fd884500220cac01d801d002500460088006802b021c1388006802704947e3401180120004008805f006603aa008c32d00421a5441987ef0ff62114004801f026e3f1c00e803a800f0004008804b065e1b3431e80151472001c184804900c6030c188804500e6436464840078022012c00a8013000228e436680070c7a00ec0438abd0032014c081899d00e90056008801300961b340038015004a012c34a803b0c7a0cbc41987ef0222132434a895102d6108c10c8a7d0c6d0096008804b0c7a000402f811700c6021403440158002005407580250021001e044811501de001a012c1350d2e00ec19788331f8e075444c80971e561fbc1798393044a05a49398521007d0056008808700020054176805e802b210c01d40118002004400a86970dea3eec01280f101060c02012c6970dea3eec0008033023e467a00fc08d0066037200ac01f002a00ea00fc011000204bc078804f00cd005600886970ff6211441987ef0656005400ec67f05e619ec09940159f8e004600880c9002a079c0cd401580022af441c86fd0022078400a86e9003a15840c1859d066e1b6c24d91792419007655e88331e56007a008c001157a20cc7958011003a158400fc02b007500460008abd019220ec3f487410336007c04480250ac20494055931304a205ac0358011000d009600080f3157a14648d9401f8336000455e883b0fd203cc28c9162802b000455e818101f1000600a8311002a000400f919d22a604ac25d8d8f004a322c013c1631dc100960008ff50002005400f919d22a604ac25d8d8f1c520584770401f9cc6007c01380251e9e004a012c027002a00942e3804a804f0094082801f802a009402b801f0002133c31f8027065a41ec01791db06224a9c01f862b006a011c0408078804b000400a858b0002022c00a84cf004a3d3c32c813f06220474953803f0c560172012c0150002009402c8079897604ac6e88ee102ba056c64580791c51022e01380130116464c29f408b802a012c7a785c10002292401f831100bb00d404040258232007c267917b004a1b3c196808f00ba0ed42898f031fe242bc7f280e304c611aa02ec0150622009408c809100ba1aac3658001002a02540cf8ff1215e0b54115808b085a053204ac09100ba45ec08c86ab117a378a048c0250d9e000400a89ee80bb005401286cf22f6046400088bd01f9009600f8025076a0eec017d07902323c0c7f8813f019e00ba02cc015062100be01391d2804b42fc00fc001099e156c278801f0dfe1a142d7802e803f007c02b811909e2016200fc0150002112c27886cd0b92173c2ac809d0aa6133c31586ab0bc601742868963096a10b41e980c101aa007a000c8e5229e133c1e78015007e453c0968001213e009434b8f810602467c041c0df0452027a012c06b018603dc30a88ef024d007e0a7809d20dd005600a81ab0d52))) (q (q (ReplayFast.packedGroup 3 0x3c003801b003e019c00a800980160022003c00700ae1b1c8f2800f0032095c4464019803a015c36380690d921d6400f809900ce007402b86c700d21b243ac801f23ca092c02886970ff61d5c037860f0ca6008c06280410079003e5f580690c1e007400080070b8a274c381800f00ae1b1c014801f08ba22343978019168a27d200cc001003a0082007c069093600640128159002601340078038804b3b640078830800f00740308065003e015c012806b00ce001a012c06b004900b60bf815f02f2007c7568f5118f900ae5f39170802b101400a4029814612ec00f402582123d948f28070802b121c3c080148047) (ReplayFast.packedGroup 2 0x373c16085c50015000e0038033058a000c5b68ff914e9000e034800707963bac0198eb1000600bc3238072800700cc0038eb100d20f2c775800f0d2a0b7c32589e7000627a2007c001003a00cc034803f001e109c75a8eb0801f000400e801700c200cc034860f02ce0164015400780c2015c36486c7003a)) (q (ReplayFast.packedGroup 1 0x600382c500ae1b243638069003a00040198061001e000c0aa800b000a00240368079005a3aba002c5f3048200540024009a3ca002400980108017) (ReplayFast.packedGroup 0 0x9c02b86c70d96001c00080670019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27842 : (runProg 6 (evenMask 217) (s27842,get4 s27842 0) p27842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h63 h64 h76 h84 h90 h91 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R (R Z5080 u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1843,Z6731,Z1843,Z1843⟩,⟨Z2659,(R Z7357 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4142 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5263,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6835 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4451,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5444 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R Z6949 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z7809,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z644 93),(R Z4911 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7106,Z2463,Z2463⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z6747,Z1874,Z1874⟩,⟨(R Z2690 u50 50),(R Z7440 u108 108),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z271,Z4216,Z271,Z271⟩,⟨Z1125,(R (R Z5315 u90 90) u91 91),Z1125,Z1125⟩,⟨Z2041,Z6863,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7633 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5471 u91 91),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2259,Z7016,Z2259,Z2259⟩,Z3390⟩,⟨⟨Z685,(R (R Z4948 u90 90) u117 117),Z685,Z685⟩,⟨(R Z1738 u50 50),Z5725,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2504,(R Z7159 u108 108),Z2504,Z2504⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5168 u84 84) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,Z6779,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7481,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4294 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5355 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6888,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7719 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4584,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),Z5596,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2342 u125 125),Z7052,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z4995,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z5772,Z1771,Z1771⟩,⟨(R u114 Z2598 114),Z7226,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5215 u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1968,Z6805,Z1968,Z1968⟩,⟨(R u56 Z2885 56),Z7547,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4352 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R Z5390 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2136,(R Z6913 u108 108),Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7759 u28 28) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4659 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1643,Z5633,Z1643,Z1643⟩,⟨Z2401,Z7086,Z2401,Z2401⟩,Z3527⟩,⟨⟨Z758,(R Z5047 u117 117),Z758,Z758⟩,⟨Z1824,Z6037,Z1824,Z1824⟩,⟨Z2637,(R Z7274 u108 108),Z2637,Z2637⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5086 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6735,Z1848,Z1848⟩,⟨Z2663,Z7400,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z6841 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5450 u91 91) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6972 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3353,Z7825,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4919 u84 84),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5685,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7124 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R Z5136 u84 84),Z875,Z875⟩,⟨Z1899,Z6752,Z1899,Z1899⟩,⟨(R u114 Z2706 114),(R Z7448 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨Z1129,(R (R Z5320 u90 90) u91 91),Z1129,Z1129⟩,⟨(R u56 Z2047 56),Z6868,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7663 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4526,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5486 u91 91),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2295,(R Z7027 u108 108),Z2295,Z2295⟩,Z3434⟩,⟨⟨Z693,(R Z4958 u91 91),Z693,Z693⟩,⟨Z1749,Z5733,Z1749,Z1749⟩,⟨(R u57 Z2518 57),(R Z7167 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5183 u84 84) u117 117),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z6785,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2829 56),(R Z7491 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4300 u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5361 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z7729 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5603,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z7067,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩,⟨⟨(R u7 Z722 7),(R Z5008 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z5818,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7241,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),Z5235,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1974,Z6810,Z1974,Z1974⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7563 u108 108),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z334,(R Z4363 u91 91),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5398 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),Z6920,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3306 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4668,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1650,Z5645,Z1650,Z1650⟩,⟨(R Z2423 u43 43),Z7093,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3563⟩,⟨⟨Z774,(R (R Z5058 u84 84) u91 91),Z774,Z774⟩,⟨Z1828,Z6525,Z1828,Z1828⟩,⟨Z2644,(R Z7283 u108 108),Z2644,Z2644⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5094 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z6739,Z1860,Z1860⟩,⟨(R u56 Z2671 56),(R Z7413 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6847 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7611,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4484,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5457 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6988 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3375,(R Z7843 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4933 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5698 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R (R Z7133 u28 28) u108 108),Z2488,Z2488⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6756,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,Z7461,Z2738,Z2738⟩⟩,⟨⟨Z292,(R Z4268 u90 90),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5341 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,Z6877,Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7693 u28 28) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4539 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1541 126),(R (R Z5499 u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7040,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3445⟩,⟨⟨Z701,(R Z4964 u91 91),Z701,Z701⟩,⟨Z1753,Z5745,Z1753,Z1753⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7192 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5198 u90 90),Z980,Z980⟩,⟨Z1954,Z6791,Z1954,Z1954⟩,⟨(R u63 Z2839 63),Z7500,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4321 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5368 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6896,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z7743 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4636 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2384 126),Z7077,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨(R u71 Z739 71),Z5016,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1805 107),Z5830,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7252 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4116,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1076,(R Z5243 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6814 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z7581,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4427,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5410 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2180,Z6932,Z2180,Z2180⟩,⟨Z3321,(R Z7778 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z625 u29 29),Z4703,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1654,Z5656,Z1654,Z1654⟩,⟨(R u107 Z2432 107),Z7098,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3569⟩,⟨⟨Z788,(R Z5065 u84 84),Z788,Z788⟩,⟨Z1832,(R Z6697 u108 108),Z1832,Z1832⟩,⟨Z2648,(R Z7289 u108 108),Z2648,Z2648⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5117 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u108 108),Z6743,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2675,(R Z7434 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z267,(R Z4184 u84 84),Z267,Z267⟩,⟨Z1119,(R Z5294 u117 117),Z1119,Z1119⟩,⟨Z2024,Z6855,Z2024,Z2024⟩,⟨Z3018,Z7626,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4495,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1484 93),(R Z5465 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2255 12),(R (R Z6997 u28 28) u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3384,Z7848,Z3384,Z3384⟩⟩,⟨⟨Z679,(R Z4940 u90 90),Z679,Z679⟩,⟨Z1730,Z5710,Z1730,Z1730⟩,⟨Z2500,Z7147,Z2500,Z2500⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R Z5153 u84 84) u117 117),Z942,Z942⟩,⟨Z1924,(R Z6760 u108 108),Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),Z7469,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4283 u90 90),Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6884,Z2074,Z2074⟩,⟨Z3115,(R Z7708 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z460,Z4571,Z460,Z460⟩,⟨(R u63 Z1560 63),Z5588,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2325,Z7044,Z2325,Z2325⟩,Z3451⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨(R u114 Z1757 114),(R Z5764 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2587 114),(R Z7211 u108 108),(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5206 u90 90),Z989,Z989⟩,⟨Z1961,(R Z6796 u28 28),Z1961,Z1961⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7518 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4329 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1195 56),(R Z5375 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6900,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 Z3230 63),(R (R Z7750 u28 28) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z551 12),Z4644,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1639,Z5625,Z1639,Z1639⟩,⟨(R u126 Z2391 126),Z7081,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5848 u117 117),Z1819,Z1819⟩,⟨Z2623,(R Z7261 u108 108),Z2623,Z2623⟩,Z3752⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4127 u84 84) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,Z5250,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4440,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5435 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2187 u122 122),Z6940,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3328,(R Z7799 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z632,(R (R Z4905 u84 84) u90 90),Z632,Z632⟩,⟨Z1658,Z5664,Z1658,Z1658⟩,⟨(R Z2451 u127 127),Z7102,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3575⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1836,Z6717,Z1836,Z1836⟩,⟨Z2655,(R Z7303 u108 108),Z2655,Z2655⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z5081 u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1844,Z6732,Z1844,Z1844⟩,⟨Z2660,(R Z7359 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z194,(R Z4144 u84 84),Z194,Z194⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6837,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7593 u28 28) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4452,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5446 u91 91),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R Z6955 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,(R Z7812 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z647,(R Z4913 u84 84),Z647,Z647⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z7107,Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z5128 u84 84),Z859,Z859⟩,⟨Z1879,Z6749,Z1879,Z1879⟩,⟨(R u114 Z2694 114),Z7442,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z284,Z4235,Z284,Z284⟩,⟨Z1126,(R (R Z5316 u90 90) u91 91),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z6864,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7639 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4522,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5481 u91 91),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u12 Z2260 12),(R Z7023 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3425⟩,⟨⟨Z689,(R Z4950 u90 90),Z689,Z689⟩,⟨(R u114 Z1741 114),Z5727,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2505 u108 108),(R Z7163 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5170 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6780,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,(R Z7483 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4295 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z5356 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z6889,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7723 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4621,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5598,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2344 u125 125),Z7054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),(R Z4998 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),(R Z5779 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u114 Z2599 114),Z7227,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5217 u91 91),Z1046,Z1046⟩,⟨Z1971,Z6806,Z1971,Z1971⟩,⟨(R u56 Z2888 56),(R Z7548 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4355 u91 91) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5392 u90 90),Z1210,Z1210⟩,⟨Z2145,Z6917,Z2145,Z2145⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7760 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4665,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1644,(R Z5634 u117 117),Z1644,Z1644⟩,⟨(R u63 Z2404 63),Z7090,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3528⟩,⟨⟨(R u12 Z769 12),Z5049,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1825,Z6233,Z1825,Z1825⟩,⟨Z2640,Z7275,Z2640,Z2640⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z5090 u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6736,Z1851,Z1851⟩,⟨Z2664,(R Z7401 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5273 u117 117),Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R Z6843 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7605,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4464,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R Z5452 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6976,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3359,(R Z7827 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4921 u90 90),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5688,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7126,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u50 50),(R Z5138 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1902,Z6753,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7449 u28 28) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4254 u90 90) u91 91),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z6870 u108 108),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7674 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5489 u91 91),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2310,(R Z7031 u108 108),Z2310,Z2310⟩,Z3437⟩,⟨⟨Z695,(R Z4959 u91 91),Z695,Z695⟩,⟨(R u114 Z1750 114),(R Z5734 u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u57 Z2524 57),(R Z7168 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R Z5185 u84 84),Z974,Z974⟩,⟨(R (R Z1950 u46 46) u54 54),Z6786,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7494,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4306 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5363 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z6893,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z7732,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4631,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5604 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),Z7068,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),(R Z5819 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7243,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z5237,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7566,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4364 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5399 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),Z6926,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7765 u28 28) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R Z4695 u117 117),Z599,Z599⟩,⟨Z1651,(R Z5648 u117 117),Z1651,Z1651⟩,⟨(R u107 Z2428 107),Z7094,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3564⟩,⟨⟨(R u12 Z777 12),(R Z5060 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1829,Z6529,Z1829,Z1829⟩,⟨Z2645,Z7286,Z2645,Z2645⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5095 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,Z6740,Z1863,Z1863⟩,⟨(R u56 Z2672 56),(R Z7419 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5288 u117 117),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z6849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7613,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5459 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u107 Z2241 107),(R Z6993 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R Z7844 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4935,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨Z2489,(R Z7136 u28 28),Z2489,Z2489⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨(R Z1921 u117 117),Z6757,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7463,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4272 u90 90),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5342 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,(R Z6879 u108 108),Z2067,Z2067⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7694 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4540 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1542 126),(R Z5501 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7041,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z702,Z4983,Z702,Z702⟩,⟨(R u114 Z1754 114),(R Z5748 u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7198 u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5200 u90 90),Z982,Z982⟩,⟨Z1955,Z6793,Z1955,Z1955⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7502 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R (R Z5369 u90 90) u117 117),Z1183,Z1183⟩,⟨(R u121 Z2117 121),(R Z6897 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R (R Z7744 u28 28) u108 108),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4641,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,⟨(R u126 Z2386 126),(R Z7078 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u71 Z740 71),(R Z5017 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1808 107),(R Z5833 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2613,(R (R Z7253 u28 28) u108 108),Z2613,Z2613⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4122 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6816,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R Z7584 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4432,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5413 u90 90) u117 117),Z1235,Z1235⟩,⟨(R (R Z2183 u108 108) u122 122),Z6933,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3322,(R Z7787 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z628 93),Z4704,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1655,Z5658,Z1655,Z1655⟩,⟨(R u107 Z2434 107),Z7099,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3570⟩,⟨⟨Z798,(R Z5066 u84 84),Z798,Z798⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨Z2649,Z7292,Z2649,Z2649⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5119 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u108 108),(R Z6744 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2683 56),Z7436,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z268,(R Z4191 u90 90),Z268,Z268⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z2030,Z6856,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7627 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4498 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1485 93),(R Z5466 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,(R Z6998 u28 28),Z2256,Z2256⟩,⟨Z3385,(R Z7849 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z682,(R Z4944 u90 90),Z682,Z682⟩,⟨Z1734,Z5712,Z1734,Z1734⟩,⟨(R Z2501 u108 108),(R Z7148 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5155 u84 84),Z943,Z943⟩,⟨Z1925,Z6763,Z1925,Z1925⟩,⟨(R Z2745 u61 61),(R Z7470 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,(R Z4284 u90 90),Z297,Z297⟩,⟨(R u7 Z1149 7),(R Z5350 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6885,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7713,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z473,(R Z4575 u117 117),Z473,Z473⟩,⟨(R u63 Z1571 63),Z5590,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2334,Z7046,Z2334,Z2334⟩,Z3452⟩,⟨⟨(R u7 Z707 7),Z4991,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1758 114),Z5766,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2589 114),Z7216,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z992 u28 28),(R Z5210 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1962,Z6799,Z1962,Z1962⟩,⟨(R (R Z2876 u120 120) u127 127),Z7520,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4338 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),(R Z5377 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6903,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 Z3231 63),(R Z7752 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z553 12),Z4654,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨(R u126 Z2393 126),Z7082,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨Z2632,Z7265,Z2632,Z2632⟩,Z3753⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4128 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5251,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6825 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4442,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5436 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6942 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3333,Z7800,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4906 u84 84) u91 91),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,Z5665,Z1659,Z1659⟩,⟨Z2454,(R Z7103 u108 108),Z2454,Z2454⟩,Z3577⟩,⟨⟨(R Z806 u76 76),(R (R Z5076 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1837,Z6719,Z1837,Z1837⟩,⟨Z2656,Z7304,Z2656,Z2656⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5083 u84 84) u90 90),Z811,Z811⟩,⟨Z1845,Z6733,Z1845,Z1845⟩,⟨Z2661,Z7387,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4148 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6838,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z7594 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4455 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z5447 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6961 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7823 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5682,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7114 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5131 u84 84),Z864,Z864⟩,⟨Z1893,Z6750,Z1893,Z1893⟩,⟨(R u114 Z2695 114),(R Z7445 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z286,(R Z4239 u117 117),Z286,Z286⟩,⟨Z1127,(R (R Z5317 u90 90) u91 91),Z1127,Z1127⟩,⟨(R u56 Z2044 56),(R Z6865 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),(R (R Z7648 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4523,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5483 u91 91),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u12 Z2261 12),Z7024,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3427⟩,⟨⟨Z690,(R Z4954 u91 91),Z690,Z690⟩,⟨(R u114 Z1744 114),(R Z5728 u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2506 u108 108),Z7164,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z5173 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1946 u46 46),Z6782,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2826 56),(R Z7484 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4298 u90 90) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5358 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z6890,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7726,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4622,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z7055,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z719 7),Z5000,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u114 Z2602 114),(R Z7234 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1048 u29 29),(R (R Z5218 u91 91) u117 117),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1972,Z6807,Z1972,Z1972⟩,⟨(R u56 Z2897 56),(R Z7557 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4361 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R Z5393 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2151,Z6918,Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7761 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4666,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1646,Z5636,Z1646,Z1646⟩,⟨(R u63 Z2409 63),(R Z7091 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3531⟩,⟨⟨(R u12 Z770 12),(R Z5052 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1826,Z6289,Z1826,Z1826⟩,⟨Z2642,Z7276,Z2642,Z2642⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R (R Z5091 u84 84) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1854,Z6737,Z1854,Z1854⟩,⟨Z2665,(R Z7407 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4164 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z5275,Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7607,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4474,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5454 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6978 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3372,(R Z7828 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5689 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,(R Z7130 u28 28),Z2482,Z2482⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z897 114),(R Z5140 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1908,(R Z6754 u28 28),Z1908,Z1908⟩,⟨Z2731,(R Z7451 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z290,(R Z4263 u90 90),Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,(R Z6874 u108 108),Z2057,Z2057⟩,⟨Z3071,(R Z7689 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4535,Z440,Z440⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5490 u91 91) u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2313,Z7038,Z2313,Z2313⟩,Z3441⟩,⟨⟨Z699,(R Z4961 u91 91),Z699,Z699⟩,⟨Z1751,Z5736,Z1751,Z1751⟩,⟨(R u57 Z2525 57),(R Z7169 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z1951,Z6788,Z1951,Z1951⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7497 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4307 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5365 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z6894,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3207 126),(R Z7741 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4634 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5606,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z7069,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨(R u71 Z733 71),Z5013,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1796 107),Z5821,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7244 u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),Z5239,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1976,Z6812,Z1976,Z1976⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7568 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R Z5401 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2162 u46 46),(R Z6928 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3318,(R Z7768 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z620 u29 29),(R Z4696 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1652,Z5653,Z1652,Z1652⟩,⟨Z2429,Z7096,Z2429,Z2429⟩,Z3566⟩,⟨⟨Z782,(R Z5062 u84 84),Z782,Z782⟩,⟨Z1830,(R Z6673 u108 108),Z1830,Z1830⟩,⟨Z2646,(R Z7287 u108 108),Z2646,Z2646⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5097 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u108 108),Z6741,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2673 56),Z7421,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z247,(R Z4182 u84 84),Z247,Z247⟩,⟨Z1116,Z5290,Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z6851,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5460 u91 91) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z6995 u28 28),Z2253,Z2253⟩,⟨Z3380,(R Z7845 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4937 u90 90) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1717,(R Z5703 u117 117),Z1717,Z1717⟩,⟨Z2490,(R Z7141 u108 108),Z2490,Z2490⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨(R Z1922 u117 117),Z6758,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7464 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4274 u90 90),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5344 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z6880 u108 108),Z2069,Z2069⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7695 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4547,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 Z1546 126),(R (R Z5504 u91 91) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7042,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z703,Z4986,Z703,Z703⟩,⟨(R u114 Z1755 114),Z5761,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 Z2547 121),Z7203,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4058 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5201 u90 90),Z983,Z983⟩,⟨Z1956,Z6794,Z1956,Z1956⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7508 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4323 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z5371 u90 90),Z1184,Z1184⟩,⟨(R u121 Z2119 121),Z6898,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3228 63),(R Z7746 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u12 Z548 12),Z4642,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1637,(R Z5613 u117 117),Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z7079,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z5843 u117 117),Z1814,Z1814⟩,⟨Z2619,(R Z7255 u28 28),Z2619,Z2619⟩,Z3739⟩⟩,⟨⟨⟨Z164,(R Z4123 u84 84),Z164,Z164⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7586,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4437,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5431 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6935,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3323,Z7790,Z3323,Z3323⟩⟩,⟨⟨Z629,(R Z4715 u117 117),Z629,Z629⟩,⟨Z1656,(R Z5659 u117 117),Z1656,Z1656⟩,⟨(R u107 Z2438 107),Z7100,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3572⟩,⟨⟨Z799,(R (R Z5069 u84 84) u117 117),Z799,Z799⟩,⟨Z1834,Z6715,Z1834,Z1834⟩,⟨Z2651,Z7293,Z2651,Z2651⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5120 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u108 108),Z6745,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2684 56),Z7437,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z269,Z4206,Z269,Z269⟩,⟨Z1123,Z5305,Z1123,Z1123⟩,⟨(R u56 Z2033 56),Z6858,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3020 57),(R Z7629 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4499 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1487 93),(R Z5468 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2257 12),Z7003,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3386,(R Z7850 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z4945 u90 90),Z683,Z683⟩,⟨(R Z1735 u50 50),(R Z5713 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2502 u108 108),(R Z7154 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5165 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7472,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z298,(R Z4286 u90 90),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5352 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6886,Z2078,Z2078⟩,⟨(R Z3119 u122 122),(R Z7714 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨(R Z1574 u29 29),Z5593,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,Z7047,Z2336,Z2336⟩,Z3454⟩,⟨⟨(R u7 Z710 7),Z4992,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨(R u114 Z2590 114),(R Z7217 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3692⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨(R Z996 u28 28),(R Z5212 u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1963,(R Z6802 u108 108),Z1963,Z1963⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7527 u28 28) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4342 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1198 56),(R (R Z5378 u90 90) u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2126 121),Z6905,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7754 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4655,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1641,(R Z5628 u117 117),Z1641,Z1641⟩,⟨(R u126 Z2394 126),Z7083,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3522⟩,⟨⟨(R u71 Z749 71),(R Z5038 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z5977,Z1822,Z1822⟩,⟨Z2634,(R Z7268 u108 108),Z2634,Z2634⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4138 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5254 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6829 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4443,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5441 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6943,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3335,(R Z7804 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z637 93),(R Z4908 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1663 1),Z5667,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7104,Z2459,Z2459⟩,Z3579⟩,⟨⟨(R Z807 u76 76),(R (R Z5077 u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1838,Z6720,Z1838,Z1838⟩,⟨Z2657,(R Z7322 u28 28),Z2657,Z2657⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,Z6734,Z1847,Z1847⟩,⟨Z2662,Z7398,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5269,Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z6840 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7595 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4462,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5449 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2234 107),Z6965,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4916 u84 84),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5683 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7118 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z869,(R Z5133 u84 84),Z869,Z869⟩,⟨Z1894,Z6751,Z1894,Z1894⟩,⟨Z2700,(R Z7447 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z287,Z4247,Z287,Z287⟩,⟨Z1128,(R (R Z5319 u90 90) u91 91),Z1128,Z1128⟩,⟨(R u56 Z2046 56),Z6867,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z3046 121),(R Z7649 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4524,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5484 u91 91) u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u12 Z2262 12),Z7026,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3433⟩,⟨⟨Z691,(R Z4956 u91 91),Z691,Z691⟩,⟨(R u114 Z1746 114),Z5730,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2507,Z7165,Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5174 u84 84) u117 117),Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6783 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7490,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4299 u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7727 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4623,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1614,Z5601,Z1614,Z1614⟩,⟨(R Z2346 u125 125),(R Z7064 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨(R u7 Z720 7),Z5007,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),(R Z5784 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u114 Z2605 114),Z7240,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5220 u91 91),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1973,(R Z6808 u28 28),Z1973,Z1973⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7561 u108 108),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4362 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5395 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u46 46),Z6919,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3303 126),(R Z7762 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4667,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1649,(R Z5643 u117 117),Z1649,Z1649⟩,⟨(R u63 Z2411 63),Z7092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3534⟩,⟨⟨(R u12 Z771 12),(R (R Z5057 u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1827,(R Z6493 u28 28),Z1827,Z1827⟩,⟨Z2643,(R Z7279 u108 108),Z2643,Z2643⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),(R (R Z5092 u84 84) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1857,(R Z6738 u28 28),Z1857,Z1857⟩,⟨Z2666,Z7412,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,Z5285,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z6846 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7608 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4482,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5456 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6982 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3373,(R Z7833 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z673 u30 30),Z4932,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z7132 u28 28),Z2484,Z2484⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z909 114),(R Z5141 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1919,Z6755,Z1919,Z1919⟩,⟨Z2735,(R Z7452 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z4266 u90 90),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5340 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6876,Z2058,Z2058⟩,⟨(R Z3092 u64 64),(R Z7690 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z450,(R Z4538 u117 117),Z450,Z450⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5492 u91 91),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7039,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z700,(R (R Z4962 u91 91) u117 117),Z700,Z700⟩,⟨(R u114 Z1752 114),(R Z5743 u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7191,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R Z5196 u90 90),Z977,Z977⟩,⟨Z1953,(R Z6789 u108 108),Z1953,Z1953⟩,⟨(R u63 Z2836 63),Z7499,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4308 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5366 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6895,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3208 126),(R Z7742 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4635 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5609,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),(R Z7072 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨(R u71 Z736 71),Z5014,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1799 107),(R Z5828 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7247,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4107 u117 117),Z141,Z141⟩,⟨(R Z1072 u117 117),Z5240,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z6813,Z1977,Z1977⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7578 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4424,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5408 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2171,Z6931,Z2171,Z2171⟩,⟨Z3319,Z7777,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4702,Z621,Z621⟩,⟨Z1653,Z5655,Z1653,Z1653⟩,⟨Z2431,(R Z7097 u28 28),Z2431,Z2431⟩,Z3568⟩,⟨⟨Z787,(R Z5063 u84 84),Z787,Z787⟩,⟨Z1831,Z6681,Z1831,Z1831⟩,⟨Z2647,(R Z7288 u108 108),Z2647,Z2647⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5100 u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u108 108),Z6742,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2674,Z7422,Z2674,Z2674⟩⟩,⟨⟨Z263,(R Z4183 u84 84),Z263,Z263⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6852 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7623 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4494,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1475 93),(R Z5462 u91 91),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2254,(R Z6996 u28 28),Z2254,Z2254⟩,⟨Z3382,Z7847,Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4939 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,Z5709,Z1723,Z1723⟩,⟨Z2495,Z7146,Z2495,Z2495⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5152 u84 84),Z940,Z940⟩,⟨(R Z1923 u117 117),Z6759,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7465,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4276 u90 90),Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5345 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6883,Z2071,Z2071⟩,⟨Z3102,(R Z7696 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨Z2323,(R Z7043 u28 28),Z2323,Z2323⟩,Z3449⟩,⟨⟨Z704,(R Z4987 u117 117),Z704,Z704⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z7204,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R (R Z5204 u90 90) u117 117),Z986,Z986⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7512 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4327 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5374 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6899,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 Z3229 63),(R Z7747 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u12 Z550 12),Z4643,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1638,Z5615,Z1638,Z1638⟩,⟨(R u126 Z2390 126),Z7080,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3509⟩,⟨⟨(R u71 Z745 71),(R Z5032 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨Z2620,(R Z7256 u28 28),Z2620,Z2620⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4124 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,Z5248,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7587,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4439,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5433 u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6936 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z631 93),(R Z4716 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1657,Z5661,Z1657,Z1657⟩,⟨(R u107 Z2440 107),Z7101,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3574⟩,⟨⟨Z800,(R Z5071 u84 84),Z800,Z800⟩,⟨Z1835,Z6716,Z1835,Z1835⟩,⟨Z2652,Z7294,Z2652,Z2652⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5122 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u56 Z2685 56),Z7439,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z270,Z4208,Z270,Z270⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨(R u56 Z2036 56),(R Z6859 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),Z7632,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1490 93),(R (R Z5469 u91 91) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2258 12),(R Z7012 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,(R Z7851 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z684,(R Z4947 u90 90),Z684,Z684⟩,⟨(R Z1736 u50 50),Z5715,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2503 u108 108),Z7158,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5167 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7479 u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4288 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5353 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6887,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7715,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4583,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),(R Z5594 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2339,(R Z7049 u108 108),Z2339,Z2339⟩,Z3455⟩,⟨⟨(R u7 Z713 7),Z4994,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5770 u117 117),Z1765,Z1765⟩,⟨(R u114 Z2596 114),(R Z7223 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5214 u91 91),Z1023,Z1023⟩,⟨Z1966,Z6804,Z1966,Z1966⟩,⟨(R u56 Z2884 56),(R Z7529 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4343 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1200 56),(R Z5380 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z6906,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7756 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4658 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1642,Z5630,Z1642,Z1642⟩,⟨Z2396,Z7084,Z2396,Z2396⟩,Z3524⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6001,Z1823,Z1823⟩,⟨Z2635,Z7273,Z2635,Z2635⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4140 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5256,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4450,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u28 28),(R Z5443 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2228 107),Z6945,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,(R Z7808 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z641 93),(R Z4909 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),(R Z5668 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z7105,Z2461,Z2461⟩,Z3610⟩,⟨⟨Z808,(R (R Z5078 u84 84) u90 90),Z808,Z808⟩,⟨Z1839,(R Z6727 u108 108),Z1839,Z1839⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27842 ok27842)
