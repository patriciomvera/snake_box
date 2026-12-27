import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20603 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 44535388921925) (lf 2105565) (lf 119852807929880)) (node (node (lf 10478164998020239958042) (lf 999892582073188364) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 53332287332377) (lf 3211591) (lf 1035913683047989276)) (node (node (lf 129753983303844) (lf 999917870841004064) (lf 129753983303844) (lf 129753983303844)) (lf 12986944728738600517664) (lf 3473785) (lf 1035922479409578028)) (node (node (lf 12819316918) (lf 972881979022901310) (lf 12819316918) (lf 12819316918)) (lf 3014736) (lf 136347495612427) (lf 1008908578226700346))) (node (node (node (lf 9887797121270128132100) (lf 1035951066711900256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 129757137707204) (lf 3195149) (lf 1117018059967332376)) (node (node (lf 6509830169) (lf 855766396733489174) (lf 6509830169) (lf 6509830169)) (lf 120410684874907) (lf 3424597) (lf 9150620974244193681436)) (node (node (lf 1515685) (lf 14497022040) (lf 1515685) (lf 1515685)) (lf 15369789603) (lf 3473791) (lf 8486421108292781178934)) (node (lf 15235326147) (lf 2056419) (lf 837755296490422296) (lf 1035940071327055948))) (node (node (node (lf 14228357266) (lf 118755108257824) (lf 14228357266) (lf 14228357266)) (lf 14698586323) (lf 3375389) (lf 7527091322972686172188)) (node (node (lf 125905692565667) (lf 7305766419586253045782) (lf 125905692565667) (lf 125905692565667)) (lf 15101305051) (lf 3440993) (lf 837764095804915756)) (node (node (lf 9076653869361651925142) (lf 13556891722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13208400242012121219110) (lf 1026906483658555403) (lf 8412697182392592056374)) (node (lf 117111747289283) (lf 974903) (lf 94565113888792) (lf 1117004865827848268))) (node (node (node (lf 1269787) (lf 122053643321438) (lf 1269787) (lf 1269787)) (lf 14832804037) (lf 3408183) (lf 7822338307344378200092)) (node (node (lf 102815948431523) (lf 127553684242458) (lf 102815948431523) (lf 102815948431523)) (lf 6376087639) (lf 3506539) (lf 1026915279752052780)) (node (node (lf 1126004372998078618) (lf 127556637884486) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1630363545428901930) (lf 918836583665713163) (lf 8486421110491804434490)) (node (lf 1908935) (lf 141303956185273) (lf 1116994970222805016) (lf 8486529211176512684116)))) (node (node (node (node (lf 13020446866) (lf 8412724223781565628506) (lf 13020446866) (lf 13020446866)) (lf 42336231399437) (lf 7449862207) (lf 7114244120)) (node (node (lf 14832345243) (lf 107764488110092) (lf 14832345243) (lf 14832345243)) (lf 136904298930389) (lf 3244363) (lf 8412697168098940895260)) (node (node (lf 3959873587) (lf 107763145932836) (lf 3959873587) (lf 3959873587)) (lf 1153045214564942040) (lf 3219847) (lf 7822257256844736544822)) (node (node (lf 21475344444) (lf 127556100407358) (lf 21475344444) (lf 21475344444)) (lf 958515) (lf 119853881704459) (lf 9150620990736868098106))) (node (node (node (lf 1812127763) (lf 9150621013826612281444) (lf 1812127763) (lf 1812127763)) (lf 5302214727) (lf 3211535) (lf 6715389547731715719196)) (node (node (lf 11476967587) (lf 90170020102166) (lf 11476967587) (lf 11476967587)) (lf 9224362949183415074970) (lf 3359063) (lf 7822239236948668891180)) (node (node (lf 11437512784544503578662) (lf 12751339582) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876069) (lf 100059182202891) (lf 8265096208204882935862)) (node (lf 14161633475) (lf 1728691) (lf 1008892084880637976) (lf 8412697194487219961932))) (node (node (node (lf 84023517546408279848181766) (lf 14899126366) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14698569875) (lf 3522845) (lf 8264961085922410414108)) (node (node (lf 1368103) (lf 1044939577221431318) (lf 1368103) (lf 1368103)) (lf 15101305045) (lf 3391845) (lf 8043699245025388494892)) (node (node (lf 16711622839) (lf 15571026008) (lf 16711622839) (lf 16711622839)) (lf 1108013067185963206) (lf 819749693805658123) (lf 8412724203990356328502)) (node (lf 15369674949) (lf 16712130743) (lf 954863182198259736) (lf 1035944469373567060))) (node (node (node (lf 120409073885339) (lf 82468740972556) (lf 120409073885339) (lf 120409073885339)) (lf 48934106488855) (lf 3473723) (lf 8486421093999130017820)) (node (node (lf 12483649698) (lf 1900576) (lf 12483649698) (lf 12483649698)) (lf 15034212570) (lf 3408241) (lf 8265123224305089069100)) (node (node (lf 4094124077) (lf 111063023337546) (lf 4094124077) (lf 4094124077)) (lf 15906676909) (lf 1116994970222805003) (lf 8043735281518988918842)) (node (lf 1908953) (lf 1153058410315186360) (lf 1008918473160097816) (lf 9150621005030519259220)))) (node (node (node (node (lf 319495) (lf 8486529214475047567450) (lf 319495) (lf 319495)) (lf 51132458639373) (lf 210014103650366) (lf 119853881704472)) (node (node (lf 4228128799) (lf 15570763788) (lf 4228128799) (lf 4228128799)) (lf 52233044189259) (lf 3457357) (lf 8412724189696705167388)) (node (node (lf 1466515) (lf 972878685722574886) (lf 1466515) (lf 1466515)) (lf 140752589668568) (lf 3441021) (lf 8412553067204515938358)) (node (node (lf 21475328032) (lf 1044953874362466378) (lf 21475328032) (lf 21475328032)) (lf 811091) (lf 1117015860944044043) (lf 8265096220299510841420))) (node (node (node (lf 1728659) (lf 138000118136844) (lf 1728659) (lf 1728659)) (lf 6510223439) (lf 3211543) (lf 774704903586414620)) (node (node (lf 12013854883) (lf 10066984982) (lf 12013854883) (lf 12013854883)) (lf 6241869901) (lf 3391835) (lf 8412535047308448284716)) (node (node (lf 105015777091735) (lf 12751585342) (lf 105015777091735) (lf 105015777091735)) (lf 1603345245796859940) (lf 136347495104523) (lf 9150539923744552026166)) (node (lf 55531042021443) (lf 958549) (lf 1116978477548142616) (lf 8412724216084984234060))) (node (node (node (lf 12215050386) (lf 2056302) (lf 12215050386) (lf 12215050386)) (lf 102762974726248130400632900) (lf 3457321) (lf 7822257242551085383708)) (node (node (lf 15436406946) (lf 909809593470238742) (lf 15436406946) (lf 15436406946)) (lf 14832803997) (lf 3359079) (lf 954857684774584364)) (node (node (lf 11584834534455804051498) (lf 104465953325118) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 136904835916005) (lf 1035922479140667403) (lf 1026920777712959542)) (node (lf 12027736546106338197510) (lf 206716307161204) (lf 1026920777309929496) (lf 8412697198885266473044))) (node (node (node (lf 119859250954395) (lf 891797393312530444) (lf 119859250954395) (lf 119859250954395)) (lf 1777753) (lf 3408193) (lf 8265096193911231774748)) (node (node (lf 33538124849165) (lf 108863999754272) (lf 33538124849165) (lf 33538124849165)) (lf 53332690051153) (lf 3506545) (lf 9150566939844758159404)) (node (node (lf 4094009373) (lf 999917876880851032) (lf 4094009373) (lf 4094009373)) (lf 909419) (lf 1117004865827602443) (lf 9150539925943575281722)) (node (lf 99739700883462732043010058) (lf 2056411) (lf 1117004865827602456) (lf 119853881704534)))) (node (node (node (node (lf 352267) (lf 9150621008329054142554) (lf 352267) (lf 352267)) (lf 120960038027460) (lf 3449251) (lf 123152416636952)) (node (node (lf 2214846489) (lf 111058056986636) (lf 2214846489) (lf 2214846489)) (lf 12765570287955624935450) (lf 3244369) (lf 8486529180390187106332)) (node (node (lf 12550824099) (lf 12752191550) (lf 12550824099) (lf 12550824099)) (lf 7181475939) (lf 3359103) (lf 7822338321638029361206)) (node (node (lf 5033746499) (lf 122053173428304) (lf 5033746499) (lf 5033746499)) (lf 2056439) (lf 1117019159478976523) (lf 9150539935839179931724))) (node (node (node (lf 1286291) (lf 1130512368456482842) (lf 1286291) (lf 1286291)) (lf 5839167571) (lf 3424537) (lf 8486276978811053899804)) (node (node (lf 8338730055520019054755) (lf 972878684648833046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6510321693) (lf 3539291) (lf 7822257251347178405932)) (node (node (lf 105015642742935) (lf 118760544075846) (lf 105015642742935) (lf 105015642742935)) (lf 1062975421309026468) (lf 918820090991050763) (lf 1035927976699150390)) (node (lf 11953940565910645915652) (lf 8121147479) (lf 94563771711512) (lf 8486529206778466173004))) (node (node (node (lf 153933775577110) (lf 999910175803162698) (lf 153933775577110) (lf 153933775577110)) (lf 12544308438262711230532) (lf 3440941) (lf 8412553052910864777244)) (node (node (lf 2424870) (lf 12349292570) (lf 2424870) (lf 2424870)) (lf 6510338139) (lf 3359083) (lf 954857686116761644)) (node (node (lf 105015911276699) (lf 107764488208452) (lf 105015911276699) (lf 105015911276699)) (lf 136355080093924) (lf 981884780365135883) (lf 1116992771199942710)) (node (lf 15436669122) (lf 141303956299993) (lf 954865381221548056) (lf 8412724220483030745172))) (node (node (node (lf 18143888236557) (lf 12348293132) (lf 18143888236557) (lf 18143888236557)) (lf 66526963769431) (lf 3522881) (lf 9150539909450900865052)) (node (node (lf 1351112876580175884) (lf 104458973855776) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 53332689952801) (lf 3375481) (lf 9150593961442522431532)) (node (node (lf 516151) (lf 122058139615326) (lf 516151) (lf 516151)) (lf 7449960551) (lf 1117009263874179083) (lf 981886980462428218)) (node (lf 14631403723) (lf 208914994659388) (lf 1026937269984591896) (lf 123152416637014))))) (node (node (node (node (node (lf 1335443) (lf 126450951569494) (lf 1335443) (lf 1335443)) (lf 51132727140427) (lf 1941725) (lf 123151745466392)) (node (node (lf 85837127663781805736280076) (lf 93465870680076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66526426865689) (lf 3227975) (lf 85769021210652)) (node (node (lf 15839109284) (lf 127557845057568) (lf 15839109284) (lf 15839109284)) (lf 12986944728738600452128) (lf 3506553) (lf 9150620983040286703660)) (node (node (lf 1564858) (lf 999903577189777470) (lf 1564858) (lf 1564858)) (lf 974965) (lf 1008926169741606923) (lf 9150593969139103825978))) (node (node (node (lf 9887797121271134789642) (lf 9150621011627589025888) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 5436465227) (lf 3244301) (lf 126450951569432)) (node (node (lf 10625756950164884652056) (lf 891795194289324054) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9224371956933029675210) (lf 3473749) (lf 1116978477548781596)) (node (node (lf 12349489316) (lf 1900728) (lf 12349489316) (lf 12349489316)) (lf 15504007363) (lf 3506559) (lf 9150503894947532996662)) (node (lf 13624729795) (lf 2056371) (lf 918820090991050776) (lf 112157300277324))) (node (node (node (lf 1237015) (lf 1507445) (lf 1237015) (lf 1237015)) (lf 14295916739) (lf 3391773) (lf 7822239228152575868956)) (node (node (lf 15369281699) (lf 855766397941694486) (lf 15369281699) (lf 15369281699)) (lf 14832853205) (lf 3490145) (lf 9150422824656682041388)) (node (node (lf 9076626847213796245654) (lf 14496235600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108608643239) (lf 1035913683047514123) (lf 8486484158687564480566)) (node (lf 125907840311491) (lf 7986798647) (lf 1116987273641295896) (lf 981901273039814740))) (node (node (node (lf 85232590831888008332066826) (lf 101165136265228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 990910679573217476) (lf 3424567) (lf 8043699236229295472668)) (node (node (lf 11544125602) (lf 1044953871141240858) (lf 11544125602) (lf 11544125602)) (lf 105784551419033653416149022) (lf 3539307) (lf 1035922479141011500)) (node (node (lf 1126004372998013082) (lf 108864000081990) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1630361895557480490) (lf 981886979388424203) (lf 918836585679126586)) (node (lf 15638143173) (lf 141303956054201) (lf 954875276826345496) (lf 1026937270387376212)))) (node (node (node (node (lf 4630618117) (lf 8486511200076538052698) (lf 4630618117) (lf 4630618117)) (lf 51132727140421) (lf 210014640652382) (lf 136347495612440)) (node (node (lf 14765236378) (lf 111063023042572) (lf 14765236378) (lf 14765236378)) (lf 16711885013) (lf 3342667) (lf 8486484144393913319452)) (node (node (lf 1499315) (lf 15570599972) (lf 1499315) (lf 1499315)) (lf 123709958095064) (lf 3375485) (lf 837769592020877366)) (node (node (lf 175926021685280) (lf 909835983762571334) (lf 175926021685280) (lf 175926021685280)) (lf 974947) (lf 1117012562409111563) (lf 1116994970223198266))) (node (node (node (lf 1237139) (lf 1117018059967381604) (lf 1237139) (lf 1237139)) (lf 6375989323) (lf 3244303) (lf 6862963500321660567580)) (node (node (lf 12013838499) (lf 12349259798) (lf 12013838499) (lf 12013838499)) (lf 1810525) (lf 3408215) (lf 819749695953223724)) (node (node (lf 11437512784544503578646) (lf 118760007204926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1603345245797105732) (lf 123151744958475) (lf 8412670160794827784246)) (node (lf 15235375299) (lf 1126035161941164210) (lf 1026906483658555416) (lf 8486484170782192386124))) (node (node (node (lf 84023517546408279781031942) (lf 16846143582) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 981901281160872082) (lf 3244321) (lf 819740901202378780)) (node (node (lf 6912663591) (lf 7453367393773962166294) (lf 6912663591) (lf 6912663591)) (lf 15101305037) (lf 3424613) (lf 8265060173910305767468)) (node (node (lf 16644513974) (lf 15571075166) (lf 16644513974) (lf 16644513974)) (lf 1108013067185963174) (lf 837764092583575559) (lf 8486511180285328752694)) (node (lf 125908377247941) (lf 16577781943) (lf 100061329932312) (lf 116555346788436))) (node (node (node (lf 120409073868947) (lf 765696601867108364) (lf 120409073868947) (lf 120409073868947)) (lf 52232641372183) (lf 3522875) (lf 918820093004709916)) (node (node (lf 1417261) (lf 901152) (lf 1417261) (lf 1417261)) (lf 1835231) (lf 3441009) (lf 8412697176895033917484)) (node (node (lf 4094124061) (lf 122058139484240) (lf 4094124061) (lf 4094124061)) (lf 15906480301) (lf 981896874993221643) (lf 8265096210403906191418)) (node (lf 127557845958852) (lf 1153058410315055288) (lf 1026932871938015256) (lf 1117009263874359380)))) (node (node (node (node (lf 581639) (lf 1026940568922259546) (lf 581639) (lf 581639)) (lf 12249052440094493458444) (lf 17249018081) (lf 1117012562409111576)) (node (node (lf 2080595991) (lf 909831583300042764) (lf 2080595991) (lf 2080595991)) (lf 52232909840411) (lf 3490125) (lf 8486511165991677591580)) (node (node (lf 12550856883) (lf 12349423658) (lf 12550856883) (lf 12550856883)) (lf 140752589652184) (lf 3473789) (lf 8486340043499488362550)) (node (node (lf 1597507) (lf 999910175333400650) (lf 1597507) (lf 1597507)) (lf 811059) (lf 1035953265466703883) (lf 8412670172889455689804))) (node (node (node (lf 10403111059) (lf 958476) (lf 10403111059) (lf 10403111059)) (lf 6510223437) (lf 3227927) (lf 8043555121041219354652)) (node (node (lf 15235080355) (lf 118757322850326) (lf 15235080355) (lf 15235080355)) (lf 6241869853) (lf 3440987) (lf 819749697295401004)) (node (node (lf 135802505339063) (lf 118760409858116) (lf 135802505339063) (lf 135802505339063)) (lf 1062977070778040516) (lf 774704900767711243) (lf 981884780365398070)) (node (lf 55531042086981) (lf 2023543) (lf 837764092583575576) (lf 8486511192379956658252))) (node (node (node (lf 1491095) (lf 122058139672670) (lf 1491095) (lf 1491095)) (lf 12544308438262711230546) (lf 3522857) (lf 837755298369716252)) (node (node (lf 126456052375714) (lf 972859988790345750) (lf 126456052375714) (lf 126456052375714)) (lf 14832738461) (lf 3408231) (lf 8043735273822407524396)) (node (node (lf 11584834534455804051482) (lf 972881985465417790) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15638257893) (lf 94565113888779) (lf 9150611981338590085174)) (node (lf 12027736550504854511622) (lf 1693419988264583256) (lf 1035927976698888216) (lf 8486484175180238897236))) (node (node (node (lf 981886983818403986) (lf 909811792090447884) (lf 981886983818403986) (lf 981886983818403986)) (lf 53332287348821) (lf 3440961) (lf 8412670146501176623132)) (node (node (lf 1351112876580225060) (lf 12348686368) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 53332690051105) (lf 3539313) (lf 8412724198492798189612)) (node (node (lf 1564735) (lf 127557845844056) (lf 1564735) (lf 1564735)) (lf 909415) (lf 1035944469373550603) (lf 981886979388653626)) (node (lf 120410282221763) (lf 2056379) (lf 116554004594712) (lf 1117012562409111638)))) (node (node (node (node (lf 614411) (lf 1117012562409242714) (lf 614411) (lf 614411)) (lf 129756131049668) (lf 3482023) (lf 1117015860944044056)) (node (node (lf 2214830105) (lf 15569911820) (lf 2214830105) (lf 2214830105)) (lf 12765561280206010400794) (lf 3342673) (lf 1026906484061798428)) (node (node (lf 12550824083) (lf 13154844740) (lf 12550824083) (lf 12550824083)) (lf 7181492323) (lf 3383707) (lf 918834385313693750)) (node (node (lf 13356277955) (lf 999917871914795096) (lf 13356277955) (lf 13356277955)) (lf 2023651) (lf 136347495776267) (lf 981896874993303628))) (node (node (node (lf 14295474323) (lf 1130514567479771162) (lf 14295474323) (lf 14295474323)) (lf 6107603027) (lf 3490073) (lf 774704904928591900)) (node (node (lf 1351717) (lf 127555698081814) (lf 1351717) (lf 1351717)) (lf 6241820749) (lf 3211615) (lf 837764094462738476)) (node (node (lf 135801968320663) (lf 122059079008326) (lf 135801968320663) (lf 135801968320663)) (lf 1062977070777794724) (lf 85767678558219) (lf 100062672371766)) (node (lf 13758931139) (lf 8121147447) (lf 981879282806915096) (lf 9150611993433217990732))) (node (node (node (lf 153937533673494) (lf 16846225488) (lf 153937533673494) (lf 153937533673494)) (lf 14564368595) (lf 3457325) (lf 8486340029205837201436)) (node (node (lf 2424868) (lf 104463939911706) (lf 2424868) (lf 2424868)) (lf 6510338135) (lf 3391851) (lf 9150539918246993887276)) (node (node (lf 105015911211163) (lf 999906881764573252) (lf 105015911211163) (lf 105015911211163)) (lf 61030076604459) (lf 1008906378532012043) (lf 7822338323837052616762)) (node (lf 14564253893) (lf 141303956299961) (lf 102260353220632) (lf 8486511196778003169364))) (node (node (node (lf 51129505521677) (lf 101166478606348) (lf 51129505521677) (lf 51129505521677)) (lf 53332287348761) (lf 3547567) (lf 981870486714236956)) (node (node (lf 130303739125925) (lf 972881979022753824) (lf 130303739125925) (lf 130303739125925)) (lf 53332555735073) (lf 3408249) (lf 8486529189186280128556)) (node (node (lf 516143) (lf 15570763886) (lf 516143) (lf 516143)) (lf 24696963152) (lf 123151745466379) (lf 9150566947541339553850)) (node (lf 119860459299010) (lf 2105595) (lf 1035944469373550616) (lf 1117015860944044118))))) (node (node (node (node (node (lf 1597587) (lf 1117019159478976598) (lf 1597587) (lf 1597587)) (lf 44535388921869) (lf 140754267504860) (lf 125351037157400)) (node (node (lf 10478164998020038606860) (lf 1507340) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 66526963769369) (lf 3260743) (lf 1116978477548617756)) (node (node (lf 7449600047) (lf 127558247759904) (lf 7449600047) (lf 7449600047)) (lf 12986944728738332016672) (lf 3539321) (lf 1116987273641803820)) (node (node (lf 1564854) (lf 8191327250706466537534) (lf 1564854) (lf 1564854)) (lf 958563) (lf 1026940568519524363) (lf 1026922976736215098))) (node (node (node (lf 9961593105864873558022) (lf 1117015860944126048) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 5436465223) (lf 3326221) (lf 1117019159478976536)) (node (node (lf 2617548835) (lf 999881586956828694) (lf 2617548835) (lf 2617548835)) (lf 9224371956933029675162) (lf 3490133) (lf 6863008545114027376684)) (node (node (lf 1499191) (lf 1507438) (lf 1499191) (lf 1499191)) (lf 15504007331) (lf 3539327) (lf 954863182332723254)) (node (lf 14161600707) (lf 1859795) (lf 85767678558232) (lf 1117004865827684428))) (node (node (node (lf 47832447000599) (lf 2056376) (lf 47832447000599) (lf 47832447000599)) (lf 14295916691) (lf 3473693) (lf 819740899860201500)) (node (node (lf 15369347237) (lf 7969849206241004863510) (lf 15369347237) (lf 15369347237)) (lf 14832853197) (lf 3514795) (lf 7822338316140471222316)) (node (node (lf 9076653869361651826838) (lf 1900624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 128108608413863) (lf 85769020735499) (lf 981884781439172662)) (node (lf 14295867589) (lf 7986667575) (lf 837769590141796376) (lf 1008922871206690900))) (node (node (node (lf 102814874558611) (lf 855766396733407244) (lf 102814874558611) (lf 102814874558611)) (lf 52232775721031) (lf 3359035) (lf 8265060165114212745244)) (node (node (lf 12483657899) (lf 1507360) (lf 12483657899) (lf 12483657899)) (lf 15034212570) (lf 3285391) (lf 94565114232876)) (node (node (lf 1126002723126591642) (lf 111063023091786) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13355938164155175485482) (lf 1035930175722176523) (lf 9150503897146556252218)) (node (lf 1777861) (lf 136904835801273) (lf 112155958018072) (lf 9150611997831264501844)))) (node (node (node (node (lf 4630814725) (lf 1008926170412744794) (lf 4630814725) (lf 4630814725)) (lf 44535388872717) (lf 210014640652350) (lf 1008926169741606936)) (node (node (lf 2214846491) (lf 12348686348) (lf 2214846491) (lf 2214846491)) (lf 16711950553) (lf 3375437) (lf 981870487788011548)) (node (node (lf 1532083) (lf 999889284612472868) (lf 1532083) (lf 1532083)) (lf 1153045214564942040) (lf 3391869) (lf 8043618185729653817398)) (node (node (lf 175926021685280) (lf 127556637032518) (lf 175926021685280) (lf 175926021685280)) (lf 974931) (lf 1035951066443415563) (lf 954875276960628812))) (node (node (node (lf 1269907) (lf 1117019159479009382) (lf 1269907) (lf 1269907)) (lf 7449731143) (lf 3260687) (lf 7527046286976412385308)) (node (node (lf 15235063971) (lf 104463671476246) (lf 15235063971) (lf 15235063971)) (lf 6510321755) (lf 3490135) (lf 8043600165833586163756)) (node (node (lf 101717107957927) (lf 122058542137406) (lf 101717107957927) (lf 101717107957927)) (lf 1603345245797105700) (lf 126450682494987) (lf 8486457137089800208438)) (node (lf 8338874188302428700867) (lf 991349) (lf 1035913683047514136) (lf 981896876067078220))) (node (node (node (lf 12215050386) (lf 1900661) (lf 12215050386) (lf 12215050386)) (lf 1744981) (lf 3408169) (lf 9150404801462079504412)) (node (node (lf 127005875298467) (lf 882787995705966614) (lf 127005875298467) (lf 127005875298467)) (lf 15101304989) (lf 3506533) (lf 918828889097732140)) (node (node (lf 1531963) (lf 14899069022) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 837764092583575563) (lf 1008906379203444790)) (node (lf 1026937276964839618) (lf 2039929) (lf 981884780365135896) (lf 1117009263874195540))) (node (node (node (lf 102265051635858) (lf 101165404733452) (lf 102265051635858) (lf 102265051635858)) (lf 103367511432038939215151174) (lf 3350935) (lf 9150503880653881835548)) (node (node (lf 33538124898341) (lf 104465953177632) (lf 33538124898341) (lf 33538124898341)) (lf 1827034) (lf 3457393) (lf 8486484153190006341676)) (node (node (lf 499757) (lf 15570763856) (lf 499757) (lf 499757)) (lf 130307430383788) (lf 1035940071326973963) (lf 8486457139288823463994)) (node (lf 1663051) (lf 1121531562716496056) (lf 1035940071326973976) (lf 1008926169741606998)))) (node (node (node (node (lf 106507) (lf 9150612001129799385178) (lf 106507) (lf 106507)) (lf 12249052438445024641036) (lf 17249009888) (lf 1026943867054456856)) (node (node (lf 6375596059) (lf 127556636950540) (lf 6375596059) (lf 6375596059)) (lf 12765570287955625001034) (lf 3178833) (lf 1008892085552283676)) (node (node (lf 12282388643) (lf 15570649130) (lf 12282388643) (lf 12282388643)) (lf 1859683) (lf 3506557) (lf 837769593363054646)) (node (node (lf 4765294659) (lf 127557845057616) (lf 4765294659) (lf 4765294659)) (lf 679987) (lf 125351439925259) (lf 8486457149184428113996))) (node (node (node (lf 14161207443) (lf 1130494776270176282) (lf 14161207443) (lf 14161207443)) (lf 1513262256791076940) (lf 3277079) (lf 8264916049926136627228)) (node (node (lf 12013887651) (lf 122055857782806) (lf 12013887651) (lf 12013887651)) (lf 6510321749) (lf 3473755) (lf 9150404810258172526636)) (node (node (lf 105015642841255) (lf 111063962566726) (lf 105015642841255) (lf 105015642841255)) (lf 1062977070778040484) (lf 819740897712504843) (lf 1008906378532274230)) (node (lf 55531042021381) (lf 991351) (lf 918828887084204056) (lf 1008918473831350348))) (node (node (node (lf 12215050386) (lf 138004280098878) (lf 12215050386) (lf 12215050386)) (lf 12544308436063486623812) (lf 3375405) (lf 8043618171436002656284)) (node (node (lf 15436529831) (lf 999883785980084250) (lf 15436529831) (lf 15436529831)) (lf 1826911) (lf 3424615) (lf 8265096202707324796972)) (node (node (lf 11584834534455803985946) (lf 891820490707484740) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16712016103) (lf 1116987273641295883) (lf 1035927976967716918)) (node (lf 98531217821735768159698950) (lf 206716307144792) (lf 100062672109592) (lf 981901274113589332))) (node (node (node (lf 119859250946194) (lf 999883785980035084) (lf 119859250946194) (lf 119859250946194)) (lf 66526426882133) (lf 3473729) (lf 8486457122796149047324)) (node (node (lf 1351112876580225036) (lf 122058139484192) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 53332690018385) (lf 3391859) (lf 8486511174787770613804)) (node (node (lf 4228341815) (lf 118759604731992) (lf 4228341815) (lf 4228341815)) (lf 909391) (lf 116555346771975) (lf 1035930175722405946)) (node (lf 119860459299010) (lf 958525) (lf 981901273039798296) (lf 1026943867054456918)))) (node (node (node (node (lf 42334217805837) (lf 1026943867457142880) (lf 42334217805837) (lf 42334217805837)) (lf 129757137707210) (lf 3514795) (lf 1035953265466703896)) (node (node (lf 53328528777241) (lf 122053173428236) (lf 53328528777241) (lf 53328528777241)) (lf 12765570287405265141786) (lf 3375445) (lf 9150611967044938924060)) (node (node (lf 1515699) (lf 13289062470) (lf 1515699) (lf 1515699)) (lf 15504023779) (lf 3408255) (lf 8043699250522946633782)) (node (node (lf 13624713411) (lf 127558247891038) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 774704900767711256) (lf 1008918473160179788))) (node (node (node (lf 1745043) (lf 137999044952090) (lf 1745043) (lf 1745043)) (lf 5704933395) (lf 3522841) (lf 9150359765465805717532)) (node (node (lf 6778363941) (lf 101165136986134) (lf 6778363941) (lf 6778363941)) (lf 6241820701) (lf 3375457) (lf 8264979109117012951084)) (node (node (lf 7010591510958326464662) (lf 15570878534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 981870486713761803) (lf 1116992771199778870)) (node (lf 14295802051) (lf 974951) (lf 1008900880973791256) (lf 1035940071595622476))) (node (node (node (lf 1261056276323049494) (lf 138004280311896) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 14832804051) (lf 3522861) (lf 837755299711893532)) (node (node (lf 1400875) (lf 1044943975536443418) (lf 1400875) (lf 1400875)) (lf 6510338127) (lf 3441003) (lf 981879282807259180)) (node (node (lf 102816351084699) (lf 127556503666756) (lf 102816351084699) (lf 102816351084699)) (lf 1630363545429098570) (lf 1035927976698888203) (lf 8043699252721969889338)) (node (lf 1630405) (lf 136905775456441) (lf 1035930175722176536) (lf 1008922871877861460))) (node (node (node (lf 10478020867438799962124) (lf 855777391849848844) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 66526426882073) (lf 3195205) (lf 1008892084881113116)) (node (node (lf 129753983303844) (lf 999903577189629984) (lf 129753983303844) (lf 129753983303844)) (lf 53332287299617) (lf 3424633) (lf 1026915280154820652)) (node (node (lf 516127) (lf 7969885257028256448574) (lf 516127) (lf 516127)) (lf 3014766) (lf 126450683002891) (lf 8412724206189379584058)) (node (lf 14631395522) (lf 2056429) (lf 116555346771992) (lf 1035953265466703958))))) (node (node (node (node (node (lf 1597603) (lf 136347495776342) (lf 1597603) (lf 1597603)) (lf 51132458688581) (lf 7986864191) (lf 126450683002904)) (node (node (lf 10478164998020239958028) (lf 1900556) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 15101272277) (lf 3342663) (lf 8265123215508996046876)) (node (node (lf 1466419) (lf 104464611000356) (lf 1466419) (lf 1466419)) (lf 12986944727638820388896) (lf 3187075) (lf 7527109351664846848054)) (node (node (lf 4228358177) (lf 1044953873557159998) (lf 4228358177) (lf 4228358177)) (lf 958547) (lf 1035947767908483083) (lf 9150611983537613340730))) (node (node (node (lf 1204243) (lf 1035953265735155812) (lf 1204243) (lf 1204243)) (lf 7449747535) (lf 3162383) (lf 136347495776280)) (node (node (lf 11208532131) (lf 127553415413782) (lf 11208532131) (lf 11208532131)) (lf 9224371956933029609626) (lf 3539285) (lf 7527091331768779194412)) (node (node (lf 34638307581975) (lf 111063425695806) (lf 34638307581975) (lf 34638307581975)) (lf 1035953273856082082) (lf 94560952975371) (lf 8043735279319965663286)) (node (lf 15235342531) (lf 1859763) (lf 981870486713761816) (lf 8265123241897275113548))) (node (node (node (lf 84022336846697872777953286) (lf 16845881406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14698569923) (lf 3490077) (lf 8043600157037493141532)) (node (node (lf 125355869642914) (lf 8191210135125922136086) (lf 125355869642914) (lf 125355869642914)) (lf 14832853149) (lf 3375461) (lf 918828887755554860)) (node (node (lf 9076653868811560468630) (lf 122060286967896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127008828350631) (lf 1116978477548142603) (lf 9150566945342316298294)) (node (lf 15369609413) (lf 16712130791) (lf 918834384642424856) (lf 1026937269984608340))) (node (node (node (lf 120407060603027) (lf 882787994900283404) (lf 120407060603027) (lf 120407060603027)) (lf 52232775720983) (lf 3391803) (lf 8412634117704157593628)) (node (node (lf 102266125508770) (lf 655392) (lf 102266125508770) (lf 102266125508770)) (lf 15034212570) (lf 3375473) (lf 1116987273641639980)) (node (node (lf 499771) (lf 127556906319946) (lf 499771) (lf 499771)) (lf 15906676941) (lf 102261695397899) (lf 954865381355978810)) (node (lf 1908933) (lf 1153058410315186392) (lf 981896874993221656) (lf 1035944469642133588)))) (node (node (node (node (lf 188423) (lf 9150593986731289870426) (lf 188423) (lf 188423)) (lf 51132727140365) (lf 210014640521278) (lf 1026940568519524376)) (node (node (lf 2214846487) (lf 122058139484172) (lf 2214846487) (lf 2214846487)) (lf 1794139) (lf 3391821) (lf 9150566931048665137180)) (node (node (lf 1466531) (lf 12349390886) (lf 1466531) (lf 1466531)) (lf 140752589668572) (lf 3416479) (lf 8264979114614571089974)) (node (node (lf 21475344416) (lf 1044953874094030918) (lf 21475344416) (lf 21475344416)) (lf 974899) (lf 123152416636939) (lf 8043735291414593568844))) (node (node (node (lf 1466515) (lf 84670247288844) (lf 1466515) (lf 1466515)) (lf 7449862223) (lf 3326223) (lf 7822194192156302082076)) (node (node (lf 11476983971) (lf 108861718052886) (lf 11476983971) (lf 11476983971)) (lf 6241869909) (lf 3359067) (lf 8264961094718503436332)) (node (node (lf 105015777091751) (lf 15570812990) (lf 105015777091751) (lf 105015777091751)) (lf 13134604253569890156580) (lf 7113736203) (lf 954863183674900534)) (node (lf 1613893) (lf 958565) (lf 85769020735512) (lf 9150566957436944203852))) (node (node (node (lf 1237138) (lf 958574) (lf 1237138) (lf 1237138)) (lf 51133264076869) (lf 3424553) (lf 7527109337371195686940)) (node (node (lf 12215181474) (lf 7969885235038023893014) (lf 12215181474) (lf 12215181474)) (lf 14832804045) (lf 3539301) (lf 9150503889449974857772)) (node (node (lf 34638710399003) (lf 1900654) (lf 34638710399003) (lf 34638710399003)) (lf 1108012517094375590) (lf 1008900880973791243) (lf 8486529194683838267446)) (node (lf 12027664488512300269574) (lf 1693419988264583256) (lf 1008906378532012056) (lf 8265123246295321624660))) (node (node (node (lf 119857237680274) (lf 855768595756695564) (lf 119857237680274) (lf 119857237680274)) (lf 103367511432038939215151126) (lf 3375425) (lf 8043735265026314502172)) (node (node (lf 24741897609229) (lf 107764488110112) (lf 24741897609229) (lf 24741897609229)) (lf 1843297) (lf 3482023) (lf 981879283881033772)) (node (node (lf 499741) (lf 12348932176) (lf 499741) (lf 499741)) (lf 7449960551) (lf 112157300195339) (lf 954865382698156090)) (node (lf 58829979623499) (lf 1153058409375531192) (lf 112157300195352) (lf 1026940568519524438)))) (node (node (node (node (lf 221195) (lf 1035947768177016922) (lf 221195) (lf 221195)) (lf 1062970472097464516) (lf 3195139) (lf 1035951066443415576)) (node (node (lf 6375596055) (lf 999910174259494924) (lf 6375596055) (lf 6375596055)) (lf 12765570287955625000986) (lf 3211601) (lf 9150593952646429409308)) (node (node (lf 12282388627) (lf 127555698245674) (lf 12282388627) (lf 12282388627)) (lf 6913040483) (lf 3539325) (lf 9150422830154240180278)) (node (node (lf 5033730115) (lf 118754638495824) (lf 5033730115) (lf 5033730115)) (lf 13651122103079349665842) (lf 126450951569419) (lf 954875278302806092))) (node (node (node (lf 12013756563) (lf 1130496975293464602) (lf 12013756563) (lf 12013756563)) (lf 1728595) (lf 3326231) (lf 8412490002516081475612)) (node (node (lf 15235113123) (lf 15570485270) (lf 15235113123) (lf 15235113123)) (lf 6510321741) (lf 3490139) (lf 7527109346167288709164)) (node (node (lf 100617327796375) (lf 13288210502) (lf 100617327796375) (lf 100617327796375)) (lf 1044961022799544484) (lf 837755296490422283) (lf 1026920777310191670)) (node (lf 11953868503918561476612) (lf 8121147495) (lf 954857684640038936) (lf 9150593979034708475980))) (node (node (node (lf 48930482233367) (lf 138004280164422) (lf 48930482233367) (lf 48930482233367)) (lf 12544308438262509879364) (lf 3391789) (lf 8264979100320919928860)) (node (node (lf 19864535076) (lf 127553683849242) (lf 19864535076) (lf 19864535076)) (lf 53332690034775) (lf 3457383) (lf 8412670155297269645356)) (node (node (lf 11584825526706189451290) (lf 909834889216999492) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16712016101) (lf 837769590141796363) (lf 9150620988537844842550)) (node (lf 15503777987) (lf 141303956300009) (lf 1116992771199516696) (lf 9150566961834990714964))) (node (node (node (lf 1286173) (lf 84669777526796) (lf 1286173) (lf 1286173)) (lf 48934106603545) (lf 3506497) (lf 954848890023739420)) (node (node (lf 11068316684945203691532) (lf 15570763808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332690018337) (lf 3252619) (lf 1008900881645305900)) (node (node (lf 516155) (lf 127558248497246) (lf 516155) (lf 516155)) (lf 909359) (lf 116555346771979) (lf 8265123232001670463546)) (node (lf 13691871426) (lf 761917) (lf 1008922871206674456) (lf 1035951066443415638)))) (node (node (node (node (lf 9887797112474035109892) (lf 9150612004428334268512) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1062970472097464516) (lf 3383707) (lf 125351439925272)) (node (node (lf 6509830173) (lf 101165136347158) (lf 6509830173) (lf 6509830173)) (lf 122610379350171) (lf 3391829) (lf 1035913683316555804)) (node (node (lf 1466533) (lf 1507408) (lf 1466533) (lf 1466533)) (lf 15369789635) (lf 3441023) (lf 8265060179407863906358)) (node (lf 14161584323) (lf 2023603) (lf 819740897712504856) (lf 1026932871938097228))) (node (node (node (lf 1745053) (lf 958496) (lf 1745053) (lf 1745053)) (lf 6107619411) (lf 3195163) (lf 6863008536317934354460)) (node (node (lf 11611185315) (lf 7231979443291280621590) (lf 11611185315) (lf 11611185315)) (lf 6241755165) (lf 3408225) (lf 8486340038001930223660)) (node (node (lf 9076653869361651925158) (lf 15570911306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61029808136231) (lf 1008892084880637963) (lf 8265123229802647207990)) (node (lf 15369543875) (lf 974935) (lf 1035922479140667416) (lf 9150621000632472748108))) (node (node (node (lf 153937533730841) (lf 127558247948382) (lf 153937533730841) (lf 153937533730841)) (lf 14295916741) (lf 3359031) (lf 9150422815860589019164)) (node (node (lf 58827831877675) (lf 909811794506760218) (lf 58827831877675) (lf 58827831877675)) (lf 6510338079) (lf 3457387) (lf 1008900880974135340)) (node (node (lf 1126004372998078634) (lf 999907981276201030) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1630363545429098538) (lf 100062672109579) (lf 8265060181606887161914)) (node (lf 1777863) (lf 141303956185305) (lf 102261695397912) (lf 9150593983432754987092))) (node (node (node (lf 10478164982626875817996) (lf 909820588183601164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 66526963769429) (lf 3227973) (lf 1026906483659030556)) (node (node (lf 15839109290) (lf 127556100014112) (lf 15839109290) (lf 15839109290)) (lf 12986944728738600517712) (lf 3449251) (lf 9150611975841031946284)) (node (node (lf 4228341815) (lf 8191246185913173721150) (lf 4228341815) (lf 4228341815)) (lf 24696963152) (lf 7114244107) (lf 8486511182484352008250)) (node (lf 1679437) (lf 2105581) (lf 1117009263874179096) (lf 125351439925334))))))
set_option maxRecDepth 524288 in
private def p20603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0348161022605e42ae4a91802e0064547c17702a929de0b9816080ff01fc53b8572951b0b1c5404a8b888e1452544c4d109192a1e25f82fe80ff01fc01f8543013a14b2540c069054901fe03f83b50a5a0a1418389e593ca0f3a03fc07f050a14b24f1c1c913c501fe53b8573076a0f3c27d8503098601fc5408a8680ff29dc2b98443002e005417c807f150f00fc2a14a8586420022541c2d905312a06505852c94ff129428183ce94fb005c00d89d514f708ec2598a798942094a53bc27f076a29d61e7801b003213ec24f8a1b04a60e441b18596892f11f424b4a7389f60f3a538c4fd04a60e341e74a6f86420c7c0044a5b8572296a536c4d10a1529ae12082a293ab0abc4ea4a69947a062a533ca37079d2996086815e94c70d9c2cb8a5f0b25298600d80150425297e00d801914ad03de00d801500320fdc15b856d06d60d9c2a885970b260c641b184e308ba02f407b4a5d89fa1372109c2330425296e00b801502de027c0414a5989fa0f3a52bc31906c5275611d829a89231244222451b83f207f40ce89ca89cb108424041d5801e09ac0ea84e500950c46019806c86170c44200830a8043002c1068020834f0a3c17641a5834e06941d545178216048a22fc45f0311073e0ca81ce8a1f0aec1fc450d8562271200fc20d003d1426516850a8a0f2754063419b8336076227fc10d02c913be23c83f889bf12bc14a422b87f2068623c818a828b06840cf83aa827b04f41cf814483ab08ac0ea432f875e0cba010c0150041018e00b806283a3004c0e841cf8026073a0e9c01303a5012e007804a8093003c0244047801e011a0f8c01b03e1007e00a801e8047005401142558762095212cc3b104b1095e1d8825684a70ec412943d1875a0f421eac3ad07a909461d8825089ab05b40794331875e0cc2195c3af06550cb61d7832c899713fc26a446389fe118a227c4ff089d10e627f8438898b13fc265448f8a1e143223dc50f091d115e28784568887143c22144278a0e109a23cc47b08f111ae23d846a88bb11ec22e445388f6114a224c47b089110f623d843c8987131426144b7898a12da252c4c50949124e2628492888f131422344d989de137a26bc4ef09ad1246277849089a3146c26c449b8a361342236c46d093511f6284847c87f3145c1fc45158a2a0fe2286c50d07f1142e28583f88a27144c1fc45118a220fe2510c029001e2882507c3c7141d05861f98160854b0fc415242a787e20a9a154c3f105510a8e1f882a282c70fcc0b1415f87e6057a22dc4ef08b529561b5821694a70b6c36e448b88da122a513c0a7018d212e42388510812289c4254a518056013a31fc1790c7d293e23d8479032129364ed834e935b203416d87f089ef0eb44d644f58ec60de43b044db89b6143c217c51d081500962178024885307fc11a4427884e00921cbc50f09ea0e5a20bc1790e15000600080250852105a23fc4f708fd121e2368486938f009411a89c7084d28960538a2494970ab411f82d7052d28d61d68a34949305b40c84a4782ce29160bb818894770fcc51d4a438a3a119e2878466948304840804a3f893611b42124a3d89fa11ca51dc0af01d128e61e88a3787f213ec287850c88a313bc22843d3875a08ec14182af07a5107620e84a4946b0ed41e84a338a3a12c628784b094031844170860889fb13fc27e44ad895a1314291449f8a1e127a232c18914021192518c3bf05b6103a517c10902fe054a509c02d142504c60988052945b146c23244218a121082515c519081d26fe1d68a070a330fe44df8518945326a4263442b804a0744215848389ee120a0eac19904d60752513c3f105d910b6014842c9447288c422442d885a0092219c4f7086510b62168435008d289609780ce94470fcc09781809443024c023443f8a1210fa50fc3f3030510a62848428809b00ac0264a1d8a3a286e28784da9433029c0674a17814e034250ac52109db0df420dc41b09d926ae1da840d13560f3a509c3f307e201d24d6c3b5135928460e280b3859e098a058c0b101660eaa507c28b141b0d541f343d384a612941e9841d883a140a505c2b9013a0c02504c4f9083f107c28c8a07876a103a20cc4fd083211cc0c44a05879205241f54a0393aa0022500c41f08dd130618083b104721304250825293ff11bc4fec41f0a3227ee1e0840e88bf11bc28d845e93f3127c28784be93ef0b1420249f5808a04aa250c4ff094110ee20e843a93e71274257c51b095d27c620c8463025527be24e84a98a3612a24f6c2d3011527ae1e2827b13d3011413749e7879e0bfc4f2c4fd09fe13024f1c3330806098a4f0c3c102f204a2055c0ab015205924efc16513bb02a407149db834607f20b2c3f302c91396242843589ca10d24ecc10d0245275e1fc84cb09fe14424eac0ab015a0eaa4e9c03104952746165821c939f0f1c1f6430385b20c0a4e6c02b0081272e165822093930a341f749c78a0e12524e2c3f90312143428784709387030c00449c185a610124dfc51b0a1526f61d683d1065a26ee27d84c98a1e13224dcc0f3136f0fe422d84ef0a2526d61b589b3859610124d8c2b103de0a6a4d7c2ad052d26b61e8840d135713e44d4c51b0a31269e1d683b904fa0f4a4d2c3ad07760f4a4d1c243048a00224d0c10902ea059c0a8499f8196035a1e7c3ad079d) (ReplayFast.packedGroup 6 0xa941d48164867f0cfc1a7807e96ff08cc17f4b7d8aa60da42ca4b7b80d216625bcc9b701e92dde089813e85130a241f54b75898a0cb25b8c28716e12dce5b68b0c96e309042964b6f88ae03d25b6ca1b16d713a41be4b69817a1632069c0a701a52d9e52e83ce96cb0e0455d83d496c704340b0459382ce164a48bc2af16c50d6e4b3897b06b6245a5b1c2bd0576198a5b0c58d065a0c643de4b5f87962d7618e834896b71fa40d987be96b32c141be4b578152031a2ccc2410549126e1928008892f0ed42cc41f1832e08040f84481815e038a23ec373081a147c23184cb02520e4c1a041b7862e16341b9849a832b08340058225032a125c0e78481090611f424c81b7050208d224bc20d001609dc13d81b7092e08d25aac27704f609f43ef4b1d876e0c5c58e83d096a70abc11d825095372a6c18342e5851e0b925a8c191060e2d3e2618476969b0d9c4e04b4b858a08725a4c31d06652d1e06f89a0883b10741ea4b4587720f3a504ca0914692cae0348b2a95d70abc5754599879e166427c4b43863a0cd25a0c31706552cfe1da840a967b0dac1104b3b893e12fc59cc2b506012cde1b48404966b05cc0a34b338b3212f2598c17913f62cbe0c489eb88f21492254c4a913d52ace1b480c51566048a254c4a909792cb61d283a901712cae089816096530b441314489844608040f881b708fe1222593c0930052012a592c1ab07552c8e0508a6907a92c8626c84b4963f013c0a34b1d89f613241954b1b87e6101258cc28b14212c5e18c832a962b0b341874b1385b22c4c1c8838d09b60d72589c2d914c62c3a2a1c2b50a85233618e88cc96230dc455cc31915720d72587c2ad05b20a52586c36f06360d72585c36b01fd2c260df8008960f05b405e80f8960b13142754b03895209ba580c2bd15d123361a9833290d302f41984867919a21a41008866919b081410488cc95ff2a6c1804afd9352103257dc4a504a12be6169821c95ef0acc51c4af5876a28e2579c28704c528e61d68a3894e30ad45384af18a2213f41ea4a71875a09fc28a8511094a29c2577c1ef05292bb61408aeb8476094a1e2c3c513e92ba611c827704a52b9e201808a95cb0c641964ae389b211a2570c4ed0a252b7e536835e95bb14642064ad382d22b4a56dc51308360dfa4f8c9f10a3d2b6616c829694f329e42884ab19562094256bc3ad14cd2b5605780d095a7037c2858a2d02a12b461fd80b5816a02dc1d54acf875602dc0b24acd896212fc1804acb877a1032564c0051532268c0204ac786622b164dd83d0958705b40c54ac186320cba51bc9a502da28da55fc16d13892af61be8abb88361402556c4a109b92aae51982969537130c28a4037806e01d254cc32315270f2c1d5405580660152548c35f14fb05cc06e815e94c712dc29184b509b20dc41ae88df8716102a417c37306f916664d4840a8b2705bc32844c187ee09cc260458d862e0cb22c3c23904e6094a24dc3410936131a2a1c2390a8515f616d8a310ae70c042b6c4c30a45150e1398a3104a6128428f452d8592098a03fc07f0a8605bc296456586e21032296ca7d09c6112400b801500fe2a6c2a1429d82e628c203fc07f0b0e005c00d857d047e0b84556829c81ef098c1d2833280ff164c03f8599058e0fc407b8405082616342968565105e0ad42b6828b0ae514b603f85990826163400b801902ee0554233847103160284296482f802e0054034882f155515b615b82b50ada15cc2cbc2411421164e16381670aca1546034808a81ef005400c80f70b260da453e855109c61174249c16d01e903de163807f0b32005c00d801914c60dac2cb856d152a0dc427184e108d6124c54983f701ee0aec2c6857315220a24120856504c601a40de81f711bd2a4e03f85990036005453082150b1a06bc0d98573051a2a26120826294c715440b68551075e2a4c531856d1512117454c83f895132a242a84a93875e138c26c845d1526144a54cc2bb15312a3e0b38a8e95572aac2894ab98656131426e4ab786e20d8255ac3e707360cd2559c3a706712ac62528514955f104c2024aad896a2aae26c8a7c95530b641568300954f13ec51a44ff80d213fa550c49f09920cac1c88250953b0aec0d98214952f0b8414e4a9387ee2a2600a801901e929f600d8019152d0d8628584d106c129d65448a948abb144c26c836280ff01fc1fb8a7d0b0e2a742b982bb057a15b42a18a750aba08dc1d28249048e2a4c2c9836715422a9627d83d49543119c24f8a9104aa15940d78069067202ac0044a93954213ec50d8a928abb01fc54e8573057a150c53e858705560fdc55084fb09f2119c4d48a910aca01a42ae82a515470b545034aa187aa29d654e8a750ae52a761da803f07a2150c54e84fa953f072c19c4a9d80fe0fdc00a801708862a6e03e809b0a592a4e52f859694fb01fc15982af153526fe27e8a3480ff01fc4df816f0a8529d6141852c80ff01fc2c383ad002e006c00a850b0a2a12bc22389d5010a2a6a4dfc07f0b0e00fc2b9852d050629f203fca9300fe16341da89bf02de150c01f85730a5a0a0c53a49bf875a145422382c1075a005c00a850b010a28b42a18a910aca157403489bf05aa0a9254dc543153300fc2b94a93876a2a4a54bc597152b0dc41b04a93846e09042b9857d04ea29fe53f82528abb)) (q (ReplayFast.packedGroup 6 0x5b40508bdf07f11b1601f86c518fe0ec436282d9055a2a5c0f786cf18ee05b41398b968d8b00fc62786c5152e07bc2f1827b0f191b1616c82ad189a1b142f180a106022d3c5244c4f94f60a041398c51152d29ee08682ad189e018453d8ad8989f313c6354c8585b61fca641c23316c932061b88c4297532ea436a4c6786e2319c1be4c7f989a1e6263dcc7b15b123e60308b62874f04341b383a700ca23e419983350386270a63ec2d9056a0ed413f8a590966147c56c8a0718f701840b98b6297531e441d68ba898f308ec24f825298ef1b3c0b68aff014217c263aca1b18e726a45654ba982da311a542c367175204340b2806513862a12638c16d0db931be16d8b9c89e3130c2784c6d86e22ec2097c12f02bd31ae0c28160989f044c1e480e3000e313a634ca4f0a492a4627484e7143626a4205841107162a42633c4e909ce286c4d48a9514fa30d2217c48f085d2e5e28a84b7172e1e92632c31d066d041e06e810698c708141bf4c61814206425f8cbf118c12e5e0f78b9698c3318415b82ad0f1d31863c882b10f9d0e9e1d389df06692a4e18e8a9295b308ec56c48f986420c7c47c4aa7855e2a9a23ec3c108f9107620e8254874f0e9c19080e298bf0ad4157880e98bb203c11d87de956308e45584251855e09425d4cba911f1313e001824b189d316e62a815e98b30ab43eb413d809e04f262bc31b06de0d7a244c16d0911260e1ff8332930331540b048fd8b8609ec37348f998aa002403280e285ef0bdc4c182fd11f90bde17b82f511f123ee47d898105f2261262ac11902360022629c321017131460f785e48a1b1ed4286880c989f0fcc08c8321075531360f78a96885b003c2164acb86360de45488aca98970e340b9835f135e058e06e816298930d441f64b2f965e10325f1c33317c60cea623c1ef05622adc289850b01ba13644d4815f02e630d2622c2e1167d310e55e8a34988305cc61b4c3f86ce2e9a61ec36717f130ee16d8279092d0a56531829498730b842054c378792044c58fc15f02c212040328b1e986b0dc41ae838b081930ce23a818895fb131c0b98afc9863123c2388190967709cc59d4c2f856a0ab43ea4a0b85b6282a616c2b9056e19aa615c2b7055a1eb2614c2b9055a1a3214ec9a905392cf615c8b3c97730b645dc4c27856e0ab43d44c2582f21d1a611c3cb064a0eaa610c2e105b21fea60fcc1f101e0acc34b4c1f855a0ae43474c1d874a0e7460e4a9b82da2a6a071c0e302c93076066834e98370b843fa4c19856e1a4a534c3ad15e127fe070810093fb27f433682b70d2d27f615f82b90f6d26964ff818a85e705e44d28a6909f20bcc4fe4c17982e0adc15c8666982f1ec415f8690982b281c53bc06114ed304e0bc89c498231f4c1588794981f28745654c0d87e6044c1e483aa98171c9c156872898131b4c15686d497ef2fdc15682b30ce12fde3e782b90cdd2b165628b1695f72c3450e8bf6899b2bec2664c078476301611c87f297f70af45fd4c0385a60882600c2af05761ea25ffc2af056a20325fec1b315612fee15782b50d0d2fe61f989c097ef0de41de840a97eb06cc55049bd817a26f25f9c16d0a292fc615782bb056a1e9a043c01d010d058e0308162820f041c0b24bef81ba295a252c4a509992fb616d840a97d70aec2894be9856a19221dbc317076e26f24f9c161079e05cc4f984f8950b2a1419a4be7965e2ec254dc0a115352f9616d8a2a97c70e9c4ef4be18796050a5efc479149115b616d856c95630ec45584b6796ce295a5eeca7d08192f6e04d8a4897030b1c5c04b2583522c925ecc27504fe1fd25ebc23704a519865eb8bd90cc20adc3384bd985720afc3c84bd785760ad415e866497ab19e415f879897a7027c1154bd182f21ca25e7c179031512962528258979b092403582a496770b6c59d858697970fcc0898a989793068c0fb41a1834214925e3c1790e4d2f1611d82390fdd2f0e13a87f89783110c23849d793ae0cb25dfc09f013618525dec3bf05c228aa5ddc09f0b5d27964f2830097730b6c3f74bb789ba131458b4a6982f229a2074c00301d12ed65a78190976713442734bb1878205e42064baf835607f25d6c257175712942664b8397060e141c3836316420a6a5c1c50b0aba12bc5c14ba9816e02a419a49bf937e147a5d3c1c711992e961b989aa806700cc0374aad955a094a5d1c1af04ad2e86030816096930d445a44b9f89d20dea5cec3bd06e6102a5cdc3730fcd2e6616c82db0f852e5e11d8b0e972b1d341708b3084a308ec12889d493e726a4518425193e609425c9c82505b2206a1b2c31b06f20d925c8c1770f0d15b6518856d16712e3e1468308971b0d541a54b8b838e0ce25c4c37113552e1e54a8371170b1364290840c94d329a44d24b13878205e45894b7b86e62b2a553c48f154d2bce1d78af2967b027c0404b23877a2c4e065847c8be709e42f94af386321572244c2851645065e0cb848883ab025c0ea4aed855e2bb254bc37116252a0e11f8a9695030ab45414303855a0c0a4e4c2c915e520f61618b7a83e3088c0f8483b85a62cf241cc033009d20de0bc89fa8b0f0ad42c348358826272219fc01707e2006c41d89db1072006441b8a3b106a20f41d08399067d01c61f883f300e1039e0fc81f7000e06a454080e697070e4414d4b8180d2) (q (ReplayFast.packedGroup 6 0x22a60bc8188853b0b4c2a840b582f20dc45f34051807e0a740c68051031a203437b816d0ff202d45ca4051821a01a462386f70e9a1864086806913be1fe40288045017a22a2560c14906aa273a527cb5915c91fb61df823f05c22aac20745b5863214742648a1b1582321c1ae429d807e313c0c680b50b6a0a7403086e90daa1abc36f8371176208ec15782e1155502d608680e70792052405a812300ca13ca14ec18d189e01440c28a6501ba293c14e87ed055e2f423f6c1790e7d0a7614e87ed0e7e183402288ac853b0abc3e282e10539293e0b683af0a26136450ec37118cd237e1d78abe8d8f0b8441b45b5821a313c5b180b502ca05cc1d9857381ba31da14ec3710539148e2b9840e80a30154028800307eb046c071437f94522b9214ecc67143a10420c6c0e7189e06341bf8c2707ea0b9c2da810d17721b1c14e83b10a46216601f87e28a470e1c1f981ef15f62c3c42c84b703f606a40d585230756303441b83c70e9d1b1e3cf85eb014209ec57f83b1007e1e4a2dac7ef1772183c050827b15fe0ec401f87d087eb0fd414e44f3809e289c0a1437f875e0a760c68c4f06fe0ab416c84f30b6a1b3437285c104660a7459945b585b20ab41b88a9703de16d436380a104f60efc0d044f391be32321bfc4f30d920adc1bf44f398960adc61584f30f360efc5274c4b82da322424784711915237e0308c3716c50a7613d82ff00c212f414e8b6282c70b641d8848f02c6147446f4c41855a0ebc247850b0a3a12bc26882d906320dc42088c4b081530de0b98abe82c70b64156848f0a16147425784d108222b641af817302c52ab65568c66935f05b4630418d831a039c6278c7500c22ee463482ad188232341c18387135e12dc29188370816103c1b88173186e1d42634cbb90dd6183c40987ef02da02841b883bf18d2102a643c1af060b07b410c418d98ea0184627818d14a6310415a82ad0b761b7437780a104f60efc18c83710816147429184c91436130c1ae8305162e0cb400681969883294c1bf8b330dca0dc4620851d09622b644d786d1046e2c62620c837082231043554b33877e292c25b8523106e28c4205817306e230dc359437f94a616ec36e86ef014209ec1df837103432ccc180418d875e31d40308c4f191a0ab40b684f306fe1fc43008371031a02841e08733186e05cc0d0841086ff13cc1df8c8e831b0dc4205851d0a42149450d841b08f2319c1bf80dd05f606340b98179186e057c64383a91631323e527803f185d293e086816d06e22a44205837f0a4a0bec52744f3855a0b6c17887f106e20dfc2798479191532360b6850b095e123c28e8471191620dc6448a4b135e0e34515840b02e60dc461b873a991305b4247851d08e231843008c890c21322e0b68c6118f132261df83710815321e15a8c0a98ff0ad46044a5385b2294a63ac10d18e931e616c82db0c0131d60718165016e31d46068c6a98ef0dc45c2cb8518cd31d662780e3000e000c01f824a98cf0c641af4acf87e62b3c0714c5198ba0ea46284c5d85d62a32628c06913be27640a48c6a97cb1f1c1df8be4989f01a45f78113188f277c0a489d897df01a40868c6a97c70ad415687d0969f2d3c0c44295985e0a525d5c31b07860dbc0658340975311c422b80f2974f05b43754b5384ae2eac58b425183de06cc5a982510946018426c8bef02c92ac60d98ab0816b0fcc07181650006001c12580b4852b1f8c36c82950bf90e9e3e886d30bea0a561d78b9681cf0a54034810d13be27640738c3d074e0f8420a40e7852a0434034816505d60b1c07382a69747150c3734b4f883611d252cc2af04762e8c19c430387f2271422e8173060603ca275c0a10b75125e0b9830381ba299214ac49706ce2e9c181829519022a6c410449786060a5424b8c811019125e181803f052a0ed424b87dd07a6186224bc303052a043401f8ba9052a0ed4181810d092e29641418c470bd1125e1b884eb06f90c0e1818367174e0a5401f8c81092e2b6e40b8a9b86e6310a24bc2d918fa1f9c2fe8373050a125a543c3d50a1b0dc455e4303852a00fc2868a870f5a0c0c3084a8798fa1e5c18185fc8a1b320414a4303850a320a14ac03f052a0c0c41287dd06ae0ec41d386f702da14340b9817914ca313c3a64303852a0c0c0e38367174e2f8c416881b14f70b64362c373142a2e72181c2950606206c16c803f0fd61f0461782330c4e0a0463c8a86860700fc61783030faa1bbc3d683b10c220a041198a9a860700fc36286d90f2e17f411980a114922d3c18146c594f60a041398608852b00fc14a86c5101e1f3c1ab83b1074e2fc4374816d138a05cc0bc8a65189e1cfa362c2950d8a071c1b38ba717c6314440c46c5852a1b12365c16d15b51b1601f8bf1021a1b143c7823306e20dfc5cc8a908d8b0ec436282330d922e5c2f346c587620dc4086837f09d22a4424782db18e10a56362829506ce2e9c365882318a304341bc8a8586fa13a463a84e68d970d9c0e3835706660c7c54242958d8a00fc5f886cb0f6e31740f78c2105291b2e01f810d0d961e44623c1ef18cd1b2e1d8803f17e2311c365816d138a05cc0bc8a650e3e313e24083c902922dda623c23b0762043401f8bf103de311c14a82e102da1b7a362c6c5038e30f41b3841517c70d5c5f183330676019418f89c2972f) (ReplayFast.packedGroup 6 0x9c40288bdf15221fac3138277100d146e28d89d0952309c4028811306e20c2c16a8a9097bf104c5024bd9850617025e8cbd104ea0a0c2dc4bd18da209f42db4bc38f9609f42fe4b9f93522ec25c2c0ed04e20434028830b18d601a41764b1f8db61b9c13b85c295f70b340e28af107fe0882578c2cd062528de06e8a36955b0ef44024aab83ee0aa251bc1ed06c50c161828a0786320d72076c03f01d926ae0b68a38852b0b8414a46e5855e0aec38e40ed821a03b2153c2af05761eb20e6c3cb069503b607681cd15560a9c15783f70dca28dc37746e586e226ac1ea817309f6281c0af42a799020a9c377823b07aa2bec17086e49557320436c816d146f0f5427d850508ae11e44f4c18902e6057c4ddc0dd121116d61da89ba854f05b41d78af0852b08fc4f441cd81da01a40718165000e037414e81cd0b6a0a9c1da8295079e0aec27d84570d9a242605e84d48b6b01a44ef829d054e1f2c3cb86d9077205b45b280bd1472082c48440ed821a03b22b9c4c9173d14560b680b4874f0dc4527425186e2058e05e8a4e81db03b451b81630ae61b5c1d38187075e16d412885150e0916d636787a502da16d21d3c489074d15ce0b185730e0a201c3e08239057614522b9c06918d6058c0b280dd02c205cc4ef812302662b3c11b8371155a2e1415d83bf0f49058e1d787cd0db605b42b986d702c61f5a2b9c7eb0f9a0efc034816102ca05cc2b94a3780a20b341f9836d155d03b655583af01da1fac382880702da16d414e881a8b6b0abc0b140ed8b6a0a7458f82af06e203b41df8a3681db03b43734b1f86e21fcc1df86f109122e9c0b98c2502be037458f8c670796137440c84c516d12e9e1b88b2e9643052c0914aed877e0f0439e45b580a20b343e686db077e0a743eb82e1017a16d2548ca9106f92ac64f5840c94cf0f1c5334aab80a229c6166885894cf104c1468a0c946f0b844f9840b00c21474503816493e70efc170823f1556102a42cc413051a0c4a36bc6d7055e0ac43cc46d78fae0aec3d745158fd61f040b68bfc874f1fcc55887ae830f08ec11f87cc82c70b8428a40e7964226c2028c18702c6039c028881f190220720b1c18700a2039c0b1882b0dae0e9c15a88588daf0a1430f43a7807e039c028818702c620ac3f183a701ce01440c3816310561f8c0868294874f31f440942f386e20df20b1c10d02c6061c07382f30dae0ab44f983a70fde0ed413c83cf09f613e450d89a9159628c4408817307962c7a4f9c2b5030e039c5e88be30f8e01a41da89f28daf00fc0b1818701ce2f4453883ad15e22e9c0b68c7d0dad0bce01f8163030e039c5e88a3707ee0ad4179872a946f039c0c3816317a20eb45388bc307760f3c5338a3709f22e9c57686d697a32f6413c87c697871cac63e874094e3058c0c380e700d205840b98a71178605b413c82950dad29c61d68a7117c92f0e0b686e0830f04340c34bb7855e1cfa5d0c2b10f69126e191849a8b6b0dc42da840a8a2b08fc28a8bbd096e05cc5d08296895b308c0044187807e061c25687dd02c60ebc5e186f702da1f741da83cf15e214145ff847900d205840b9818896cf01a40b044ad82c60ed40c384ad137a1b5414185bc895b058c0c384ad076a0f3c27d849f13762bac36a44ad82c60a9c1da818709592cce17086de96070b8457d44ad93761ba2153c3b500d20b1c0b0816502e603741534163807e058a137c3bf008a20dc256826e95f713ec27c84b11352305414b4a0781ba286c63349bb817a26ea4dec31913790a9e1e784fb09f2286c4d48a57140e07b416a82a6933f2c0c27c43a7848231720c3c03f02c60e9c0c3458782da2cc2244c16d0de10e9e15a827f052a0ed42c34295876a01a40b08173079e13ec27c849f1352094c5998a06830f122407382950912058c1da80e7030e0ab460485f501420a141e78bdf0a09061e0c382850b6e2edc2fa4187876a0eb41e78af109f2140c4d484c3074e0b645038187060112260b1805100d205840b9848900d2059406e816102e60ed44cf82d51411267e1638069054e2bec0f68b6682c704340738051133e207c3f283b110561bfc15a816d091e14745e8881506e2058a5e8c06902c205cc561ca311001267e028899f104a1be45618bd118be2b625e8c051133e1be40b6810d00d22d8c0b2817301ba02f45d4cba903112e8e22b847095db0b6415a89a9095e31ec4fd4ad986e203b24cfcac3056a01444cf85c30502028456c86f105b20c0425f849f15d92b66028806916c605cc5d1499f875e267c15a8051075e05b45f984b717a22b640308b6302e627125e8c2b5172e184a4cfc2b500a201a45b181730a86267c3054bb782da31024cfc0a1133d2b0e0288ac30fbd2cce16a823715192b0e36d83af15861f5c1568b3295871b6c0348b6302e62b0c23789a914621f3251fca3f04692ab6086816501ba2ab2076c3af15c20df427484c914362b940768c66972b2edc6334b33972e17fa561cac3014217fa4ddc3cf13762b92587c28304ea180a57dc2850be5267e0b684ef1585161e15a827f079e13ec24f858704a608ec6388a7089bf052c4ec44898fd617f424486d888a7133c229899e831b137c2634051831a039c0288afb00a206340738c51101206340738051103a0dc4379816d07620abc5704afb807e1f62227c44f01b5)))) (q (q (ReplayFast.packedGroup 6 0x27ac21f4d2187e209042834d1f86e20dcc4164d1d86e6188a64bc2c506ce07cc0e1821e936f05c400e82bf136e03e22b9c3710ae62c5a14cc2b105310d061b98b7b192e0d0268dcca51a3306145324d178292145a68ac123073e0faa073c1ef01ce0d72689c31719ed15b64f5818e80bb09cc2b6400f801e0172688c28507a9136e1b884da9a1f05dc5184411942a104219dc1c7067534360b681670c55342e0b8816b0d85232e43388ca9a13000c0204d078072126a110c221058a34160fe821896a706cc5a94d0386be2b8c0a84d01821612b654c84ac99ff29bc0628cec959b00b403741a185b2068214bc2ad05b22b3414b4cfd8006031a5b4c37316b22da267dca6f066d33e6119837a99ef06cc1954cf588020882679c09b031611e45aac2bf07f12d3e5a7837c961f05bc0b38654910f1be411986ce8bef2d542fb8283050a1f12077c0ef110d17de5aa87fb16aa0a043e645f38be6186c2ff82730c1517ce2f98b0f0bed17ce13f85f299e3178c2f4827f0be133be41c8140853307bc531829899db0da419c4ceb81d60142581c23f160533a60f68371140d339e0bc8c26938310544e04ccb82da32324ffc0bf13fd317e66582bd05721f7a62ccc5f18b21f7a57cc36b15f12456610840a8b8b05e42e240ef922a03bc4854ce5814e338a14fc29f00dd307608a8c1d184511960b38464833306640e84ce3828a0022388c17902ee1c42389c17902ee1c4a670c82505021faa024c08f04d201225a8c16f05722d4266fc17702f21c3a03dc07b160d2ed60508bb50601337615e82bf0f2929ce0bb8a7299b711e45234cd984660c1a66bc23904ea094a66ac3f908f23052669c0a1167533461b589c0999f08fc14b4ccd813e30c2051c0790145195e6668657056a1942666c2b9057a1daa665c679056a1a5a664c2b9056a19ca588cb1105660abc3284b118caa0af43b4421d844208740d781ed162126064c08c5b81c2316a4c0c00900d62602663c3f307e21de2615c2b7057e195a5d0cc2b17422032614cc290d2a0acc4064ab182ee2ac460a4cc582e20ae42474cc383662c5a660c61b046617c265fc0c90681053e0a78296997b09fc14186168c0b0a0c302437f86fe159265dc167197305d40c44cb782ea29ce0b389c4869f02f4572404f805e002201ac143006a013a079c16901e5033e5508a7281630eac1a780b1019d04d60708164819f04d40674cb586d203145a141cb859e072c13148a58126023404a88a493cf0ee416b89e6831b0abc11d831903660cac0f7818c95df08fc5774cb386e20d7a19dc367067532c6402862504ee1fa24d0c1f30359009604880248a33268426c835d186a0e1428c49a18a42144c1c1840c88cb26840ba8464995f0ec415e848e95772aec1c04cad851e01ba114c199045207420a9c10902a521ae00c801710d532ae1b4833299531a4c05085ac91f7104c18942f785ee23ea653c31d06a20cd2652c0af019d328e0d181d89943083c07c4bcf86e628545bd4b1f85b6028404f85a495ff06ac1548337033a07da56bc2b915fd12ee1d78ad70716275a0d5c3a5055206ac0fb443f82de2f3a171cbd1163d018e1718063087e12ea64fc371158a281c100837a993b0b3c1104c9b9346098a64cc173019204fa64bc4d70a4132565bd8a290b1927de1f889f693e3104c14683e692a70f044f889fa8b330b0c2cc49119222049c4a94c93877e27c45184c9193d630525bfc2b716fd2aee55d83d0991f059c0c44b3d82de2cf25c7c2cb171d06de1de81b697f70b2c42c4bf797f62fda54fc367153d298615b8a60937f0b1c4df4c7586d231d2544c2c315112b260038ac8843704640af42198436100c10c4c8d875e123a645c2b10a21322605d8330990f027c15c8300990b0b644fd4c7b82ee2cba63cc13307552ab61da8aac98ef08ec12b430d85aa0c322e2c1770b890d361e5834c98eb0c84060833498433084642880e98d3002403289809533042c54c40f381be03ca47ec8fd0df1319e633877705621d7a633c2ad056e1d72630cc610fbe0adc3cc4c61856a0aec3db4c5d82f205dc35249bf80ce26fa628c4051426022a627c12112e5007e005801e989706740044c4781961f6a620c04f0285309e0b68188955b0efc5564c1582ce05dc0c54a2f82ce28ba606c169145d30160f9821692eb0b1c602497192a625c42048974980b09240338aaa97fb061c60287d697e700e44e14be78796045c1d54be582ee1dc201ac143006a0eaa4a8c95112d52f0e19a8b99863e0c84088c0390011043e08781110011045e08a81170011290e5cc8bc292df05dc0b3840f148605524a8c96f0812254201dc03b00112f660628102882f05dc20b4bc38f8a0b843e74b8598f218341708602967f05e40bb871695f7118c28f4aed859a2aba017c02f00620eaa455c8ab024e243a553c3b515d927461698a54938f05dc5bd49bf84920a92300c9bf167d17d62fa8275050618022bac3b515890c1602880ed04e22bec0768b85060a15d436c8bd913a115d607683051786014417781ff0aea0a0c14e83af0c2205b4553457582da15d42bb85fd146a310c280850506ea0ddc20d84790702064404c89c6860b01445e18371076a0b3451a8ac509f606bc50d830497bf0ed44de4bc3970a27440764a91978609d414186088beb17d413e87c293a3) (q (ReplayFast.packedGroup 6 0x51e08981611072051a266c2b7056a1e4a24bc0ff1a01050e01581428917332415e8690890f05bc657448589f226a427d8a1b143a125c2b24483805a0102230c9a30165082e105886888970dc467c4437882a34da186c30d1455054e022810902fe054c1e24435808a324a0a9c46112a6119c16a815300c21662219c0df143910c616c8b7e885b0dc4276442b8806040a212c961112225dc4b688bb039e2572210c421084a08141008888884b255c106888a884322344b2820912b10e8615689e6871b05bc1bdc09b03210dbe0b78cf2868f34a41824197832e0dea17ec0bb15c9033e15d81b3019e0e2c1c684cd06550bb60d7883a84530a0c1144047808e2b92134c36b0201011e02384ce849302ec68b422d83de2ae2114cbf51549088e2788cf884432e0454680e101fd02ce0e080b2839f09ac0e741cd819a07320fac23914f107c606e84d483ab0a3c0fa41d38332231a0e8c1af151105ae1b5810280bb05e402e413b922222e209cc10d16cd047e1648308822f0dbc1bd40f783322312079c16902d618f2053c2db13c9023e1ab81c905160f9c1ff840101ed02361b780799ab20dea025c39b073a0a2c4f140498d0e0b8433e404788ba03ca021c015003621ca013c0170859008e1b885188043048450c8a17079600840118043014e009c0f0835506a60d0c513811f028204dc02480b11346011c176830a808f074449040278042008c0218047022e07aa010c0a7008e286450b81e9023e04840ef83cb00f2088c51380eb067a009c04b8349064607dc48f804b084a246c01088848097121c49e8229127d009e0238a19142e07a409081df0796008c19e81250272012c4b183490646126c013808d044207da046c2eb12d207544bc404b814e011c50c8a1703d2047c09081df079601e40118223144e04e4075833d024a0d24191849b027608840fb802700960bac48e826b1295012e04681d3090a10d4593804b011e235a046c955126e0234212843700422c9c438408d83e20a3c174808d009610c42108021112907c624581f1126904e60538a19142e07a408f812103be0f2c03c8023008605041118a2701f604e40b2818283a708b40e9422383d2356a0f2c3af07621f920e8c5f70be506a61348267127506660cc826b04ce25f20ccc97f04d22612009c013045a10aa09bc3f1075603fe12482470011008e5288a19142e0f2c0118355021605240a089cf143e077c1a48323026d008e090802280930ff451d80fe8047286450b83cb067a011c0538049027207a40f083530686289c075810b028200b450980b10012268c0c98ac9048e06a403b8d391a7a03fc1ff886305da2c5401141399432042c50c8a170796050409c813b805a126a09cca1f1432285c1e580a7009e075c1a44049822e286450b83cb067a011c2728a2701d6042c0a08a23026e064c1918a9915920d2412181a900ee20ec04581e9059a218c011c02310ce232c10688d08047008c09d88d3009204e209dc5f719e104e62118425090611b40e88235119e0bf445141379432285c1e580a7009e0d0c45b41179432285c1e580a7068e075c08b81411446013a04bc36b1395011e0f38046811b010c04788a5012e235203cc3a10691012611282270446262a023c1e503ba23a409b8049011a011c4ca898d04d200b4470889b00f200e42d2408d80ae313a023c049005a009c4748137011e286409281e503ba011c219844b0272263c46e82fd011a225209cc027011e04940238437090e029c11280d1067a074c1348948809304dc50c812511d207940ee80a7189604e41f983f110ba216c42b807500ae0894068833d009104e609c8a18809304ec242843500922884471413b83a6066413489908273029c6af8d5c826f28646b081371192289445d4137827200ac09b813b10aa33926b0ca1902e6358401581370276212c6724d61824222ea6afc3cb142d357608f8ce29ab70f2c5af831d034a013a4e9c25f13a513961a98b5e839f073c27280209ab308041ae4bd597aa0af415d866c8e631cc46ac85d704ea172a6acc27705061cf2398c5c90e4a09f43984d57848209240204c79822e31e26aacb3d05722a2a252c2bb0366129467b4d5384ca099c4604d5183960e9454f4d4f84660e026a6c3531685352e0bb8a3d831628f451a49a582f2269231fc1770c7d2f4e15c8bd29a931d7c15c864e9a8f027c21f4d458142305232bc1770cad10461b884109a87027c56b4d4182ee2f3a5ddcbbb0d2a026c30c4d3f80da0aa2136c23f05c209b2051c17f13f5023604680a29a230284688404980ae01225f6c3bf17d92bbe1588aee860b0ca418240ed865203b20e7c225039d27de1b589f6971f104c5c74a6b858629aa435c01510d50a561df8294980b0b146024213856e084a63fc2ef18fd308e08a8c229a7b056c0168074853f00b4044829e9a770b2c10bc367038e085a69cc1e710752eee0508bba819f0adc0d9827f019d344660a8a3d1a212d4604f8b5099b30adc66c4d3797f2014269ac2db1a452fe61b58bf89a670a2c2cb4d23813e348a698cad502bd2ce60508281167134be06680b894f30ec453c49eb877e05dc52389eb081d34b626483150655267e4cf83ce957b2af41e84d2b813630525fac2bb17e934a61b58b1a938b05bc4e24d2782de1442692c09b134e28f460a4d23906e) (ReplayFast.packedGroup 6 0x3842d4cacd02c90eee5848cec85db090455541a185da16a40d085d504fa1cea0d0c3bb0b521cc41e884f9135213f41768271075a182454887330b5e05bc36385ef0342187c0e48a8919161842363c5970d8e18420d0c99503411cce2d482ed007e2a42398c2ed050609f42d483bb0f960f442828479007e268434145a985da16a439983cd0e611cce45485a90e660bb413885cb0772072454485cd007e167c0b78af6915316a439982ed04e2174401f859f02de0ed45628a39035e0acc54c47338b520bb41e6873111520bb42d4827d04e2191445582bf05661c6c2cb8732915705bc57a48a985da16a41e6803f0e61072e6a8893503951cbe0b7816d0b3916a61dd83d109f226a445d45a58b5209e42d247158392274a2e0c3cd09bd0bb654382ed0b821c541ea864b99b614122e0ca8705da17541ea850508f217041c6864a8b832a1c17683d509f6127c01f872f15d62fbc3a242ed950e0f340a583bb079e141423c82ed11521704613817302ea235c2ef48a9950e0bb41e6814b115216bc0b78ac891530eec1e7850508f222a465d85de91530eec1e784fb093e00fc2fe89d9018a02fc088861f15d62fd430885ef058e01a412381f305510bb654382ed1152289456448a985da0eec1e7850508f22a1c45489e719720e3432e48a985da04344e783cd02962a1c17689d9017e268c4c683bb079e140c21d8bbb00bd0bb61dd83cf0a0a11e454382ed11561b0445448ab879a052c176803f07760f3c2828479150e04344ec8a1913be01540348a1302da22ac0c44a138db20f4c37742ed87760f3c282847909f6127c54383cd02960bb401f80c5156628dc4ec8cbb035e070c3b7876305760962176c3bb079e141423c88a9150e0eec1e783cd0296059c01f8a2105da29fc3c242ed879a052c5438a1306d6059c1fb84fb09922a840d789cb05da276405d8aa90659284e5098a7f93b200e405f8ad694430f340a58a8707760f3c01f81670a0211445108b150f0928861fb8a8707760f3c27d84c9079a052c5938bf51442276405d832d072229fa593ca8707760f3c2808451079a052c5098b1593b202ec06d4aa98a06130c27d849f150e0e441298aa8813302640c74ad79076312c57c4ac987760f3c282847911512ae63cb82b70fb90bb61768784955317f43b787dd17de028455487d48407059c0b686b6822f2c341018116954b0da45e14aa3817606bc1344a9f82de05b43174a9995121732546c16f02da18a251dc9a301c22cb218fc31f153d23c6478866293a700f467f45ab977e16aa067c27f019d0d1e169834684db0efc13643a184f20e820e6c3250399012e1ab804a833f067c4e94975800a25d2021c017008507961d681e483430ebc2884095855a0682031c09500c522464488cb0946f2fcc471426984d228dc4e845ab8b560284348465382ce194a2d9c16d02ce16ca515c16d02ce1ae22d0c16f02ce1682176c16707ee1e0450980cf15420bb43b146c182da059c3604a2782da05bc3164a2582da05bc31d45d98bb209d414185da8bb3176413e87669443059c3b14a1382ce1dba4f3c16f02ce19724f2c16f02ce193a4f1c1bb1395273e020802d18d5268604d843e932b17bc15f85ae93232554335498f83ee21724c6c9531391262e3ee82b90ced26162428a3492ff0ab415c868892fb1cac15a874892b32ffc4ac497782ee2e224b4c7b312d22ffc06f851892d3256406f89658ed20ab43b5496398160ad45db496197c61f624accc2f0fb902e606e80b892af255434682b10cd5255615982bf0f59234661688d1057e1ed24a9c1bd09c924f60b68bd08cb3059c0b7865892772f5c1d5493786e22fb23cfc67f057e1e7a191c32303ae06ec12389a08bc7178c13e878c926b00f412189c2923f2c2467f48c98936215a463c8c9057e231a479c8f3056a0af434948f38fb60ae433a48f1855a1992446c91f19ba2232477c8ef0cee0aec33548ef857a0afc3cb48dd8ce6335c33f48798b560afc2f5487182f217420e7c8f511e621e447788f1039e227a433cbb910cd218e0b681670d7d1e4e600879305621f423d8c8dd10e1133626688630f6121c64388672923f337433a491d82de05b431c43f580d60fd2488c9110e3e0aec394491b8e9a0ad43974911856e0ad438c48e3821e048a470c16d02ce1a92469c8d305720afc38f48a5914a1ca415c864291bb0af415d866691af04344ec89dd02bd23560918cfd0081234e32082b70c91234661686948917332424587d8919f0a1c2cb48cb857e3062464c6890562199a463c2b30f5122ee0bc856491731c9c1588718914b0af45f447b398fe302415786e8805f00bc02047958f2a1ecc15d87da914705cc61341db9686100c1ff8c6503b60c4a302c36917b10c7e18f860483b7076c5ae489b85660afc3d548959952026c04f86168c0b0c8427244d589aa18143e3463782da05bc31b489191221f2413e85fa91230a0c13a8606911b0aec3344795856a0adc3ca488b813a05c456b488982e62a8a439c007018d21c615f879290cf306c404486385761f6242ec2410586216e69f802d0551194e0b7865290af0fc412083aa90ab05b435e483990722d8a3bbc32309c917de0898cef02c117ce0b78d0c8a330abc15a877689e30ac42f144ed82de350a272c03d0011135613e82750bf1133e15e82af0d11))) (q (ReplayFast.packedGroup 6 0x178c1da8a350bce141423c848506f617ba2f3c4850cd5095e30085e3146a2bd427d8a1b0ca20acc12b8c9d0bce026c51e425790b633a412b4651946a141423c8a470c9d18062f186510f1a1802328c66b0cb60ed451a84850c9d180651a8af50a0a0af423c8a470eb5178e32881a10216178c57a86c9076a28d41f8824109f6286c4688ac5007a081c2568b0d1195178e0d0865115ea042c51a84fb0a02286c20d85e312ae180418c80788bc70afc12085e30bc91946328878d95ea23bc3bbc3b51309194657a82bf0576194432dc64b146918062ba89568bcb2c742ba869f146a0f2c27d8d2d10ad178e0d789c88b83044c42b43258d9223c2176c2c305d90456192811489eb0ab44b040b3818a2a92047c2430165012e025808e883b05bc6aa4093864a1dda013c093004d100e15d8b52866f2c0c3e54197832e281a03cc37100f10cd66008a38845f1f3c58187c4805308bc014430f87e209045f342a985621e3212ac2c304a9095e608899484ab01ac154419d90ba2a240ce898e822b045469741e38bc628dc13a85e483b70d4c0ed41cd839225da046cad501f900be302802f1732073419b8353005e00fc0468b99039a0ce41ff840306ce09540f1828319023474621425593b204341e68b2107aa13ec24f81e304aa0aec32d8b2b02e62e945c487bc84ab2bac1f98a691276335c0998b2b18e1078e0288ac90c020b5418741cd811a00bc0f1803906a62c240e685c083c700bc0468b99007e078c47e805104aa0a0c13a8a3509f626441d6893d091d09561388ac90c020b5418541e3835e00bc04689d917320fcc47e825707aa13ec24f81bf03c609645758255057608dc11c8c7916561e6a0f1c02f00a20b341ea84f913522e6401f8ac9076a102c16a830f06160ffc0f1833484af1704046c08d12ee071c20e84f504ea0a0c0d781a1021602346a683fd152608dc51a84fb093e095c4c8c2bb0bc913d6017803f09ea28d220ec1af005e0684085803f011a264420e823715260ff46a6499187aa13d62828479148e32043b7408d805e00fc1078c090119083e5cc88fc811b083c04682bb07aa140420d864b09ea0df2046c3d50a02106c27d8a1b093e09641298a6907221b04101808d10c5196e64082a6841f0f54280841b17fd00be32d831d03420f2c107802f1a99196e32d820f03423424085848301c504be56a812e8cb7083c604820f07aa17cc32d8af4841f0724107897786a63192107c20f0b533204512420f83420c7c0e4897713b2042c01e8a6f026228d4282847915ea083c1388a1315120e742d4862d15aa2cd4613420f95ea25dc1e6820f04822724510420f95ea28d427d84570b5218b406e8c8116ca03d4107899092ef17cc51a8af50a0a11e46518241151227241388c2b12ee2342651cc9d184e18b264ec1770ce500be1fe802e941709ec5054c938f32007436d4c2b985635224cfc3b9133d2e2e537813691fb0d9c5c545b98b7223f263fc61303de17c25e9c16f17a52ea60b68ba8931704342d4435f9436123c1d883850fd6262c1af4c4f87622afa617cc2f0d1e0ac43364c2f857e0acc3d74b0186a632d24ebc953151119f605e89d68b4b1ffc580861e850b1694142827d0cf91b7e65181ea8b731b7c14282790b711b7e2de827d0dbd25fe40f809f0d391a464bf86908447088c66c4c2d8fbe06cc3db4c1b9352271a10fcb25043d301e6038256983305bc0b3865e96a308cc5a8446188c21392608c7a30cd634943b14c0b83ce098a0dbcc95193206da604c3cd0bb2350444840638142018a3d5cc11055e0aec3d54c018716275a32dc4f91352140420d8bff057a196c4bb89c70d3d196e417865a97ff2b241be4be997d20af415986d290b70904161803f10b52fa631782af0c652f8e15d876a97b3026c0404063813618d2014c02900c51a5e04d80a10d2d2f5e56680e297a3071464e4bc38b620ae430d4bbf948e2c425dcccaf08e12eb60d98bad19ed015602a8c6a976f05b4570429f853e31aa5cdc1670f152e060dd809693bb277468c4b5d82de1a8a5a1c3710c4d2aae55585b0962b05b458a470782f205dc3834b2d86e61892593c1670bc12c560b386c295ef2b2415a8a7f86e229fa4c5c7eb13161dc2564c37117350cbe18b832e957305b40b7863c92f725ec3eb82b30cf12ace0bb81790e1117e61d783b10bf1268e4d1898c9557027c30d4aa982f21c6a551c41307d52a8615c87a693af0ebc4eb4a99904a0b6c40349799a3e25e253fc373104128de14185e2933b347c610899c9443234454389fc9433238c05f811081e703cc685865e9427098c20183389073182c1708612826304c441c49df85aa1b124e7c005008124ee08e893a9343043409b499786e2265a023c0bd008d262e06f86da92f70af4157868e91370dcc4bd475d913619a2364c2b705620afc343462d8c5a0afc15886328c5b18b415986c88ce719cc15f82b10ca919ce3ae82b30c9d133e26787d1056619ca154c24105da0674154496185660ac433248b98d260acc40546e58dca22e249ac6a9056a1aba46bc64905661cfa45dc98b056a0af434a47b595720aec15a87b49157132424f832b0722095a454c319158a2a8c572427f945609fc42ac16710a91cce4b08be3055e2022348c80905661a42398c2b70eb51b1e0628ab3024606fc08741198232) (q (ReplayFast.packedGroup 6 0x2f8c3af4667856a1cc2330c3c91a2e042c333465785aa2cc2329c9110c4b05e41e086250a42106c17987b48c4b15943da45e587c228622b9c7b30c0a1ccc2b9817912c609244ac457387ee256428cc42d1865132e28c896487470e8c1cc8149123a345a259c6f7056a1b62245c6b9056a1af21d4c9c3005d083e10788a502f20f041fb8b2f06e222ea107c20f18be320445d420f841e08ce0a48922841f0524107848b00620f2447982330cae2f3a119c3bd062e22ec21685210995083e330820f187e052444d88f2841f0aac5fb83f10cc20d9c20283c906a20f7c1f088f3179e05cc32b811310d22dda104c3c90292194a080c9ed005a22bc585408f811e260201dc8c100761894350403b820220a401d88c30f1210541a38209007e2d6a104c03b1046040441488c30f1210541a387bf046615cc41641018076230c3c480510202038401c891e8203230c3c4803b00a20da4062810083870fcc4e0403b91861e24086803b038600e406286c719fe2c8409788ca8387230c3c4803b0e0608243df83670752037410780bb01862ea40b98c690386272a1d4c8c30f1229940b988c1184d08264618789021a082406e8a6502ca05cc0348c27103211bc4d483a884130824613846f135200fc41e8c4f0fd10826461878902e61d5c5b1881900c208241d8803f0fd10826158816d19160fe428584a108ba12bc01f80f50fd2082463b403b80760374414882d1a3e12ca01dc03b0f7e230c3c4810d14ca05940b9806100d2206415887ed100900ee41488c30f1200ec1828b0b11861e240ad89ec8077230c3c48829027229945b1881901ba2314032803b0fd20abc2f28ad70e0517961d7816d0bc900ee143803a918b0384182475782e6230c3c48b2b02f21d5a1d4c80505c20ea241ec8c30f120ac415d88190fd2235c41e48c382ee059c0c488c188ea106c68f837c841308244ea4625871a189214bc27b052d0ff61df837118710f7619c83fd075503de1ee80f6917f0abc5a284fb093e335a45ac3f7194122be0708ad690d331246984865878e23c2422c3c102522bec4fd47f79922343a27ac0c5005d051e089812f028d132e08983790aca2b2c0b984dd16ee132c65f44b396da28720cfc10b07960c741a881490a2e211447880c315260ffc09b819f066509261b88249149d129e1b884a5942a31b221ec2db13d509ae21e8a5104d510f60f4892e868b0ffc67a426b9256015c456404f8292013a132c3f30689084602880e483a713d45ce41a9863226c425984c50655066615a8bed0a3a127c574415987622faa07cc3af0992115c2478869042203e201bc159006d016e4a381a9116a0994457404f87ca0f841ab8355023a013402781e103ce0614635848300d22bc41738d3700b62e140cc894703a6065413986c50bf506560bc85ce80b72fc41738195094a1fdc4a38a4315d2129c21e805b04d624e23fbc27b04ee1fdc3ed44a5894a2aa44328281126606cc11989970ffd21963e487f794861b12252c1790e6906662e58179131d013e027804d07ca0f841aa818103c2079c57882eb0332171425241998302065420b8ab319a6337a0cac2f70fee066446088c510ca230c0ca88be8fef2f3c3fb498f8b962c8c30343dd9aa6074a185c7130e222acc18b830a809f34244e783dd06ae0d54193804e894b0bdc5e7861686171294383429f853e0c2a4c2c413136925e61b389b292c30f24551493d83d2302a49dc2e7184225e248ec021143e04fa478c35107d12376062851691af0b541d448cf82160f24329803d09e6145a465cb0901c2314a42ec0e10229074616c81d086430da419080c10671216e4fc8aea86830ef41a047c5839227223d8c3710c451e6e1e4841307d10a261e482888f1b0af415982bf0fca205446787ba8e5f0d9c0e389ca8dbf27bc57546c986e62b8233fc3590cfd00ae1e5802a8cff347c4a7467b8fd60ad4412428988260a22333cd070cb302fc09b4035819a00d2329c10b0ca6194405f85168ca7042c183865289e7285c62043078216145c01c84f285ff0c1c58f82fe8ca73424328c0d10287050c620460194a205022f5cb2503f50ea6556840e806b0f241d283a9006900ee047803a89eb28a45a04297847e0a5a192c6c90649125e0898b02864b0c9427a8aa080572f840158c40868b044c256434387e2125a10dc0e1043502c636f8a5480630f2c0858041139a00c45f08141068a0d0c51180b08bcf06dc3ca45e5817a26e22f1c2cb0b430a1c189432f91ae0ae4197437b86f60ab4159863486f71ba415c8632865f0ab43234257835e0cba0e8c2db0cf5029e01780a7022e199c0b78a350a0a11e41bd85ea822f045c01780a707ee19641f9810d076a06841e884fb09f2127c50d89a902de19fc34d88dd16062b2c01e86890d32355c6804117805e029c0d08af50f62231c15f824107e21a6c51a84fb0a02286c20d803d1a02045c34c40a7814e095c4f2816f146a0ed42f340a78342095c2f1803d0b4218040b783f7076a28d40e88485050a0ed434186951776029a0e8c10b050e268c08c81d10bc918061f9816f02da042c1fb872f144a18c44d38b0309f613e43198a1b135209045658d011239178e2f182568b43095c2d08653134e0ee427d85011436106c64f89e68bc705bc2f187770cee08a42d745e38b4208a42c9425784ae) (ReplayFast.packedGroup 6 0xc41044419876a10641e844bf82f21d2a25eca6315dd12ce1c18b2e8917127c57543c387860dcc107437f837e23320a7ca3509f612c40a78af4868b07141a285e286a3309c0b68b6f08e10d060b8837e85ff0d441a0877d09160bfc3c143418c0a0d041a8870f10aa2bd43c1804b026e0ec4609434186a200d4025834086a30d443c1848b946a140420d837d06e21e021a8c14906a2345c05d84530efa05241e4810b036e1dfa1a8c14906ae248a191c35119690bfe19182fe87430df45cf84e6868306843c142ff8e1e1dfc065831705fd0c8e1aa8cdf030224ba17fccdf068109e615d8a78846300fc013c0270516182c143861b05b6009c1458271050e16c411886210c360ebc2764231850e0a2c013861b0c1608c430981c9178616c413889d305ce170c0b882790c160efc30d861305ae12fc28e8b7f122a17c461f8b2c84f30b5c424848e8463009c14582870c36182c11884bd135224dc3134231804e0a2c143861b0c1609c411880c3007a002416d8b7f192e17c2118c02705160a1c1388bc30c360c7c66082fe822f07fc08b4027850e009c30c8271150d009e1388027150e1822013c271076a0f3c27c89a9046224dc637802707e209042f7862303420c8c61184e4804f09c41da83cf09f226a461d8377126e13ec25881a1024a009c308423184e2320a013c2790742292c16b823f0462009c4cf43f58d461a3c0f7866c87d331fc313437f857e14421bcc1770d8508be00183f48253037c0948ad28443268c00380bf11c506ae46e88cf0a2e042c015c021005504de09b822f0292042c09180bb07d1035e646844d08e2035c64c8188826f1ca411783790daa06ac3ec8369018a329c09b41ab8e5205e41bc86d5006a1ca41d78cb70ed60fcc117837f0fba2714338816b021a08843c887db1a0e0f1c0d587cf0bd607bc1aa893e86ff02ec1f483790daa03143ec8729078205e41bf87dc87d308bc1f48149045e114e1aa892287d3114c1f441378fb6311c09b44538fb608bc1b98453179e0f240b981770ed6044c0af8ad516ee0f844a743e988a608bc0a4822f07920fa40f483ea88a71ca43ed83790daa03143ec84530b1908be3ef81a109161dac08983790daa1f7c01a8a3515ea05bc3388067045d122e3ef803502ce2bd2232c17709ed0de61bc87290a2a1f721bcc3790ed6119401a82f182920bc2232c7df074b05b401a8af486f305b401a837915ea1f7a1bcc0350292210c53942f182da276405d8843060508ce0bb8371077e2cba110c03504421dac0b38c1b01c908863ee810d06f228541be8bb315961f72107c16d02f22cba0e1cb3f11d905d655982810b8903fe1068a3f003d03961d7850a80cf08845f7403580ce00d407285150915039601a8109041e019c0758051024a068415583f702ea11940c480df12d211c4239867b08ce118c1e08b31165e28bc4f082d515ee018406482a5078e0e945c64035806a083c03380eb00a2070c0bb818112360dc44984035806a019c075820f00a225644b48c8101ca316201ac20f00ce03ac0288035091632041b882f10292249201ac23300ce03ac107803502ee03fc5e783c9099605241a88306846708cc2458371129d08ce01a823301fd00d6033820f006a03ac02883f101be039420a8b4d00ce011c64084b281cb0524072891281ff122c32d867a806b00d4630806717e2083c3128911146a141423c8c27148e05cc2f2403597e20fdc01a80bb1a2e244407f818908e2119c329403580ce2fc41078039006a244407f8ba901ba13fc0c089070242246201ac3c90292042c01a85168ca7019c075820f00a21ed45a386668bcf0f0c0bc8373165d1796595866682530dc41fb81511a0611ac1c581288997208415a87e68917083c03380eb00a21dbc15a878083871c2415a870e825314942b24067841e019c09481c318c22fc424584cb04432cac0b98a0905aa0882265c0670386132c27c89a918c2199c3da83b502ee1592265ca3518c1122e0e18067034231820e1c06702520dac107848b00ce04a4265836b0386083a265c0670252179426583f106d6270410745e587ee15ce51a8177083112ce3f282b5103d122e62c83f113810bc63b882b50f0504a60338129041e0144245817709ee0dc425941298db60ad437c406780ce04a449a83f7041e01442458175031211bc4d48c6d096504a62b9820f0792345c0858149007200d6279814902160fc425680350685019e2b9820f00ce18141fb865317de179c094871107820bc415a8ba70fc50bc61e0860507ee2e9c40e41298bce083c033865317de0fc466883f705e2337c0c4847108e611d42648463083611f41be831507160e4c57b8129078e2be406481f30bca0d2a178c3f7056a2acc0c4847508360e041788b308bcf083c03386530c0a25f410780670ca6179c48d465380720fc41e48d170216052405f8ce3143207cc4e845e780ce133618c847d099213a4179447d865a02ec0b541ab80d2043409a89a081ff083c0b981750272199a033c5e7099a0da4033891101fe2d245898794826f05e423e40ff80ce244410783f701fe195c4df40ff8bce133409b8b0880cf179c26682ab041e042c1e4813701fe019c5c5413786ae31d207fc3c901fe03040d5813681ff0d5c63a80ff15fd179e32983c9041e345c08581490cc202ec2f346678cce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d60bc8558806f00dc0288037002e006403a854f0a9a2a3c23384711a8a149a03ac0750036005400c8155092611544d484d1186a159a0aac075002e00640b4815508ce08462388a4682b7005400c849281d30d8c1c283f880eb01d40bc80e902ee155a074c0150032052443d4075806e0842021c3c7171900de01b80150036010c03a8183112501d600d8037002a22640ad827c806f01d44358015003220c402180e90426060401b8b0b079217aa109c15b042501d602180e9030601d40ad8017002a21d410d8876850b0524436415b81d20b9a021c04302b627b210dc40910dd056e021821b02b62c2a10dc21b00ca2b5c0214213802a00644418881081221f2021c0e90036005400c821310fe010c0ad8893002a006c174889904fb102444b421383f203a6163855101d227b41f8803919a2060c10982a103e628641ed8a0302d5084e00d801511262264204840706e2005c00c896f0acd03a613e8017002a0aa4074818310de084c14240e984fa03a4154c035002e006417f813702ce2a3c1d8850884fb0aa413e82eb14d50aa6163808a84fb0fc4074827c850b05dc2b040e981d201a4109427d802e006c00c858f152a138c26c846b0a422a3c63682ff0ab601a41e481130bd5084e00b801b002a0064109848d145a078c13aca8f0acd03a600b801b003215bc54a8a9709c615ac2358069151e158203ac0e900e909960bc8350845f2e8c524407180e20cfa114cae3152907c615c82b70a71078e00d8015003229d41094117822e00ec2f281170076345c1e481490216030c3284117822e078c640870083c728d428284791146045c0f1802f017628d427d8457021607c40af4117822e13d451a850508f208a430e838d0d3108a608b8a350a0a11e41174117845200fc0338a3509f6045c13e826519021f9a132c4fb055e122c65e8097035e22aa08bc03f09ea03ac1e681170c3a1f84141848a845313d413287fd09ea099430387a1045200fc3e441e3946a141423c84fd09f609d40f1829d0509078e0f186e3146a141423c82a90c3a2f6c34c42a9946a141423c84fb00f61a0213ac1e30dc628d427e850508f2042c13a82a90603140422880db817a036a154c3ad0df618740b6838d0d3200fc3f082af0a21078e51a810b04ca078c154827516061eac158803f0eb90aa60f18265146a141423c84fd09f60a16154800d05090aa61d686fb0f72309c1a0817302721a62142c4c901da029c05d8ae50551078e1328a350a0a11e427d828503c61ddc154c70100f61a7a142c265060a078a13ac50508f213ec22b86ed102205b44f44265946a0f341328067007e224413a827d9902205a13ac03f09f226a445f8ac91889099651a850508f2078c117c7770d3e0e3431141e39902209a08bc03b0df6019c4084027804e00fc1d24027804e28d42828479076a045c52389bd0cb9009e1d2811701d60ca467581a1146a13ec282847901f20a140f18ccb004e16d4614402781d6090411782650b2e009c4d78b690d25078e33289af0b45045e51a84fb0a0a11e403dc07b149103e613a81170176078c0b68a3501f213ea13ac1170176078c0d083cd076e09d431a8639076a28d415b80cf079628e42818a9f098634840318a530b720c0213ac11701760afc0b7833483c707fc60b81e284ab052c47b81a1049d070e0c081c2826b002462a813480df01bc004424f8d2e2aaa0cec3170cf901be03780aa829f0d5c55a40ad994a03f2006c00d15ea3204056819d0342093c006825504fa0ee411f8a0107a228240a784970bbd09560b7803f0d05093e6408a90815b320405641e38c6e2bd2056c0ad04e22a4454481c903c61ffc13e861e83c728d40cbc4fb099200fc54481af1912029a056c2711902165c548400d832e02b40068a91076a28d427c89a906e215940b981a1165611942ec419d8fe209f430840ad815a065e01f800c815b17d415881e3015a16f439784d4815b2a44056824f0ae902b6056819705521f0a0cbc27d09e217d2056c4cd015a2f7c36840ad87720f4427d84f9099226a41a783fd0da50036640800d015a09f430882b30b5d02b634182b30fe1003613880ad04fa0ee40068a890b2e06bc0e48995158a21e2006c0ad001a09d464087e311de30fc54d87e6801b02b45488a350a02106c27d8a1b09920ee413a828f158a2b940068371032d02b613880ad19021a0c15e87ca815b0fc41208a890b2e06740d781bd0392029c12a8009140602b41d9879f03422b141878b1d100516f62de862504e200d454481af04820fc42cb81bd0392067446880a704aa305c50183b3158916f62de8625807e00d22cec59d0b7b3204614459d875a0f5427d859d009216f40b88a688b7b2ccc374459d83a233145294123818a048a277c16f09de0e32031c0630b3a027c2de407b82da115c03d8c8c889f02f422784728c370f1c50645dd86ae02ca2edc5df0bba0bfc1b8837d09ce26a45f685da8bbb143453385dd051a104c50285c5179d17861648953193514362ef850d146a178230cc2bb036622aa0cec24114220672304c0c51a2d06ae0a481aa8bcb052446744f781421fda276c10b02be2d8c4ec80a915aa01ac1a1420f987e07e2097c3c1041d04b6096812e899705bc5ec443585762eb2183c435072a09ba144c4d918e508261e48149060d00c60a482890f36) (ReplayFast.packedGroup 6 0xdc0038243131a093c41f40379386073468f884e8037189c00d8b270bb608cc30540338762143a011c16d0339006e01186210c4e2d0c0b185c3006e00cc2ff82310c16006c54483bf035e06f458b8afd130100ce01b85f1004600cc2d882bf0c4e18841d78cc3098a349a01bc627004618845a18163006d008e0868b430046052c2eb8123025e170a011c10d0c4e2d0c542803b004617c41f98a931602170c0b680750bfe0ec415d8ae080eb090400d40719756134c26b8a1b0a422b2a011c0230c0a05b42e140238c0a170c038803f00460a742ff861307620abc1814071968618142e185b100e217fc11881ca80e30ec415e8bb680d706cc45584e91a9d00ce3108033007e17fa019cb430c4e0aec01981b3045a2e5430980dd09fd00ce5a18627076201ac01985f080d7176c03586210c0a170c0b48ae080d72b6401bc4cd0b8500ce2ed803f0bfe0ec415d8a72804702ec2e180bd0c4200fc2ff83b11732043447e85f10576006c61b8b668037182c31385f10c260fa441c84bc80332f545b889fc8023004406c40178296243a00ac0710066046c2b7803709f611ec00a806b0aed00560388033023615bc01181a1002e006c00a80190992119c23d8075035e2c74195821500fe0c541c983f705620f2c0ab85890b82159a03ac4b100fa272403a407d8066046c2b78017003608dc120858905620a6a03ac0710066046c2b780230b1e033c03e857707aa13ec2218a5b007e1512019c071004600cc03a407d801a008a03ac023002e006451a84fb08ce2a3c2b384b1003601d42a2829d01c901d60118017146a13ec00a844302de14bc04d807c80e3008c08d8595146a13ec22b815b09ea154a035c01b002a2a7201bca35004500ce51a8a5d14bd008e019802300d605bc00b80150a4e026c0388549087e11c4221807c806701ac0b78015003200cc11780f4806700cc035809b0a52005400c8264806701ac0b7808f006e005c00a80190792124c22d8475031205cc0a4810b11b2050409f831109da00ca035c037004614cc00a801900d601c6047801502922212035c2650a69008e0358023002e006c038858300ea11042578a830af501d60358071004605542c182b302de005c00a8083013614aa038c08f0826055401180170036006403a84e309c211ac25b81c100e20214159816f170502160118017003600642c2816f151e2bcc2b182ab057e34a42b5407180460554047841300ea138c224803700e2078c04289790ad5078e0aa807509c212dc268801700360acc14d838702de142a03ac0230036006403a8a950383005c00d80e58b122a0c2bf4075803600642578075152a008c2c4859502de0acc0724075897211ac257808f0826008c00b801906d201d42c4816f151e0acc2b38b1b059215dc1d8850a80eb023c00d801906ca01d20aac037003600640aa84b509b22a542a24155804600dc29e801700362a0c29d406b804600dc00b801b00d614f45408155096a14d426c808f006e18242a08a5f0a8901ae0b7806a80eb0c8c03f406b8572008c04780170036006452d809f0882111c2578477150201ac304858515e61622035c075031500c61d783f88047008c01b801b003200c4035854504520702035c0170036006452d8445088213645168a9504e900c6011801b003200c454a84e3089211ac0358085038300dc00b8019151e14da035c01b00322a54271846b011e00dc0388017151e0bfc4c285608063008c04780170032159c2c78a8f08d614944e38a6700fd008e075808f006e01c4011806b023615142b7858f02de0afc20982c1155e2cdc5be8031075e304c2af411b8036006454a80e986e22db2042c017002a05bc15f808480d707c407481e300d614e2074c5450ade296c2488a6080d7006c00c816f14b6111422484d901d1008e04782c5006e01c41b58aaf00d6091c120830f006a006c00c8a9506e21364290802302de14fc5f6853a8047006c109802280d7023c162803700e20dac557801b003201ac10d838307160ef41e0807f04fa046c0e08bcb006a15742af411b80d6086c1e083bd00fe09f41d9838b0706023c162803700e20dac557801b00320a8401a855d055101ae0478017002a046c035828518d5086e10d82d5011e0b1401b807106d62abc15b41c18382301215bc0370036006418784db1529086e04782c5006e01c41b58aaf05460adc10d830f8a8a163c0b7809f14b6111c23b8190856f0b1401b8071011e0dac5578bcd054607cc00c838307160ecc1de83c100fe09f4150803505520dc456f42a9806e15142c78a8b14b50a8662a88c884fb00dc038816f1a0214d210dc1f3003600645c3821382e62602047c037003600642a3821304360ae415e82bf0b2215e42b88581077e09f42aa859b170e05cc0bb8569050e023a13ec01b002a0064249845509a209f210dc59b006e151c0b7801b00322adc00d8019006e151c0b78017002a0e141b184e308920212109c0370a8e005c00a858b056605bc10980370a8e0acc00b801b088212bc14d823f0b01084e041809b0a6100de01b8017002a084c10d80690b360dc443b421b806e162c10d84b509b2166c00d80191529084e01b8569006e084c00c846909b2006c13eca950b35086e01b801700362a0c2c04213802e0064547403794e200da0aac179002e006c5408a331909)) (q (ReplayFast.packedGroup 6 0xc2024c05900921dea02cc0591436206c21984cd0de1016602482110ef501260188305099a206a018c059009200c41aa8a6700fe23a2018c19f006201f406680710e861bb4068c515102d01c6018807116d20dcc0ef81cc819b1bac40883c30e8101f60188059033e0524467810b02922b0414588d4809300c402c819f0d1218cc0e4864716d204bc345403180b204fc53380d100fa01c4018828b08c20464066807f009103360688059027e0604533803105ce0d54026828b120a240c45388ff04ce105a018c0cd00b204fc533807103e201fc01a803083e3016409f8a67006a033406883af00e2304c32340498c8e0124598413f80b20344066807d00e204fc1b981cd17f62c4c19741cd991a2daa09fc0cd01a20ebc03e805900e21a2c3a181791662304c5e982d5171e22e2068c059033e179402c8d1701760f240858149019a01c45338ac1051600d406b40cd80b2067c0388689039a052408583c91a2e02fc066833d14ce2b0403a869104e2183c4338bb4819b20445e7817301a204fa03ec059033e01f434487a9019a07363a081cd03c72c4c40841cd867a01d469a87ee819b179419e8ac100ea09c45a8407d80b2067c03e85e5039a0c941d78071019907360e682c910b201620e6c059051a104c50283af00e20734066cc8d09d20df460983710e8902c65398c130e1901f602c8a67064a01c403e86630f4e027c018407d80b20ebc5338071091e13a46a7868701b2183202cc0b1033e20541d7868f00e2016437880bd136e1ebc03e834512f6237c4dc817701ba262c3bd407d8162067c40a83af0d1e01c460f807c80b302c400d80b1033e20541d7868f00e2026c02c847309ba147c21f8d2b0e8e1dec085881b1596144401d82ab185e307c066897a80b302c402c817302ee1dec5668b6280b301c4058868f0136062c23789a90872016402f87f3077e099c20741d1889e339a0cfc605016201c40cf86f10d1e002c4bd87d70762144436484a1007630fc3d789b7017625dc0d78c06833f01c41ab804b033e30fc397803505ce07441d88a4310bd07460e886c902810746247851d0d92202c49b8816833f012c0e68071033e198c3c78bb903c5067e025807103a219bc1d88c130d92191c0cf868a83a3012c0e8803308f2078e02581d107620d5c1c68c130322027c2e681490f3618320e8c0190f862f1c3938d35179e04dc53387d2839b245c3c782bf0cdd02c60388af503c602c40e88c3f039907460f18691068a133a058c1e30162074451a850503be11e40138345177d078e0e883b503c619cc32583d083c701c457a40b18342078c27a81d1079a01c457a82ab03e219cc5888287038a033405841fb814e02ec572895683e301c42b940cd87960a1c2f08093038a03345268a5481630d6405841e3946a141423c8503098607441e681e300fe305417f850d14161dca0f1c6550d0e34442d341df86f618b41a28be883a3074451a83b5090a28d428284790d1a0e3430841d183a20776640881283a300bc061810d09ea2f5a0e6cc8115b5072e54d8015022d01c60b780710d1e3204346407182de01c40a486470393129c346407180e205bc3448b0f13b202ec1d3868c80e32c3c038816f0d1901c664081c900e20c8c0b7868e80e305bc0e48c81021a1a2c347860900e2191a0e4c16f02da18ca07cc0f9144d070605480a683730dc43f541ad86e21e2a0d5c16719a906766a38bc1167905c61df817f13e900c60c884790061058e1f98aed00a1056e00680ec82af0dc426e851f17ba28720aac2b3091d05160a2821e8093074402441418282291c3ba81170e72129c401414188ea106c1be8371100504be0a4845282370c6c073410f86e21f5207dc0c110b90056017812101e5004e00a8012804b00540124001802a000207ac015084d03ce079835307962d7c1a9896d063a0d2c61f8bc903ba0d4c4b38c3f063a32ac199895d09020ffc100835b10ca1f02079c0f3063a00bc1a98021069903ce1a9800d03be25ca078c59d05ce2402072c167046503661d784ee81a70f2c1a440cf849e02b603180270b55023e05f885c810b034c056408389d61ba203fc09b013e183203ecccd101d01d64088a67101100de07d8b568033007c01b876900321f0a01bc01f006a06ac17886d2803f104c1468a04803310f409b400b839200fc38a803d001629bc120824304ba096c4e181cb039a0ce468f8c2f00760ffc1de831318420b9c4cd890d113a21842dc80f1085d002e0e489c9001630840e489c9007e0064090824f11c900660e489c900160b0c16a82a3003e2a640f9803f003207b401e81cd0076347c18d835d09a200fc38a8ab9006e142a00fc2c300160b5415181ed0392272401e803f0e2a270c18f81cd1532006401d8d1f06360d7455c803714d9002e01e81c9139200fc00589c3039a347c12788ea8017072401e80750586002c49e8cfa8017072400d87150652048400581c913920baa005c193151209c416189c9049a0a8c429895b03e6068c4af888f001606e423f8423093225ac4438225041a007c445823480eb07244e4803f183e29bc38a82e700ea270c087831f039a07ec68f83dd132621841d9899907ea10bc0b8888680eb07244e482e7007e307c38a800700ea00ec1de8d1f1276218408e8bd701e610ba03ac1c903ae083c0d64037807e) (q (ReplayFast.packedGroup 6 0x2b652286b68147132406080b1075a186424780cf04160e0203dc0ad016201ec0188287014e02ec0518a3509f613241d68331035e2a24064c1550031028e1d680b1146a13f427d84c900f600c405380bb01820cc406480a302ee193a03dc07b146a141423c80c101620334522862a819b0c0451a407b946a141423c84fb00f628d428284790182033415e80cf948e1ae2066ca3509fa01d2056c0c101620ca417f80ad1a9503060588af50182014401a8031146a13ec26480a705fa2342060c15b01820334018824103420fcc19480a70176141c1e58a3509f6132408b82571391033606089a3131600c40e040c9835e322c5b880188183030451a850508f2032406682bd0c620ee4242863a819b18bc1c685b6819302c457a40c1946a141423c84fb08ae309c0b989bb14c902c606080b11536218a058c0b1018228ac2d982830be6068451a84fb076a127c1fb803907a6094c00c823707e23402060c5a901620f34076816d05c502c61948031016200fc07c40b1876a00c414380b1032e0f42058c031065200fc0538b57131617ca051c2030831021e3f68806810705cc47c8cce80fb01f4400801910560ff41b88a14810305b4181407f88be0f1203ec0a30d3a01f403f808301461a740b780b108e2110c24387e501021bfc3c68345010e1eea040c0a30d3a1e344d1803d000e020403081348163028c34e816f0321020e058817314ca020c5b140b1814625fc40f869d02de062c23789a91585028e03f8085858e154203fc787172201fc523408380d21a740b7815d105603741b880b5150a1d4c01d83cb010611c41c686208107286c6578cb30fca0c5442b407f905611bc4d48565077e200203ec09b0c4101e61b48113018203840468c5280eb0ebc693405f9436132418c8079162d01265338140806300c46998048806300c40d08345007e017c17380311842052c12788f480bf017c61f803f00ea165c14380310296033c4724075807e165c1438031059e0dac0d0814b082a093c58d81c280bf017c03a81f306b200f41d4800a80eb0b3c10b835880bf165c1438031007e0952018c07500be34cc12083f102160c7c01e84ad006219fa03ac05f1a6609041f8810b024200f4256807506b2248a03acc971385017e0248345038a08640fe82e9059e090c49e8baf13b6034c018899c8093071458c82431a0900c61e6800d17a20ffc1b3836b0bc600c42cb803f019e03c2018cbd106d60ffc2f18367001a28d4281843b0462017c01f80ac8033012403f801900620cf4041874114ce01d403e87d10fde2f14433827304de183a041c0490062299c025808502f20f0401a83230146020c37440a382f200d42c38c4f1485021600c80490062299c39f83230d5a1c9c01a83b1172e1732018c01900621d0c5e781770e1a04341b98a850e8900c6024808500622c4c05185dd0dd9028e58980d0810b006403f81e30e8100660188049007205240858d17079213cc0798049029200641aa88ce803300c403f860f009200fc00c8149079227c41f68867101200d413887ef176a0284260407f80fe0124018803f0032021468b83a30792042c0a480b101461eb415d80bb036e205c0358a671019028e024824900ff0214018807f0e8a0dc4266837d0e3a13a4264803f19861c9a042c07f01921ab4042870d014605cc53280dd12121164262834f0e89028e03f80c90d5a05b405140c9806201241948208810b01241948031010a082403f80c8810b00c4024803f010a05240668035051a2582066c0491a2e02ec0a4810b0792059c06b40b185a60dac0a28a18810b00c401f80cd010a00d40b3814d075e02c2066c031007e01fc1d786e514e503260b38177014714643a2409982da113c0c4407f814602640248179024a0ca4018836d02c606044238aed074201fc1b886ee80ff0ebc05e8abf17522e8406f807e8147026405184a70ddd028e1d78049006200fc0bc8587157e0b545c780348133028c06480a302f22f3c1d08371102e02643d6847d098e26a44d688368193021425387ac814701f41d080a30366043a051c179179e0e841b8881700920f1c1aa89f101320cac26484e91a9e203204cc049078e0d544f883150726010c06489ad1089020e17785bb0dba294c041827b0a4502161b5851a80ff01446334049809201fc27a804903ba02146408048810b02140248a3509f600c43d68619007e1f52042c049076a01fc0d08a350a0a11e427d8a1b099200c44548a9b102e291c6638af9107600e44ed8c1d189501fe024807f017600bc03f80491902204c05e86ee80ff012451a8501083613ec22b803100ee021402882ef076a01fc621838119020dd440986ef160e03fc563407f80fe02160248a350a0a11e46408a470ef101fe02481cb034101660be809880530f040bf80a302e2303420680290255012602c881500921ebc03e87d710360c645fe843480b301240188059007e1f5c36b83b100e229cc3bd4071818a2e6401c8369021a276458083bb01c2314c096808480b301c437880590ef6206c06f837102d201243d7807d0dae0d7c1b08b7909d2318a03ec03f006101c61d8800b0fad016640d837100b2122459783bf0fe501660b9881b06e21bc402487af09123094089815f01ba002c3eb86d707620d845bc82050d9501260248815038e012440a83671806) (ReplayFast.packedGroup 6 0xb840418bbc80270abc038803900fa006c047817302fa05ec53280e115ae002406f8193005622ac25584e906fa0dcc00980c104ee09b2047c07100fa006c01c8bcf0076023c0048b810182037c1df82e104ee2fd428e840e82ff03341578087876229ca002c005010d05c600281b880fb001403e416b800a06b2005c0050015006e002801a82d300141bc403b800a00ea0b1c00519250576002867e82b700146164155800a30ba0a6c005183104fe0028ab8827b00146704139800a2e6a09ac00516b904be0028b14825b00145ea412b800a347a08cc00517c9045e0028b92822b00140c34111800a27f2087c0050f990416002873c81ff00143fd40f9800a1e6207ac0050e4503c600286ce81db00143d240df800a1f0206bc0050f6d0346002863c819f001435140cd800a1faa064c0050eb1030e00288248183001440340b1800a1b6a053c0050e09028e002878a812300143b24085800a1b0a03dc0050e2d01d6002877080df001435a406d800a197a033c0050dcd017e002868480b30014326402f800a19e2015c005035e06cc03e80c506422e641dd4027800a0c1461e807c802b00141b8870480230fcc08983aa801b04e400c4005802a00340028367004e2bd401a803f0021009e006800506ce13d451a850108360054015805110aa1b042258202800b00141558af5005600fc0068015004e13d451a8503098600ac02882c710aa080c13f8431003100ae00684f50b51009e15584f5146a13ec1d682d30b52123a002c00d09ea28d427d83cd002a0eb40028027006200d420a8b1b0be6123a013c005001a13d400a83cd082a101458d83f10be60c9457a40058342003401780c309ea005402880210222060c00281210279009614389d6802b003427a800d004a00bc05d80270342005451a850108360e0454d8c8109f6115c1da87bd116a26aa013c00d1902068454d80150e010096397800c80233204468400d804e0044015805f00b200940088031014e21cc033800d05d9019e0138031118e2bd2006c00d004a01640188011014e33f403382d500da2b3469083b316ae0f3c53284f902e6107a033c0250022016401880a710e6017c51a84fb00ce07dc5354067875a032202fc0250022009c31b4059804a00440138637001a29a40138059057a32043f14059804e00ae640869a804b004451a84fb19020094013869b0fc6127c01385a4804b320400880250062029c05f89a2804b009c34d881d146a140c2618027001a1ffc16d8c868023016451a850108a200442828479083613f401383ad19020e041be86fd0c3e089c1bb8a4702da292461389af004a00ac0b9846d0272028c11a405980b20dac51a850508f2291c015883b037601ea02cca350a0a11e402c8067148e00aa02cc059007e009c3c98019034228d40858b0319021ffa02cca3509fa009c1d6803f0f2614440b3802b804e32043c24027946a13ec264805900ea029c05d8ae509fa017c0158241003209141218027075a01bc4f38c8a8057068402f805906520f3451a84fb0992042c01f80a70176163419881af13920214015889506b223da042c05f007e016409080a6804f0164013808500ea068405389e5146a02ec27d833509920cb418a8b6103f60f2c0858658810b016402f8a3509f613240428ae5017600fc0534085834228d427d84c900b2009c0068075014e19ac05d816f16c20cb425d83cb062a255405f89a080eb00fc02fc1a100b228d427d84c900be196c048832d0176029c03a80b1055e00640428c810ec502c602c8a3509f6132402f865b01220cb405d80a700ea127c01c80b10506094c575823700320fc40428d0115361d82058cc810bdd024603a8059146a13ec01383190ec6044c243866b0122019c00c8b030f45024604282a680eb28d430c84fa80bf017c02c80750eb628d42828479191e017c02c807502ee1d6a03ac3b5146a13f408981570f2d017e03a809100be025e042801880bf02441588113146a140420d84fb00be0cda048c091146a140420d84fb02ce017c3b7409180ea016451a850508f213ec50d84c909fa0eb4645848f003225d40488b1715ca081c05d8a57140e0374564811506850246522876e80eb016451a84fb09920eb405380bb15ca01d4477848e80eb164c02c8a3509f6132405380bb065a0c542c68ae509fa009c1d680bf022e0f2c4d08019191605bc33b405980b2009c0dd8097004e28d427d84c9143600c402c81bb00ea024401a80cd016102460dd883a80eb0c6457280bb04d2273a02ccc81034200c40858027146a13e44d484fd00b2342404880c1003201d433b82af16061a0a03ac2b300e9033651a84fd006200d401383cd082a27dc00c80750d2a31f433b40c1858a00244c08889179902460138a3509f60164018850508f2279c0608caf012103064f38a450cb902c627d89e7191902462fe8d2b0edd016602c8a1880f727fc0884059824205aa013ca350a02106c1be8a350a0a11e4280841b08a2024401382ef00f607fc06083cd0cb614341c0837706ea08d402c80cc815b166400c40a399160062048c0b10ae60304058854b076a28d455d8abd15ea14141ba837708f206240c882fb004a11b4214807b80f600fc51a850508f2140420d845109f6030405880a3015a0df41c08c271492089c11a81050122033624a801101e9)))) (q (q (ReplayFast.packedGroup 6 0x4a00bc005000e0dc401283b100b204fc57040118762001c0128a72800f009c03c8007002e00440978167021601d4048801b00760dcc1be84e90992286c689807d00720da40628a6f000a0eec04680b918ad006e580807d000a05ac5ac8cc28023001c00b80270022011c0bb8081169d00460038017004e01c400d8011012101c60038017023205c45a7401b82b2106c1798004800f05b4013800506e2023c00d8007008f01d415d80908037001c00d402986e22eda00dc079000a05b40138371011e03ac023836d00ea0ec4014801b0d922e5c01d82ff079604840ed404782da009c038800506e2023c03a809107620aec5db402781060014013803b02560574428807b03da2dca013c005004e30fc03e84cd000a04bc0238169002a2d3a041c027000a05ac1be84e91436020c61f807d04a213340424083800a00ec5e78b0d02e607b4425815d00f70d9c69d89c0804f009c038407980f2001c03d800502d61292040c371000901e603c80c901ca041203cc167016a001200ec3f908ba123c23880bd148e2c1c181801c80bf0b840a0405980f201f4002831900b20dc404381130102017c1df837d09d2139c50d89a90105017e0b7805e810f0014553807900fa0c6408684df02ae02ec5ba4081875e0164012842d0a2501e6086812302960314002836901fa2c0406e803b025601e40b98c0f18ad01e60628b0100f22d8c01683bb0736029a00cc069003101be0958005007604345424065821a2f4c53b841c8007000c65680aa8023021c07c400780e2001c0348ae6800f01bc02c80810052002c086806516c600e4071813314de001c06d801080cb01bc0058115021a0194537806100e2020401383f3019e069c0458a9307960d4c06981a501b5022e002803b0256046c4a68941052203a2040c10d00b22774590402981e600a2038c01702da01c404b803f01160abc1d88017021a2c8405d830280e3044c038816102e6025c01f808b055e0ec455f801680e3025c01f808b055e0ec40378017013201c40df83390176020204cc06514de01ba038c0650226025c01f808b00de00144e18a591a9a128c24e8289007501be037805901ad01be04b807d002e0ebc037816d017a0c0c157803f01f101be158807d075e01c400b402787fe01640134017800a0164086801701e20dc41828a85013201f200bc017021a31ac02c801700de05e403080690562035200bc059002e00ec08983cb000a02bc03480a300cd02be002805901c60594567803f016e02bc11b80b106960d4c201807c81ab1fb4033401780b2005c0378113077a0dcc5e7837d02e6139c0b089a900d2102c1708066802f0cf409280cb01aa005a045c097011600ec1b9837d09ce26a45ce82e1021d022e02c80b1012e038407c82b101160dfc5f98d4c81c3016461f80d7860a01f2045c07d03ca01c605e808080b30014038807d0632035c0b9808b00d2018402c80e1007e04541b880e701da0b8420840e981da0dc44f940d780e201f4086815f000a037418c80e91965022e02c82cd0115016604b810101f6001402c80d7014603fa02cc00500e201f418c83af189a03b411f83bf00b2147450d8397020e32ca07dc0fb00c210545fc803f00e201f406b815b026e08ec0d4800481f70b6403080fb0532001207dc2ad05b2018421b80ed00b228cc66740f58b5a2f4c30b40e186d600e44ff89e300110076042801d0121037e13d82db02f20c1a06dc28f0495033e14781f880e70a3c0394019854a0062034c06900310336163801881870b0c00c40c18582006203cc0fb00f1002e025800a814f051c2fb40a383de0b8425e408f98f605dc1c1838f0251020e6598a7d0ac9016649b8004804b029c02c82bf01da020c0aa808f0146009400d80f500a601140a5809b113d016605381550146023c04183f700be006c012805902a601b4060800b00f9009612083f118460092060c0a7011e055412083f10146020c0128c2300b2137c0e880bf01a1028e04780a702aa090404187c5007601f40538155011e020c12089c9035e2d040e984c705aa134405140a78062023a051ca6b03da2c34002408f814601f4047812c814700141d380bd0146034415e80b0814704b41b5800505560872047c72f01070444018803480b7036c665844c805706040158cdf082e0b5c02d402b924e236c149892c800b00ac00280830062037a041c00500fa020c01f80ce81070afc03bc0d9003500ae0058005819a0014067848708e204d40478190805304ac4924013871a006a002c005019a0ec401580a70106032400980a314e60ad4084817902da01dc0c4847108e611bc2338463135200a400d4099987e00ea041c02b014e001400c80cd0762020c53980a3186e2caa041c02b014e001400c80cd0576037c14e80a302ee05b40c4846f13522dec01d8c3f013201f2015c0050032033400980a3027205dc01582bb01be0dac302818900fa11c4264846708fa0e4c5a5815103e603745208a188057033400980870145004e04b8005819a0a3c00280c3022e006c09e885b1671001600280a702da033415783b1091e142c23884af148e028c01580c0800b033400982af076203240bc89c5019e0b3400280610115004e0bf80a3019a0abc1d88013019e04d41fc8449010605cc115808f8136006a041c0cf16c60184265801a8057) (q (ReplayFast.packedGroup 6 0xb201fc02d030200fc2e28181005a00ac01f841704f60284480403f80560bda016c02d007e337a016c03d00f200b4021cbcf028100b601f82eb007a01e4015804d030200b407b403f807a0b242d0403d805e012c02181eb07f601bc01f8073007a097c24d83aa807f02341fd807300de097c1d5802f007e01240de800b00e20c9c5688063011502361ff80490205022e01788e88087012c016800b005e01c4045803f0092010a031c0ef00c5010e47485ab0086018a045c1d7003a00bc03783ff0126139405f80fd194a0d2a044c37306e21d54033807b0baa1d3439d82db01420bac482408781421d22042c01b0815000e098800280df01bc0014073823a000a027c04f0005012e025800280c305840048061052d01a611c84a9167100e603087ed00d100be0398002804b009433a402d802207640cd824304c500a6016801d007e239c0c28039125200a4017805702f2167a021c0bd1215001602180048107186c0024081930a001203ec9f1000901ee533800480f3283c0024077851a001203ac3e7000901ce1f0800480e3104c002406f87b60012036c3c90009019e1aa800480b30d5c002404f87ca0012025c3e3000901260908002808f01240024037804a190a016c02d006d010616d8416805b00b401c402380462d8a016c005005a010400183f3009e2512020c01d02e900de01b80388077007468d4039928a001400183e5128500de00e802f006e00b42e2801f032900b60168928806f015c473402f803a0134458402d803a0612015c28b000900a600e8005009605bc014802d005e0ebc2e887490136299c015874e805f00141458011005e026c47d85ce805f00140b78031051630c446982bf14ce1c844ef802e805b0014014816f00960a2c04f82b918620ebc42085d104f61cda014c02902de2cc400282d502f20a2c008804b006200b41708037075e00e4301836f0f3900e600282b3078205e40b7828b0022104c1864037800a1fd42098308805b001416a828b009a012c01880ad00c200bc0168037182e18542d584cb178210fa01bc16f075e304c0bc82bf0bd2026c0228185114100b63fa879d057e00b2017c0050826047a016c3af02de304a014cd2305aa0b64056806103390096012801d005204dc69a813705b600d40b785c900262ed2014c005003a05bc01485c914ce026c396802b832211d420d882e805300140bc8a6700522c8c2fd4029800a0094146841302de026c4d282d505c203041844027800a0da420980c5051a053a012c16f003a008639280b50f950076002814900050066066801880370ef41df8140801301a40b040038012145c001400980420014001810b0792050a001c185123200140b980030792042c30040038006105c00180090036337c2e2827b03d22482004c003082e006c66f8009007e17146698ab28013000c31f801b19be23dc04e85c4800700140b9801b07e62d8c53289d9021a00b4054800900060154145804100d20224172801d018e00dc0758c5107b20f7c0d28ce30849007600283570029000e00289d902e629940548b63005a000c584835714de260c1f74003800a05cc5b1802d13b229940548ca5021a0fcc00d80030802248c1aa83d719c6326c00e890f0196049c25f80251592013409d82730281009602688bc803b00141f9817316c600b44ec8a6501520024086800312460f5c2008ce3193600dc0a2801d003610844908719155209cc38f401d800a276453280a916c600b4004810d07e62c9462581a307ae07aa001c00502e629944ec80a9006e2d8c016800907de2c6c0018089139d006e0028413003600940b9828d106a0d5c1f58399003a2d8c532802d0152268c004803715da273a00ec005106a00745338357004a1c4c388802716d23172013c005003a00945338713106a0d5c3888317082e104c14683eb073226d41108ab3047210d43834025803a061448c402380d2120a00fc005051a043400e8413053e0c4a00ec01f0009006e0028413051a345200bc8fb000900560598050802709ec13b813680230014200800307ce0e7416880110592030c1e383b30556012c00988e9112a0dcc00a40138282004c011806311d1005615585ab00c60ebc170816d085d000e0028401002a0fac1ce8011000a100400a83eb0792030c16482d100960b3c0268d15007a21cc063800300e60b940f081d5005500560028401002a2814029401583c2001416480c305ca0b441678401140a047401e8185195a0584067802a8023098400840138b5623a2008c00504c6030c200852d1652004400983eb07de001402583c707920e7c17280bb01d6013401e81e1030a32b463581cf0b5622544a88971192a1b1417a8cde80270484008c42b04c50016002800b000a00fc0088059029a01f41d7802507f211e40098a4700d9004e03e802500ed00460088015002604fc012807d002e0ebc00e4017804a01f41d78177017a0c0c0364013802204fc03e83af01e203445aa84790025005609f802500fa0ebc00a802511bd005603383bf002a2b72008c0310009001e13b86df05290016008801b000a001c01280f906e2005c02c80b115b201f461f806e803700140088371002e01640588007005e07fc0b18025106600a200bc007005e05bc0128075023212cc5394011800e00941d88011002e0534036848f08e2) (ReplayFast.packedGroup 5 0xd40138021000e019403580010e3604043224007801600d40cc82db0a8607d41b88089098205cc003800917750086005801500f600740868055006a00841df8ae90942055c3a68045116d009e0058013050200863fc84a70e69005600e801500f600840138277008e105c5e74027801606045598ac91311008600a800300fa0e64040802700ee01ec00e8181130e002c1854015802a0bfc0058137076200d45394015802a002c00e80210e12037c3b34021801600740b384f7004100560508b3b003a060420b80a111fd003e00e8185000b09ac47f4003803a000c03b8949009a22dc02b88e88007002c01a801d000600541d8802b000a05b46658c1309d202241be40058006007400a802b00160ec401a801d001e1abc0bc8c1301b22f3c42a86350dea00ec6838004801f002c1d88035003a028461881ab02de000431480510d4900060508281078205e4291818f05ba0b7c238847308de132424f843908c626a412c8253001e2ec40da81b107220e5411e8377065a2784052800080570ec401586b10de6037c370402b801600d40b68c13010e30c200cc72b01be1f1a00ac00b002304dc05088e88007002c00e8003005a004400a80b50bce011c01a8c1307621f2a00ac00b0e4a005401a82bb0e5e1c6a00ac00b0e4a0ec401c8b97008e1cd2008c00b005a000c00e8019005600cc0088037156600e400a82ef006100e642686c88067002c01a872f00660dcc4a74033801600d403d82ef00620aec390402b877e0624597847108de0dcc1b8849f135228c4018802b15d100c6005813700f61cb2015c00b006a01ec3aa4019801605e42f38b3100fe0b541708389157e00d403e872f00f6014c1ce802b00322232016c003003a00c435585e7005a050401d831d000900c60058003003a00c40bc86a9047209dc024833b04f21a9a018c003077e0624597847906e20124005833b0db200cc366402d83023174497402b8016060402288ad0e0e2acc15d801080070074015802d0016059c0b6816f153e18ac54686310c6a09dc001804500ee22ca016c16d005a01f4397807b073e00c40b98c5d02f2002435586a701461aca018c07d073e00e40188bcf008d00e60b3816d179e1afa018c3f7007231aa016c16700a20bfa015c16702da0bbc050802b00a2238406f86ba8057002c0b6816f153e2a3402e8630802308e413b8a78801700fc01580110082098c0de8031001600b401e8b1b09ca316c1b6403f805600f401f807500da0612020c03d007e0e740158074807f079c027801104c600c4005802d007a012458d803b14760db2016c01d005a0bbc175802b005a060417b803f0082))) (q (ReplayFast.packedGroup 4 0x74003800d004e00d43a7400d801a05e406f8027008500360138037000e1872001c027003e02840018141003a0dcc1de8ab1001a004453d809680232c4c005400d96260042001c0a1003a0bbc01483bf0026000c27b80df0afa0dcc008800b02e60254006402780ce000200cc01d0ba61ec41d0400f800e0ec415784ef0d3219a40c6869e8007004c01480230056028427b80df0afa003c00c81730005008600380290c2e009c30e802114e600c401985da806f001c00e8871179d00d6003801d179e1c440868373150a1d4200fc01d00422c4c00f403380d62afc07a85ed020216fa017c02f0c2d00c600e81790ba500be00e8b130b9d00b600e8b130b95002e00580368027002c00940098012020a015c00b026d00a60058034804f002c2fc402580120d1a011c00b0049008600585fa803f002c2e4401980161cb200ac009061100460058708801f002c3b64009805e0002003c059000100164178b051a250006000801d030a24ba000c00b000200a4474801d030a1714011801f05ca065417c894a8007044c0304001929e000c00e800106e20dcc3aa81790009000e0b9800e8003000c03d8b01003a00040038749094e2072003c00701422cec39b87ff02f215b4636400780160062000c00b00f6004400583af0006005403d801d021a) (q (ReplayFast.packedGroup 3 0x4589874900b61abc0028d390e3d003600380030012002c0068029003a2c4c3a480d90c910036001802e8017002400e8077001a005c15582cb1626002c0078037000a171a007cb13006a036400e8b1300160014320400d80ee0b3400a82d500120dcc50a80848013002403b800d059a005a006c023001201dc00b82cb0182017c00780188013000c00e874b14fe0e82001c0110002019c00e8003001205040cc82db00d20222004c00100ce006c004801d001a000c177802906e6066458980a11562088c06c870b0e36009432240118002019c17780210d8a0b6c0084009800609c41408273001200460168140801b) (ReplayFast.packedGroup 0 0x4e001c001800d001600ac0148009003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20603 : (runProg 6 (evenMask 217) (s20603,get4 s20603 0) p20603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h54 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20603 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5805 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1925,(R u126 Z3202 126),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z675 u10 10),(R Z6979 u70 70),(R Z675 u10 10),(R Z675 u10 10)⟩,Z2255,Z3644,(R Z5024 u107 107)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R Z7483 u80 80),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,(R Z2477 u64 64),Z3862,(R Z5303 u117 117)⟩,⟨⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7787 u104 104),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z4615 u107 107),(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5843 u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R Z1976 u70 70) u104 104),Z3373,(R Z4892 u76 76)⟩,⟨⟨(R u32 Z777 32),(R Z7193 u80 80),(R u32 Z777 32),(R u32 Z777 32)⟩,Z2339,Z3710,Z5049⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z7693 u24 24) u28 28) u88 88),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,(R u121 Z2542 121),Z3884,Z5459⟩,⟨(R u65 Z1695 65),(R u121 Z2958 121),(R Z4737 u76 76),(R Z5720 u107 107)⟩⟩,⟨⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R Z6333 u80 80),(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,(R u121 Z2115 121),Z3451,Z4955⟩,⟨⟨Z897,Z7258,Z897,Z897⟩,(R u126 Z2377 126),Z3760,(R Z5231 u117 117)⟩,⟨⟨Z1390,(R (R (R Z7722 u24 24) u88 88) u119 119),Z1390,Z1390⟩,(R Z2635 u52 52),Z4099,Z5482⟩,⟨Z1743,(R u63 (R u57 Z3031 57) 63),(R (R Z4780 u76 76) u117 117),(R Z5748 u117 117)⟩⟩,⟨⟨⟨Z599,(R Z6705 u119 119),Z599,Z599⟩,(R u74 Z2180 74),Z3574,Z5002⟩,⟨⟨Z1054,(R (R Z7390 u52 52) u104 104),Z1054,Z1054⟩,(R u63 Z2413 63),Z3808,(R Z5279 u107 107)⟩,⟨⟨(R Z1496 u94 94),(R (R Z7752 u28 28) u52 52),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2743 u54 54) u61 61),Z4379,Z5537⟩,⟨(R u100 (R u68 Z1854 68) 100),Z3115,(R Z4824 u76 76),Z5774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z5817,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1931,(R u63 Z3231 63),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u74 Z685 74),(R (R Z6993 u28 28) u70 70),(R u74 Z685 74),(R u74 Z685 74)⟩,Z2280,Z3665,Z5030⟩,⟨⟨(R u57 Z1248 57),(R (R Z7514 u24 24) u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2501 u104 104),Z3868,Z5421⟩,⟨⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R Z7796 u52 52) u119 119),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,(R u57 Z2937 57),(R Z4635 u117 117),Z5579⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5855,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1990 7),Z3384,Z4922⟩,⟨⟨(R u65 Z843 65),(R (R Z7204 u24 24) u88 88),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2346,Z3716,Z5212⟩,⟨⟨(R Z1363 u28 28),(R (R (R Z7700 u24 24) u88 88) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2560,(R Z3991 u76 76),Z5466⟩,⟨(R u65 Z1703 65),(R u121 Z2963 121),(R Z4744 u76 76),Z5726⟩⟩,⟨⟨⟨Z518,(R (R Z6521 u24 24) u88 88),Z518,Z518⟩,(R u121 Z2128 121),Z3458,Z4959⟩,⟨⟨Z917,(R Z7263 u52 52),Z917,Z917⟩,(R u126 Z2386 126),Z3776,Z5260⟩,⟨⟨(R u90 Z1424 90),(R (R (R Z7728 u24 24) u52 52) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2660 u119 119),Z4195,Z5488⟩,⟨(R u100 Z1752 100),(R u121 Z3048 121),(R Z4803 u76 76),(R Z5756 u107 107)⟩⟩,⟨⟨⟨Z635,(R (R Z6912 u70 70) u104 104),Z635,Z635⟩,Z2198,Z3594,Z5007⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R (R Z7442 u24 24) u52 52) u80 80) u88 88),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3827,Z5285⟩,⟨⟨(R u62 Z1509 62),(R (R Z7758 u28 28) u119 119),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2816 126),Z4415,Z5543⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z3119 u122 122),(R Z4852 u76 76),Z5781⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1942,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z6999 u28 28) u52 52) u70 70),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2297,Z3675,Z5036⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z7593 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2505 u80 80) u104 104),Z3876,Z5425⟩,⟨⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z7838 u52 52),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,(R u57 Z2945 57),Z4667,Z5710⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),(R Z6056 u70 70),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u56 Z2038 56),Z3424,(R Z4928 u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z7243 u24 24) u88 88) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u62 Z2356 62),Z3735,Z5216⟩,⟨⟨Z1373,(R (R (R Z7704 u24 24) u88 88) u119 119),Z1373,Z1373⟩,(R (R Z2586 u52 52) u54 54),(R Z4043 u76 76),Z5471⟩,⟨Z1720,(R u62 (R u57 Z2971 57) 62),(R Z4749 u76 76),Z5732⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z6532 u24 24) u88 88) u119 119),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z2157,Z3512,Z4969⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7278 u104 104),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u126 Z2393 126),Z3784,(R Z5268 u107 107)⟩,⟨⟨(R Z1469 u61 61),(R (R Z7736 u28 28) u104 104),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2694,Z4235,(R Z5495 u117 117)⟩,⟨(R Z1788 u36 36),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4807 u76 76),Z5762⟩⟩,⟨⟨⟨(R (R Z649 u69 69) u79 79),(R Z6925 u70 70),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2242,Z3615,Z5014⟩,⟨⟨Z1093,(R (R Z7446 u28 28) u80 80),Z1093,Z1093⟩,Z2456,Z3831,Z5290⟩,⟨⟨(R u62 Z1520 62),(R Z7763 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u63 (R u56 Z2827 56) 63),Z4547,Z5549⟩,⟨Z1893,(R u126 (R u121 Z3156 121) 126),(R Z4857 u76 76),(R (R Z5792 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1972 u70 70) u104 104),Z3333,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u32 Z764 32),(R (R Z7026 u70 70) u119 119),(R u32 Z764 32),(R u32 Z764 32)⟩,(R Z2319 u61 61),Z3691,Z5042⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z7688 u24 24) u28 28) u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2512 57),Z3880,Z5454⟩,⟨⟨(R u1 Z1672 1),(R (R Z7847 u104 104) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2954 121),Z4703,Z5715⟩⟩,⟨⟨⟨(R u90 (R u74 Z472 74) 90),Z6268,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u57 Z2086 57),Z3434,Z4932⟩,⟨⟨Z859,(R Z7253 u28 28),Z859,Z859⟩,(R u62 Z2364 62),Z3741,Z5225⟩,⟨⟨Z1384,(R (R Z7714 u24 24) u88 88),Z1384,Z1384⟩,(R Z2611 u122 122),Z4079,(R Z5476 u107 107)⟩,⟨(R Z1736 u36 36),(R u57 Z3021 57),(R (R Z4775 u76 76) u107 107),Z5738⟩⟩,⟨⟨⟨(R (R (R Z567 u4 4) u10 10) u28 28),Z6661,(R (R (R Z567 u4 4) u10 10) u28 28),(R (R (R Z567 u4 4) u10 10) u28 28)⟩,(R Z2162 u10 10),Z3530,Z4973⟩,⟨⟨(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R Z7343 u24 24) u28 28) u88 88),(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52)⟩,(R u63 Z2404 63),Z3801,(R Z5273 u117 117)⟩,⟨⟨Z1485,(R (R Z7743 u28 28) u104 104),Z1485,Z1485⟩,(R (R Z2714 u84 84) u120 120),Z4339,(R Z5504 u117 117)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z3103,(R Z4816 u76 76),Z5768⟩⟩,⟨⟨⟨Z654,(R (R (R Z6936 u28 28) u70 70) u80 80),Z654,Z654⟩,Z2248,Z3619,Z5019⟩,⟨⟨(R (R Z1102 u24 24) u54 54),(R (R Z7456 u80 80) u104 104),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,Z2463,Z3858,Z5296⟩,⟨⟨(R u63 (R u32 Z1560 32) 63),(R (R Z7767 u28 28) u119 119),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u63 Z2836 63),Z4583,(R Z5562 u117 117)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z4862 u76 76),(R (R Z5798 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5807 u107 107) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1926,(R u126 Z3207 126),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z676,(R (R Z6981 u70 70) u119 119),Z676,Z676⟩,Z2258,Z3645,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R Z7484 u52 52) u80 80),(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,(R Z2478 u64 64),Z3863,Z5305⟩,⟨⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z7788 u104 104),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u57 Z2933 57),Z4623,Z5570⟩⟩,⟨⟨⟨(R Z271 u8 8),Z5845,(R Z271 u8 8),(R Z271 u8 8)⟩,(R u7 Z1981 7),Z3375,(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R Z780 u8 8),(R Z7195 u80 80),(R Z780 u8 8),(R Z780 u8 8)⟩,Z2342,Z3712,(R Z5052 u117 117)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R (R Z7695 u24 24) u28 28) u52 52) u88 88),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u121 Z2547 121),Z3885,Z5462⟩,⟨(R u65 Z1698 65),(R u121 Z2960 121),(R Z4740 u76 76),(R (R Z5721 u107 107) u117 117)⟩⟩,⟨⟨⟨Z493,(R (R (R Z6493 u24 24) u28 28) u88 88),Z493,Z493⟩,(R u121 Z2117 121),Z3452,Z4956⟩,⟨⟨(R u90 Z899 90),(R Z7260 u104 104),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u126 Z2380 126),Z3762,Z5233⟩,⟨⟨Z1391,(R (R (R Z7723 u24 24) u88 88) u104 104),Z1391,Z1391⟩,Z2643,Z4103,Z5483⟩,⟨Z1744,(R u57 Z3033 57),(R Z4782 u76 76),(R Z5753 u107 107)⟩⟩,⟨⟨⟨Z621,(R (R Z6907 u28 28) u70 70),Z621,Z621⟩,(R Z2183 u122 122),Z3575,Z5004⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7393 u52 52),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2423,Z3809,(R Z5280 u107 107)⟩,⟨⟨(R Z1497 u94 94),(R (R Z7753 u28 28) u119 119),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R (R Z2744 u54 54) u61 61),Z4391,(R Z5538 u117 117)⟩,⟨(R u100 Z1858 100),Z3116,(R Z4849 u76 76),(R Z5775 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5818,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1935,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R Z6995 u28 28) u70 70),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,(R u100 Z2282 100),Z3670,Z5031⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z7520 u24 24) u52 52) u88 88),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2502 u80 80) u104 104),Z3873,(R Z5422 u107 107)⟩,⟨⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z7822 u119 119),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,(R u57 Z2939 57),Z4643,(R Z5582 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5858 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u7 Z1992 7),Z3385,Z4923⟩,⟨⟨(R u65 Z845 65),(R (R (R Z7238 u24 24) u28 28) u88 88),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2348,Z3718,(R Z5213 u107 107)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7701 u24 24) u88 88),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2581 u52 52) u54 54),(R Z4023 u76 76),Z5467⟩,⟨(R u65 Z1704 65),(R (R u121 Z2964 121) u122 122),(R Z4745 u76 76),Z5727⟩⟩,⟨⟨⟨Z519,(R (R Z6524 u24 24) u88 88),Z519,Z519⟩,(R Z2131 u107 107),Z3471,(R Z4962 u117 117)⟩,⟨⟨(R u20 Z926 20),Z7266,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u126 Z2388 126),Z3778,Z5261⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z7730 u24 24) u52 52) u88 88),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2661 u119 119),Z4197,Z5489⟩,⟨Z1755,(R u121 Z3059 121),(R (R Z4804 u76 76) u107 107),(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨Z644,(R Z6920 u70 70),Z644,Z644⟩,Z2207,Z3596,(R Z5008 u117 117)⟩,⟨⟨Z1076,(R (R (R (R Z7443 u24 24) u80 80) u88 88) u119 119),Z1076,Z1076⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3828,Z5286⟩,⟨⟨(R u62 Z1510 62),(R (R Z7760 u28 28) u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2818 126),Z4523,Z5544⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z3120 u122 122),(R Z4853 u76 76),(R Z5784 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5824 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1948 u54 54),(R u126 Z3302 126),(R Z4881 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z7003 u70 70),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2310,Z3677,Z5037⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z7633 u24 24) u28 28) u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2506 u80 80) u104 104),Z3877,Z5426⟩,⟨⟨Z1659,(R Z7841 u119 119),Z1659,Z1659⟩,(R u57 Z2946 57),Z4675,Z5711⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R (R Z6057 u24 24) u70 70) u88 88),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z2044 56),Z3425,Z4929⟩,⟨⟨(R u65 Z853 65),(R (R Z7244 u24 24) u88 88),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u62 Z2358 62),Z3737,(R Z5218 u117 117)⟩,⟨⟨Z1374,(R (R Z7708 u24 24) u88 88),Z1374,Z1374⟩,(R Z2607 u122 122),Z4055,(R Z5473 u107 107)⟩,⟨Z1729,Z3018,(R Z4770 u76 76),Z5733⟩⟩,⟨⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z6557 u28 28),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,(R Z2159 u10 10),Z3515,(R Z4970 u107 107)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7283 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u126 Z2394 126),Z3786,Z5269⟩,⟨⟨(R Z1470 u61 61),(R Z7737 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u100 Z2695 100),(R Z4239 u117 117),Z5497⟩,⟨(R Z1790 u36 36),(R (R Z3094 u28 28) u64 64),(R Z4808 u76 76),Z5763⟩⟩,⟨⟨⟨(R Z650 u69 69),(R Z6926 u70 70),(R Z650 u69 69),(R Z650 u69 69)⟩,Z2243,Z3616,Z5015⟩,⟨⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,Z2458,Z3832,Z5292⟩,⟨⟨Z1553,(R (R Z7764 u28 28) u52 52),Z1553,Z1553⟩,(R u63 (R u56 Z2830 56) 63),Z4571,(R Z5551 u107 107)⟩,⟨Z1902,(R u126 (R u121 Z3157 121) 126),(R (R Z4859 u76 76) u107 107),(R Z5794 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5833 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1973 u70 70) u104 104),Z3335,(R Z4887 u76 76)⟩,⟨⟨(R u32 Z770 32),(R (R (R Z7029 u52 52) u70 70) u104 104),(R u32 Z770 32),(R u32 Z770 32)⟩,(R Z2320 u61 61),Z3696,(R Z5043 u117 117)⟩,⟨⟨(R u121 Z1280 121),(R (R (R Z7689 u24 24) u28 28) u88 88),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2518 57),Z3881,(R Z5455 u107 107)⟩,⟨⟨(R u65 Z1689 65),(R Z7850 u119 119),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2955 121),(R Z4715 u117 117),(R Z5717 u107 107)⟩⟩,⟨⟨⟨(R u74 Z473 74),Z6272,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u57 Z2089 57),Z3437,(R Z4933 u117 117)⟩,⟨⟨Z864,(R (R Z7255 u28 28) u52 52),Z864,Z864⟩,(R u62 Z2365 62),Z3752,(R Z5226 u107 107)⟩,⟨⟨Z1387,(R (R Z7715 u24 24) u88 88),Z1387,Z1387⟩,(R Z2612 u122 122),(R Z4087 u107 107),(R (R Z5477 u107 107) u117 117)⟩,⟨(R u100 Z1739 100),(R u57 Z3022 57),(R Z4776 u76 76),Z5741⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u10 10) u28 28),(R (R Z6684 u52 52) u104 104),(R (R (R Z570 u4 4) u10 10) u28 28),(R (R (R Z570 u4 4) u10 10) u28 28)⟩,(R u74 Z2166 74),Z3531,Z4974⟩,⟨⟨(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),(R (R Z7344 u24 24) u88 88),(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52)⟩,(R u63 Z2407 63),Z3803,Z5275⟩,⟨⟨Z1487,(R Z7745 u28 28),Z1487,Z1487⟩,Z2735,Z4343,Z5532⟩,⟨(R u100 Z1846 100),Z3104,(R (R Z4817 u76 76) u107 107),Z5769⟩⟩,⟨⟨⟨Z667,(R (R Z6972 u28 28) u70 70),Z667,Z667⟩,Z2249,Z3620,(R Z5021 u107 107)⟩,⟨⟨Z1109,(R Z7457 u80 80),Z1109,Z1109⟩,Z2469,Z3859,Z5298⟩,⟨⟨(R u63 (R u32 Z1562 32) 63),(R (R (R Z7768 u28 28) u52 52) u119 119),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4595 u107 107),Z5564⟩,⟨(R (R Z1922 u69 69) u117 117),(R u126 Z3195 126),(R Z4863 u76 76),(R Z5800 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z5809 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1928,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R Z677 u10 10),(R (R (R (R Z6982 u24 24) u28 28) u70 70) u88 88),(R Z677 u10 10),(R Z677 u10 10)⟩,Z2261,Z3647,(R Z5027 u107 107)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7486 u52 52) u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2479 u64 64),Z3864,(R Z5308 u117 117)⟩,⟨⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z7791,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u57 Z2935 57),Z4627,(R Z5573 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5848 u117 117),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R u7 Z1984 7),Z3380,(R Z4896 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z7199 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2344,Z3713,Z5208⟩,⟨⟨Z1341,(R (R (R (R Z7696 u24 24) u28 28) u88 88) u119 119),Z1341,Z1341⟩,(R u121 Z2548 121),Z3886,(R Z5464 u107 107)⟩,⟨(R u65 Z1700 65),(R u121 Z2961 121),(R (R Z4742 u76 76) u107 107),(R Z5723 u107 107)⟩⟩,⟨⟨⟨Z503,(R (R (R Z6496 u24 24) u28 28) u88 88),Z503,Z503⟩,(R u121 Z2119 121),Z3455,(R Z4957 u107 107)⟩,⟨⟨(R u90 Z908 90),Z7261,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u126 Z2382 126),Z3763,Z5258⟩,⟨⟨Z1392,(R (R (R (R Z7725 u24 24) u52 52) u88 88) u104 104),Z1392,Z1392⟩,Z2649,(R Z4107 u117 117),(R Z5484 u117 117)⟩,⟨(R u100 Z1749 100),(R u57 Z3034 57),(R Z4799 u76 76),(R Z5754 u107 107)⟩⟩,⟨⟨⟨Z631,(R Z6908 u70 70),Z631,Z631⟩,Z2194,Z3589,Z5005⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R (R Z7434 u24 24) u28 28) u80 80) u88 88),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3823,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R Z1498 u94 94),(R (R Z7754 u28 28) u104 104),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2745 u61 61),Z4403,Z5540⟩,⟨(R u100 (R u68 Z1859 68) 100),Z3117,(R (R Z4850 u76 76) u107 107),Z5777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5819 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1937,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4876 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z6996 u28 28) u70 70) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z2285 100),Z3671,(R Z5032 u117 117)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7565 u119 119),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R Z2503 u80 80),Z3874,Z5423⟩,⟨⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R Z7825 u52 52) u104 104),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,(R u57 Z2940 57),Z4655,(R Z5708 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5864 u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u7 Z1996 7),Z3386,Z4926⟩,⟨⟨(R u65 Z847 65),(R (R Z7239 u24 24) u88 88),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u62 Z2351 62),Z3722,Z5214⟩,⟨⟨Z1369,(R (R Z7702 u24 24) u88 88),Z1369,Z1369⟩,(R (R Z2582 u52 52) u54 54),(R Z4031 u76 76),Z5468⟩,⟨Z1706,(R u62 (R u57 Z2966 57) 62),(R Z4746 u76 76),(R Z5728 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z6525 u24 24) u52 52) u88 88),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,Z2136,Z3509,Z4964⟩,⟨⟨Z958,(R Z7267 u104 104),Z958,Z958⟩,(R u126 Z2390 126),Z3782,(R Z5264 u117 117)⟩,⟨⟨Z1447,(R (R (R Z7731 u24 24) u88 88) u119 119),Z1447,Z1447⟩,Z2663,Z4199,(R Z5490 u117 117)⟩,⟨(R Z1763 u66 66),Z3071,(R Z4805 u76 76),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z6922 u28 28) u70 70),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z2210,Z3613,Z5010⟩,⟨⟨Z1081,(R (R Z7444 u28 28) u80 80),Z1081,Z1081⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3829,Z5287⟩,⟨⟨(R u62 (R u32 Z1515 32) 62),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R Z2821 u117 117) u120 120),Z4535,Z5546⟩,⟨Z1871,(R Z3121 u122 122),(R Z4854 u76 76),(R Z5789 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1949 u54 54),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4883 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z7020 u52 52) u70 70),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2316 u61 61),Z3689,(R Z5038 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z7641 u24 24) u52 52) u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2507,Z3878,(R Z5427 u117 117)⟩,⟨⟨(R u1 Z1663 1),(R (R Z7844 u52 52) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2947 57),(R Z4679 u117 117),Z5712⟩⟩,⟨⟨⟨(R u65 Z428 65),Z6244,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z2052 u8 8) u36 36),Z3427,Z4930⟩,⟨⟨(R u65 Z854 65),(R (R Z7245 u24 24) u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u62 Z2360 62),Z3738,Z5220⟩,⟨⟨Z1378,(R (R Z7712 u24 24) u88 88),Z1378,Z1378⟩,(R Z2608 u122 122),Z4063,(R Z5474 u107 107)⟩,⟨Z1732,(R u63 (R u57 Z3019 57) 63),(R Z4773 u76 76),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z6596 u52 52),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,(R Z2160 u10 10),Z3527,Z4971⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7304 u80 80),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2401,Z3787,Z5270⟩,⟨⟨(R Z1471 u61 61),(R Z7741 u28 28),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u100 Z2700 100),Z4247,(R Z5499 u117 117)⟩,⟨Z1791,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4809 u76 76) u117 117),(R Z5764 u117 117)⟩⟩,⟨⟨⟨(R (R Z651 u69 69) u79 79),(R Z6929 u70 70),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2245,Z3617,Z5016⟩,⟨⟨(R (R Z1100 u24 24) u54 54),(R (R Z7450 u28 28) u80 80),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,Z2459,Z3835,Z5293⟩,⟨⟨(R u32 Z1554 32),(R (R Z7765 u28 28) u119 119),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4573 u117 117),(R Z5554 u107 107)⟩,⟨(R (R Z1919 u69 69) u103 103),(R u62 Z3190 62),(R Z4860 u76 76),(R Z5796 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z5839 u117 117),Z267,Z267⟩,(R (R Z1974 u70 70) u104 104),Z3337,(R Z4889 u76 76)⟩,⟨⟨Z771,(R (R Z7035 u70 70) u119 119),Z771,Z771⟩,(R Z2321 u61 61),Z3707,Z5045⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z7690 u24 24) u28 28) u88 88),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,(R u121 Z2535 121),Z3882,Z5456⟩,⟨⟨(R u65 Z1692 65),(R (R Z7852 u52 52) u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R Z4734 u76 76),(R Z5718 u107 107)⟩⟩,⟨⟨⟨(R u90 (R u74 Z476 74) 90),(R Z6292 u119 119),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u57 Z2093 57),Z3439,Z4935⟩,⟨⟨(R u20 Z877 20),(R (R Z7256 u28 28) u119 119),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u62 Z2367 62),Z3758,Z5228⟩,⟨⟨Z1388,(R (R (R Z7716 u24 24) u52 52) u88 88),Z1388,Z1388⟩,Z2613,Z4091,(R Z5479 u107 107)⟩,⟨(R u100 Z1740 100),(R u63 (R u57 Z3029 57) 63),(R Z4777 u76 76),(R Z5743 u117 117)⟩⟩,⟨⟨⟨(R (R Z571 u4 4) u28 28),(R Z6696 u52 52),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,(R u74 Z2169 74),Z3534,(R Z4975 u117 117)⟩,⟨⟨Z1023,(R Z7381 u52 52),Z1023,Z1023⟩,(R u63 Z2409 63),Z3805,(R Z5277 u107 107)⟩,⟨⟨Z1490,(R (R Z7746 u28 28) u52 52),Z1490,Z1490⟩,(R (R Z2740 u54 54) u61 61),Z4351,Z5534⟩,⟨(R u100 (R u68 Z1848 68) 100),Z3106,(R Z4821 u76 76),(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R Z673 u10 10),(R Z6973 u70 70),(R Z673 u10 10),(R Z673 u10 10)⟩,Z2252,Z3633,(R Z5022 u107 107)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z7458 u80 80),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,Z2472,Z3860,(R Z5299 u117 117)⟩,⟨⟨(R u63 (R u32 Z1563 32) 63),Z7778,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z4603 u107 107),Z5566⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R u126 Z3197 126),(R (R Z4864 u76 76) u117 117),(R Z5802 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5812 u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1929,(R u63 Z3229 63),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R Z678 u10 10),(R (R (R (R Z6990 u24 24) u52 52) u70 70) u88 88),(R Z678 u10 10),(R Z678 u10 10)⟩,(R u100 Z2279 100),Z3651,Z5029⟩,⟨⟨Z1235,(R (R Z7513 u24 24) u88 88),Z1235,Z1235⟩,(R Z2480 u64 64),Z3866,Z5420⟩,⟨⟨(R u32 Z1609 32),(R Z7792 u52 52),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u57 Z2936 57),Z4631,Z5575⟩⟩,⟨⟨⟨Z387,(R Z5853 u117 117),Z387,Z387⟩,(R u7 Z1987 7),Z3382,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z7200 u52 52) u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2345,Z3715,Z5211⟩,⟨⟨Z1358,(R (R Z7699 u24 24) u88 88),Z1358,Z1358⟩,(R Z2556 u117 117),(R Z3983 u76 76),Z5465⟩,⟨(R u65 Z1701 65),(R u121 Z2962 121),(R Z4743 u76 76),Z5725⟩⟩,⟨⟨⟨Z514,(R (R Z6500 u24 24) u88 88),Z514,Z514⟩,(R u121 Z2126 121),Z3456,Z4958⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z7262,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R u126 Z2384 126),Z3775,(R Z5259 u107 107)⟩,⟨⟨Z1393,(R (R Z7727 u24 24) u88 88),Z1393,Z1393⟩,Z2655,Z4115,Z5486⟩,⟨(R u100 Z1750 100),(R u121 Z3046 121),(R Z4802 u76 76),(R Z5755 u107 107)⟩⟩,⟨⟨⟨Z632,(R Z6909 u70 70),Z632,Z632⟩,Z2196,Z3591,Z5006⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z7439 u24 24) u80 80) u88 88) u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3826,(R Z5283 u107 107)⟩,⟨⟨(R u62 (R u32 Z1504 32) 62),(R (R Z7757 u28 28) u52 52),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u126 Z2815 126),(R Z4407 u117 117),(R Z5542 u107 107)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z3118 u122 122),(R Z4851 u76 76),(R Z5779 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1939,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4877 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z6998 u28 28) u70 70),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2295,Z3672,Z5034⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z7578 u24 24) u28 28) u88 88),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2504 u80 80) u104 104),Z3875,Z5424⟩,⟨⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z7828 u52 52),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,(R u57 Z2941 57),(R Z4659 u117 117),Z5709⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),(R Z6037 u70 70),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u7 Z1997 7),Z3390,Z4927⟩,⟨⟨(R u65 Z849 65),(R (R Z7241 u24 24) u88 88),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z2354 62),Z3733,Z5215⟩,⟨⟨Z1372,(R (R (R Z7703 u24 24) u52 52) u88 88),Z1372,Z1372⟩,(R Z2585 u54 54),(R (R Z4035 u76 76) u117 117),(R Z5469 u117 117)⟩,⟨Z1712,(R u62 (R u57 Z2970 57) 62),(R (R Z4747 u76 76) u117 117),Z5730⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R Z6529 u24 24) u88 88) u119 119),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,Z2147,Z3510,Z4968⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z7274,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u126 Z2391 126),Z3783,Z5266⟩,⟨⟨Z1450,(R (R (R (R Z7732 u24 24) u52 52) u88 88) u119 119),Z1450,Z1450⟩,(R Z2665 u119 119),Z4227,Z5494⟩,⟨(R Z1787 u36 36),(R (R Z3092 u52 52) u64 64),(R Z4806 u76 76),Z5761⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u79 79),(R Z6923 u70 70),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z2212,Z3614,Z5013⟩,⟨⟨Z1082,(R (R Z7445 u28 28) u80 80),Z1082,Z1082⟩,Z2454,Z3830,(R Z5288 u117 117)⟩,⟨⟨(R u62 (R u32 Z1516 32) 62),(R (R (R Z7762 u28 28) u104 104) u119 119),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u56 Z2826 56),(R Z4539 u117 117),(R Z5547 u117 117)⟩,⟨Z1879,(R Z3123 u122 122),(R (R Z4855 u76 76) u117 117),(R Z5790 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5828 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1971 u104 104),Z3319,(R Z4884 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z7024 u70 70),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2318 u61 61),Z3690,Z5040⟩,⟨⟨(R u121 Z1277 121),(R (R Z7650 u28 28) u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2509 57),Z3879,Z5429⟩,⟨⟨(R u1 Z1666 1),(R (R Z7845 u104 104) u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u57 Z2948 57) u61 61),(R Z4695 u117 117),(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6248,(R u65 Z430 65),(R u65 Z430 65)⟩,Z2083,Z3430,Z4931⟩,⟨⟨(R u65 Z856 65),(R (R (R Z7246 u24 24) u52 52) u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 Z2362 62),Z3739,Z5224⟩,⟨⟨Z1381,(R (R (R Z7713 u24 24) u88 88) u104 104),Z1381,Z1381⟩,(R Z2610 u122 122),Z4067,(R Z5475 u107 107)⟩,⟨(R Z1734 u36 36),(R u57 Z3020 57),(R Z4774 u76 76),Z5736⟩⟩,⟨⟨⟨Z553,(R Z6648 u52 52),Z553,Z553⟩,(R Z2161 u10 10),Z3528,Z4972⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z7305 u52 52) u80 80),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,Z2402,Z3789,Z5271⟩,⟨⟨(R Z1472 u61 61),(R Z7742 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u100 Z2706 100),Z4315,Z5501⟩,⟨(R u100 Z1794 100),Z3102,(R Z4811 u76 76),Z5766⟩⟩,⟨⟨⟨Z652,(R (R Z6931 u70 70) u119 119),Z652,Z652⟩,Z2246,Z3618,(R Z5017 u117 117)⟩,⟨⟨(R Z1101 u54 54),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2461,Z3854,(R Z5294 u117 117)⟩,⟨⟨(R u63 (R u32 Z1557 32) 63),(R (R Z7766 u28 28) u52 52),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4575 u117 117),Z5559⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R u62 Z3193 62),(R Z4861 u76 76),(R Z5797 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u8 8),Z5841,(R Z269 u8 8),(R Z269 u8 8)⟩,(R Z1975 u70 70),Z3341,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u32 Z774 32),(R (R Z7192 u28 28) u80 80),(R u32 Z774 32),(R u32 Z774 32)⟩,Z2325,Z3708,(R Z5047 u117 117)⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R (R (R (R Z7692 u24 24) u28 28) u88 88) u104 104),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R u121 Z2541 121),Z3883,Z5457⟩,⟨(R u65 Z1694 65),(R u121 Z2957 121),(R Z4736 u76 76),(R Z5719 u107 107)⟩⟩,⟨⟨⟨(R u90 (R u74 Z485 74) 90),(R (R (R Z6305 u24 24) u80 80) u88 88),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u57 Z2095 57),Z3443,Z4952⟩,⟨⟨(R u90 Z895 90),Z7257,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u62 Z2368 62),Z3759,Z5230⟩,⟨⟨Z1389,(R (R (R Z7721 u24 24) u52 52) u88 88),Z1389,Z1389⟩,Z2632,Z4095,Z5481⟩,⟨(R u100 Z1741 100),(R u63 (R u57 Z3030 57) 63),(R Z4779 u76 76),Z5745⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u10 10) u28 28),(R Z6701 u52 52),(R (R (R Z572 u4 4) u10 10) u28 28),(R (R (R Z572 u4 4) u10 10) u28 28)⟩,(R u74 Z2171 74),Z3572,Z4977⟩,⟨⟨Z1032,(R Z7387 u119 119),Z1032,Z1032⟩,(R u63 Z2411 63),Z3806,(R Z5278 u107 107)⟩,⟨⟨(R Z1495 u94 94),(R Z7751 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2741 u54 54) u61 61),(R Z4355 u117 117),Z5535⟩,⟨(R u100 (R u68 Z1853 68) 100),Z3114,(R (R Z4822 u76 76) u117 117),Z5772⟩⟩,⟨⟨⟨(R Z674 u10 10),(R Z6976 u70 70),(R Z674 u10 10),(R Z674 u10 10)⟩,Z2254,Z3635,(R Z5023 u107 107)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R Z7459 u52 52) u80 80),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,(R Z2475 u64 64),Z3861,Z5301⟩,⟨⟨(R u63 Z1566 63),Z7779,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z4607 u107 107) u117 117),Z5567⟩,⟨Z1924,(R u126 Z3201 126),(R Z4866 u76 76),(R (R Z5803 u107 107) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20603 ok20603)
