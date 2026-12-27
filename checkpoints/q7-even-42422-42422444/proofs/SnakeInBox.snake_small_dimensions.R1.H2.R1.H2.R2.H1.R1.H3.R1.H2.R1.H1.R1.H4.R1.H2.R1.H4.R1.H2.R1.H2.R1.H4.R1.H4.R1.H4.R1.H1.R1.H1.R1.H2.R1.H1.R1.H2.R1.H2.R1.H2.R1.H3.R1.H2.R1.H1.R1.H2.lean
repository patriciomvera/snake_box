import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359079) (lf 1044943976341749798) (lf 155653)) (node (lf 6778298403) (lf 6863008545114027376684) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 1130491477466808342) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418382426148) (lf 936825693675880460) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 80999653353768227677749252) (lf 819749699241558060) (lf 8191327250706466537534) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8265042165009354391606) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1130500274902138922) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 127553415331860) (lf 893005) (lf 893005))) (node (node (lf 12013723795) (lf 918844280247222279) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 7822338331533634011208) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 1044923084546768918) (lf 2056429) (lf 2056429))) (node (node (lf 51129505521677) (lf 136347495776267) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 9150621011627589025888) (lf 1597507) (lf 1597507)) (node (lf 1126021967331868826) (lf 828753600028393480) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359035) (lf 936849887898239002) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1071961176327831594) (lf 1204363)) (node (lf 6912663591) (lf 8486340038001930223660) (lf 6912663591) (lf 6912663591)) (node (lf 114912455598217) (lf 1130491477735243802) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062975421309026468) (lf 8191029985643268849676) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 1044953874362466378) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1130517867491098672) (lf 6376005711) (lf 6376005711)) (node (lf 24696946768) (lf 855771894291628052) (lf 24696946768) (lf 24696946768))) (node (node (lf 100065692762246) (lf 1026932871938015239) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 9150593976835685220424) (lf 16711622839) (lf 16711622839)) (node (lf 5973270551) (lf 909801896485748744) (lf 5973270551) (lf 5973270551)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1130488177992351752) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338139) (lf 7674638242969750470664) (lf 6510338139) (lf 6510338139)) (node (lf 3227973) (lf 936849888300892192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 130857454403632) (lf 13221568645)) (node (lf 162730942431240) (lf 8043735273822407524396) (lf 162730942431240) (lf 162730942431240)) (node (lf 58829174317131) (lf 1130496975696117792) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805726941351) (lf 8191093036038052151308) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 1008906381418037302) (lf 1695903) (lf 1695903)) (node (lf 401455) (lf 8043681238323460374586) (lf 401455) (lf 401455)) (node (lf 44535523156041) (lf 1130512370872401982) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 108863999754260) (lf 2056371) (lf 2056371))) (node (node (lf 1261056276323008520) (lf 1117009264881107028) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1126004372998013082) (lf 1008918473831350348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287332425) (lf 7453160220494521352200) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7305793441184017317910) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 7822320292945868685340) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 76973665845260) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690051153) (lf 7674728314962298044424) (lf 53332690051153) (lf 53332690051153)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900799099506311300) (lf 819740903148535836) (lf 127556637884486) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 9150611975841031946284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 1130507971080994852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093896) (lf 7969903243938975268876) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456909) (lf 954865384644313146) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 954865382698156090) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 1130525565817438282) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456473) (lf 127557308121108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073901723) (lf 123154631311456) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 9150611997831264501844) (lf 12819292319) (lf 12819292319)) (node (lf 136354476007624) (lf 6493974564656153624584) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227943) (lf 130857454190614) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1130525561656688652) (lf 113812943986883) (lf 113812943986883)) (node (lf 1153045214564909216) (lf 1044953869933281288) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473755) (lf 828759099599880230) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 1071975469710770214) (lf 548883)) (node (lf 125905692565667) (lf 8043600165833586163756) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039078920) (lf 792716005641420822) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130307766132963) (lf 130851279110156) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 86321394720901) (lf 900814492534374444) (lf 1044943978355015748) (lf 86321394720901)) (node (lf 130303739125901) (lf 7822338321638029361206) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1130512369530224682) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 792718200033984532) (lf 7315497005) (lf 7315497005))) (node (node (lf 945853788618670227) (lf 981894679258415176) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642841255) (lf 918844282260521032) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 1044912088490803208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3129406) (lf 7674584207470803320854) (lf 3129406) (lf 3129406))) (node (node (lf 85837127663780156267462668) (lf 7379472334386467536924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 1117018059967381604) (lf 13356277955) (lf 13356277955)) (node (lf 6510321755) (lf 1044926382142177288) (lf 6510321755) (lf 6510321755)) (node (lf 3522875) (lf 7969849208440028119066) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3252619) (lf 936849889374634032) (lf 1597587)) (node (lf 127005875364007) (lf 8043681230626878980140) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668971721) (lf 1130496975293464602) (lf 128107668971721) (lf 128107668971721)) (node (lf 196819494387782) (lf 6493947545257412608012) (lf 196819494387782) (lf 196819494387782))) (node (node (lf 1187979) (lf 900819990092513334) (lf 130857454665808) (lf 1187979)) (node (lf 4228243495) (lf 981884781439172662) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 138004682637360) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 127554086502420) (lf 958563) (lf 958563))) (node (node (lf 1543675913) (lf 112159515033676) (lf 1543675913) (lf 1543675913)) (node (lf 34638710399003) (lf 8043735291414593568844) (lf 34638710399003) (lf 34638710399003)) (node (lf 1540282755513466902) (lf 127552475791368) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 819740901202378780) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 1130496974085505032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087631) (lf 855785093397463048) (lf 6376087631) (lf 6376087631)) (node (lf 3260743) (lf 1071964474191675424) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3539325) (lf 999903583229689918) (lf 1105927)) (node (lf 32438747488291) (lf 954857686116761644) (lf 32438747488291) (lf 32438747488291)) (node (lf 58829979607107) (lf 138001058627616) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394278) (lf 7969759128750899150860) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 1035927976698888203) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 9150485882748046737466) (lf 11879702701) (lf 11879702701)) (node (lf 6510223437) (lf 138004280098878) (lf 6510223437) (lf 6510223437)) (node (lf 1126035161941164210) (lf 972881979022753812) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 50031738724379) (lf 1026940568519524359) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 9150611993433217990732) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1044917586049024008) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 1044942875756363798) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 900805694495195164) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 1130491476795719692) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 1071964472581062664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375445) (lf 1044931881579446308) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960827576452) (lf 918820094950866972) (lf 972891881070067792) (lf 109960827576452)) (node (lf 26941055131661) (lf 7379535399074901999670) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1130496976098770982) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 1044953870201716748) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14026940553) (lf 1008908580441292858) (lf 14026940553) (lf 14026940553)) (node (lf 1507506) (lf 8486484160886587736122) (lf 1507506) (lf 1507506)) (node (lf 1008921229187940496) (lf 138004280246352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315186392) (lf 15973810196) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043618172539944263818) (lf 1035953267681312868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248542905) (lf 8412724223781565628506) (lf 17248542905) (lf 17248542905)) (node (lf 52233044189211) (lf 7674566185375712411656) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195179) (lf 7010483408616565243930) (lf 3195179) (lf 3195179))) (node (node (lf 3422904355) (lf 8412697168098940895260) (lf 3422904355) (lf 3422904355)) (node (lf 8486430125394151096454) (lf 137999446966292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 675616911396077580) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 855785095410728998) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 7969786166841337839658) (lf 1138821)) (node (lf 125905692565637) (lf 819749697295401004) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 855766400424722454) (lf 119311039013063) (lf 119311039013063)) (node (lf 125909316706469) (lf 6272568601973985820684) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 981879286095626284) (lf 1044953873959813188) (lf 95118293049477)) (node (lf 130303739076749) (lf 8486421108292781178934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697860) (lf 1130525563669954602) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307430383788) (lf 909811792090447892) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3691175955) (lf 1026930672914726923) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 8412670170690432434248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 738665108095533064) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105593) (lf 828753600967917590) (lf 2105593) (lf 2105593))) (node (node (lf 10738704538) (lf 8264916049926136627228) (lf 10738704538) (lf 10738704538)) (node (lf 13624729795) (lf 138001997799494) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 7453250292487068925960) (lf 6510321749) (lf 6510321749)) (node (lf 3211583) (lf 1044925284241145888) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7305766433879904206896) (lf 1409359877)) (node (lf 1035927981531652230) (lf 9150485875051465343020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769540) (lf 1130512368456482842) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407277777095) (lf 8191048000041778364428) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1008906379203444790) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 114361558278224) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 936839987327189012) (lf 679987) (lf 679987))) (node (node (lf 5972877321) (lf 981901276328181844) (lf 5972877321) (lf 5972877321)) (node (lf 32439015923739) (lf 954875278302806092) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 6051207670890045292552) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 936849887629803542) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 7822257242551085383708) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 1130507969201946632) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195679) (lf 936849886690279432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 1044953871543894048) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 3441023) (lf 909834889216999492) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8486484153190006341676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1130514567882424352) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 1044931879968833548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 8412634134196832010298) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1130522266879852612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 936857579513495572) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 119856096428122) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 8412697198885266473044) (lf 4228341807) (lf 4228341807)) (node (lf 123709622493385) (lf 6272586614173472079880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 8265060165114212745244) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 792710508083281932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490641) (lf 8191246156226359771144) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490133) (lf 7969903257133114802212) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 1008892087498440732) (lf 127557845844056) (lf 352267)) (node (lf 33538393350181) (lf 8264979114614571089974) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 1130511269750145062) (lf 59928820162629) (lf 59928820162629)) (node (lf 1630362445917274154) (lf 792716001010696212) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 7674638256168252833928) (lf 1026922978950807610) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 8486511182484352008250) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 130856380178520) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 7010456384819777716246) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 1117018060974129252) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248493745) (lf 8486529214475047567450) (lf 17248493745) (lf 17248493745)) (node (lf 12765570287955625000986) (lf 6272631650169745866760) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391789) (lf 6272631660065350516762) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 16845832212) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 747674506507747340) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 936849888971980842) (lf 1138823)) (node (lf 3691307043) (lf 7822257251347178405932) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125705) (lf 1130517865746268182) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497435301) (lf 7231799293808627335180) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6346382602072256233604) (lf 94565113888779) (lf 1044957172628963398) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 8265096208204882935862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027648652) (lf 1130507971886301232) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040706222) (lf 127553683800084) (lf 16040706222) (lf 16040706222))) (node (node (lf 450583) (lf 1117002667811340360) (lf 450583) (lf 450583)) (node (lf 9076653869361651826838) (lf 8412697192288196706376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295908548) (lf 101164196724744) (lf 14295908548) (lf 14295908548)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 74774642589704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820701) (lf 1071950178929688584) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 1071950180540301344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1044943977012838448) (lf 4630618117)) (node (lf 3288653833) (lf 8412634126500250615852) (lf 3288653833) (lf 3288653833)) (node (lf 8560262142083443769480) (lf 1130525562596212762) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407143526599) (lf 1044923083875680268) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 981884780365135883) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9150620988537844842550) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 16846225592) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 936845484885409812) (lf 2023635) (lf 2023635))) (node (node (lf 5972959241) (lf 1026937272601968724) (lf 5972959241) (lf 5972959241)) (node (lf 105015911276699) (lf 981896876067078220) (lf 105015911276699) (lf 105015911276699)) (node (lf 794713) (lf 828744803935240200) (lf 794713) (lf 794713)) (node (lf 3211535) (lf 130854232965142) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 8486340029205837201436) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 1130522262853320712) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926708908190) (lf 130854232850440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 7969741127546529169444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 100064618266635) (lf 127556503666756) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1130494776941264932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 127555697999884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 900822189384204346) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 8043735281518988918842) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 1130525565549002822) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 999910174259494932) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1026943869403299936) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 8486511196778003169364) (lf 12819325111) (lf 12819325111)) (node (lf 1117015867454554312) (lf 7674539163777948139528) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522845) (lf 8191327228716233981974) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 9150503880653881835548) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1130512367516958732) (lf 1630279) (lf 1630279)) (node (lf 141302345441441) (lf 7969930263337716285448) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490135) (lf 1044957170347261988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1400971) (lf 85771235967004) (lf 15973810360) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 9150422830154240180278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1130525563401519142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 909809593067159572) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 1116994970222804999) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 9150611983537613340730) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 630578715964833800) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 7305631311597431685142) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750240546992) (lf 1117012562409242714) (lf 140750240546992) (lf 140750240546992)) (node (lf 122610245066907) (lf 7969732104954111623176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 6494019610548032061466) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 1026906484061798428) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 138002668584980) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 855760899175251980) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 130854233096230) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 1044949473899970598) (lf 286725)) (node (lf 6778363941) (lf 7379517379178834346028) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1130493676490096662) (lf 48933166948361) (lf 48933166948361)) (node (lf 13134604253569890156580) (lf 972854491231715340) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 130857454518334) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 8412616117599299239990) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 138001058709546) (lf 130305886871749) (lf 130305886871749)) (node (lf 892973) (lf 720660604922314772) (lf 892973) (lf 892973))) (node (node (lf 14161207443) (lf 918844284206678088) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8043699260418551283784) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995625029) (lf 6272523563778688778248) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 6272631657866327261206) (lf 2105581) (lf 2105581))) (node (node (lf 33537050976269) (lf 136348770959466) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 1117015860944126048) (lf 4765294659) (lf 4765294659)) (node (lf 1126021967331803290) (lf 7305658325498614562824) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391803) (lf 972878684917268506) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7969930282029413957674) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 837764095804915756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1130493676758532122) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062977070777794724) (lf 6051225687487578062860) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 385035) (lf 837769595309211702) (lf 1044953874765119568) (lf 385035)) (node (lf 4228259887) (lf 8265123229802647207990) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130522265537675312) (lf 5302214727) (lf 5302214727)) (node (lf 24696946736) (lf 891800691847462932) (lf 24696946736) (lf 24696946736))) (node (node (lf 100066162565254) (lf 1026932874287022156) (lf 100066162565254) (lf 100066162565254)) (node (lf 2039993) (lf 1026930673317609544) (lf 2039993) (lf 2039993)) (node (lf 6376022087) (lf 936823494652624904) (lf 6376022087) (lf 6376022087)) (node (lf 3482023) (lf 7969786155846221561878) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 8043600157037493141532) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1130491476527284232) (lf 55531042054213) (lf 55531042054213)) (node (lf 794719) (lf 7969786148149640167432) (lf 794719) (lf 794719)) (node (lf 3162439) (lf 972878685319921696) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 909831590682116158) (lf 11074117765)) (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 58829040083011) (lf 792721503199559712) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 1026920779659116598) (lf 1695919) (lf 1695919)) (node (lf 3288702993) (lf 8265042167208377647162) (lf 3288702993) (lf 3288702993)) (node (lf 6510223439) (lf 1130514569895690302) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 114361557975060) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1117009263874179083) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 9150593979034708475980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769429) (lf 7674521149379438624776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 7453367393773962166294) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627843104918) (lf 8043681221830785957916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 137998104690700) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332689952801) (lf 7969876220142187741192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 7010555471708161441828) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 819740903416971292) (lf 130855172767814) (lf 900799099506311300)) (node (lf 1417261) (lf 1035922479409578028) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1130514568150859812) (lf 1679437) (lf 1679437)) (node (lf 136355080077512) (lf 1044946173620207628) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14026940557) (lf 954865384912748602) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 9150539925943575281722) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 138004682850378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 127557845057556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1035944469642133588) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454554312) (lf 828750301493461000) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 138004682342412) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153045214564843680) (lf 1071975467697504264) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490139) (lf 7305703377987562766374) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 1044957170481479718) (lf 548899)) (node (lf 15369281699) (lf 8264961094718503436332) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 1130500273559961622) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474425541) (lf 5682272791614206427148) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95118293082253) (lf 918828891043889196) (lf 7969903274725300846660) (lf 95118293082253)) (node (lf 97318390243469) (lf 8043699250522946633782) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1130514568553513002) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 101165404733460) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704491029) (lf 1008916276754251848) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 9150503904843137646664) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 675614712372822024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25636356158) (lf 7969732112650693017622) (lf 25636356158) (lf 25636356158))) (node (node (lf 85837127663781805736230924) (lf 7527046286976412385308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624713411) (lf 1117019159479009382) (lf 13624713411) (lf 13624713411)) (node (lf 6241869909) (lf 1071947979906400264) (lf 6241869909) (lf 6241869909)) (node (lf 3178813) (lf 8191210137324945391642) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597603) (lf 3375481) (lf 972878686393663536) (lf 1597603)) (node (lf 819750800901554310) (lf 8265042159511796252716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013001) (lf 1130500273828397082) (lf 119311039013001) (lf 119311039013001)) (node (lf 196819494387750) (lf 828747003226963980) (lf 196819494387750) (lf 196819494387750))) (node (node (lf 1187975) (lf 900819985864507403) (lf 1044957173836922968) (lf 1187975)) (node (lf 11879702699) (lf 9150566945342316298294) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 138001461477438) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 891802890870751252) (lf 958547) (lf 958547))) (node (node (lf 5972877333) (lf 1117004866834595916) (lf 5972877333) (lf 5972877333)) (node (lf 33539064422427) (lf 8265096220299510841420) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 130851010674696) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 882806692101259286) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 1130500272620437512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376087583) (lf 882806691161735176) (lf 6376087583) (lf 6376087583)) (node (lf 3293511) (lf 7969885240535582031904) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 3359103) (lf 127556101013566) (lf 73735)) (node (lf 58827831894059) (lf 9150539918246993887276) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 855771897982861344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 828759097855049740) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 7822338323837052616762) (lf 11879686289) (lf 11879686289)) (node (lf 6510223433) (lf 138004682752062) (lf 6510223433) (lf 6510223433)) (node (lf 991349) (lf 127556100014100) (lf 991349) (lf 991349))) (node (node (lf 50031738740763) (lf 1026940568519524363) (lf 50031738740763) (lf 50031738740763)) (node (lf 1423171021246398492) (lf 9150621000632472748108) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 8120901717) (lf 1071939183813246984) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 1071964473520586774) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 9150485866255372320796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 1130493675819008012) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944727638820388896) (lf 7453376393276635529224) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391829) (lf 909828290805055524) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 918820095219302428) (lf 999913478834339920) (lf 1138699)) (node (lf 24741897609229) (lf 7527109351664846848054) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 693636807732150292) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 1026922976333217799) (lf 11879587985) (lf 11879587985)) (node (lf 1458340) (lf 981886980462428218) (lf 1458340) (lf 1458340)) (node (lf 1728595) (lf 138004682899536) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 5903651740395191353366) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 1035953265466703883) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819243169) (lf 8486511200076538052698) (lf 12819243169) (lf 12819243169)) (node (lf 52232909905995) (lf 7969714090555602108424) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 7969714100451206758426) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 8486484144393913319452) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 137999849668628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7181475939) (lf 693631310173995020) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 882806693175001126) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1044931881982099498) (lf 1204357)) (node (lf 15369281669) (lf 9150404810258172526636) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035271) (lf 1130507970141470742) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307766132933) (lf 6493929530858903093260) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479093893) (lf 1008900883591462956) (lf 7969930297422576746566) (lf 112710479093893)) (node (lf 792728653582860428) (lf 918834386655871030) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 138004279935018) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040902862) (lf 936833390257324052) (lf 16040902862) (lf 16040902862))) (node (node (lf 188435) (lf 1035937874518523976) (lf 188435) (lf 188435)) (node (lf 9076653869361651925158) (lf 954873079279550536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551708356) (lf 747672307484491784) (lf 118761551708356) (lf 118761551708356)) (node (lf 2105569) (lf 7674593214670058078230) (lf 2105569) (lf 2105569))) (node (node (lf 87971467575436) (lf 8412490002516081475612) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 138002668888144) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 7969759126551875895304) (lf 6510321741) (lf 6510321741)) (node (lf 3244351) (lf 6494001599448057430048) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 1044939578966261808) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7822338316140471222316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 1130514567479771162) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407277777063) (lf 6272613637970259607564) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 954863185621057590) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 138002669437008) (lf 14966972619) (lf 14966972619)) (node (lf 1666395640378834994) (lf 972868784883023892) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 2214764553) (lf 1008922874092453972) (lf 2214764553) (lf 2214764553)) (node (lf 11584834534455804051498) (lf 9150539935839179931724) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 729173) (lf 6124994647185017716744) (lf 729173) (lf 729173)) (node (lf 3293453) (lf 972878684648833046) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 8043618171436002656284) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1130512367248523272) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269373646) (lf 972878683709308936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195211) (lf 6272640672762163413028) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 3473791) (lf 936856486981271620) (lf 1122439)) (node (lf 102816082665643) (lf 981879283881033772) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1130517866417356832) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 882806691430170636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473609) (lf 1116992771199516683) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 8486421110491804434490) (lf 1499315) (lf 1499315)) (node (lf 114912858317001) (lf 138004682801220) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 972886377069330452) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 1117012562409111563) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309039) (lf 981901274113589332) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930389) (lf 828747002958528520) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326235) (lf 7969930271034297679894) (lf 3326235) (lf 3326235))) (node (node (lf 10805813393) (lf 8412634117704157593628) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 1130500272888872972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025113761) (lf 1044943974328483848) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539285) (lf 1044949473765752868) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 130856380727384) (lf 614411)) (node (lf 26941055082509) (lf 8412553067204515938358) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130512369261789222) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 101165136265236) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 1396149973036711974) (lf 1008908578226700346) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 745555) (lf 138004682965080) (lf 745555) (lf 745555)) (node (lf 2056379) (lf 6493974572352735019030) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 1117018059967332363) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248493729) (lf 1026940568922259546) (lf 17248493729) (lf 17248493729)) (node (lf 12765570287955624935450) (lf 6493992579054663139336) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3440941) (lf 6493992588950267789338) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 138001460477972) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 765688905285664780) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 972878685722574886) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 972878685991010346) (lf 1204359)) (node (lf 6912532515) (lf 8043618180232095678508) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147913) (lf 972859990736568342) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062977070778040516) (lf 7453160222693544607756) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7526974222789667537028) (lf 94567328989228) (lf 130857454583878) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 8412670160794827784246) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1130511270421233712) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 765699900402040852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100615985488019) (lf 954875280248963148) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 981894677043822664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14497259716) (lf 855758700151996424) (lf 14497259716) (lf 14497259716)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 6863008536317934354460) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 137997836255240) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 828759097586614280) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1044931881311010848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8191327243009885143088) (lf 4630814725)) (node (lf 3288637449) (lf 8486421102795223040044) (lf 3288637449) (lf 3288637449)) (node (lf 8560262142083443753096) (lf 138004279803930) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407143526567) (lf 828752500785184780) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1116992771199942710) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 15973417077) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 972874282441244692) (lf 2023603) (lf 2023603))) (node (node (lf 1261056276323024916) (lf 1035944471588290644) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015911211163) (lf 9150566957436944203852) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 7010438362724686807048) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 837755299711893532) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1130525561388253192) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269275294) (lf 7969849198544423469064) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375437) (lf 1044926384021225508) (lf 3375437) (lf 3375437)))) (node (node (node (lf 139273) (lf 102263909990407) (lf 130855038550084) (lf 139273)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1130496975964553252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 7453340366678639755276) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436219409) (lf 918836583665713159) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8265096210403906191418) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 138004682817606) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307144792) (lf 127556905418772) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 102814874558611) (lf 1035951068658057312) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1008922871877861460) (lf 12819325103) (lf 12819325103)) (node (lf 123159866671304) (lf 8191047997842755108872) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178785) (lf 1044953870872805398) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 8043735265026314502172) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302198343) (lf 1130514566540247052) (lf 5302198343) (lf 5302198343)) (node (lf 141302345375905) (lf 8191291192222633558024) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359067) (lf 130857454305316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1663115) (lf 1116978478555529244) (lf 7969885257028256448574) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 7527172402059630149686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 138004279902246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 936831191234035732) (lf 7315742797) (lf 7315742797))) (node (node (lf 3422773267) (lf 1116994971229945914) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 1035930175990972474) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 5534653800828964536328) (lf 14698569923) (lf 14698569923)) (node (lf 761917) (lf 7674566193072293806102) (lf 761917) (lf 761917))) (node (node (lf 33537319477269) (lf 1117019159478976523) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750240546976) (lf 1026943867457142880) (lf 140750240546976) (lf 140750240546976)) (node (lf 122610245001371) (lf 1044925282630533128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 828755800259641370) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 9150611967044938924060) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 138003608223764) (lf 44535120453641) (lf 44535120453641)) (node (lf 1035953273856082082) (lf 882782497342128140) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 1044939578295173158) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 8191327237512327004198) (lf 548869)) (node (lf 6778298373) (lf 7527091331768779194412) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852041) (lf 1130494776001740822) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678076771388835266596) (lf 999876089398591500) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017446539126980612) (lf 837764092583575559) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 900819988146356278) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130507971483648042) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 747682203089190932) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 954873081225707592) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8265060189303468556360) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 6493884492663606050824) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181917420) (lf 6493992586751244533782) (lf 17181917420) (lf 17181917420))) (node (node (lf 85837127663781805736280084) (lf 6715389547731715719196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 1035953265735155812) (lf 5033730115) (lf 5033730115)) (node (lf 1126020317460381850) (lf 7674593206973476683784) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440955) (lf 999900282681540634) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1071975469979205674) (lf 1597579)) (node (lf 127005338427555) (lf 9150422824656682041388) (lf 127005338427555) (lf 127005338427555)) (node (lf 119310502109321) (lf 1130494776270176282) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455))) (node (node (lf 385031) (lf 837769595577647158) (lf 1071975472529342544) (lf 385031)) (node (lf 3154468903) (lf 8412697182392592056374) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1130525564072607792) (lf 6375989323) (lf 6375989323)) (node (lf 202317387923504) (lf 972865486348091412) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 819742003734659206) (lf 1026932874555457612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 9150611991234194735176) (lf 1531963) (lf 1531963)) (node (lf 5570617367) (lf 972852292208459784) (lf 5570617367) (lf 5570617367)) (node (lf 3514795) (lf 1044931880639922198) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 8264961085922410414108) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1130493675550572552) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338127) (lf 8191147077034557440008) (lf 6510338127) (lf 6510338127)) (node (lf 3211591) (lf 127555698163744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 936853188446388286) (lf 13221601413)) (node (lf 32438747504683) (lf 8412670155297269645356) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 1130500274231050272) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 1044926382410612748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401453) (lf 8412616119798322495546) (lf 401453) (lf 401453)) (node (lf 53331750395977) (lf 1130517868430622782) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 118759604551700) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 1117009265149542484) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 8486529206778466173004) (lf 4094124077) (lf 4094124077)) (node (lf 6510288981) (lf 7969669054559328321544) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 7674728322658879438870) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 8265042150715703230492) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1130488178260787212) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 8191237149027105013768) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960357789828) (lf 837755301926486044) (lf 936859785516154954) (lf 109960357789828)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1130525563267301412) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173323) (lf 7969930265536739541004) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 10805715081) (lf 981886982408585274) (lf 10805715081) (lf 10805715081)) (node (lf 12416606373) (lf 8265123232001670463546) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322190992) (lf 1130522267685158992) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956054201) (lf 130856379940884) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6862900449933387776138) (lf 1117015860944044043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819308721) (lf 9150621005030519259220) (lf 12819308721) (lf 12819308721)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 6272613645666841002010) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 9150539909450900865052) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 137998775795732) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214162190496) (lf 1044957168468213768) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3539291) (lf 7969786164642314584102) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 130857454321702) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 101165137043478) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474425509) (lf 5903633720499123699724) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112710479126669) (lf 918828891312324652) (lf 7969930296323065118788) (lf 112710479126669)) (node (lf 130304007577765) (lf 8265060179407863906358) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1130517867088445482) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 855768595756695572) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981046450943836164) (lf 1026930672914726919) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 8043735289215570313288) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 693629111150739464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25636356158) (lf 8191093041535610290198) (lf 25636356158) (lf 25636356158))) (node (node (lf 88521223397517) (lf 7822194192156302082076) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 137997837049864) (lf 14161584323) (lf 14161584323)) (node (lf 6241869901) (lf 6494019600652427411464) (lf 6241869901) (lf 6241869901)) (node (lf 3277117) (lf 6125057710773940551712) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 127555698294832) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8412616112101741101100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 138001058578458) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407277777123) (lf 7010456379322219577356) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302673) (lf 900819990360948790) (lf 130857454731352) (lf 1302673)) (node (lf 11879702695) (lf 8412724203990356328502) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 138001998348358) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 101166210138132) (lf 811091) (lf 811091))) (node (node (lf 2214780937) (lf 1117004865827602443) (lf 2214780937) (lf 2214780937)) (node (lf 34638576115755) (lf 8412670172889455689804) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 5682272789415183171592) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 891813891356016662) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 7379535384781250838556) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 101164197519368) (lf 112713432342723) (lf 112713432342723)) (node (lf 778319) (lf 891813890416492552) (lf 778319) (lf 778319)) (node (lf 3342663) (lf 7969930276531855818784) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3383707) (lf 130854635896894) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1130507970812559392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 7010555458514021908492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 100064618692662) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 8043699252721969889338) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436416017) (lf 1130512371275055172) (lf 5436416017) (lf 5436416017)) (node (lf 958565) (lf 891820483057057812) (lf 958565) (lf 958565))) (node (node (lf 50031738707987) (lf 1026940571136852058) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 1117004865827848268) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 5903651732698609958920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 10805829789) (lf 7822338307344378200092) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 1130494775330652172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025179345) (lf 7674737322161552801800) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424597) (lf 127555698196516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 981870489734168604) (lf 127557308973136) (lf 106507)) (node (lf 33538124898317) (lf 7822257256844736544822) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688525) (lf 138001058676774) (lf 51132458688525) (lf 51132458688525)) (node (lf 1630362445917470794) (lf 720658405899026452) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 14027071633) (lf 1026922978682372154) (lf 14027071633) (lf 14027071633)) (node (lf 1507492) (lf 9150566947541339553850) (lf 1507492) (lf 1507492)) (node (lf 696403) (lf 1130525566756962392) (lf 696403) (lf 696403)) (node (lf 1153058410315055288) (lf 6272586621870053474326) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618172539877081226) (lf 125351439925259) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248542881) (lf 1008926170412744794) (lf 17248542881) (lf 17248542881)) (node (lf 52232909840411) (lf 8191075019440519381000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8191075029336124031002) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 981870487788011548) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 138000118136852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7181492323) (lf 720652908340871180) (lf 7181492323) (lf 7181492323)) (node (lf 3440993) (lf 891813892429758502) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 855785095679164458) (lf 1335429)) (node (lf 1026915284114751620) (lf 7379535393577343860780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 1130512368188047382) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307766132901) (lf 828744804203675660) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835717) (lf 1008900883859898412) (lf 1044949476047454278) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 9150503894947532996662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697804) (lf 130853293170730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040902830) (lf 972862187813158932) (lf 16040902830) (lf 16040902830))) (node (node (lf 3691241495) (lf 1035937872303685643) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 9150539933640156676168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14497259730) (lf 765686706262409224) (lf 14497259730) (lf 14497259730)) (node (lf 3187075) (lf 7969741119849947774998) (lf 3187075) (lf 3187075))) (node (node (lf 10537353356) (lf 8486276978811053899804) (lf 10537353356) (lf 10537353356)) (node (lf 15235342531) (lf 16846274677) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 8191120055436793167880) (lf 6510321693) (lf 6510321693)) (node (lf 3277119) (lf 828753601639006240) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 7674737344151785357360) (lf 1409392645)) (node (lf 3288653861) (lf 8043699245025388494892) (lf 3288653861) (lf 3288653861)) (node (lf 8560226109437932765320) (lf 1130517866014703642) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 135805324288199) (lf 7010483400919983849484) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 954863182198259723) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1026920777712959542) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 138003206307928) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 127554489204756) (lf 2056439) (lf 2056439))) (node (node (lf 5972959253) (lf 1026937269984591879) (lf 5972959253) (lf 5972959253)) (node (lf 11584834534455804051482) (lf 8265123241897275113548) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510288969) (lf 6272568599774962565128) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 999900282413105174) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 8264979100320919928860) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 1130514566271811592) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708908190) (lf 999900281473581064) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 828753601907441700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 3506559) (lf 972885284000301124) (lf 1237127)) (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1130525562998865952) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 909828289194442764) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 918836585679126586) (lf 1532083) (lf 1532083)) (node (lf 123709085573325) (lf 1130514570432561222) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 999907975236206612) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309023) (lf 9150566961834990714964) (lf 4228309023) (lf 4228309023)) (node (lf 136903762026697) (lf 7010456377123196321800) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440925) (lf 8191291199919214952470) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 8486421093999130017820) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 101164465954828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441489) (lf 8191264170624869285896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359063) (lf 1044953871812329508) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 1026906486276390940) (lf 127558248497246) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 8486340043499488362550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1130514568285077542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 855766396733407252) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 102263641948218) (lf 1543675923) (lf 1543675923)) (node (lf 1396149973036711958) (lf 9150593969139103825978) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14698586323) (lf 138004683014238) (lf 14698586323) (lf 14698586323)) (node (lf 958557) (lf 828750302432985110) (lf 958557) (lf 958557))) (node (node (lf 33537319477275) (lf 1117018061242564708) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248428193) (lf 9150612001129799385178) (lf 17248428193) (lf 17248428193)) (node (lf 12765561280206010400794) (lf 828752500516749320) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457325) (lf 6272640667264605274138) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 1008892085552283676) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 138001997414420) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 792710503452540940) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 127555698245674) (lf 1335431)) (node (lf 3691372583) (lf 8264979109117012951084) (lf 3691372583) (lf 3691372583)) (node (lf 119311039013061) (lf 1130525562327777302) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062977070778040484) (lf 7674521151578461880332) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7527046280383705464964) (lf 1116987274648551468) (lf 7969930299621600002122) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8486457137089800208438) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1130512369932877872) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 792721498568917012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 819742003734659206) (lf 981896878281670732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 9150566955237920948296) (lf 1515703) (lf 1515703)) (node (lf 6376071239) (lf 882780298318872584) (lf 6376071239) (lf 6376071239)) (node (lf 3318163) (lf 1071950179869212694) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 7379517370382741323804) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 675614718748180488) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 882806692772347936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 1044953872617635888) (lf 9463472261)) (node (lf 162730942447652) (lf 918828889097732140) (lf 162730942447652) (lf 162730942447652)) (node (lf 1663051) (lf 138004682457114) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 7010501415318493364236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 7527172404258653405242) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 16846274744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 127555160375316) (lf 2056419) (lf 2056419))) (node (node (lf 1261056275651919880) (lf 1035944469373550603) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1126004372998078634) (lf 8412724216084984234060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 729161) (lf 7231799291609604079624) (lf 729161) (lf 729161)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 9150422815860589019164) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 138004279656456) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177917086) (lf 1044939576281907208) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440973) (lf 6494019616045590200356) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598025) (lf 126452897726475) (lf 936857586492899398) (lf 598025)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 1130500274499485732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093924) (lf 7969849200743446724620) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731940489) (lf 918836587625283642) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 8412670162993851039802) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 1130517869235929162) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924212) (lf 130855440302100) (lf 25233924212) (lf 25233924212))) (node (node (lf 120407060603027) (lf 1035951066443415563) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 9150593983432754987092) (lf 12819325087) (lf 12819325087)) (node (lf 136354476007636) (lf 6051252706886319079432) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211553) (lf 1071975468637028374) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 6912811079) (lf 1130517865075179532) (lf 6912811079) (lf 6912811079)) (node (lf 1153045214564909264) (lf 1044949471886704648) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391835) (lf 6494019617145101828134) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 1116978477548142603) (lf 8191246185913173721150) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 7822320307239519846454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 130853024735270) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 972859988789870612) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570256915) (lf 1116994970222805003) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 9150620990736868098106) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (node (lf 1711431637323710524) (lf 7969714098252183502870) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 51129505521685) (lf 1117019160754192486) (lf 51129505521685) (lf 51129505521685)) (node (lf 140750240481440) (lf 9150612004428334268512) (lf 140750240481440) (lf 140750240481440)) (node (lf 120410684874907) (lf 6272640657369000624136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 7010528444612839030810) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 16846274580) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 891789696731086860) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 7674737338654227218470) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 1044953871946547238) (lf 286739)) (node (lf 11611185315) (lf 7822239236948668891180) (lf 11611185315) (lf 11611185315)) (node (lf 12101460473106039095364) (lf 1130496975025029142) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13134604257418382180388) (lf 127552744226828) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 81000834017453136398098442) (lf 837764098019508268) (lf 7969885260326791331908) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 9150485880549023481910) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1130511270018580522) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 765696601867108372) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 981894678989979720) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 8412634141893413404744) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 7969624018563054534664) (lf 48933972254741) (lf 48933972254741)) (node (lf 3129438) (lf 828752501456273430) (lf 3129438) (lf 3129438))) (node (node (lf 85837127663781805736280076) (lf 6862963500321660567580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956382669815962) (lf 7969741112153366380552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 127555698114586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3473779) (lf 909828291610361904) (lf 1335443)) (node (lf 127005875298467) (lf 7822320301741961707564) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 765696606900404250) (lf 128106595131529) (lf 128106595131529)) (node (lf 56631493189671) (lf 6272586616372495335436) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 900819985864507399) (lf 1044957173300052048) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8486484158687564480566) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 138004279984176) (lf 6375989319) (lf 6375989319)) (node (lf 202317387923504) (lf 999887084514967572) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 2214780949) (lf 1035940071326973963) (lf 2214780949) (lf 2214780949)) (node (lf 34638710399019) (lf 1117002666804592712) (lf 34638710399019) (lf 34638710399019)) (node (lf 6375923735) (lf 999873890375335944) (lf 6375923735) (lf 6375923735)) (node (lf 3547567) (lf 1071953478404145174) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 8412535038512355262492) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 1130494775062216712) (lf 55531042021381) (lf 55531042021381)) (node (lf 778331) (lf 1044931879700398088) (lf 778331) (lf 778331)) (node (lf 3227975) (lf 130854233047072) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 972881985465417790) (lf 13221798021)) (node (lf 58827831877675) (lf 8486457131592242069548) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 101165808132128) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 7453250294686092181516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 401425) (lf 900822187169611834) (lf 401425) (lf 401425)) (node (lf 5436448841) (lf 1130525565012131902) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 15570763796) (lf 1728691) (lf 1728691))) (node (node (lf 50029725442067) (lf 1008926172627337306) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 1026932872340865100) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865737) (lf 8191029983444245594120) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 7969876227838769135638) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 8412616103305648078876) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 720652914045222924) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1044942874816839688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342673) (lf 7969786163542802956324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576454) (lf 900805696441352220) (lf 127556906319946) (lf 109960827576454)) (node (lf 33538393350187) (lf 1116987273641803820) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132727140427) (lf 138004682539044) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173291) (lf 8191327223218675843084) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 12349489316) (lf 8412697184591615311930) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229322158224) (lf 1130525566220091472) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136904835801273) (lf 127558247759892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308705) (lf 1117009263874359380) (lf 12819308705) (lf 12819308705)) (node (lf 52233044189259) (lf 7305631303900850290696) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522857) (lf 828750302701420570) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 8265123215508996046876) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 137999044263956) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859683) (lf 130857454075912) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 828759099868315690) (lf 1106053)) (node (lf 15369347237) (lf 8486322023603420708908) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 138001058545686) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497681061) (lf 6051207673089068548108) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112711552868493) (lf 954857688331354156) (lf 1044949475913236548) (lf 112711552868493)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1130522265135022122) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 891797393312530452) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8265096218100487585864) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400518164) (lf 720650709317615624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018081) (lf 1044925283570057238) (lf 17249018081) (lf 17249018081))) (node (node (lf 87971467575436) (lf 8043555121041219354652) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235326147) (lf 137998776573974) (lf 15235326147) (lf 15235326147)) (node (lf 6241869853) (lf 7305676339897124077576) (lf 6241869853) (lf 6241869853)) (node (lf 3309885) (lf 6493992592248802672672) (lf 3309885) (lf 3309885)))) (node (node (node (lf 872488965) (lf 3424633) (lf 130854233178160) (lf 872488965)) (node (lf 1035927981061849222) (lf 900814490588217388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 1130507970409906202) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805726957799) (lf 7969687071156861091852) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 918834388602028086) (lf 130857454780510) (lf 1433745)) (node (lf 12819243183) (lf 8486511180285328752694) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 138002266783818) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 891803990382395412) (lf 811059) (lf 811059))) (node (node (lf 5972959255) (lf 1117004867103031372) (lf 5972959255) (lf 5972959255)) (node (lf 34638576050203) (lf 8486457149184428113996) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 5903633718300100444168) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 909828289865531414) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 7527109337371195686940) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 138001058430984) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195727) (lf 909828288926007304) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 1044949473497317408) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 3408255) (lf 891820490707484740) (lf 319495)) (node (lf 90068884532267570048622602) (lf 8412697176895033917484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1130512368859136032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 7969786150348663422988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957261) (lf 100064887128118) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8265060181606887161914) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1130514570298343492) (lf 6510223377) (lf 6510223377)) (node (lf 958549) (lf 909835981346619412) (lf 958549) (lf 958549))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 8265123246295321624660) (lf 4228341815) (lf 4228341815)) (node (lf 8120967257) (lf 6125012661583527231496) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 8043699236229295472668) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 1130496974353940492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025179297) (lf 7969885227341442498568) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473749) (lf 130854233079844) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 981870490002604060) (lf 999917876880851032) (lf 221195)) (node (lf 59926403964941) (lf 8043618185729653817398) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132727140421) (lf 1130507971215212582) (lf 51132727140421) (lf 51132727140421)) (node (lf 1630362445917470762) (lf 747680004065902612) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 14027202705) (lf 1026922976333217803) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 8412724206189379584058) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 138004280311896) (lf 6107603027) (lf 6107603027)) (node (lf 1153058409375531192) (lf 828747003898052630) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 125353654567012) (lf 1286173) (lf 1286173)) (node (lf 12416589985) (lf 9150593986731289870426) (lf 12416589985) (lf 12416589985)) (node (lf 12765570287955625001034) (lf 1044923083607244808) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3375405) (lf 1044923084815204378) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 138000520839188) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181459491) (lf 738667307118788620) (lf 7181459491) (lf 7181459491)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 909828291207708714) (lf 1597573)) (node (lf 1368103) (lf 7527109346167288709164) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 1130514567211335702) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474179749) (lf 7010438364923710062604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552966797) (lf 1035922479140667403) (lf 1044953874094030918) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 8043735279319965663286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 138004682588202) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407076245678) (lf 999883785980035092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253975) (lf 109960223342664) (lf 253975) (lf 253975)) (node (lf 9076626847213796245654) (lf 8265123239698251857992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551708356) (lf 792708304429285384) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195139) (lf 1044926383081701398) (lf 3195139) (lf 3195139))) (node (node (lf 10738704524) (lf 774704904928591900) (lf 10738704524) (lf 10738704524)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 6241820749) (lf 1044928581165465608) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 1044926383752790048) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 7969885249331675054128) (lf 2483134469)) (node (lf 2617548809) (lf 8265060173910305767468) (lf 2617548809) (lf 2617548809)) (node (lf 8560262138234951729288) (lf 999883787524096026) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608413863) (lf 7969714092754625363980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150611981338590085174) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 138003608961118) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 891809487940616212) (lf 2023651) (lf 2023651))) (node (node (lf 5972860937) (lf 1026937272333533268) (lf 5972860937) (lf 5972860937)) (node (lf 11584825526706189451290) (lf 8412697194487219961932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120967257) (lf 6493929528659879837704) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 127555698081814) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 8412553052910864777244) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1130517864806744072) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269373598) (lf 127555697967112) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260747) (lf 7305658340891777351716) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 3539327) (lf 999906881764573252) (lf 1368199)) (node (lf 102816082649251) (lf 8412724198492798189612) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 138004682506272) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835915977) (lf 936849886958714892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 900822189115768890) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 9150503897146556252218) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 1130517868967493702) (lf 123709085573321) (lf 123709085573321)) (node (lf 136356019617974) (lf 127556636950548) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 102815008792731) (lf 1026943867054456839) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8412724220483030745172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930377) (lf 7305604282303086018568) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490077) (lf 1044949472826228758) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 918820093004709916) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167501956) (lf 1130507969470382092) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123709622460577) (lf 1044946173351772168) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424599) (lf 1071975469576552484) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1269899) (lf 1035913683047514123) (lf 130856783380574) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 837769593363054646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 1130517866820010022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893035) (lf 891795194289242132) (lf 893035) (lf 893035))) (node (node (lf 1812111379) (lf 102263910383674) (lf 1812111379) (lf 1812111379)) (node (lf 1396146124410372118) (lf 1026922976736215098) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14295916739) (lf 16846274792) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 7231844335302459260950) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 126450951569419) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 9150621008329054142554) (lf 104465954111648) (lf 104465954111648)) (node (lf 12765570287405265141786) (lf 7674584199774221926408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522861) (lf 828753601236353050) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 138002265882644) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 101164465160204) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 127555698212902) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 130854233129002) (lf 1597575)) (node (lf 6912598055) (lf 8412553061706957799468) (lf 6912598055) (lf 6912598055)) (node (lf 128107132035269) (lf 138004682424342) (lf 128107132035269) (lf 128107132035269)) (node (lf 1044961022799544484) (lf 7969669056758351577100) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7527046286980976582794) (lf 1116987273641295883) (lf 8191327257303536304202) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 954863183674900534) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1130514568956166192) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 101165807435796) (lf 7315529777) (lf 7315529777))) (node (node (lf 86871553228934) (lf 1008918475777507404) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711622839) (lf 1008916274808094792) (lf 16711622839) (lf 16711622839)) (node (lf 6376071191) (lf 891787497707831304) (lf 6376071191) (lf 6376071191)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 7527091322972686172188) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1130485978969063432) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338139) (lf 7453277314084833198088) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 909828290536620064) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 1071975470381858864) (lf 11074084997)) (node (lf 162730271342600) (lf 9150503889449974857772) (lf 162730271342600) (lf 162730271342600)) (node (lf 50033081294923) (lf 1130493677161185312) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941383) (lf 7969732107153134878732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 1008906378532012043) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1130511271360757822) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 104465953177620) (lf 2056403) (lf 2056403))) (node (node (lf 1261056276323024904) (lf 116557561544788) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1126004372998078618) (lf 8486511192379956658252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 991321) (lf 7305586267904576503816) (lf 991321) (lf 991321)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 7527172387765978988572) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 138004682309640) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 7969759141945038684196) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79174032212100) (lf 774704907143184412) (lf 972886383511928902) (lf 79174032212100)) (node (lf 837764100167843978) (lf 1026915280154820652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 138001058660388) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108541542600) (lf 7969876222341210996748) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715085) (lf 918836587893719098) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 8486457139288823463994) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 1130522267282505802) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307144792) (lf 972891874627551252) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120409073885339) (lf 123154362876000) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 1026937270387376212) (lf 12819292335) (lf 12819292335)) (node (lf 136354006204616) (lf 6125039683181291503624) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244321) (lf 1044957169407737878) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1130522263121756172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 8191327221019652587528) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 7969930293024530235454) (lf 42334217805837)) (node (lf 97318390292645) (lf 8043681236124437119030) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 138004682555430) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 999881586956746772) (lf 893029) (lf 893029))) (node (node (lf 10403111059) (lf 1116994971498381370) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1116994970223198266) (lf 105015777091735) (lf 105015777091735)) (node (lf 981901281160872082) (lf 6051162634893771505672) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105595) (lf 8191075027137100775446) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477261) (lf 136348502524010) (lf 33537319477261) (lf 33537319477261)) (node (lf 140749837828256) (lf 1035951066711900256) (lf 140749837828256) (lf 140749837828256)) (node (lf 1126021967331868874) (lf 6494001586253917896712) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522871) (lf 828759098794573850) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1130488178931875862) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426180) (lf 909804095509004300) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539301) (lf 7969885243834116915238) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ec5e1521d857a48662578698a40f457c8f582bd243231b411a823918be2ebc01f9206a43743bc5d05219857a47ac34a86331971485e25d8698a42b12bc0625213853e0a8463452119922149c6445203a4060d8a8f8c4a7094a47c2907c5a71839483637981bd05fe0d8a905c23b18b1474606e91d0a4130af434c4bc9979248245e18171178948260bc817317cd2f265f48c2102ee2f22903c05300be02c434c519380aa06f48c9520589361a628f5d15f057a47ac901c0c10d3147ae8af82bd0de647aa8bdc05305fe45ec02f51eb863a0d8a62dd1eb17fe066c6004bcb98b62f2c5e7511d807e4472900c1c10b7947fe3788c8b223632228fec8290ec147ee06980cd172d47e611a82391749316e139826918b547de0de82ff23eb015409151f381ba017a8f8cc75223631ca8f7c0db014d1e064268780a3db03041b151eb833a068c6104bcb84ca2f2a8f4c6f30d821ad40d98367062e0d8a8f3c83b0e59436e35986fd21b6208a8f2c70b10971bf486d884aa3c742fc3fa51e199ae475c67351df81c647760218098a3b720ec3b451d983ae0dfa8ebc4b7238d47560cd8173014e020c8e9c73710721caa8e8c075007a02628e7c05500c21eb601e81948ec712a43b1471f8f5a029c38f87408e371c6c8e6c73b014d472e41487a6a393013c0288c728ec701d43788762a38f1bc42de51c5804e09828e1d1bb1889470664f911b1939462e03b918aa37f446c66c50f9807e43e28dec6c105d146de0d181a7183946ce03780711851468e15c805705fa08aa8cfc8150e9d45fe37f80df06fd457e38086f322fe46cc03a915f23460ae48cf829503e609828d1d15f18ce46cc8d18c7f046e2efc01e90fca2bf46cc8bf828b1952010c8d1915f18fe08e48db515f80ae0ae40f5915f045546ee0c691a6a37308e465451b7a1fa2efa8dac83b0e9546ce8bf919f0e021bcc14b829b00f20ad48d851a3a2fe1c0437980a9015e0b2c8d18297053646c60f68260a34745fc1658ca922f61bfc06f80dd06fe468c5df51af896616f23d1c8390f451c5624f8051034e029c39b87150f8646b62cf84d0a3571d2c8d4c83b0e7145fe8bf8cbca313029c8c4875aa34f1bcc37891a580ee05a28d1c2fd234308e463f51878372458a8bfc31d230e467464b917b22fe0d9c1b28c57195209941348c6717c6010c5fe805f02662efa8c3c6f3230e32f418e917f06c602bc15c82af18fe32a411c8235177e319c01f805ea30f1bc40e081bd037206cc67a8c1f230e338c88d852719b5467e1b28cbca33b1bcc8c7c079231d1d8e240845c8e3b1c743b1519b8b4e33d28ccc03d00bd465e42791959082202a8c9c2ff0239464607082cca3171bcc378918aa31f0ad412e518d884a01928c5c0ff02d9462641c8736a30f30f462b91850de215b40c8898ea30b05c45fe51838de2129c252918199b6446c671517f8de602e405d8362a2fb45cc633517b8de645e60569177815e0d8a8bac057057245ce0f5822a80cb014c032481d80ae0ae40f5822c8e471c8c40e51718e021af401f80410c4145be38490c1a1821b6a8b6c041084145ae35f9166a2d3039402f5167877e144a8b2c4bf0921458e37986f122c301dc0b6515f85fa32f28aec54d0996449a3bfc3b90a251c9e393877e83ef07d40fb86c8a2b7142c3e886df0e4b1c9441a51598b2a071c2e45157829206128aac82b0e531ca4425870aa2a70b4c17451518da61c4419086eca29f172436784ed0fda1f34285514d83da010c10a4779909a1de28a5c0c30b7545262e391478f9621043f5514582320bd23aac7550f9b20c43e647478e4a1d1a8a1c05d0a7a35123c3c7e30fe21e1a3edc84d0fb545060eb85e48e431c843be82f4a27f1f2489ec84d0fa944ee379833f06820b8412d5139811a07540c951378a7244d608c8528a2671af43825131856a0962897c2b304b544b634583c5092144ae38386a12253212c4268816a24f1b6c2e384e9905e20c43f644e189c202c427451258d9e14bc2768508a247004c01483ce83df07bc0f68342a2430cfc1a1807903da0ad412d511f80a6039c02f511d80a610bc032511b80f612c41c88460a2331c3c33143438de60d0a88bc0b10182076a88ac3f91ba50f9e02c83e6a227014c0728060a2230b54173510f816e02f4016510d8d9a181c885c6fd0ff220c4421510983de07c4364510780b212c41f3510580a603b42158060a20712ec06251018e221bba87fc0e521fb014c02f50fb81ca014c2128060a1f3014c2168062a1ef198c32f86d10dda1bfc36450f580a643ce2138062a1e30ac434d45db8bb61c122e8c5d10e0943be5da856d177543b60da90eb83b6439e38987048b6f01ec1c590e68b6716dc06085b2a1d306d42e984ad0b71108602980e908420182873c47d09521162872c4ab082a0f9a871c213041600b2870c54f0dbd437e2b790dd8dfa1f6c86dc84d1079436615b825ca1af07cc12c50d58cf6111433850d38d961b7430090d1905a1fde42087f6a19f09d43bac6fd0eea207c42250cd8d7e432e3478704a19316342228574a18f16242b850c589ae137c06250c38dba1c24860c82b217f213442550bd820e059a85dc6c30d72193432382bb045542e627b84f9005908ce0f982b3046542de2c4859f216b13cc2b750b3844208f236dc6cb0db542c626384cb1685) (ReplayFast.packedGroup 6 0x12c94a80a70e7220ec3b4832f253a093413192a4a53b49dc94b832f0faa1e4c92791b3252606640259295014e1cf440a8795017e02e40ee924f252a4a7411552a5a2fa4a8e05680bf05994a8602580a70e7a20543ca873b10521e9c1fb838307be4a7e3128231253b0bbc1ab529b802a08b294cc527182d4a5e3ea8c3ca52b0a9c64b5293a4ee129c67a81b5037e4a4662b812d183d4a3e2308c8aa2fb45f406080bf0d3232a2944c34921b51126153832f0012002c0aa844904a145f606080bf0d32457c6658793249e457c93f92890faa1e4c92791b30332012c62b9259036a33d48c180a70e7a20543ca8357047645f2946c3b50c414a2e88d8ce0a513030405f869922be1bfc943c1c506f94a1666d84a319c54a0e39b80a6a5031d8c661527fa4de0a8c6424793818202fc34c8792994f329c3188c9ca4d30cbc5724c2d8de212942538cc3223633023c9c793037a30b461fcc7f0552332a616cc2d0f2606c40de8c3f017e02cc3798c7f18ae332c67a9269192e09840f6823718cd49a63ea8c3d00de06640259183014e1ce441d874b018202cc378832f230a053c0a980010ada338c88d845d08c2336c231838b23aa334c5f183f70ec61c5467551bfa37e3382632c1ed046e31928d8c2372361317e6128239185530b63c981b101a2315a3c9c793185930fe3c981bf185b49dc60f47938d821ad4087812d24d249fc1a6831b0faa08e43c98c21185a0dbc6154793846e08e417882a90332030405f804b18be311461f81e3065e0d5c3c988290ec2088c9398c5698bf08dc11c82f1036a317c65b836f1949317e05f9281065e46c41b78c83249a317a940c6f10de6169c537527fa4d204b493f8c4d047232ac1b78c98a4ff02fc087812d24d247a411c8c4906ca311293ec1b503823132412c841104a1aca93dc1e3065e098c1265269817e03049345279865e0d5a93bc0c1017e1a6293ac5bf0b6549ce312869ca4e3325c9268c66a4df0a9c14f8c98a4db030405f84a319b233d4935c6430d3949a634c8c7ea3e31bc48f8517d85de02fc05c917ca4cf18941165265818202fc930c6330d391f5693087d4a4c720543ca4c3f9882493461f5261835e030405f812d0d32315a3eac0bf0fa9497e379925d855e48928d4c00d014e46a438b473f8e7e09343b6c7e70ed92fc60998bf0a3631bcc62e8c8100f246c292cd259187949360f6924ca4b701540df811ea4b30cbc64b47a190521e8292bc0750de60a0412e525585621a628e9d1d3014d494e39c80a6a3570cbc05391ab029d4946640832f1931493e03c8b8ea49b1bcc03c827f04bd468e0f591a2a48b04a45f85235865e093290fc58909e6483e2cf8570a2e7015c8b94b4596e211145a24c0180e2093236ec6cb0db92e3e3798b8e97cb213c3c1c8410f0505a603b86f10de605a40cb807d2316487c5f281331801477617e837ca2f70c7418a4bfb8f8e1e6439a47338eda1f9c3994be980ea038414591dc97cf07fc17548f591ea1b7a5c7c1f30566098247ac6c1063a0ba236fd17b0dbe0d3c37f917b069a2fa40e2837d11ea06444d48bc901c22f9c36f924502662e8247ac6ff22f60d345f481c506fa1b7c37886f300ee23d45c781bb02d2065c03e80e117f6491490f8b9a97f745ec36f8be9024e23d25c7d17b0dbe2fa447a834f171e049c5fd4b8f8de22aa40e2834d0b422ac45c7812717f923d61a786f11552462c0e2834d11ea06ec60e85a1241e307a47ad18b11e91f568c587d491eb2f9403b86ff069a07141be88f50de21bcc0b49163032e004c070805f2469492e156822aa4931b74923c6fd105a210441f4765903e1d925f4cbe90dbe0d3c8bd4be997d2491c46786f1155245ec36f88f50de649245f381af22c605a401381d717e22ac41b785a117de2fec11c85b917d6030c1155249a2f61b7c92388f5025248b41b7924917fe06c40915249919e1bc455486f3231606bc8b18c0b02d2009c11c81d7180a2ac411585a1018616e460e5247a48e233c3788aa90de62e840d7816903ae2ac42d085b31775491e36f917b01ca491647a86c100be00fc1754be9919e45ec36f88f5069a1bc437f86f306fa30845f4918b180204a45d180e72487017c009803d032e05aa907cb8f156146268c481ca91eb0d3c46646dfa4861b7c5ff920f187206fc37988f50245483e37886f30b4e2baa5c7c6ff06fa178c3eec2b124311f560608699183d1b7e921918b0d7e1f7428a86f3241e2bfc2958b8f0de22bac36f882b109a1f5427985a70a51483e37886f315d6154c2d9920e8fbb462c3798ae1248648b437886f315d6162c2778b8f06462bfc2a586df105a21043ee85a70ae1490e379811914ed456e36584ef0a96162c8ad47258e4a1f428b9c2ad22e5490627485c8a46708d4630517ba37a48fc8bd922f24662fca91cc28b032d45ee91f923922f548fe36082eaa47b213c91dc8410fb948ce9198129007e2ec291cc6f303720d8c91bc2bd22bd48d60998b9ea2f730bc5f383671842049c0998bff174200fc8bd5233824e04a462690ff176120be418882ea4631cfc053522f985e462c609522d981e48ae8c58c2c8fb31f643f888548f9721043e5522983ae0df2913c5a30e15488e03b86f3244548960dc8362a447097c12e8027017e458a8c5c1b723154886168834f0669487e096812917d2)) (q (ReplayFast.packedGroup 6 0x127c64592a519b9483615182a918d547fe25d9254a3370aac92b400b8016466a3c9c07b0de212a4077879308c146b663782391931332e8af8ccaa2ff46e463f4caf805e0212124c239195e0d9464f400b801609248bf927c8493002c8bf9219001609248bfc2b1057631966528c2d847231e2124c2490d311c6e24e804b070e1c6a3b1c04b0e370fec1ef42498016338467380b70972336438d8cc702963244124917f236d092637981c306c60fec0058ce1070e1274025824919c2127406a806f00961e9c414873b014e0a7c1528ca518f20dac1868c55025a4aaa38dc00b097233641fd8387016e127406a806f009606940a58c91054e029c39d88290f4e09261ef814d8c4a1a520a5c6f3171e0922005c14d00160aec158829d018602d42b681a700de1bc4616911b08ba1d8c23e8461070231c434986250296012c253871b18c931c606980c917a5319602587a707be0fdc63882391935318e6408c4f847231a2616c2bb056200623eac26721b5053600582bb05620a7406180b50ada1bc400c911b08ba118c0a6871598ee08e4650414da522052e63982391939006664f823918e9002e34c800b0ada12e425a8cd50faa149c955400ba43249f40a582a7185a15b40d3801900de012c9558cdd01f2035425080a70e6e1ce439d8839107620a43e1874b0ed21e9c0a7869919ba128406a80b7017a02c425c8cd507f6002c38a824c829715b4378814b029a01ec25a801f08c130b690c805500320534153927d0d3201bc2b68cdd01aa069c02584a1014e1cec41487a70e7220ec3b4874b0e6e20e43e18055038602dc05884b919aa0fec005824d0e2a053c079811e8017012c0ee800b03c60f7c9338c748e2b05bc38082630e2a026404f804509211c5666e84a117b601fc8d6414d8ada052c940929523fd052e3798c8b00f22e3c6314019829a006460e8c65198e04b462a8367196d00660a4814b00de012c00c8715097e483414e82b1057a0adc6278c85185a3264064802f04d2474c0404793803e031238ac01900de1bc4380879300f612d422e846108c60e2c24c807d241a0a7415e8c4f0e2a4a4a906d27d0f2700642b6814d2556330c0968c5106ce32ba00cc56d0de21bcc1978793003a006400f80bb017a0984947414d829a319466382bd22ff483465b4c658de60cbc6488079171e0adc124c26118ca31e20a6c0550f26053494982bd255d053602a87930ada05340a4814b00de012c37884a722fe4ad425f84af243a313c66180c9005e01ec22e846108c60e04041872f0e5a20a441d87190e72003412480a6a56b15b402a87930de21c043ea807b096a117423084630716126403e92af053a0af49488c4ea55f15b43ea927d896a1a623eaccc3057a1f528bfd17f095e4a949048c84a2ff01540e186f10e0249f403d84b508ba4a042308c8507160af49068499018a03848bf527d9916330c15a87d5a41a32ba3c9c56d0de60cbc3ea927d00f22e3c15b826103da1e4c940c6f300f20adc130802b0de212d423047938f2631d23eac32f0ada05240a5806f0386012c37884a7255e4a0425f80ed095e4a9464587d500f61174064802f018a118c041829d23a54a062b681c30de21c04936807b096a1174230846300560e2c24c928101be4a4406282b719194abe253856d00de012c3789295097e12bc9528c8b18821f5403d845d01a200bc23191d5053a1a62952c4af252f0adc34c52958ada070c37887010de649b403d84b508ba1184231802b0716126403e928125221f5415b8260a52301bc38ac0d507f61c52940c6f3053a0a8c062826101c23202936c6f3191601e45c782b718c7098463a81ed0f2708dc63141c3817e03040e18699252d070e06080bf0f2606d434c8cf524da1bcc3789281017e03040e180d50d321e4c0d88c1f19d6147c2d18cf30bae2b92940d2af017e030434c879303664ada936d27703860354064928124da338a940cbe30ec633aa936c793036a49dc8bec56d19e9313e6638cc517ae15b494047d599222f3c646856d0ec6322a3c9c1c301a24a920e1c7930faa030405f81c3189e30c49359296989f070c3ea8793249e46cc0cc80c1017e012c627917d036206cc0da929524da029c39c883b0e964ad49358c97183e4a4466552b5982a3224660929181f20cbc0aa517da2fa06fc93b9290a55f49dc957517d8f2645f493b80bf0182070c8af9294a2fb49dc3c9917d038649b462787d5249e46cc0cc804b014e4ad41b281bd25514ad639c883b0e9646cc0cc92b502a6325c95bc32f19951d063a080a6989f070c62781b524ee4a2a955cc1d0ada305a945d2ab19e9313e3c980c1017e4a2c0df8c4f24d64a42627c1bf189d4a5694a82a7198249ac6655295a49e3214644926b25294ad68c28c56a56720a438c52b1a52a332a957c793255b493c64b4c4f8386313c0968c14a51749dc67a81c3255549b606080bf0de21a648c18cd924da4a2a955c56d23031bc48c052938de23304663911b0ada330a93ed1ff0ada32420e1d2ad2526070c0e0927d025a304a0e1d2ab255a49dc0e152aba52649dc95541c38faa457c0e152ada52649dc0de8ccaa55706cc66552a9989204b460752a7a36649640aa80f9183d4a7694e8c40a54b49dc62b52938f26493c93b9293192d4a760b88beca52749dc94b87d50f26493c8d992930332) (q (ReplayFast.packedGroup 6 0xdac1b18365061a4aa2655c4b91959310637886f308c3168c57241a3834611840d28ccd096e3302230cc41199600149278c41256201bc02580a708c2068e00281c3251206940d18cab18254a266208ccb000a493c62092b100de012c053873d102a1e5439d88290f4e1ce441d874b055a015c005928f065e0554004929f0ec532ae65580570606492c013812498830014927800b00de012c37886f3097612d425c8ccd188233045c88c8919aa0cbc1538aeb014e19a4335873910761d2c3b487b302a60554224926d8896166c00380fd01f64a241264ccd834a069c6634c4180de012c66680a7188249b41538caaa4db00149278c411905092e25f86ff038a170c2f1824a999b12d46664c41896a12ec002924f00de012c9368ccd014e0dbc62682a7188149b625f8005249e002c037804b0dfe07142f18ccd014e092c2e18cc7054e3242125c6f10de62b945b6824b06a23212666c005055a31260a68bf18e7620a43d3873910761d2c38d876324da330a091c6cb21850016002836506d62fc462440058246001466650db8b36436a002c005024633142578cca8247070c3788123093616f494a918319e94a5624d92548247048c002929482470694037804b0246495461f92a7014d4b6e0778cf2a54f1ce441d874b034a002c037928f24f70cbc0aa8c4581ee2ff2091c005024630fc622526999b612ac6754c4598fe0694037804b014e1ce441d87b30ed21d2c00586f10de62e54675928f0952338c19781e308922bac0a98155049a1cde22586690cd6166c07e80fb2511048e05e81a5000a002c03781c300961b0435a84af0972339c63b8cd70552029c39c883b0e96149c60c812325b1001639b800503861bc462285bca37f20ec3d947378e6e126c24f849d24aa460239bc00503861bc439b85bc99e701e415580c488bb01ec22e4737800a12ec61f84bb017a01bc0d2804b014e1ce441d874b0016070c947832f02aa03cc07c811f183d00160028737199b49546654bd98de2128424e91be8e6f001492a8c0306de32f2395c0e10189052e07581da800b052c0028cc10972332a002c14b0096002c002849b00de069461f80a708c3118439c883b0f661d2c0d2849b016202dc005806f23024a3c225832f08c61194234815319a62f8c0b780450135118639c883b0e960694005806f25c100160d2849b018602dc03786f3096a12e466a8c730552029c39b8739107220ec395874b0ed21ecc230844b000a1124644919b04ba2f64131808488c30aa405880b700de118c2328469199a2f648cd8045191249ec04e414b82964954665814b24aa30fc24f800b00de050c0e1804b0de20694053873910761d2c93480eb19e601ec230801f00520314155811f254d33ce24f800b25b61ce441d87b307f601bc37886f319ea338c947851d08960cbc679846519ee2b042118cd2a5b70e1c6715269a4aa300e25f86ff0bc6002c37886f319ea315c94785c324d1052e0a58cc718de069c66580c3093e002c037804b096a330c1c38c0325af053438d4c038f4a1e9c41d88290f661cec22580a708d20a945eb919b1909052e24f806f0386012c0d292db187e029c39c883b0e96052c96f80bd0016070c96b414b80de069402580a70e7220ec3a580c3016e002c0a192a7029649342938c03046e3012970c00902aa0cbc94752db834a030c05e80b7093e01bc0e1804b0de64b6c05382a7055231e4634852704c23014013811ea5bf02f496ec6c10d6a048e091836f06254b6e25a80c3093e1ce439d883b10521d2c3d3926d029a1d8a96cc0bd25af047c94ec1a5018602dc03786f3004e03cc130815502a20cbc94e526d834a002c0378009070e0554197926c849f4824665400b80161bc40e1824f0b794b563788cc521d23132969c699057a46b262dc1430de6066c62d8c4d25a30c341b152cf8de243a41b58cc4a59b43a40c952cb8de24b2603d8460a58b08e46395291847231da127c24f0016311625d8cca849f002c12780d101aa034c622929125894b1e02b82ad01894b16378925519d643a462b4c458de231148748ca0a5872f748cd8c8ca583325c8cd8be2a523093c06a929100154afe9339180a57b1bc4259834d0dfe495438a92bba1d20df2127c6f10016070c8d7824ea573100426852b580f61bc4230838b003e117438082ad0f2603140708498849f002c0e186f1049e126c2de526b857649aa127c24f25694ade1568698a56b1bc400581c325374a6c2de52af8d26329e11c8ca6a53712dc25d8cda971f02c406182cc849f002c5c7824f19c646e625d9266849f002c0e186f12372093a5c7cb8f255e0062405c80b108249d64278706971f002c95a82ad049e485c671424f80ae2e3c153806f034a012c053873b10521e9c39c883b0ed21cdc41c87c3065e002c0e186f10de64a5438d92750c4a118c2228469253623dc12785bd04c602c425d809d17c54ad600592af23fe338a957cb8f054e01bc0d2804b014e1ce441d87690e6e20e43e1832f00164a540e186f124ea111412885bd03c612ec63f529583861bc42de9291895a12ec67552758de20fec93a84d0a4af0ac41be51b9818616f25c7c00b24ae325c03c8b8f18fe46e4947cc9700f22e3c63f823724e1495e25d925724cf0aec34c5257897647fc94b8c62a43b487466a8c89093a4a9466b521d8946) (ReplayFast.packedGroup 6 0x93c34c471f800a070c06880c901aa314c5ee91bb1869093e00284bb01fa12e425a849b049e0a9c3ee82b10f4e1c7c61a918b183204a45fc47a7800a30c48c58793982a04a45fa471f800a002c619918b0cd7305c0948bf6849f1f74127924f000a30a48c58c0702522fb2127d2550f4e0ac400280b7096a12ec25c871f049e19ac07e82a90f251e9e06480d525851e4e24d82b1000a002c61a8b932316334a127c00503861bc43798c31049e322238fc00503861bc43798c25049e31a2335c00503861bc43798c331916093e8e2816c81fb06a40d68c1d231630e2005c14d0013012c039871f0e35001602d800522be0014005849b2411001600580050de21bfc0049183049e4aec67a40098016002415d92048013002400286f10dfe4aec3358c2d01f919ae00580fd047247c20d1c26914350026005800903861bc466281a319ae446c66e84a523c1068e005849b24ce002425184a719ba4af467340fd8016126c93380051932002c0e1866b193a03f425281a28cd7002c00480050946129c64f92bd1949093e0048cea8017002c8af800b057a00240e186f306c61e9c90c8c77061a499c60c926d0a4e2e4a005c7d5199623943ea80090f2601bc025824f000a19ac927927f014e1ce441d874b001649ea472c7d5255a19aa3eac0090f2601bc025824f000a19ac927927f014e1ce441d874b05761f544728cc5095e1a743198cc891cb0aec004800b00de0cbc0aa80f724322fe23eac2bb249e3234257869d0c66324a335c66b18fe1e9e11c824e8cd700243358793834a066c96a8ccc8cd71e4c335800524de093c005806f00961bc437980a70e7220ec3a58769047231bc19788e702aa054c003816f049a098c1348265179a477c62c4793849e19ac9528c4e8cd7093c0049290849f0014654866b069a00240028ca1095e093a335c0051952001464c81a50012328495287931901002600281c30012126c24f849d17b24afc07e91d7093e4b12124c32f05e229ba07ec6f123810026004915f01f9068e8eb8ca481fb03f400481a3249e4ac466581a500de012c053873910761da43a5924f001223920d1c0fd0012468207ec0051952002600481c30de603f415e83630346499c17e8caa834700140d187a72411068e64e84b9241103f60048005001601bc02586f10de609240d1924f24ce49fc25d84b5097233345c88cd519823224053832f0e722bac41d86690cd61d2c3b487b308920554225800701fa03ec23387d50499068e004824903861bc43d38c03001209243d3800503464abc63741a380de012c00482490546029c39c883b0ed21d2c0d1800904921e9c34c82b7189d1e9e25c92c48493001464e84b924d64abc63540098492457c00481c30de2300c1248ccb04921e9c92792b100de012c053873910761da43a580051952239664b81a3865e068a3d3c00522fe09260049209000a00249338249034a4b4a124c00500de012c124926f014e1ce441d874b0ed21e4c0d1832f047231ba3c9c06f0096001493780a70e7220ec3a582430016070c37886f324a223940aa80f301f2047c6054249800a09243c9920d054231ba3c9c249001201bc02580a7189e4a0415b927317e109260028c9919024a0415b8792801300245ca80050492493c004915f19524ac4037804b014e1ce441d874b0ed2325c0d1832f1995068e005806f02aa001c162824c8013092406181c30de612ec0048ccd25a246da004c4b50976092492780c3000a070c379800906c60bf418681a30f4e0a7c62447a7996e1e9c94c4c49994a149c60541a387b248446034009896a030c002806f0096068c25a8249249e030c002806f0096321464082a300112e560d28cca849300148bf8005097609240d38c648493001462482430492484c1528c6a8493030c5ca84b50f4e092463a47a780de012c053873b10521e9c96b4c498de6030c05b800500de318c13081ed18b63124150920a9893030c0028c4898b7030c25a804b014e1cec41487a718b61a5431282390e3631d262dc0c3189346c46354b95896a030c00291ad0f270014037804b241a00220d1d26f0013312405340058386001415680090936068c34c9183038633d48eb8cda8347068c24d82ad07b2128c5ca879324aa4a125cad2b519b9068e24d849f093a460493592b519a9002600282ad0386068c00481a518b60dac9678ccc801300240d18005055a493c02b800b038649a434c8ccb192e1bc43798b94a4d349a4936c4af0972335a004c00924da49548af526d801200140e182ad0de60d8c18681a322be12bc5c98cd38a4e3062004c005055a002434c8ccb000a0ab40d180090d32015c00581c30de21bcc9478b95865e239c06280ef19d52e4e25d84af19cd00260d18005249e002c0258b932562332c037804b014e1ce441d87b30ed21d2c0d18005055a015c00586f10de64a3c1978aeb254205540a98cd30012001c07e80fb172a33ac2db824d19c60d2433e866b21b6112a5c9c06f0de21bcc25a84af19ba33145c98c8d070e0a9c19780a715d61ce4334866b10761d2c3b487b302aa49b40a94c038b7a33320d1c1a318064a240e186f10b7a33d2601d2951996068c00282ad249e015c005814303861bc43798c0301d6031492c88e698071674601529583464a2695b8004995b11a448e41a3800a0ab40e186f30346)))) (q (q (ReplayFast.packedGroup 6 0x2cc3798169192e0974130826303ba0062042c00b0182495405f80b901661bcc0d881bf089219ac0428c9684a301bc67592c124e2315c23480cf006e475207ec41b00c5021607e8260803301bc60f8ceb258249c466d80f90109002e379800b00f20aac130801d00321124073825088c303bc1ecc4ad018903f607383d880331bcc00580790556098400280fd016200641ec8ba08033002c07e84b901621bcc03c82ab04c2001400c83d9176103f61558698803301bc00c87dd001601e415586f304ba098c8cd924d0486472490e80fd24aa02c4379807905560f641304085870e00dc23480cf010a0034959872e81fb001407e8bb487b30074128c01500bd03f60028ba7176e2e945cb82a9006e11a406780d1a3a60212005c00b00322e5461e4019803230bc8ff80fc803347fc666400b8016006461e80d104a2332c67183d90d821ad418d8461065e1bc43798a6f0ada4a6c67a42518032332c00c8ce301a2006461e86c10d6a002c18d8169238e12b419786f10de609442308a6e84a30cbc224825108c331fc1788c1e84a302c405e87010de629dc2228a6b092a124467b803d21e505a619786c10d6a0c6c12480530cd645f439b40d1992e006636086b500160c6c002870105621f7400c88f5185e30cc5d08c2517fe30d402980e705e2034425c80c500ea05a447240d197fe47fc61885271871006600580d1003201641ec84b923ae1f7415886c10d6a0c6c37887010492039c0628075092a09446619293198a32b45eb42518de21bcc19788a511ce23dc46f92ab088a0bc463a40198d821ad418d8019236647fc12482511982331c2938c1284a347fc92a87dd065e094439b92ab08c212f239bc6f10de629bc1b7871f8232303a230c7010de64aac2b68c7919b20bc453b84450a4229ac6768495092200f487d4251a3921bfc2f184612556094425eccd50a4e3382230c6f10de629bc6208c7905e23072128c49b0de615b49558c7918aa2e4c07c82f101b229c4053873910761d2c0e3814e84931b0435a831b000a1bc43798ba7173e2ec490d824881a31f7415886c10d6a0c6c00286f10e022ea46428c8b18d2301c02980e705e2034425c80c500ea233c45d8169892a111445840d1980e47fc908400b8016112423080d1001630f425e82510892332c61e832f23ae0f6407386f10de6315c945871f082a473c0b489b302e62f8a38fccf50dfe1c7a128c4490e6e015436086b504a11cde2248ccb19c6015437885bd0cd71ad435e865101ce1bfc67a856d19ee19ac38fc5e30e3e33aa25ec00b0892118400591b300aa034422484bd23ae12b400c8ccb19d60cbc8e4849b18ae0364053873910761d2c8c28c45029d12f625e83d90956338c37f85e319ea15b49348ccb0e3f1bc4379832f15ca170c62b44bd81621af435a8651097a1c5667b866b885a197c8b88062889300145df425186de0c4c224811c80170944005446180aa047c224c01322d1094602a92dc80631ecc3b4874b0ada00145d38bb1171a078c197844904a200c40aa873702a5002e3ee801908c230d461080d900164952230d2550fba034400c84bb0016093c335846118aa03645c9466b99ba03646284461865e1bfc2f186f10de615b4230424f998a036462641c3800a2e8c06c8bb681a3034464b4169807a039c02a806280d3010403440d180aa495464587dd191a1274634804f000a2ea400c91b3097612e406880a7019e2f3c01e91f281a3322c6448387185232442b6849d000a2ea48d9873910761ecc225846508d2321c5e7804123e5006600c82a7054a31ba00cc7d51909002e25c91c90976126c8d980a70e721cec39e883b105220543a587610f2a00640054031849a001c0f1815518ea15b463c4019897602c402a800500320bbc01880d1174100c60588055000a00c45d880d180be004c08e403181620154002811d00264a7402f921a803312e48e4803124f2006461240318972472463780198562078c0a6822280171ce441d874b190a322c6148c910ada4b62002c0190016070c37982b906c60bf4922800b03861bcc15c836305fa001491640198016006491b81c32316002c8f48168803319ac005800503861b0435a86f3055e0d8c1b2922b062d002e00287a7001600645c884b524cd0066127800b22fe00140e184b5259600a48b18c5e80172e440059267001600640188c730d2618c463d4031849e002c00c866b00ee070c37886f302da006c0148239049e327465383ee8033002c933800b0e2a1c7c12780d10d320adc01880188e3f00140e186f10b7a03f2068c1c301a2034c8e18c7080630e1c2518073241a462c02580a70e7220ec38b8c63006230140948bea80631bc43798077038605b4079804b03c60034018823917dd1c560059267049e19ae0028c5e8017093c25c8bc523161e4c12786f3018602dc37881c3178a05b401382610e2a462c00284bb01fa12bc05e800b045a1894319866a8e2b49bc93f8c808cd719ac674400b849e12bc38a80190936093c9068005097603f4257871f0186002a5e2c005097603f4257871f0972126c0618c2b186630d461882a30015093e1278b919722462c60f812917f919ae06a849b001219aa5c8c00518792396378870100ee01d403d8bc5092a32b461947d5855231a2127c24f000a1e9e917812917e5093e15887dd0e3e) (ReplayFast.packedGroup 6 0x26204fc075013d047e02a811e80c7014c03143418de60d0219ec6f306791f5603b90bc82cf01dc0b3416580ee05920b5c07702d5161e378858687d701641f543ed80b20fb23dcc391220d1ece07490f88467015c11947ad800a2eea3d3c00517711e5e0028bb28f2b00145d54793800a2ea23c8c005174d1da60028ba28ec300145cf474f800a2e6a39fc005172d1cf60028ba08e7700145d84739857a4852396c68b0e09048602a81208e2b01bc07b8171029d141e1b987050d16085208ec05503620472260c68f052912f638990ca88431a3c24843ef8bb21c12161c05907dd09363f3879682db409c11c8dae829b3fbc1788f2e814f1e643dc405f810a0d94005401980da033413980370101002e00c800b00ee001437886f300be06bc0b6801b002645a45da8bb100e606bc8d3816f2376462c00286f117562e7c8fd8b9717360a8c02681a9006a0534040872d10761ce43ea80a7176e12948748bba829b0014131826924462ea202fc6ff06fa006600c80570016462c03b86f10d821ad4379805f035e05b4013924b06de0c5202fc6ff06f6006402b800b063a492c00a802722c602b402f8019000a05345df41c380520f520d1c077037611820a6c2c30495006600c86c106de0ba2042c005175d00660058019000a02145d8401980160064042c0e700a601dc37886f3248500668c58077000a2e9c5da8ba3173e0aa40cf82f1177e01cc02780050de60ac43ee8bb703861274053873b10521d8400c822303ba078c1308ba880330ac40a6400b8016006461e82bb0d2a18cc61d40198346002c00c8085193200145d880e5249e321466180570e0219ac02f8c61052a00f43d6804104ca2fcc5eb84bd197d02160028bb101ca493c02b87010109068e00c81a30d8219ac17541a389820cbc21080190892002c37f8379049a005492781a301be01d40028bab00ae1bc438086f3057609340f58ba5052a099404c8a1b039a440c90d424d800a09345d982bb00ae08ac1819217173e149c5dd41a3800a2eac5da86f10e021bcc14b8b97034609a48748a23143612543ca44c18032002c927842100ae00145d480e519163204380866b00be0a5401e87ad00822fb45e78bcb190e12f624b817708d6262a210c0190016493c02b870101d6103c042c421010a111e07582ad0599108602b803f22d1103e002836f175d0b0e15686330d29006637f801906f909460f58214849f02b4124c0b10b79006600582490032002c1569216849700145de40198016493c8d98ccd0032330c663856d1996331c25280051762039c626924f00ae1f741268cc5049e33041258051070e029c39c883b0f66112c2328cbf0082017a00cc00b0032092612484488033002c92787dd04920062126c4b924d509260b480e7055a493c02b8701059a02168cc8298803300145d4832f0109002e25e8019001630946158005174219ac11a8c2280c301e486c40198016006425e8c6f193200145d8866b246500660058019097a00145df8ca90cd631fc11a8c6680331c04005801900f20adc379825d04c207b414d801d002a01848f986f3056e01e413081ed0061018600291f3175500c600291f9174d006693b800b241a0694037800500322ed463a8c8b009e078c19782510f26322c64f8005176a1bc438086f3052e2f6c13480cd143609343b4883b0e72029c2d48ce121d2337424a849f142e33542608473142a103c667401980161bc400c84bd21d21cf403084210f261bc4874800b241a06940378005174e092490d8bbb009e078c252803110761ce43c880a700aa0cbc0d2806f24f20bbc08e80f302aa1d3c40a876b05860932210c32f001648340d2806f0de21c04379829703461c5413480cd14362214511856d088e31e405381e30e7d068e00286f10de6486c0d18b9680c30cbc07686f121d2001438086f30d7e2eac65280530ada239c335829518ba286c1358bd3007a02740308421220a1dfc5f78c9b1946141c56c473d800a2ea402986f121d23244076873d03b6175c647851f0a3a301c644811f0052439239ec7ad21fd1cde39e80a68033002c00c84bd0f4e1cda3eac49d23dd1e9e25d91c68f2b111450b47378e6e1e4e01e90fe8e9700f402991f28e6f1bc438086f3052e125439b832f0e2a1d2c6508ce704d215b450d47158e020a5c37886f317a62f842b6871514351d2e37886f308d2285c56682690ada329239bc701052e1bc46408bcf192232342b68469146a1c565e5866b807e43fa25ec00b04a31bfc1be4019a41a06940378005174e2edc5d48bab009e036c24e832f03c6029c39c883b0e961da4126826304d209945cb8ba500ea010c00c80df1736026407b816f029d006619786f1010a12ec2de400b8016006493b8c3c82d300fc88f4019801605a400c8449018202b405c86bd0d6a017c0338017083619241f74169a4ee002a042c6ff0bc6001437886f324362eec5db8ba30b862b9200cc00b0182495466580190016030492a80ad01721ad435e8651000a1c545df40198016030492a8ce30016030492a8c3f0d6a1b04042831b003206d40b4919b0d6a1af432880050de21c043798bbf18fe307c66d925905e229dc5378a75088a0f745358cf714d2109c2484169a50a472438084950de631fc60f8ceb17c609441788469065e29aa00cc0850016030492a91c9017e)) (q (ReplayFast.packedGroup 6 0x328c036807109961a0c16286a704ee1dc440c4cbf8e221c12657c915192224f43de895d0a8201b40238caf196e121423e84cb1cc932de039806d1cc2122c265909c995f2454648893d0f7a25742a0807300da249c1e784c50716398484e8cad81c60272655c045090a0e2c1e74ca3987625ec0ff8cab0e22328a655c1ff187625ec17682eb0dc61b043824ca38dd21adc30e47bd922a324449e8c3b12f601bc039870f194607544a786f10f7a1c12654c6c50c41329e3e8883e8f7b2454648893d00e601bc65181d5129e1bc465286cf00da19d46158927073e11e43de87cd224930ae33a868f1856225c4038c851045329637b8597124e3294615868b12ee20344b585eb0ff20e8c2ff4ca5987625ec387870499471f844038ca180e601c46474c91993a253c039806d0a3614542758c910fbe48ec2d387d70fd614f42948ca112ba16cc2c485c7213e399c2628485124d328635c8c3b12f61c3c3768c3b12f6046418f88c8993f16842c485c8993b13d428a4c3b9876326e41686dc987730ec4b5919512ee326633c8c14992f057c5c64c938f961fdc2ff86ad0a113246037807309d613d44a785778b4e15da61dc07300e230ec4169195191f304c4bb4c8d89ea1462645c20f05d532261078c8785aa0baa642c349068a21dc47982d502be0ba40c88367067d3206037806d038e061a63fc09702be065263bc67d104e1f9c3384c7580e601c433a868b124e25dc60f8c630ce130ee63a8c3b18ee31ee1df851a98f31c4c2ee4c77927a152c36d4c75922a14ec36d46739046201c3394c738fce1dba638c68b18d131be2ce870a98d70f143104c698de2439a633c71303ae0dea632c34d067d318e3f387ba98c31fac2e34c5f82be160262ec5f50059316e2d0857298b31f4462bc8350db53156037807303aa13bc3ef8c538f9a142a3cfc79f0f8931462648c4f8d0211da626c5f50be600b2624c7e7104d311625f85c6988313d42bf4c3f80e601c4609c6770ce107562c58c12839f07540e780c4987714ac36d4c358cea1c12618d2470db530be16a833c985b07b412d4c2b8d1625dc60a896a983f01cc0368c1e982b01cc0388c14984b19d4039806d00e21bec2c989270d1e1a2c44b897712d617ac33988130eee308e101827a984320bc4064c1f899211da60ed21f182e1f7a60cc1c506f5305e41786da982b17ac3394c1389de15d2605c2b506764892603c07501be0312602c389081a0f9a359c62b10021aca601c04501350f660da80ed07b12ffe0bc808097fb48c4126835697f300f404d4bf7856212bc34b411d81fe04725fac1b701fe05925f9c68f092d2fc62bc87d497df0abc1664bed820a0b540b24beb81ce2f8e02090f497c3085416b82e897bb05948d281070afd2f6e16680c309c52f662ea870497af10ac0334bd3837a047a5e7c1c10b7518fe07782cc8c7318e431f86c8979b15942de4bcb8bf61b221cac39507261b225e2c071054e46aa0a6c14d20852efe1ba8704909b0a3c4264bbd89de15ba5ddc2d305cd2ee61b58f9e976f0dc43824bb5802643f25d9c2b105992ec61ae80c4975f0abc0e08460975707045d545c58b8a134239cc1bd00aa1ce25d5c2bd22052ea625b83ec974f11cc0414ba589560f9a5d1c61717431b9c3314b9f85221c125cdc781104d2e5e01583d0972b1b9c2b04b93a21208525c8c38905852e3616a8342959b00fc87e4a7787060f7a426c48d0139212633f87f0908f1f0c2684605a2161812422c3bb0d1644cc30d48438c2e0f4a420c1bd23e920f6071848b01390e3e1c7838d0d9120ee0218291091e027218cc6e70cc10c4618886bb06311dae3b5926306ad034603680d08013128c004483980e248d2418c0d5257120a6379912081fb016407e4763893e1d8a40fc06d195d2056002921a901f101488a4809800a43ba301c6cd0c0518163668604829f01bc0a7415180de05420aac06f02a90f7e02883de810301b4040444d80e611320a9c06f02a5088e0278222889701cc225408380da020a043c06d010d143e367850e8a1b1b3c286450b8d9e142a227c073089d142636785088c0f1b3430345ff8d9a17fa300c6cd0c01201641888048faf20c43eb477d90621df23a2c8310e891fe641887f88fe3210441e477190821dc2006c82900191d0e41487428f6320e4941479b90721ec23c4c79b0f111dde3cd87768ecf1e6c3b347598f361d623a4c79b0e911fbe3f887ee8fc71fc43f147d18fe21f423e0c7f10f811d5e3f88756900f207c4074801903e201a3dfc81f0f7d1fee40f87fa8f1721343c547e7909a20223e3c84d10011e663cc87c68e331f9c38c478d902a1e3238bc83b0e2d1e7e41d879e8dfb212437e483f908e1bf241ec83f0df9209e41e86fc9047211437e478f90861bf2359c8270d651e2e41186b286971e2c1a5478d8f1a0d2a38cc78f0695003638c800c8e2f1c5c006471583361c5253ac057249523d603c912e91cb01e4898445980f61162050c0750141027603a809c8457015c115445b80f6116a22fc07b08bd08be02b822e845b015c116423180ae08c2130c07904c1096603c825884b701e412d425d80f209723eec07921ad097e03c825e867f1bcc19f45818de216022c1c6f10b05161637885848aff1bc42bf43e980b20fa2092c0550249019e0298066813701d404d409980ea) (q (ReplayFast.packedGroup 6 0x43f443c8961038e3bac74181291a993bb603c80771dda01e403b8f65024e3a1a714c07500ee09ac1328e289c7b38f41348fc2a29f1b2c92450f98e26098c74dc0b5016602a4166836306f938ce03c90f91c6605cc0bb8e9a9c6743e403a80791be605c47195133816a02cc03d8363001544c60eb819292671b2c499912fa48e4382890c67d1251447e222856ea22b13bc2854f7d80f601dc7be51039cd637a40b98e6c9ee713b4299850a8f0b23fc87487851ed221fc0a4895511aa01ec03b85830b0a167427584f5128a3dc62cc81190a66042c294913f0a15388e03a807900ee388c7b882691ee53df627a85848f0b1e1443f8f6980ea01dc0ca478580f201dc3c291031306091c7be836721f11e161a388d505a222841a787849ec73d8c1788e6b1dd605e47054785815201d4008807900ee0cd43c287f91ed20a5c14986750d1a07fc4ba90d713053da61b2836f1de243f47b4812d1aa9441e2ce85708c5b18b43644f6380ea01dc7b18e8502f23892882c823184f1c8c3504b9b80f201dc19b8c271735440e1a788d4a1f7208c3fd85fea1f301d403c80771c4e3d940bc8e86a1eb201c33750d78bd6180285ec20f05313126624866e9097212c38441fb868a07ea7b3c6c505d53a8633b8683113538d603a80771c6a3d9a72ecec902ee397271ad0bd1d4205dc71a47218e4221427b3d0d71ed13a2e03a80771ece38ac0bc8e8a906f0bd436d8727106d43ce0a48b9b066943be33e88cea037139c24a4f8380f201dc7c1901b065e411a392c7250a1543a601080b302494396391882298a7314c3c74ca7994e142286cc6cb1861435e74681791c5942f60b881731bf138de0bb8e36a13f0acc0f9822ca13b011404e41fb8cfa091c4138781066507e60fc81fb0d91422e85b85370b3e410e91d87eb0b9140c6038829f2461409e0f5822ca04316ec05684e49fa3173c2dd4f9f80e612943d84e5b88ca11cc72d4e6781d639960d980c49cc3120c3824e5f8b0216da67bc0eb19eb06d40624ceda0aa10048344ceb8956138a674c2ab04fe339e0f6825899cb0dbc1b3903099c719fc4ae4ce18c0e337e86886dc9247337c48183a31245337e1d2839f121d337623484651bf5336e3518cd98e4620ca66bce03026237a266ad23d0ae1334e11c8df099a308e478a4ccf81da037c7004ccd805e11a40414cc984d202043998c00998f1fbc41f4cc580f20ad40624cc3857208aa660c48d09c932de023802c995f17dc655c6d50d91329605880af0d31328e0db80ff024932863378c91869a090c19e4c8f8fc621543834c85851e3206070809c98eb091c8104c6386b20b6c19e45a98b521c1a62dc34f1877455436d4c2b812e065a60cc2af06c525ee4bd837e97bf1bec4a785a3175f1f244b5d0bf0e0d11d637d85a308ea25ac1a68c1892f72ebc2f2496b8df614b48a7495d8bd218024a7c4ed0a5a142a23ac4ed08e924f63fb8600924f168c479d22710ef172442ec7ef10a911d629692270a161f344284189987625ec42e887711e632844088189194220444938475129e1f04403896b10461b3c49e49279942204461d897b0e1e2f7c4ae4475929e1d5c036885d10ee01bc0c381c5031211d45ef895d0bca13644934189929e1d5c036885d10ee01bc0c381891856071c4ae4bdf8eae2f7a615c85d10ee30ec4bd8553021624f25efc94f10ba320443b49278d02249a4a7c85d10ee30ec4bd85990b3616542c7893d124e25744a7855309ea1dfc23a48f3868e23cc464c323112f0b54174485d912e257461d897b0e1e232442e806b17bd309635a8704912f225c4a7806f00e601c42c48c5b0fc2201c6474c1f8a261b0c30d496b88ea01cc036851b18f60e6c1dc896b124e1a1423c48c9912e253c61d897b00de01cc2958711183e25742c485a118b61f7c3f1923b0fae21543f585c9038a13cc9139137069a2324190837a983f30ec4bd8897129e1c44037807303ae154c49e85a703aa1f8c42a870b06460d341bd497789ea1dfa48ac4f50a25225e3788c3b12f6225c48a895d184a32fa48ac8970de230ec4bd870f192224f46528597122a249c2ab84d92281225e3788c3b12f632fc33a8c63112e257463a8c1f12d6249c3668c2a912f318c33a8c3b12f601cc036807112ee304c4038c91127a1b3c6158823124e321423c8897074a1a344b54c918aa63272631c07300e21eec3f38c8e97bf075c19185e50bc20dfc5d7837a8f7b17fc371c7f910190f5e9658704879b0f3400b83d688eb11d448a8c91127a1ef44ae854100da1b8c65584cb1cca11f427046e388ea2454648893d0f7a25742a08073196e249c26284e1213911d648a8c91127a1ef44ae85910a8230ec4bd807318c60e8c4b58c7508ea337c65f4475922a324449e87bd12ba15042c8847518c60e8c4b58c7509960e7c4938c3b12f601b43718bdf197d1b8e2408c3b12f601c48118ce5050a1c1431186e305d9318e48a8c91127a1ef44ae854100e601b48458e5f0996423424084e088eb2454648893d0f7a25742a08591187625ec039806d112e328c4b583a30d0e32bc668908b1cbe11d465f4c1590461c8c353447580e601b4243892712ee131423a8c63182932be6578ca312d62454648893d0f7a257444b8541040601cc0368e3f1fa2011424283d699472454648893d0f7a257444b859118ea) (ReplayFast.packedGroup 6 0x24e62378e4d016a02cc03c893910f2091c1b1834f202924e623780b7016601dc49c8565029216f42d38f84927311bc1a78939048e01ec03b89511efa160c2c2893f0b3a13ac7b84939816a02cc03c8363202922562cc8e3284df111c13780b7016a02cc03c88a106c61a6444a8982911b09bc441844705a222344b389831efa25542c488a10cfa091c7be8955068a01d403b8b9b0292065443f488d84de220c4508967088e22344a249338caa186a446c9830b221b3c44649318c3a1b14173492580ba36aa460c2030c0d22ee26386a091071c4423780b5016602a41b182cd06f1218e03d80770b0520de41b8e1d08ca386241bc46908d63d12333c34f209116e608c8f348b0f008c115444788de01ec03b8883088e23042dc88bb1efa22dc333859d1136161a333d0ef068a1644367883f0fa201d403b852d09da19940e2850b031e218c0b88e8a8ccb331c2e445b98cce052446085890aca220c8778345016e02cc03b85b5243e167c3f18c37107d111e13788d508de16e472688630292111c44145b98e2211bc05b80b5016601ec03b88bb0b0616141b186b90dda3f441bd426f88de01ec03b86cb0cca0d147b4826f21de218c2dc88b70b3220dc45d85830b3a24264b58826906f22dc2cc90ef068a1b2c41387e7029222dc2cc90ef068a233c1238b9b0d5e19ba2dccf7d11760524223c07900ee3dec12388ce84df43a4899846f0cca16e47b489251efa20dc223826f21ce251a137c6cb016a01d403c802300ee163c0a482d1068a3dec7158eef04de1bf43c4833505e208ac7bb44478cca43a42378f69106e0b441a286cb00ea01dc33a87031212163c0a486fd173638ac777878904d20cd47bf834d05e20dec2238f76921343a423785b9124a3df405b80250022251c49889330aa2175c48483e7222604647968d3907f63cc2499c9330a7e3e0a499c0b501660d8a498c7031d35249633280b5016624941b1834f016e02d403c869918e92236168888c924b24fc3328f69106e0d142cc86cb1d42389244dc6c705d122561a78c74911b0d3c0fd486f8fa214222dcc6650b7222347be83450d963da4437858921c220b43f8867d10f1223633386cb00f601dc44688950b22162449890e10b061614415859d09d644f489b48958b7e0d146a8889b0a86225244dc9330cfa24fa44ac1c5068a1b2c03d807518ae1fbc2e584bf0db620b43f886750d121254890488d8cce20de05b80b5016601e41b18699069e31d443c46679ed2218a2dcc46f0cca199c3658595068a16e4343912e8b7316541a286cb225e01ec03a86750d1219f489085b9127e0f1424b45b98b7e02dc059807712723df44a685b9029216847c246678cca150c2ca86668f0b20b436d4667868a1b2c36d882d1d421fc2332c46f2266220c3c2888f1ed2217c2cc834705a2199444a87130b320d1c3658e288ccb1b2c03d80790a861b6c41687f1124a209444d86650cce405a3c2c88308de43a47be889100ee3da442f814902323bba237d13321d20c8c3c288371c4611bc4418f6910be0d1c44688950e2630d46a6888f1efa22442c7914e9a9b0d1c2cc8d4d02921b2c7754d4d80f601dc44885830b3a14c462d492580f601dc27584ef0b0a2242446c0b7015201ec03a85bf0b2a249433a8d4d111a125c24a8eed111e150c72d4eed8772139a775c6fd0f12488272dcc591c67042c7b94d5180ea01dc0c74d4d8cf6226a492c6cb225d11be03a807908de38cc462867f1ed2218c1a3914f0b32163c45b8f7d117511be49280b5004608ac1b78365057e38d47b48eeb0cea1a3c6a6846e90eb166c2c7891c88df01ec03a807710ea21ac43c86dd0bd620b441987f70e4617fc353846f08e6396c8a783291aa13bae03a8079053207fc36e882d0fee353443a867f21ae21e271ac07500f238ce34690bc9a9b38cc71a832f1a99249603a8079052e0a4c33a868f0d1a2492494c5510a2524960ff8f690dba20b43fb892921ae24947418874925321e44948e83868e21ca711c3230f0a326c41b888721d20c8c3c288a51ed2219405a807500f2008c03b87f704561b7441987650e46388c0ff8e83052e0afc1b2836f047a38d46a682f1220605c40bb8e0c9d0719d434688f721ae23c2711c07500f20a4c14c82bf0cea1a8a41bc3230f0a44cc41b8f691c45393603a80772261388e71686cb10ca0d2471188e90b2a44ba71ec5370db538b633e88f69c4721941a486cb0e26388c47185991c531c1433a8e258a6230c2711c7131efa239c382858f069219d48a74e0b8d960d3c8614d519c1638941788e2c9a9b01d403b8f631c6920de19187851ed20d141319133002220dc1b790ff1c7a35441238e291a9a388a6a8c0b5004608ac03c80771eea3de411c8d509c7b004487f836f1ed202d4011822b00f238f47268e831dd635f411d8fdc9dd708dc11a8d8c9d0702d4011822b00f23ecc7de82391ae1393671e83730e0a00441b7802304c6085430a8079058a404a71ec36706de0d141318075048e0cbc7268e3d1a9b353443c4e4d84d609947264d4d86e61c1433a80110046141c49488738b36453a41bd0e906461e147b483450d9643e46a688371c66218c43990e105a220b43c1834f066520de123832f066220da4b0c0b7016601ec03b85bb0b0520de4b088cf0a9e046441b4d4d8152004403b8eed048e))))) (q (q (q (ReplayFast.packedGroup 6 0x403c687812f1a4a173469184c312d2127c1f980d907ba14940f2901503ce01b4039806f19f23484686857b11e1405602980571a260aa415086039a360d9468b41e7833a48c438e901483cb014c6928d190dce015c6898b9903be079c0f28d110fea20ac30b86030db625c280ac119044507960f381e50f15404e3c5882aa01f173c2e98fcb9a4a0fe46914fc187e22ee27cec5eb0cf218027a0c5f10c393c6e33186610be21882770c0bb0156198c34682cc8c9f139c770464b8c9e1adc3254ef99e5604b47ce4ecd9e6604b47d14843803e003c4214ea38c261c1274fc05900aa3be40948ea29d171a3c04b84989c67184c1e84e23899622f26a6c0531b6d25a60298d28927701540298d489227014c6b748c780b2014c1ee8dd291831a1c460485988023d0210dcd4d0435133e0298daa8987016426183fb08023b32261c05900a6347c1f98d1c843f01540298e9e8437087c78d821b0aaa3a2c3738711000a388a10fcf1b04361554745821f098622a210fcf1b1d161b9c71984cb043d130e08c8f1b0dce01540298d38843f403c45e421b9d163f047e58f1b0ab638cc4898f1b0dce195c211893b1e5e133c2618969201e2164463821f0436015402980491a7236ac08b8113074e0e748d4500f80aa014c7f1c1191a713f2e7198e8b1f82244c78d86e70e22156c32b800512d208e411b867f1f96231c6718fdd8fee3f4640c86a29f9702ec055805502323c7c78382cd1f870a343824fc19e363a2c373805700a6360478d8e8b00ae1b9c02a8f1100ae3ef60948eac9d170c8c74590749f6f1b4c190806a9f670fec6f24fab8d1a1c127cdc05900aa0fec7a7812d1f553e0e27685089e370c8c78d4d4d8da60c7c6a649138ca6244c2658f2e9eff016402b80531b063edc11d8fe29ef7016402b805307f210146c149138ca619644894969918608844b44f79846a08dc6d14f759a6e04ac68b4f6580ae01540298f651a6604dc7374f6580ae014c098812b1a253d8e29c853d121524ee49d8221116538ce1918e329e5f22f4110895a9c6738cc78dc0bd0172015478d8f2f026216ec79a4f2f817a02e42dd906e9e3702f405c80530b7636d2776cdb3025e34e2719ce8b1c653a7e74d8e9f1a3201540298ea1824e34e274fc0551d36014c6b14e9b9d3604b40998e729d373a7c0948ef49d1702f405c85ba9cb704a47984e339c660c8c72d4e3b80aa014c6a38d6d024e349a719c0b9017a16ec74580551d360c8c7198e3b0b72231a74dc0bd0176189434d90ae9d171b9c214906a9cb72ee48354e4b92d61fa271dc0bd0176016402b86d10d32193a719c6d300d538b60af819098af315c89b4e2b825a04cc73d4e2980ae014c6ee9003046e3f4a711c01f001e1c1417682e90c2a1b1c5f085190d1e0f4270cc239046e3f02489c8a90442244a6a8c68d041e32a665482e69a9b015c02a82d3062d332611b8ddc98eb17c43264c57a27a1fa25dcc0bd0156139a5cdc42f00cd259e00a822a929b06dc08f48cb807a232a4a3c04123191ed600b801f004a00ac85c85168f431274232844b07521e843da43e989720fa249fc637204d24e67cd82391f2d24ce159828305991a7605880af0d3923c62428459871611623a8c0f702ee05422bcc57922c1001e0fb822a80070cbc1348003029e000400388e880071d448cf876d0e6220e4001808082ab15b40aa48e9853e3322473c3670679238e15282229197037403141cf839e178a462c823100e19b23f0c8070fc122de02a811f00420312452c057045a008c06248918de61c12447c3a3111b17ac2ff488783663312432c6770b422194356880b0cd9220e8af82bd0d2921962d08c8f0d2d216e2f889328f7b19fc2f587bd0cd91cce16c82ea8d2f16242d0856e888717b433644418d1e025c14b421d87620f0c01641c38026070a0a6c0450141016e237826d029a1c4402d88cb043a231422085e90cfe01d403c8ce30bfe07fc14c868f05ce22c435d83a1074a1bb44568555116d11060a6805b043a231433f87110fee206423780b501660d8c11ec379057e1a8a10ece3504d9086682d8db907ee418a02dd0e908de02d402d80b300f201dc08c8f1b1dde0cbc1b18f28829b09b40a68e350cb905b608a8600829b02d423780b70d2e41e208ac7f910350446368806b8e221baa02dc8f704da38d4478867f00d607fc452826308de43a403a80790bd618043ff87670222118c3478297057e08f4120821d0432016c08a8f1b1c2a3004399881e822b0464452411184da38d4478807b21d211bc45280b5004608ac054801121fa044401288df088a239c7be88e307aa0e9408c8f2a82233cbc7f78daf029a05b40968bb880d7216c452826d08de43a405a80a900f601d4035801100f2008c03b82990d1e08ac87e88df11ee044417386c70b0a239c2228fef046e36ba088cfcb1f6a38ec7838d750886110410e8219022a0444064802f235109be0c1910c84db09bc44188ff08de1b7443286cb110e38b441687f1110e02d4054807500f20b341628e4b04da403a432c88f11d23934432858f0b322232447c5910b1222364718f7d11cd111e89e852884df11bc8748447111a1c4c726826f1272223c49f86ec911f217c03d80770aa6223c276810b02323dc47358e790b3a15b42c18890927f02dc05a80b30da21a741b1834f2099) (ReplayFast.packedGroup 6 0x130e6bb836f1b410c6e0f2812b00a61e9c267822303ca0fc40938d6b0636370c1f98dd91bc22ee430185da8637014c0f281271ad6015c6c387a7099e0fc44638dd909860dcc1b38dbb05e21c141f8805700aa416c28a8e230d721b1c18d44c387e207942678053024e35ac46387a7017a02e41b984c30bb9231e02987a7215e360a267c1e500a6133c4638129025636ca463c4cf044601540298d3907fa3cca267c1e5043e014c11183f100aa133c69c83fb1d82396a267c1e50252231c029821f04460fc426783f31d8236c2463c05303ca04a41f8821f1d8236c4176800f07e2007c0f281291a9a185c1e8801d118e1a3c10a48c780a6087c04283ef00ae014c0f281291b02087c04280550e0a0db41888da905e2388a42cc34d21dd088e42c822303ca015402c81291e592166463822307e201641b7885919ca3a7c81b84051b3a40d274fcce510b2231c11183f11b3a08e47554d9da15e3672672c3f110b2088c463836f1d3e2e8c6724ee1817202ac00781db0136123c8734e9f86de016402b8dada00208e481c4859918e088c02c83f110b2444c7608d8e90b3088c0f288c71b5a04a402c805510b23d326d6c3f11b5a180e19186029b5b0fc46cec0bd0156139c02c80530f2e176a6c7d089080242526c1c0bd0156176c27348c78446231c74f4d67899621c2672d0f900b23dfc11b8fc4918f088c09981e48ba705e42e9471780e2078c38b45d38196020a111c1e500a6016402a8d3f044604ac6e744c38e0a149482d422380a601642e98dcd0986079402a8d3f1b5a1e5c1f8801f001e046409381171ace17642e78dd11dc21c14111868f0d1a0f443318e7a8447128402b805900a6360c463822305420aa467242239b3a015c02c80531b0602ec024801d239a47f41118d8e9b3b02ec02c8053003a01c46c7c25b1b1d231e02c805301b60dbc6ce422383c60a941f882230c4a19844634ee180a601642ec879707e21b9c2a990171cf5174e261805300b2015469f81e50ba6049c6b345d380a6016402a8d3f0ba6175c6e8851f1b9d3b3630d84cd8d861462261c05300b236b4029805907e23d8c6e783230ac107961f880bd01560794273805d099a130a6b2c05900a635946b483f31acd39ee02c80531ba60dc66e383f31bb9079602e84cd06e2079402c80531cf63b3468f80530986175c6b786e70baa3ae41f88eaf8e0a16747574ecd9cf60174266837100b2014c6d68dab1ac60fcc2eb8db09cf701740f28e7b00a601646d680550a4e34e273dc05d00b2014c68f81e50b3a07141b8805d1d9a0fc40298d291cf63aba613c2a1184d3b5e02a80531a7a0fcc6a1493787e224da766c1e51d72439a261c0530986348a75cc05500a6149c3b04eaf8e06180c2f1464f8c9e1b6a73dc0530dce34a2613c2a51b1923c61f8805500a61d8469e83f31a8635242ea86e70e0a180e05e80ab209113361f884cd03ca23c405e80ab00aa180c1fd84e30a4e39ea327cc271065180e02988f103ca01542938d0a899b07944788371099a180c293864e9a3b08e46fa464f80a61d3c1f880551d9a39ea301c4cd1a3a0fc41b886030c9e014c3a783f117721b9c7578eb91d633b845db4eaf80ae08e4758464f817a02ac327460380a602f405584e71a4513360f288f1094e347402983fb1a523abc0298ed70c2e344426686029daf01b40398cf9090a3482301c05300ae344c0ef901500aa342c0d58049239a47f476b8223046a0bc43014ed7817a02ec02986250d3634aa757c8f107f634740298d2906e21b9c7bd48f19a3a0dc402c80531a3e3b5c37380571d5e0fc447886629f971c1437285629a3b34741f88053010a0dc405e80ab09ce3b368578bd89d83175c5dc4d1d80b2014c68c8ec107f63b0a1b8cecd1f960dc468e83fd205608e475d502b80ae3aca7e5c05900ae3abc1b880591d6e08e468e4f9b847240aa768c0bd003e4b2c1b3800a9a3b0fc402c80530e9e347c69283f51a3a42bc7684edf87e23d8a768c0bd0156439c2734ecd80b23b3476f8ed3080a3b4276fc3fd07f63b7a766c05900a63f2c68f4371a0ea0fc405e80ab00b2015402983711f363b346d68d391b660fd46d584e7215e176c8614ecd9f3641d41f880bd0156016402a84e71d9a417c0988f2c9d9b3e6c1f8805507ee0ff482a90af0bb63b327cdc05921c23e6c1fe83fb20d13e6e82f840520b90dc60f283711f35444e8448403212d44361fb83fd21213e6e2ce836f0bc23e6a881c3fd22053e6e1f88bb91f3644347b1805500a6149c6a2510d80aa0fec1fe8fad9f5a04b47a94f9b87e22ee402c910d1ec63e6c849510d80b201540298dcf0a3e34fa881c3fb214542be05e80ab215d43e615f82391efd034608b80d09b4308d46d050efa2aa1b72870c05900a636b46d983f91b61430e0978d629afb015c02982a1053e35f285ec26904e635c2857c48909c541d605e8053003e4b2c02f49379246246c1d08936a0d7162c88a505b803e003c1e9868b079d4126271868b0cc5405e00f800f07a61cb41e7500f87e215827ffc6db1ffb25ac4154f7b87e2198a755c05900ae3ffc7bd8ffc92d34254202909683cb079402c805300ba347a478c617046e3aaa0f2c05d03c9149664e85bc83cf185c68841e580a6349c1f881e504363d8c2b08d2483cb014c02b8d1300aa342c68c80bd0092)) (q (ReplayFast.packedGroup 6 0x207a614c06f00e630cc0388c29250230f23d6c6f10de605ac01491a501824b240dc800a8f2f02e402980590f2e1bc405e8eb90b7a1eb22bcc1bb0af12fc60dd8bf08fbb0acc3ee4d8f890e0a246c7809d002a005c12d80c308b5367e0af85829b3b057c2c086c70685365e3818d7e9b1f02bc058825b0056116a6c4c4b71809361626485c69b070afc1be4d7f8aa217726bec1d70bc535ee0af88929aef07ac1154d6d8eea09e26b3c39b0a2535962a889149a7b080c343895c9a030ab41184cfd83d608ba610cc210db533963538cd90db5309e16a833e91c7078c47149cf8b16273a5fcc6770d0219fc5a34b9d8d0629224e7c5990b2e273a5cace5d1f11180e3018e371ed525a61fd8d8e92770d0c13f8828901f24ec6ee880f1bc124ee88189688af3041c2bc491f81ba2fe247ac98b13260e944c648f183da0852449c4f50b0121c62c79156908717e4016479f87122e92372c38508ca112a34fc63107d11a560f988f48d2703945cd45db81fe464a2eac69301861a522e8c70910a21df440282f30d5e18aa267c04501310ea624f838307fe11cc01c80cf0a6614e41d4879f09a1130e29985390a7e2d7218dc0e71735088e03380650162079600b83e683571a142ff417d8d0a434a068c0bd015601541f8822301a205f40d583fd07f63d4c273817d01a2088c0f2805503560ff418d837182663bf218dc3f103560ff402a83fb1ea60fdc7a390af00a61d842ed41ab80aa014c1f88d4507f20fd46a18d3d215e3b7c0d5851d1a8d06ae02a80530ec217420bec05500a60344267822307e2015c18d817d06e234cc6978ec103560dbc49d8d371746130a1b8c3f1017a02ac27383f107f60154029876100ae06ac7898f5717461b9c7588f09046a3c820bec31b00aa014c0688761099e088c1f8805702fa0fec5dc8f131eae1b9c75882391e4105f60f280d100aa014c0be8cfb02f2071418d83f1017a02ac0cb8d6709ce350a0bec05301a201545ce831b0a561d84267822303ca0fc47e081ab1a8624ec26586e71d62258c69b85d506e221c40bd817d0db620b434f87f08bab24ec029805500ae34cc1f8801f001e0f4430b84c3846a34c21b8c05301a201541f884cf06363f046a1893b0dce1d847588d370996025c16288928637034411181e507e20c6c1b883f70baa175c02a80530ec21c1485781331ded0dc618d805500a603443b084cf04460dc45ec43d78ada35021b8c3f1215e23c218dc0d1099e088c1f881ab063624ec373871701a20154029876121cd0c6e11180d100aa133c1fd8f570dce0344111805507f63d5c1f880530ec2133c18d8eb11e410c6e068805504460fec02b82391e2506ae02a8ed707ee0fec7a240d183ca04a411180d106360794267812706e2014c0d58d650b9e0f5c1f985271b890f5e2e780530a4e376a0d5c1ab10860fc402984bf0bae17542e68d6d1d5e0f5a1b8d00f03570fc402986e706e212fc1eb40d183ca049c18d84cf03ca034437281e502520fc426781ab06362e8c76080d100ae014c2618d849227162c27785088dcb0fc405e80ab00a604a46b490af09ce210c5ec41ab81a20c6c0f281ab02521b92421c0531da21da2372c3f107af014c6ee8ec11add06ae09381e481a30794093822307f60fc418d84cf01a206ac1eb8b9512250f5e0558053003e003c768837307ae0f4438286130d1a027468443d786de3b4402b8053001e0074382848f0d1e34046828507046a33fa0d5c0d104460fec1f8831b099e014c0d58ed10bb21b941eb8d088dcb1b9c37287178c26198a372ced10e090f5e0eb8ee083570fc41fd805700a6007c0078d5f0ed2244c3738eb11ac206ac1e88617046a35720d5c05307f633f424283f112261b9c25f8663225a157a068c22307f612fc1f8831b03ca03d4267803510860f5c372855301a2244c0d5912d0cc506ae029876900ae357c1f8801f001e0f4430986171aba08d45db8d6081a30fc400f800f1da217642e780d107a23a8c02985271f6503462e780cf00fa01b424f83fb097e0fc405d805700a6012400e8463092a1a3c12d80d11b12375c6cb8fb3070e0a9438b81ab24a50346036805700a601245d1836f01a235fc6d28d9f1b1a309c0d5838719c9034602980491afa42f406846e587e2007c007801d0dca3b441b9836f0e0a247c1e8868f0a0e2e841fd805700a6222a48fc3fb00ae014c3098619111736246d382351af51b961fd83f100a6007c007876912261b9c37283d10c26222a372c4bf225a247a1ebc31b0446133c42180bd003e4b2c6bb83d7078a1c143728373123f0fec7bd891287af0f5c48f488b801e0fc400f83d100fa014c48986171d62357414d8d6104e6224c262888a9aef02f400f848308b50f5e111831b07f602f400f83d71226367422d43d78636088c267801f07e2003c6bb83d10c261c4c00f80bd07ad35de421801f017a4b2c1f883c522323982421c07d07f60fc405e805700a6007c00783cf20b635dc9658d831b421b9c4218d9d1abe357475882351ac1367600f80bd259636726d0c3f107f6416c00f80bd00fa35dc965800f079e360c4898d9d8bb239826c1c3f11f9535de1f884bf003e003c1e7905b0929331e66385ca9a9b15942da491f898e132c48f4ce58e2e494a463cc010eda40c227fc4ff0d91180e0bc81711c5d0c6e0f281290635) (q (ReplayFast.packedGroup 6 0xe7c26285412292244a94dc7df0f9a244a410c7ef10414a662d08706a52b49ac949c04503294a46279859f226d4a3e10e861aa5170bf419e52898786187a942c2c5146d4a0e93f86a2a50307ac326527f92d6205a93dc819102e465485f8c91182549e6381837ea4e312cc22d51f1828647c2937c1ed245d499e2f8861ea2fb090c8be501588d21a9259acb3524cd1a5e2d090150d2d49b68e0801524d706440ca80df013949a627790c8879f005401583cea4cf499c2c985891651499e595858d169d494692888290c3932ae2f88caaa4c72c042c98b0ea427484c33d867d1469483e277920ea4b3496433d867d146d49665a0868914b549062fa85f324812e7633b8b9ca0271b2c2f690130db5024e345801701260f2481a5255858a4832928c6c50bea4702926c5910b162dba91acb6f09de2d7289dc0b32275406e25985ba8a7701d403d80a9016e406a29ac53b0a5a14dc29a4f9ba4660cf229dc53b0a623e6a916c58916a914ee5ae853b161d422e1f3864a9f8b01dc01191c09f3714bc5904d7b9fe63e6c6d945358a6a2c5248cd13106b2055c48bc11f0621241e4648fc51af60f2c1df83b7078a0b547b482eb041648d492081c501a2240c48b890b1232241c2c98445211535ee27a8d7b02be1614259922ca49717b43374fc5991a23247e2524780a6016405580bd248d3f167e285191ed21b1c27b84f905d60ba4871820b042602ac05d809d04b6239c0cb524789ca10d28c8c2ab23213f16345851b0a3215847b486c309ee13e4635861b085212447e290e2a48b0cfc1a080792465490e03b807906814906919802d246f056c8e052359ed2065c0c8909d02b602ac016523385c20b8c01641fd8bea07f281ad035092d48be155825aa45b0f14915c38b08b548962228864a3ab19dc8ea4ca18bda328438452238cee1a0c52951ef8cee47ba90ed21d0cf619f451f521d94ce1a245a6521b83a60df2909ca530d122ce2908c44521aa1c243368243069a1ab41a081432191483666d86dca4171934324920589720f9a89dc0bf038244ea8ffc68b10b547ee34588909eab13247aa51f9991e15ba8f9c5a70e0d15d60a18574a3e307140c851ef8d06299a8f4c5910b122d4a8f0c5a322b1477e2ca859313ad475e0e386648faf1f7c3eb9136a3ab1a043418a3ca3a71f5c3ef51cf8d0619fc52f51c98b2a16244f645778aee2db28e3d1c70b1a16245a151c796de164c59d51c58daa17e436451c3a3862dbc2c789f6a38716242ca89eea3830d0c19f82b504b546ee92086daa36f0e6c28c51b384aa0a628d8d1b113b2164c4fb51b18b3616545a151ada35a164c2ca89d2a35b2cf42cd89f0a35713d4023851898cb1c2c0a18c649d733ae422151a79482162452151a1a34216242c789dca3432d3c2ca89da99bf19e466f888c9017202c221519b8d0e1fc2437c88d10de1ff28c2c5992309466635d822b0ca1464e1d283a3161146362c5859116d946162c5859113cd329e2778ca6a3070e9464951818406434a59ac58b0b2e164459a517f81be02628bec2cf068545c611a8df0a21b44343fe516985b6318c1ac86d306421a54189515b8b461c1a4d2c5911349455e3e3882a98bb188c30e83c918b9329e3678ca699233244384515582321f4c3a4813aa267010c0504a398cf228e2898c2db06b20cfa897d12f0d0e1a1451e512f94be1a245a34a398cfa19ec51c418b8dfa01fc3ac818a84f71dd413d49d193a244bc4e6859313b944be2ca859b165527462cb85910b322742890c9e50b362cca88cc4a90bb9445633d86791691444e86886daa21b1f4428745fb99261e121cbc3970bf5440e27e81630b0143e62d18664a1c30e44258845aa18710c40208438a17b17ac33c90afa2161802462c5eb0cf22312844c53d164d41d61b790fd010941760a48b78a0b712a427350558da21942824c149138d40e62d391e4a06f21742e35035a59212a424c43c7878e1462818c80d0ff22232815c0d1123140860688916a02f009c014826101864b2280ad23b18c130c633f8c30a01f132c350500189b603127e2c01f1f893f2e0ab81929f8b02f49644fc189ce03b40c94c9b8bda209464d4f898fa21ff27bfd0dd03a93dee1cb838b0c3530866108c329d5f3abc428485b8776216a7b8c3151ed706dc07f81669ec703b42734cc78996331a7a6d1951e8b20643504ce399c61a8c11a862a9e5b046479c4f2189de1a5a789cb830b422de2676cced1b651fa63ed87e89def042c8ad4ee1835e0df276fc2cb053513a627486da9daf0f743144ed187761882760cc131d73201c42987089d630f24108c2110c413abe41786dc9d5719fc8a74e9f8bd6434a733c6e30c0139762a08543164d396e06888669c6f034448246738d9a19ca717c4cb0d4d388e0f982b304c1174611085d097cb2f9438446738cf219ca6edc7e7182519ce2f586729baf19fc5c440038546000a5e2c1a517891e861c287a091d303344744dc5895a4082004c0d5001125a625f896890e30d1c4384da5a21a444a0aac1a702a9223e33c888e9983038c6604ba7819e2e9a675c0ef19d536861578e6698ab13b47b84bff806a2ffa2bbc4f30aed20e615388388dcb127437245d3806a174a61ec1b1023d253607f894c986719dc221494f8b22253a426c58b18a9207e071884c81fb039c07e40c98192) (ReplayFast.packedGroup 6 0x57c19f4be7a57a05b45f3918121a3152c5214be7a57a19e45f390d0a573169c95c52c18766146295fc04707a200ac10a52bd85d620a40af88c902da07fc5b78b83217a169c85b47d98fb214a295dceaf0e0d4ae6416882b2476319685f8c650ae14ade956921ea56b090c8ca927ea30317ac33c9180a4f7444c30050c1a182489a223c4471055307627a927a82db0ba417581ff1052057c0b6831d256a20a40a18c1ca56b153c95a86870a9e1b6c415913d256e2aa489bc5a321a61ab489b52b78a9e434295aca53256719e48684c1d8a6e30720b6c2eb1052050c17488c9063a05b495987d715754ace414814311924acc3eb8a12a5671624133416d919242f4175882902be07fc52a8b790bd605b291bc1ff190d246616a9237123109061628240a17b1a1c33c8a669233318c18e869512312fee5fd84d08e4b1c9436d42678d0e1b3413387f1104e42f440c87e70d46099493f5031a06249fa958c20321a1231e14f88c6a1a31b6c86890d6a3f31fdc5f390d690df046443750b389e621be8fc85708ecf1ffc3b390b28a9319e41d1854910dd4abe3488890a46f009c91b52ad82860642955c6f904cf080c86b811504cd4a9e6518121004e4a8617191c0a16f1c1c8f190d69ccf465c38642718b1214e482190b684cf17ac351826704e2399c93f416d82da28a294fc1291e45473e33b91cea50b392c2e452838b22469a93fc5eb0cdd49ee0af8c5f0b0a44ec80d510ba216223293ac455246549b62c8858916a1496608c805d027e172c91ac7490fe5489608a86a6a4270e8c65350f5904617ac87a52118bda483e110862aa3f3474c294500189a640028b4c1d522cb1f843364f898a1a3e24446512f871e0f4251cca39225d457608c8a9a8faf13cc2cf87d7243d446e36690bc9cf73e243034e5d85aa0c8c9504c618576001a62bc59d21dd13162628c2185aa057c4149111184e057c1b38190969f0d34617485b9042171a34bcc570b8d193e06084e48aef0d341218c2e8a9b474c85b44c58aee1a2c262885b07761a5c2a6864f14b6241e34192548c9f241c33b911b0d16495452c854b1842193c21e91648aef1a5c92c854d0aee495452645778d2e4964483854d05aa2d3c5ad8a5b16820b142a586db19ca305c41687df0f960bac489882908ca050c2bb4b4f8d2e496416a89071cf6153434b9259169e152c60b4b4f8fbe203440d88512422483a34bcc61098a15344838697169e294c91192548d2f1a2c42d86972446397492a8a409cbb488c16a85430db620b4419882b232a1c8c85f8ca11452294234bc68b077616849528b9d0d2d3186483854d23aa39748ae8a4118c22ca28aec54324aa4a1451a500f824e172272ecb4f0a9931862a78a2a969f16843b9c54f1ffd15362a6877317062db416a916906462ac417385b31052169c08c8ca31e691dce2a6877323f61c445338b790b4247bc94147738a9a232416a8b790b42241c5b38b4d23d213242a2926d18c11536262854d0ee62dbc16a86590e2245a41918aa30dd60b9c3688829023217546518f388ee71534262877323f61a2c42d871114aa39745bb47738a9a484c4648b3b14aa132416292250d491536262854d0ee61a2c42d8b4f14ba2e0472ec2d50cfa38be16286a310324a7c40b4b4f8e2247ea3b9c54d120e2cd44648b43246a11142d391f88a9b13142a691fb0e2247bc34583bb0b421a5e432843d24fe124425f86a08a9b241c46492a70b420b542c4926d24e91506259845c898b241c464854d098a15045b68b531636294c72e86db10661c8c9118e2e8a8313142a682d5120e150458f8b5b14b6151c36d8c17105a1dcc3e58913073e2d0417482eb23f60dcc1b481ff032e30bc03e8683058a090c13b45418b121684952915d162513162a688c9120e2d9c5938b79170616442a085a10989153634b927b120e153458b8a4d169e19f42a392aa94530b14351454d920e15345144e2f858a38ba2a6d2230a9a1b6c4198723201d28a65148b0d0cfa150c955c6db25530b1466d52858992193a93dc6971192295458e8b6f0cfa403c912c5a324fd3166254845c945713243f4c2c519c91a5e48386970fd21a2c62c86771456446e92a8a42945728ac33b8547182e1f7c40d916f0d421b6c1a684bf105a309c3e58143122649040ea4a2b8cee49545154c598b1216849528b9d22ba4a0c51347e985aa241c59a87e924b2316473dca431cf62caa62cd2592236151c60b881b0a8e483c1cf8c591225483e94286a2a237496416a8b05145639ee22282c524f61a8a3f4c5a122ba241c952922516011a5e46491ef0d2e297416286a30b4e49fa34bd1ef0b424aa4265912a8a8316248fd868b05aa452448385411cf61a5c21e87e90736185c48991110f920da43ed8c270286483a3f4c5a10b123c6c2488829097e050c2e387e9241d1a5e2a084ef0b121a2c79086970fbe12fc3e682eb1226185c1f984010ac60194248911b1b9d4aa68f78a3125070b1494152a7a44a2cca952c5a10b22150c60b87df10a2483c385925182860d346135241887a0e6c2484e7b8a8216842c882d522923f149288143241e1f7c91d87cd0fd6244c2e3839b080212fc30d8e7b248113162628b4ca54320a4173526da476483c0a1926ca53f465485f8ca0863f0c7c8a9529d8fb615c28a4c21305d51bbe2ad86ee898b)))) (q (q (ReplayFast.packedGroup 6 0x124325865512b2362c32886d5117a257c36e882b217e20cc391882d232a1fdc33f85eb0e121c1c8c08f9d241a19bc3508e0b035a16b4100933181b6231a6c5c0d11216015c02c864b0caa256433f80530bce434c906823b046a362a93fc09717e51c3633c870ca34319e493f4d7d8e2635f28c2d18523413ac63478eb0911b19e44464c6b8d1631aa675c41319d52ffe0658bfea62f1a3498b51878de6461a8cdc6cd233521762e3885d0e154cbe16582c901894cb62c6878ea65715442f0532985b20ba2438c1ff0c0d1d562c784ef0216142c3aa887099ef0ac467b532783b20df2992c6770d022d32991cec51b6604a4799532185360a6416482609dbf022c76f531f80ea01ec24b4da59b4a378298ec0dd0139000e0668002994f162c653531b8266049c69b46418c821b22931c1d7032d2c1693185910b2e2c1298cc6d50c9940ce1e59032a62f17d4104861ca62b13b46395313835e4582988c5a70b462dba987c02d02b64912986cfd51bc208dc80352df84264b7a94dd29b1e414c2e1698cae9657153c5954275848e09d2750c53914b93a6e74d8d631d423462903d2070f294c261db84f70a314c1e03b807906854c169828b5d0b262cca982c5910b2e2d0a97bc07b25ed3efe0e0833e9c93056c0ca4e3f9c7e4044727826b1f8d38fe71f826504e6392271fce3f04d23efa981c5910b9539760ae8e5ca6030aac12e52ff8082019297ec34d02452e9e01c8ba6a5f707b412f52f986ce309a97bc38b00594bd622f85f307161882979c3711d4a3494978c12d1cf94bbe1108b58a5db0af41b143719ad60dc46a24d6b824e04a46b542b5856a0982975c34f157d461e01580270de245848c380c125d34b2c0054bd3862e2f4c189501ba0361612973c34524414b9622a8490a5c313f40ae92e125c749c42c252e18afe160422d815d221d3f8627984ed16a93b267f08ec8a5bf4b4417452dd8daa3fec3644fb58b462bd270cc7e70cdd366e1c492d09aeb366c6ba8e191f69429e18b909982061b227d9d0991f66429a968c2d705b200b2819c3b725a53fee16e8ffa907b011441e4d9ba5a2366a7fdc2df005936f68198dbd04723fea96ccd490a4e374a96bc2bb04594b562ce857ea5a71ccc17582d700594b4611d82351b0140b66db902d04723fda967c20f05354af604b84949fc33cf40948dba9b373f8470c8d9aa56b05642c252af8b4e2b62953c6d305be0c4a93ac221170140e62c69038a3a7022c0c94e5d89fa16026cfc681229d2ec61ad8bb089ab09240b6852b0e26075c2f08e5d0bca135416a8d9f0b7944d625b8438a20f14cc88350d78a66435a883c53d1625435e29e8b14a18730b4617500589e611142c685a72426474c2b74c578d8e0f1c0af8c569f8b10e486190fc911303444444d8382be161262bc6c71efa49d42c24c178cc6191a460c38907d51c362f5866c849309240b686f305aa3f1417482eb1052055c0af81d711921c4c8e787051232065c9538043042a07b419e834d0d22123c28d900518ae15441a681970086085400e81ff0d222e84802808d0b3a16f45d584b70c961c2c42787f70e1a299c69e8b8a8fbf401c81e82391bc11c3686b91e30e19092648c8d8302da1c4c12486f305aa1c143488d9f255e23042c584ef182e1f7c38981d70322065c0a19107200923065298aa90db620b441587f7227a44d458d83a3118144d638984d9226a35f2957ca9f16a64ab636d882b227a484e2d392129b0705b438981d7049219e48b78cdb069a360a954c1191e6544d62ce84ed2269336e66d86daa42713cc89a424985aa09225f3c3a517cd40ee2c59212a00b1c1424685e299ab1c4c66a4f458fee3d126efd03b200a08e46ef424982da092489dc713255d335634887048493092466a4e5d82ae44ea66acd9f02da075c66a8b6716f2169c48c886f1575335672e84f319a94a7694e882699ab169c85e89192552162c66a52a9954244e608c8c729cbb367c5aa84ed02da1c4c0eb891915560464639859d1afa178426c855e98e71f64383486f8b1613b4956886e84f331cc13c42499b3e39740ab82489e930c8c1bd4249849205b23e2d1bf0f8933562d3870f0e0e050c42792b506851c3e2d384f319aa1c1a124c1d70e1e0c8c1bd837f06b618fc16682491af9367e0af833f06b60d747e2816d02be470489c801d018a114c2d78d9e984330842c5858d166530865aa859716752f9e1d18b0a8fc33cac3738f4889bb137426a80c4898b1f84864416d82da2f9c26288c916fa2dec52b8c1d8cfa49525f3c2d502da13146108c1d257a162452791cf17ce4aa471e52bd97ce1314175854f0b461b6c4158835217e1fbc38585c9069a0714617914d032d4a9e8ba8695185d308648c8c210b6613140b68be70a6e232495e855d254e168c7ac92cf0e1621444178e3ca59f0d341788c2f0d2a401295eca9b254a2a925f3c16d1192131416a82eb1052057c5ba814312321f5e3eb8ab682db0b540b648438bee210a0b6c16d257a2f9c9678a5b0d0e0bac0ff882902be2db448c8ab121a61b74356882d10561fdc89e88c10736146c29585a7226947168e2802ca59f4af433c85eb05d607fc8694be7a57a05b45f38b5b0a961b6c9678b6d231a13bc95c52cf92322ac452d88c902be20a419f92a70aba0b9c1b28119058a3c8a962c34d2587) (q (ReplayFast.packedGroup 6 0x714186819b03961d748f391b507e21d3c03e92630e2600bc1fe808301020d442f088930aa616dc09684a3061606f438b811f01e60542251c689033639fc26e8e7886a3173425681c10a4903e606581810b7e1094186819b03961d748da83f106a203e425185cd1a2a0ff49784d159a4a0f6e0978d0a81f33a0407c81510aca16dc38b85cd1a520ff4771435180a2032c0c085bf084a0c340cd81cb0eba46d43ad83f100da182c44984a30b6e3b2c38b815307b60d443d84d138ada348238bcee70ada3b6a305c5cd037e145427c811e8947014406581810b7e066c0e5875d23ce1d6c212874f038a01b438985e11126154c2db87171a4e3b6401784a30102182c3d8471780a2032c0cd81cb0eb61d3c03684a70f620a7438b8d1b05520a9c6898d2b1a2a24ce0f9863304591c5e065819b03961d748f3802f0102182e131830e89bb15b423689ef02a60d1486c430f853a0714187871706f90c3e0e2863f06ed0c361f8879f0e9e032c03681c50e2616fc6868e8f00960ff474a8e990b9a3a5c0d084a703961d6c3d8936706163a34499837a83030714389816f02e605e4715818107e21e7c943830d17e23a541fe8e8e861b4a1c715818107e21094742816f02e64dec0bc87130a2217349be8e99061604b4735430b80aa06f4420811f05fe0c34185830f06be00840098029214e137430583d0a6ff06840ce8e7ea6fb05bc0bc8e33837225341f8812d1d0238cc2bf847d88fa48aa719d1a502ce22440098029091238ca943ce2b03020714212816f02e64dec0bc87131a1a2fc42a99286a6eb15940b3528797b20fc49ba48e583f22392744c6d90cc53a1e1b180af09c53a160e287131d0a0dea5f8c5e117e21452742c42502de05cc9bd818107e238ac0e2871326fa17842888e851d0e2edc9bc848901860304254857f17ba059c0138013005204141e8833d0d1a096a743c713250d3a160b9817900ba343238bc717176d24ce15182a9054e3a247428e8701de24cc5db537d82de1c4c0e28e2b03020fc4212817326f612b49bc837ca6f71eb439e53798e0a122407784e2a6ef0aa43d8537388161e7a8a8c38709460f7a0c0c179084a1c4c3a781810e093a46341867f145906068a885150aa214ac748867502fe060486c536f815a03042715151838a10940bc817302de1c4c28885e117e2343409c8e949d2305e40b9816f084a07143898e910aa645442f08515267e2fc49b34e919c5612240bc817f030205cc0b781c50e262c2c03f8a31164e48ac9b785e10a2a32745f88b1d088a3a429b7c5110b9a4dba915c4a924554dbe3468b250d9a2c9c9bc85a7163a231421e857e9c5705fc0c08425038a1c4c2f185e50b3a15442a9936f26e619d47159379146201fc58583c526ed4de633a868d26ef2c9436689089c5710940e287130bca178c6c485510aa64dcc0b981791d26253471593758e2e34a29b9c1790e9e439a715c12d1c560fec73b537182ca4d8e00993629d273a3c74983fb1a190cd61688334a6df10940bc81c50e2617943a7852b02fe060461a90d8a6db33cc617536b84b234529b4c1bb02c94cfe0df91f4a6374cfc98d8d16a6cf39ac0968d0ca6cb071474d4425838a1c4c020842501d217942a88064a6c700a41e8516d824e37da212c1c50e2601048b68063084a17925ebc0e917ad0ace0f982b304554d866bb803f015e43f29afc0bf02494d760d88190896347d409080ad0026018a1c8c4b107220b0a2e2c3f90b894d6e026804f05ed4d6635086e50e194d5e2d28706a6ab0aec11851198b5e44642bf5353857e1a9a860c53721814d4627685310e49492633f90d8a1a3292c2a28a5c9b17153c8684c9b9e8a3e7211ec34d103208f2600caef069e2ab22d6c1230b5a48325fec5ad0e112eee66f870d08ca1a822d6c34d0b591dae0d684a117f918a61b083768ad7200442944a5863a454a233c3470fe10cb618e8bba83d31b2c2f686dd02464aec9068907105a20cc0d682c1058e46544008723187e30cc33786290c561a842528051070e08843a08d8b03d2029c1938c9b249215ac233844a83d30cb40f4876b1801258e2f587fb100e258c30052fda5fa0df415f920ca69f1bc43824f4d9e9a19b29a6c04725ed1e1e3c38570a1eb1b3487a49598a62256436d47218e421c2a9a5c68516994d26129816ca68f06bc0b2534583ee08ba9a1c0f7033605429a0c36d0e094cfe099812d1ce11ebe3e587ae9e1704b478548ed8d1a23b2753c6e71e0138ee02a8e3b267e3a9c0968e7ea67f04a40998efea67b1c84913533b82be1b1c19f4d858b26361223fc05900a610d423f9246a11f0fdc84753398b46012299bc5910a8646ea99accd90db94cce09481271add4cc621185189e5f0b3c3c54ce380aa3a024b1d1a103fe090c14a4959905a1f2c7c140498092242e05e80bb0d3116b615f8378809301244b1821b01a2242c02c80550b5a256432c895b9ec2149c84d45ad81a2242c2d6895b00ae257c384834d19c63cbc1918ff899c7015c02a83210621257e2f4867f109e214442987f7100a1c8c67148bd846a1a8a2d6c05900ae195c32540498b5a256c36e882b217e20cc3918801105a465402b80550e0e1c240d6834d120e01241a788bd063a0c42024c04912be362e33b8c330bda19bc350920d094a18ac0f193308b5b0344485805900ae) (ReplayFast.packedGroup 6 0x371e2a5854f16ad36be571854515e9365611d8fd49b233e8c6b181311de909ae0988137027239b2134c26904d6099470942699c1e09a47824d8d9b1643426b9c4f31a4935c677c8daa9ad338fc0a789969ab72e0c2a28b669ab3476c41c4d57808e0f526aac161184d354e7e68ff7046e36da6a7c34303720cf2043ce51010e342249cc9391add352e75e8d2904723ad26a1c10502c9289e5138599131135061fd83f31b8d34d62cc859b165d34ae26485ca8a1713b4298850a8eaf1a2c6954185907e1d5c0c24d2d89de042c285460380f601d403c807700fe391c7138445029223da0a7c603029d34ae1e2931e98f7154463d4d278aa21452692c4450cf645942b748c58d9a2312691c6bb0d8a191a3b7c275048e38643b7477f8aa21dfa690c1291d7d341627985709a071a2c29d83bb263d016e5c6805a99ff340c6908cff04ca3412690c26904d635ca5c6c07900ee2e32681cd031ae209cc6c64c5d8d16317268fc6bb05cd345e345861a98d70f142668c6a9a2b19ec2cd87f09a273bf47538ef49a2334444da8591136134462ca859915b5343601484fb19ef16149b4857e99c3444c4464c5793ca16444fb4bf18b2a16444ef4ba1893212541cd843d0f792e665cc82551f352e66016816324892e5e379815f18ae064c9a0833e92d71a3487342118d1a0f2c10849638bea0824635488ba39227d42c78b6c90130d242ca87f08fb319fc351416982d20dfa3d1c25306791e7633f8ce08f33057c89844818902038c25484e28ebf075c2f0475d8f461e72245c48b18051d6e33c910a8ea31de44134735869e0d1c42547178e12478c7ce47159ef6116a311c2bf12c5182e15c9175045607d417345d384063e722bdc313062e06f4853811e84eb0d1413a41f78d9219440fb857a8b6f09541a14587802a2e5a2bdc2b9061208aa2a3ca7522e6149616b82e689bb1a341078f4089471a3430e446d878a144a22cc4bb19ed10fe9128606884b06ec7df40d79116035c11c82371f91035e7dd823b1fcd034e06980d701b635a21ebc59f224d0d463ec870a861f00f498e430d808632b2185c88f0a8e444a183c34f05a20cca12cc4f3223d091625d920883cf1a2c31141cb8a662d920c0c2b704c105e625583ec82e716844b541538d9e16643f8414f9c063a540b98ea481f705e40bb8f6e81f34cd435340cb8b0e0312043c2391c89020e7768139025a3cca01bc037027204b47914037806e34da017c02f02723c2a01bc12f1b4500be6bc812f1a61006601283d0800310940e28713000204d400c85e50bc2182c97940198002032c2128181006a14042df8127003201b401785cd1b1200dc4a6933f24b603cc041819b03961d7c3a1810c8107355c6a98d5900a2127c17f83031aaa353c0cf82a9231100de065807d038a1c4c2df8d430ec234fc74d849f006e067c0cd8d3b1a5a0d9403b80f10106350423485d30e6a1e6426880d11756352a041ce61096615ec22c4037806a032c0e5875d236a479c041846308d2350425984590aca15ec3a88d2c805f14442a88001019610940c0807d24c600d42df81270032071403687130bc61e7c0178d470ec234fc74d81a100a2129c0e5875d0eb646d48f387b10106020423180371a5a48ac0438d3501f234ec1518d4b263612bc9bc40f983720cec5ee4087854e09a469d8365263500de6a381432686397c1eb402f8aa21c4c0e285e30f3e144400080cb084a060401a85bf003201b44a68e5f005e066c0e5875d0eb646d48f393430e2a020c040808701f201443d880371b5e15b46da40f99ba215b46e54087887e37542538dca806f098c1928809053a091401b8d950ada364201bc259004e07e41838120805f032c212894d0002006401a81810b7e14046ad8d530342072c3af8743021a03cc18e8120803304cc000c1c503021c4c00085e50aa2154c017805d084a06040e280010e2617942a88553005e178c2df80370032342a01bcd231b12347c694849f00a2032c036894d267e496c7499131004e004c01480f30336072c3ae875b236a479c3d8814f01f2021c0408463006e079c1e840f9853a098c122936a803310940c081c500021c4c2f285510b7e032c0ce81cb0eba479c0878d2926ca2e843a786130c2e2edc68880191a2d00be38981c50bc61794295859d00fa498c7ff89ca8003109403e926303021c4c00080f901f600bc0cd81a126fe253474b402f8e26032c212818100fa498c0e2800101f200bc07d85e10aa2154c4e5852b097e16fc0e5875d23ce020c04086890fd103ee09685cd0c1604e473e40f9838a03ec2f08d270aa214443cf8d1f0a4e342c4a68d0d1126397c68989c280030714212807d24c6060438985bf000225345f885530a22173407c937f02a6342c2938d2682a703e40178051129a0fc43a780cb00da072c3ae875b23ce0204131812d1cfe129c71987b1061e3a0207cc94d07e21e7c68f812d1ced00061f8879f038a032c212807d24c6060438985bf061a066c0e5875d236a479c0008d1f005e020c040868901f217844498ed50a56154c2db84dd1d9d03e62e681391da5000606581810b7e1094186819b03961d748f391bf236a03e41a6830b000203ee2e6860b1a2900065cc88931a4e16dc2538d21070e15b4227815102a6112c00080fb08da07ec040430b81f2032c0c085bf084a))) (q (ReplayFast.packedGroup 6 0x79624f83f314ed077e7038e271cd5069e25b82c300564b5c704419b9bee0c0c73c4107833603a467c81071bea381c2578cd3015e49820cdc1071bea381c257819902a237c411c87b319f1054615d86331149041e70384af178603bc158810709c637dc0778bb70d1e0b32083cba319f210a470181e51bed03ce0d08f9e814b03bc5cd40339c02333c07480a4803738240838df101e6381400d8021006637b466e84590c8100ce0198de9002604b40a88cf8820f2ea408340f3806637a407985271bf905566f6836b1bf105460978e031d260192083c19b020b381c080c6331c1103fe0828107053903ce316802907ce00cc6f480f319f2335c20b8e0681e7337420c8be2814b33e4031c12d1bd900ce0198e09057637c400980af056237d411c8d58806738242e281011bf202946f8804f01fe37ac037803301e6004c0108bc10162126c1ef81df1be618b46fe8e090e7212ec25a8e011c0a37fc0d3856d070e1cdc8e68741233e472c053815502a2018c227844b06560cc431383e88c5b12e470445239d0a33e21f4c5230cd2436a1efc63d1c11077e0808df903be37dc17f8dd083bf126c0528df1009e03fc6f5806f00661cdc8cf81df1c11018e24d80b107be1d8c67c83f100c5077e0798027097612d47028dff03be0552080c0ff1bd604040798027069a38241f4919f0c5a12ec25a8e051bfe0554197863a8c5b38242e2c10302022f0c2e2862d1c0d11862c092c887d3382431e80ff1bd606940528df1009e01bc081810100662f0c39b83e9093e12746fe8dff0c720e421f4c0290202040c70480ff1bd606940378033014a37c4027863d0e6e008400d8199093603141f48e051c02118407486419bea104e11c8cf887d32f0c25084a71bfa18e420983e88c7b006c0108199018e06dc06284af1c0118ee6f9833f04c1029670980a4853b18f432286c883bf0c94130419b804e08b2052c027045500ce7048033053a009c499822c814718ec3204033853a382434c8df1054a37cc14e802704c2382425a8dff097237f41c384bb1c0a006c0cd8e01054a37cc1508df5055237e405280a301e600a40098021064a48cc19d8deb0ada05543a68753014e1b946fd893b1bde077c006803319f22fac703419b9c120664257819a9c4f00ac6a68e08844b37e40d48de9034a089270cc199023d32de70c8dec81fb12e40cc82b1053e004407e8e0686331894703842f06312e8e21680ef00cd2e6e15892148f6708d46f787b31c0d079609c8e5e83bb07746fc41bd81d2019a0cccb9b19f206f46f681991bfa03040568e611bd207947234b9b9c0e06646fe8e090c6237dc7228417063106f67288df1196e33e411c8e26836f035406c8e6c833339fc7008e511be2013c0cc80c1017e127c5cd8de9037a06dc0df81b11bf237ac7028ded055201bc06c91cd23963a3467c83fb174614747018e0924e60f7c1c18e07084637ea5d1ce511be22e6c6f481bd1bf20aa40cc81b71bd601bc73f8e01036237b406c804f1d1a33e41fd849f239a472c74a8ba31d2e38225d1c3df046e0e0c6f78df71c0e2e8c6fd4e97818202fc9394e8d9d1a2e6c6f481bf1c0a3a4c28e8e029d2b2e6c6f48e47837e391c7024e93885e381a747d2971be52e6e7478ded025a33e42908e03015a2e6c7034e8f836a149c7024e7f9c0e39fc67c842d1d1b02b40334e859bee0d9468e4e7f9ca237c47038bc31c8a382468e842926de030405684e717661a3c5ec4e79825a37a273bc1f904c139b66f68cdd19f139ae31b822c83cb10640f280629ca339447044e61815a381c0978067085e380a72fc36f1bd939469328e069c8f380c7228cf919ba37b40568e07027233e4033841b0a3a37f2722ce0319ae04e40d88dec9c6709fc1664e2b9c0203bc11d8df49ab343f467c4d4d89720b0a226c1bd02490e1624e8385089933767038e2b196f37c465b82351c4d32de3358dee97c737b40978e0297530aec70449338c66381a34ec1012131104e70084131c0d0a9e008807b015237fc7038063085a380420d80691bf90a7e02980e7018907ce03882a72399066e15082a51bea4b6c6f9411d871e32da034c1f301b2014424e8073023a37d40fa80690336473208ec11d1c0a039c18d90fd1c06004c290925b1bd1047628e831b1c0501a624e838723960f7c31280d900a201cc0fa80691c0a06842e187b10f860a7c08e45c58d363822034c069033706740cd8de9044b25346f5406983ea0144039849d01b2494c8df87b10f860e1c8e583df0c4a089406c849d1c06171466e842700d20a7e34e8e08844b10bc88e8def053e37f411285bf128e019c6fd80ad01623534372429f975218dc8b84225893a1f0c4a38dfb19ba0fcc26841f5853a0a7c1508df31be224cc70441f387e637ec02083f100c9047624f84d117c63372065c1f303d60a4c112822700ae047470080ef019612bc704411d897e07cc0f582931c02127c02882631c3237b406c82990e06065c08e81dd86ca37da08ec1f31be601c40fa81dd004e37e419e837b023a0a9c0b292531ab237aa715ce09057618cc116801521fd389e6fa8e1986de37da08ec19f035206946f68de91bd60c0c08e4e13860637da17ec2fd1bed383e67c90271bab08ec6f74dd1833247d2316c62f0c59372e045819687ef0fdc6e183fb21190fde1f983f71bb1) (q (ReplayFast.packedGroup 6 0x4cdc416882b0f9644f428581270a51022e04580f0972310ec5c884388dcf195c08843039f5e1b9c7d041b5836a0c0a6f7c34f05a24cf2322c6810c8931d62f88c752372191a6f6c2cf104937ae4af87069bd30b448a24c538d9e314a4bdc71312f6319a223c4470db537562c78149253937462cb91829b9f1c2489486a489771b3c25d4d9b823214cc73e472582161c926c8c6f926a60dfa08bc91508fa3102089c117022646a26afc3490d061e3a00dc4af0035357616890f285fb0bf48494b938de213d48d58b929ab3194c7db4d1d8cee336a68ccfa71e7204b46dc462b895e139a0d0c5ed0c55067e0d0819f18751dd61a4807f0b361dd413e469f858a1a7a67cc6cd0d9e2c4267ac67f1e8a2232139c5390a6614f4587426984e609a47084cf38442046417b4cdd855e0b340568c1899af184c32f4ccf8646333a669c1191e51333e17386bb0dd9131622284c50cd933262ca898c996f0d3c5124c5d85a2209262bc81b100a483a5f1c04d009604fa0d4c52d03512f0e2de815f06c52f063888f48975318cc9aa41e78776079a5d1c349068e28925cdc0591b352dae0b2816b037615fa53bc8371e8509ce03e82691e0609cc78c49c3872a0f9a1e7c02700560f3c62e83d2927f037c04f493b8e0e24ce8f1888c91c71c4c44848a580860652154c247055121c61d28f888f670b4c98591c48f57313410782a48edf0ba479882d902411d8e27e84fb21c51d4e59d868914a91d362c485a1208615c239cc7390e9a358411b8f928e9b08ec11a8d5e8e733e3c6ae82391f191c7619d85788e37009c0098214807f00fc032469f8d063f7469e4669868e4362322c4c90d41190633c90f48c7b40347ed82371bcd18ee31d8f911fb2170c7e9463b8c7618f411b8f970b86402a31ecd6f0b86379231dccc9200518e67b3861e83570e940d5462d8be2195494446278db604ec3a388348b8b083464344bb8b3212ea291c599138512ee0858c5288b329742648a3e889f01ec2598cf484e3167c13844138e060de21f4c4d909310f7e7988ec3025236c2198c5a316d50c6699183051ce604dc69c4305826204ac68c4303a22e16ea17ec3f70802373a178c68f09c50b0e122915e8107020c6c842bb89ea327428c852b0736338215bc2d9191509ee1a4868900fe166c13d42a98cee492a153c3b90a350a963468620854313cc95c41b7877e06da0c7c15b06860a140c7429f8b3a1c82112c373185507d61cd843d24fd077e12382d1069e0d1419941dd8a6206a20dec6bb0d721464175839b10e106de2b08514835313b41d285970a11069e1dc8560833b004c935419ba356321a0ccc2072365055610682ea82a3315c2cc859516b9041e01690b925810416347816c820349349168b5c818f1c0c248849701c60262034c68f2579018e34185ed0edd00ce25081ad0f61006e15e8e648013002400d8df105420aa40ee8df4803700240318df9054600cc6fa400980d2006c0808dfd001202c47048e070c6243c2034c01b018e37c40348640818f00240348cf9018e37bc71581011bfa12847028e090c86069a080c2bb1bd20024034849f02a1031e0f58009015e0414116401b8036031c6f8806385fa0aec6f4800900d233e48ba8def0476018a063c01b00d2148a00dc2bb1bd200240348cf90036018a019c06919f2002415d80331bd1006e00d806919f208ec11c80c71bde07ac6f840c7801202bc0348cf9047208ac6f8401b9bf2041c00d8df080c737d4019c0eb00c5006e00d80711be6381c080909e80370aec6f481a90012031c057806919f2012c8e691cb0066066c00d8df51bf608ec7038def127e409c6fe862503c900ce15d8de9006600220a8ccf9199e018a00dc06919f2002405580a900362f0c0cd8df51bee0bec1828dd503d60472083c2bb1bd200240348cf9025a37b40758d1c801300240838df100d2104a083cba91c0e040400480691c1d00266fa8e070012041c6f882ad0c6e077a083c1071c0237d40048059033205540a8849d1c1237fc158807b018905460ce815502a237cc152807100d233e46fb81071c0206dc6fa800900b207d40258199239a47f447182ef1c120ac4062846f06ca490a0cecdf71bea0d9411241559bea18b4004415180d233e411b81bc8013041c00440cb89c612f42734009819637f40fa81991c020a9c6ff81511be601e467992c71be201546f4806919f2055400482a903b905560ce81a902a905466fe81f500d233e470082a71bfe1c6c3d5871d02a237c415288e3053e00241778dd11bd105460658e070332054470442a79c02032c0cc807b258e37c46fe81f51c120ac406280551bd23a3c14fc49f00d233e40db804b1bee0d946fc822505e207cc8fe88e2833732dc034819b19f1032e6fe80c3059a01a467c8199053e0a346f782371be237dc1b78ded033634040658a74853f2f0c5db8df6820f041c70441f58c4a17547044041808243f2034c0691c0d06f66fa8def055638ca07ec2b70c9501a670480691bfa106c34f801700c901a670480691bea07d40de8e01036e33746f682bb1bd20674026849f025e380c217916d25fe44746fd8def01fa47348e5831903c903f60388df3046a37c4319909e80d333746f682a71c1206f47008cdd1bda066407e829f1bfa01a46ff41bd885a06f214fc4b505620a7a15dc01b1c31) (ReplayFast.packedGroup 6 0x1a3c4b88e2b193a498c6858cfb12560e6c436826f10f511861778da90e26016402a805308c21d7c43481191b36246c2f0836f17b233446a3851d1a7d334609b8e2b083e338a5ecc05500a633446a2486980aa014c29f8119106f3514668849386de4bca230cda917b214ac36d882d0f9615443898797017a02e4055801f001e007408c8e150852108c6be85e30e0a20dc347850701320bac24986c717da118241bc0bd0156015400f800f10d2026c22d88369c2b016402b805500a63c5c67482391e4a0dbc7808e8d19c52f666d481190aa2250402b80551c2a2f6478b84291afa21ec0858e6e9c2b15444a0805500a635242148d7d10f6042c6854bd98aa2250402a8239046e2f6479284291ce235f4085887a97b31e5c05d80ab00aa0dbc1668e15097e2f641468e849c2b1c4c2f14da9817602ac02b805500a63a647538ea502323c4469c8239046e3c7c7838f37059a0a2c21484231b5238547988f2b08e624aa753c5cf043d3a9629586db105a1f2c2a880bb0156015c02a805302323c4469c8f37047208dc21484231e3e3c1c6be8f311e560b341458da91c2a11cc4344e9980aa014c18c4e97851a085274ac5331f053a4e36385149b3721ec46889410a66015408c810b1cf9246e3af887b00aa35fc4a0810b1b3521a648d850b10d13a3e02a80531b461ce694f8eba806f04dc0988e70805f1ce401b8139025e00bc11a8d3299a3015c02a8cd11e453a3602a8053024e04cc6a44da780aa014c6d381291e4904362ae850102193a1678484291e1d39fe36385189ccb015c0298e648a3f147c79f486d8b3616344364e79812e1a3c14d452180b2015475d8e710a423ada6fcc6851bf139d616a92c29ce7226c28c49378da21bb2491c923126e2412736c67923f1377e02b80531bbd39ae2c784669ccb08d46c3c23b1b0d377628f8f3c8ae3074c8e9456f812e15942ce86fb0ade15c421e8143259a01a2691c4f50fa931861a28347133125a64b48ddd211e4252326c6c50d761b04363864d18c2348a5f0c04717c1374e1a2834713113506061836292d325a46a08dd2940328041a4899a983f1a2c1e28ecc8dd319641df85550dd21c0c60f438187021a82730c6b90aaa459a45dc6811175142e2cc810b0a151d7623480c88dc71b8c38643ab9f4a3cdc0968db6870714d483842758eee09d201cc47300720fcc1c181e50eba0eaa079c5c301e5397e25293609ca31b343678b609c8b1b642614e2b8aa2146a70dd0b90a31147e70d85270a3e41ea70dd07d0a424202432cb7d171221945ba4de58de21b2453bc4fd09f600b207fc3e301fe00b241bc83714ee386c2398f509b531a3c1f44c03939a27644e78c0285870b0c0054d21838e26f2674d2d91bc9339e6908da897ff43842bf4bf58fba463c189447189fa0422079c49d01b203cc423433983720ce46a1444d81de2ecc25780ca87bf02b406084e6870311c4232866c83c7166c2cb89c0821f196c83840dda24216642cb89d8801b0d2450c40039d86043c44b83df17ea3e0407b806f22a60bb417490e905b2000c8148be919d245cc72b90191fe2078c027800d25460492006c03505b20154131820d25a20e04006872f17fe38aa001c2e905b20f7c8a98003089a4112001c2e905b20bb48a98ec3021e225c1ef8bf51f02391406e8e5702ee000c80c935f19cd391617482d905da454c1ef8ec3041a049405681b121fa39147d043df87be0bb2659cbed05d10f7e659866b07bd0376087804301ba0262659cec31e62049c7d0410f821e32cc723c74b032d39160998db099671dbc08740dd996602bc07080dd205236c48a982e90d8e1aec00382391fe138ce1d692e4821f043c1ef476f8cd60bb2087d153021e1dba715c12503623e82713c0ef09cd389629f8539164138662cb83a5221a06aa709c51d0a3e3cea708c1bb0966458c01492ca9c1f1aec3628648899f125426784909c1338245a4868914c138263438685147d14be85e8a610cfa2e22203c52f224a1ebc2034e07938619423aac1c70a8a1d52702c6cd0cfe119a3adc6cd0eb5006626486a68023004400c4d1b8caa3d02156cd1b026239d2116c22d213e0ab414947878f0e0cd2701cea926663c022a1cacb0a862b3a700c6c505be4a3a595c54b165537fe149909f01ad07e62ce810f0e41060636286bb0d821b1c0fc8e23030219226fec34f244d37461a7870a9b9b1a146e8401b81da006a696c58b1a59343622a8d0c9b8319dc33742758cfa09d212cc58d04b11e7e013879e89ab17f426a42498bfa0922001c1a500050e1623283848ebf1c4c3af4dbf8d1e4d3a6b5c28123213146142914c8e57458c3d6879700ee00a49748da1032e0abc395448b81c6122a437c53310dd300e3678e24962f19e485b4a2b8d1228aa3cfc01325c112160958d6a880b14fc86b44038b2631421ffc5bf25050ff633c903087270e241c9851887f3168c58b43f78f721e7c24a40df81be300a1fac045071612141e842fd85fa0fdc1fe83f907ea370217ec2fd080a100c1ff8dcc880b42142028dbe85fb0bf48434ccf8e22333a213c42d084e3a2a6fdc2b9046137e62c983a50a8617ea274c54f09d24562695c5931a5521762d1885c9bef05b434788909beb04647a94def823237ba6f9c1ed030137c6085814082eb487c0ba8c9e8a5313b42a185910db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321a5ecc1d90bc9027e070809e801f003c70d4bb9801e379207fc00f01fd2ec60078e008037003c00d497b801e25ea3b1c00f0ec51eae00787aa889f003c22743cf801e0f3a0e7c00f039d210e00788428f67003c3d9411d801e04725d5c00f2699029600780a4820f003c0834b99801e2e625cbc00f25b929de0078b96938b003c62649bf801e4db24bfc00f1f3525e6007932e92e3003c9874941801e4bda498c00f25bd24ae0078bb09247003c968491b801e40ca487c00f25a5242e0078ffa920b003c8004903801e48ca10ec00f0439221e007888691f7003c66248ed801e3682470c00f180d0f6600783d891bb003c5d541a3801e068a46bc00f21c5031600780c491a3003c862402d801e00b2466c00f2171230e00790ba916746544014797911a3e741cd81ff0f2d22be2cf91ba915313841e68867961616d44338b209147162c2cb8b02913b1ff43e88e94911316642cb89be910316642c889c490f72f742c148738d1e32fa433c4c921191e166e687848aeb025c93f8195087a15d2291c58b0a45216629585e484eb09d47ce4837a196280a410c68f012e0a62311c7230cfe188c35147ff8b1630c23cbce8b24fe39e4077905a84eb09d43ff4743897e16746be472f868a453a0a6c14d0a311a7699d8d828143028431dc043190d16d658a8be71649124e2e2821e85e32084322421f801e367462f825514ed086e989819683171a2c24c40d18db6336445d40538d3a047a007c00f0646014a02acfbd1b01014e02a80530632034400785530435034606882f1001e155c74c40d183160bc4068890509da087c482800f0e221e5c0eb88670e0a225c33a88d708ff0d1c25d42f1801e086e99c821a8317003c191852b1d3104362f68ed681eb1c44066c6ed017b1aec17440bb990a065a055c20f0d1a24c2040c2f10599015e33f815280931a2c873401f8b3a216200ec71323b1003e007902b001e1e5c068801f003a0124389870501021a3c34690211246337c487401d801e007c71b854b01a2129445485bf0ac6007200fc00f003e012402b88890a9e02ec05582cd058a1584747405781a2003c00f80491c7a20d43f7854f017a02ac02b84e7019a240c1e28e8b23c2396a066ce3d10661c8c3224057801e0344487801f019a129445480491c7a20ac89e86630cfe015c0ff913680af1e5c02b80531aa62edc06b40cd8092153c068800f17721a3c34690211206243c33192b3099207fc714401f81a2003c3cb80bd0156015c02987130e0a02047d5868f003e0bc448786632042240c66f85eb02fa07fc06b8e29051e11942398e62810319d400792551111016633180d6806b16743af401d80aa0464799849317b1003e41b80351ce600d4007805500a6108c18c400f806a01643cb805700a6003c00e902d1aa608541468bbf043d016601a8837077e39ca01ac837006a01640408423017339fc1754081906e09bc02cc837019a02e405e818b0a3213d42da80350f2e016430a870506e64ce471d40598d861ae402c805701021972066c035106e016402b83bf0846145432e86b90d8602064858650806b20dc0c58797017202ac02b805500a6003c00e887308fe035c6a5863b042a098c6d38e8d1272076c1b9816f173e021c01a80cd01021cbc3a1810d01ea352411c8f168c77307c1df924688ff21cc3cb805900a6003c00e836f176e11fc21a83bf1d2e012405e80b900ae014c2dd863a90e702f4055805900a610dc21c83b909c921b66b18db50b8636c223fc0bd017602ac214841d198211fc1668bf309c921a685f8dd0803f02f400f868f08b520de41b818b017a02e4261855d0b764ce46ef836f20dd21861a68e74906f062c2ae818b00aa014c26192f284df3a4c175418b894a062a0eecb9f24c5062e0ee88d10316218413788c30a0f19fc230c1d70e264bf2137c7130f2e02ac00787050d1a1a2c134c09d24c5062e0ee818b04d2118413788c288c309a40ee818b11a21c4c3cb87050d1e22bc46685eb08c222cc2a8853f0bd619fc93d8e6519b511862a5810b1c3109be38987971f5509a618e915305da062c0ee88d1041e230c13488b3112e152c2cc88a3068e4922134c7130f2e015c02985510e0a0a3429f8d7a8317062c38987970e09062e13780bb01560b3423081dd03160c7405d80ab059a1184007816f013207744688881058a042c13488b3115e154403f853f1c9d062e05d80ab059a062c230c05700a6003c00e8d75205a185410a418b863a071433a800f015605bc04c80bb059a234444086cb069209a4457859b031509a644086750f2e02ec02a8053001e0074283868b119a096c67f8269118604c4958426f8cea02ec05582cd03ba1c4c1bf831d11a22204137868b119a4604461426f91020d244688873115d0776389879708c21674137852b0aa2173c38288370db620b43e580bb015630ec62d834d06fa0b34141868f185e237447081dd11d920de2ce89410a43046498a451d922a16f2249c05500a6124a137cda900aa014c08c88371b521c4c3cb80bb015614fc29989410e0a19d413782bf06de0d9416682830bca1a3461784bf12fe25c447d86cd0bd61a9c40c87f718ba22342758d6684df14fc2998941023209bc09b8f6504721482137c7970e261c1433a805700aa014c6998d37044208d416289791a6222746a48655173e) (ReplayFast.packedGroup 6 0xf3427090912146079484b90e1214239b41c2465b8cb617542b190ac8ed70c9445388ab0fb2048c95d86a10546036c3b54737925625fa338c6dd00ae1cdc4168cd90ce22c4441b8153138d20de588882b217e152c384886111451cde02b86dd0df21cdc5888671905642fc416919516461c24383834d0b3a30bc1218671087a31042d38b188e6f1be402b8737145a0d244e3846102d91cde37d80570dba20ac85f88330e4620b48ca8a830e6e271c5918709069a30bc1218dc10d5a1c962a587248e6f098c37c8911121a0c940b7878d0a961c243838cdb0d420d541a980db09421cda3ffc1b322ee076a2dac8810b2a2c3a2b4c34923350fe61a2919a853f169c1fc407d812e064a02bc05700fa2c945438ac90d9a19fc14f89cb068e0aec58e833582320b441a78335228909961a790bf0f02099438543f582324cf219ac77b0e421e0c132c59d04ca0cd214fc05700fa2b2454382d1069e0bd458e8c9d0ac213d428c926307ea046414f8c4085eb04642d3872084cb050c449407d80fa382c13242bb8292163c775407d80fa09942da8a831aa619fc4ce8cff0db64364378882d0b3634c4873919514f61a3c5018a8504fb091c8d0407d80fa015c13285b504fa14ac28a851b183e330435f848f21ce389213ec27d0cfe1b6c86c882d0f060d3c61d92210b3a15a40a181911126075c1fc407d80ae16d4132827d0cfe354c36d90d9105a1dc48b7834d05ea280c03e8d6305762a1217ac05704ca09f46a98f6919c60e6c17a427d9c162a0a132c5b504fa14fc4d68ac50cfe2c1c36d859b19f6342c4168abd0de2465438990cb142a2b1c9598cdb04ca468213ecac50cfe16d402b87ff0a561b6c4168771106e28548b7834d0ac201f6931878b00fa0afc101827c906f2b1446c8ce307363384563478b8e2648a22dac0570b6a1e2c41b897b0a561ffa41bc0570b6a1e2c3ff852b255a2b0415d8ac68fff09bc28d81ff0f391e2e7058ac48b6b015c53483451406354c4568ce307362a0c17acce11509015e67c8057164a2a1c5648b15069e2c9c27687090bd6317442740578f1616d417a8cf900ae29fc3ff8b1114fa0d3c33f8be513820c1c39a81e30b2a2c045878713162636fc1238a268fff1e2c2da853100af1ffc36d882d105642fc41b80571b4e29f202bc6db105a25ec02b48379622271c66c815280af015c4ce47ff958a2afc4d6867f0b3243623c5c4050f1616d43ff88371c1629f241bc67f21b216444bd846115011e2e2da8ac5157e152c33f90d90b22118456145b58b6a1e2c564834713951e2e2da878b106e0d1c4e0854b12f520de5628abf135a29fc3c283490db62af450a88330d1e188c56345b585ea16d45648405068a28c4543834f164a2c5441b8b250ac622a43478b270e122c363118852906f1bec37c87131b7e2f9c649884f0e1116d617a85b5106e14ac6da834f006a14d241bc7ff0db620b43fb834512f61bc46d08a03106e1c4c3cb8a848fff25ec54145b5958a2afc2a586fb0db61e144168abd0fee148c56382670f2e2852291c6f908c10bd617a8523150e2b244e5834f068e3572291c7ff05ea148c67c85b5186236746d4854b161a270433f81491dd536a62a58b109b3b0bd43ff8db50b6930c67558ac48b6b148c2da8b0721b21b6c1a7882d0f060cd433f8d9c960f492456247ff85ea1ffc53f83470a96270253fc54b157d1ffe17a878b12f60bd436d882d0f962afc4d68d2d15811e2e534834713390bd667c82f50ffe2c545928a8715922c7433f82d109de162c413878b0bd62c9a3ffc2f50ffe14ac29a875f0b3a36d46ef90ee8fff33e42da86db11461ffc4bdc34f22dd1ffe55f87ff1581228e416923b0f962c4458c858b09de244c86c88a3073615d474845b599f22a0c5838c308adf075c726897b0ebd0bd637d8a7f162a2c945438ac9163a0d3c1a282d109de28c4384884f10a21f2c91d85b50efa0bd46d8856f17ce04ac28645b5962a13bc59286fb0df248ec649839b0aea16d253fc6dd105a20ac85f8da9024629fc6da8ddf8a964baa6dac54b14f929fe53f834f24761bec37c8abf1582324c6e684ef07362af42ba8a1504ce2b1a6d8c52b0ebe14d201ac03521dd29fe91d86fb0df229f45348a7f1b42324c1a284ef073615d45014da9958a2a0c6d3c34f0e1136768248b188a47148c6ce89c09abb33e458a8b25150e2b2458e89cb0a4619fc6ae4cff99fe4922583ca7d0b1629fa451c82f105a33e458387f111462c349968b009b4329f43c28a7a9b3b16642c78b0c9b371b3487d47678ece34f26c1c595229d359e02388cc9ac72a042c48a7e9aa714fc5434d4782323cda69fc7f50fce46823cec39b0f3934de36385129a6326742ca8a809a1726b42ca8ac299ff26742c78a7e99f726b42c78ac099c7146405c84f909ee0834103802c99b319fc33b8b2299a319341744cc5836247d2583c6810cfe2c1a660cc9d0a2a13e410d44699982331423484651ca5331682884731ca9330672b906508d6414a10dc21b0329307e64e85150a3613e427b83d1183e011410d4bf385aa2fcc6434107812e06540ad8f690b8a321c103810698bf081c4664c4d8db620b43fb82d505d607fc303839b0ac2146a60fd29307a10f5e2c483d6980f1b0c3638e068acf159c3d04bf39ed2432c1068207225e003a5eec1670e36)) (q (ReplayFast.packedGroup 6 0x1a272ac2ed17c239ca729cb310b262d6a544ca8913f12e1657b878515a90f765c283dd1645394608c8e3c9c9f47d4651935c9c7b3d6c431d1f5096206c47718de102663ec23d5c67d1011124e39987ab054a1b140aa43c78d8e0f1a064c6d90191087e431821e879f218c249402380460f3a1ebc53707ad07a633b81e89237246c71dcf69160d2fc67b48bf09c6f1c4c8a04ae59ed22b923cfc0290f3d2a062f98a809c531b2c7284e1b89ee4b02089c67f26b101360268112937f24ac4df48718d0a21c2262c6771e990b8e33d84c4831f0b8c0c743cf802a0f3a692c58d1a49072e29f81ca91cb46744724c9b8cfe326a3d5ce350f552e669218b98926324c41764e198cfe19dc55a49b186922922006c9b1068e00324d8c9b1068a263270ad3290241381e7038349068a26ea707c3471309381e5118347132d38062f58e0092373da448d4e0189da3cbc7364de985422d4a544c9d70f0a278a1d0c3a3074204645444d898d8e3622676c4e119d9379636e86231065377e0aa912e9bab34544944dcb9ed236d605c8bd905d536c60948f5a9b532d6c2ca89e29b4307fc8db86069b3b16242ca89e8952f2a5c2cc858b13452a5e54b858f1341362696083c69ae7269c2c78aa49ac726dc2c78ae695372a6c2c88aac948b295c2c88a449a6b463469a43c7878e248a6aec52b0bca130a56ccad90b122b6a6a9d26d16ad34d68f48b5a9a630d3c6f44bfd9032213c5fe86a29a2f345c4f6858d13ad345e2c7859b16712c768ef8b1d0b362d0268ac3c11a17233469341698cd605a22bac39b0ae933fe4f8834914ad33ee67d89b70692287a67dc345068e264a670ca450692277a66dc20b165d33661dc8ce2960f02e428c8213160d324e2a8826f0a2a38ac38981d724c61afc56087051b9620ea45bc8b71af9320653b8c758516320231cc3c314ee18e2637c12109f2145262fd1f5108206c41bd4c4d8aa2327261dc4f30b4e3752316c2130c592b1e32683e312452b16563859b15892d66347849909220254047845312562e623d4c9cf0f52166c4f9c58f165126e64dc85910b3227ca4dccb590b2a2782486c9b91a6a2432601cc0313c6165c4eb4c038b32166c59847a98df6273c3d48c0298630d1c15d4c1f838e172a3d1c7a30189001e36386bb000e383a5f9c3c10a35229e2d188a6967f056c0164439984e30bc0ab934901890f5621c843b07c60f52454cb3f11510cc62d38330914713bc88f45678ace228c59e48a99152277a4dccd3513c126564dc8995068e28824dcc349068a26e20b1c16325410ce619c82e897e339cc1748bd987820ebc4914a8d97b22a342cb8a9897cf2ac42c88a9e97b3164c2c88a88968b248c17449a5934a2a642ca89a0967f16642cb89d28a97152c4ee4b2f85ae0baa461d28111852c768ef89f496372c6c544859b13412c6e2cc8597133d141e5f8850716ad2c662a88976961f030c1154b0784162332582c3cb076e00b2580c213041618640074ae5a61209bc28a84f911ad2b2612785e29517166c2c78a8a958f27a42c689d2958b163c59b4ac38d164d3a560d141107a498a55fc6770d0628ba541c0bf06ba430a4d2c599134924460eb816c8c23184448843ff87fe469c2c58a4c95030ed468b4a7f92f24c9a53bc043032d29a61c4920a945b091c80f49db8cee1a0c531490192022cfc2cb8b588817499c205841d1e821c0c93385e513b6178a205cf410e06499c2f285e1081631d2513c68d259d1dd605780c309c9187e3ba861e93b7362463a49d5a40e002a315cca50c5525fe29b8ada92231444364490d8b2e2752480c5910b262cba46ccb45170909ee121827a916f0d3463748ad8b1a17ac6b948ab8056005c10a48a98b362cb2453c5a716d1228e2cb8b56911307340ac81909103145420e8518906f32349b888928fb30b4c8bd431785fe0c5a3dbc1d106f51ea62c689da82371b5418983150452046c45b479783a606423c6c15518bd1dd672f84348ee7253461342ff85a60bfc174476b8b16164457247319a2a4cb44ed468991a22f64062467185b60d647b891308a53168c294465b8d121dd225dc4ed097516c62f285e10b6223422dac5990b1627a22bbc227263111c60ae84708acf164c2c88b2c86c30d8406245238b461dca283cbf10b3227c2064c6dd019219c402b8501120e28ba280c82b217e20b48ca91a10aee1c22274cde1261a365453a903c83c722042da89c0837b22240f18b008193015c33886dd1066032437981bd0d1e188c4e490e7163e07962d184e8837b015c33886dd10661c8c33f876b019220d43f7882b217e20b48ca87f704c60c940f289c9161206f458f854f070b071c69541e58cfe4aec66f8f9d23421c2438687d90d4212840f0835501b6119448088c6837b015c47186dd105642fc16a81550cc601940de8c2f069a1c220dec28705060acc06b40c981921b744198723105a46543fb867100ae1b2c33f87f10a0e06f42808385163e07942c4868f012e29dc58d43858cfe4aec66f8f9d0d421c3401d856683cb2c7c2c98b08837b2c143cb8b1f0b222c4a064c53f00ae19c437c80c9189a032402b86710dba1be441687f70e261bcc0de8bf28193148c29a86710dba20b4291865b0c4a198c0b7826300ae0c942b182d50b8a1e3403287a90e621edc6f081e508c6025c0648e6883cb) (q (ReplayFast.packedGroup 6 0x1f2c3a487eb23c22e0c38987b7063a2aec08c813d18a91ede23a846d08f7129470a92a915750ce64ff8aff189a2de40a48eef06721edc659446d8a5611d44ff846d063a2aec23d85510e8b11d44ff8b830b46392c8ac471f877e19543168ebb24cd11ee08c852b16ce1574085889518aa1c4c3e98749027b04ec09e8005038a22543e787bf0b3a1f342cc86cf1abe299c7d590cb0bc62e246eb8b4d097e12ec1d2817f08f511b6252847513fe2aec70a8119181e1c7c2a88b83038e168c236471f823214ac4ff8b670aba315408588950e2616743e787d30e461d2409d90e7038a19d42f184bb097e364223ac3230e2211d4375c52b019911d619186e708ea1a4e2ea907288eb0c8c37385d50aaa129470a85570d2611d44d489e3023213b42d18c7288eb0c8c37385570aaa129470a85d50d2611d432c80bd817a01aa349cf2d156111d63498da9094a1c4419186eb021611d2375ce190b463152349cb5b16c62d7c2e5c5a31bd5158e2cc834718a511d6276847518a503ee07d90890a5604fe19180f481f7000c4ff8b270d260c7402e8563027e3784465803f00ce3b8c73482eb015a03945f680fa827f2aec59389830cc61c7c5b3813f0dd62e0a09fc05d0b2a132c0e385cb0fda1d1408c813e8e3f01742048b4d0d162c8c2638b828ac72c9c349805d063a2aec4ff89830ac6157c38f85610e26131c380811916121a446719363128e2c02584cd8921960bac01f871b160304846a4471f863a260c2b084c716023ada2b1cb270d26017418e89ff1306198c2b185610dd7131c30a8eb6898f1c4c2634563964e2d9c2b1871308122d3434584c791c6439c9a78aff20ba1b7a204c599098e1022349c693094a2aec70a8d468d271a4c65a86eb0e3e439c331886d8c2a184c69b82e68e3f1a4c4ff8b6702163b12375cb2713fe2e0c26581c720d20e7c7d14693894a2aec2af86eb0d26385408c8c0f21ce101e20386628dd73a5c331469397062c9c26589ff0b2a071c2e587eb23de299c1a48809175a311a236cef5036a3cd2001c7110646000c066439fa22e3d8a18dc61708da00fc6764003800612944e4839f163e16540e383230e2238545428119181a303c6898c35222e3d8c79884c9161221cc517834921f1000e25283230e22000c375430382323c42001c3230e22385434980031c321c7c61a40038646225c349839f19ba000c4fa8af3068e315a001c3230e2238541cf84cb00060dfc1bd831b183207041ef886d060604b479840038996445c7b18002975b071488b8f631759315e5bd89f515622bcc3668c3b066a2db25d6c4cb1962331a349c3230e2233741cf88971d2e0f743498085186a2eb43968b1c975b381c1ee81c50d26315c02e8bac99bb0e7c2ad4cd7841e0bb262bc827217e331c5588da715e52c8e26581c700ba042c981923502810e7e3888323073e0332589c3230e221bb436886b92202144c66b87048fc31f4c3a4805d02790e7e1918553094a38543f08c57073e2cc454f8b130232131c02e8f3117ae34e21cfc3230e220e7c37543dd86fe33741bd439f8fc20c8c62b8553180635c41cf84a51c2a1c441ee8693010a1c14203c61505d90f761bf831b1d350e7e5a38b2307ba131c1cf84069ae317f48c9865f079a416262bc32318ae1a2c87385d51979315e38883230cbe1bae05e86ea8fc30c8c2a984a51c2a1c4408887e1153e2c4c08c805d1a720c6c349837e8fc30c8c08886530aa6315c6018bf90fc22d1c59189f9098e017420447e186460444329855318ae0f3460184a51c2a1c448c987e11ae2464c3298553079a173c34990571b563e0c29387cf209e1fec31b8607046e3faa6b8d19306fe0c6c6b84c578646044432984a51c2a315c73b869316462ad402e8fe29cef19fc19181110e22315c2e7869303a2021486582e90d8e0b545f68e070b0212ec4e4903b13d9315e1918111094a1c441bf837b063602148658bef05d202b416a8c188f5f315c3224409873e042c20487af0a1d34363788faa93e7069c4b1c96318d527362c9858d0b36279a4b1c757078a1a2c98490350086003c4b180990162038c964912c8e631bec39889f3139932be4c6859b14652eae5d5859b0b1a263a5d5c98b0b1e28d25cbc7f7232a2234920870c8b6b16d45a8858f13bd242e16d8d0d12152a2e6578843172d208673c8821055639da221c6f708861c1c21e92d4834f32740d38c8c92e339e42208e8b00d207b403c804707162eac4b88e5d202d267e545899f0b1a268a75eca070b22282a6d4cda90b2216644fa4ebb8416003a729ce530b2e16445a045758aea244a14cc07900ea0a62736c20f0d1e0bac73686c5251939b61078e3505d6243c3628eb09bdb1b2c36d882d0bd637b473647318cf61cc23d4c6f70f51354e6a9926d0b162da275bd30901720f2c4874eb596d2163c4f84a378b2e28da5f5c8cb17d60a6a753c5931595248e1078e351aa20b9c1d883c312450476103811c9d4b081c4874e99878a323274bce35041e124c64593090796248a749c68b05d63c6c1da89229d2338ac68a820704dd3a3e71a820f056e322c36282d71d1b087415243c7878e0ba2742c4f525c6224a738c3c51c7539be0b68ada9ccb083c1df84929cb70e6c72d4e639ce63da41db89309cb713ac4944cf385a233ca72bd175056630ba4a0ce8b1282) (ReplayFast.packedGroup 6 0x101c051895a8813011c389871b04a2048432584090bc6091492b921688ff0b941f98713063a11fc86586d71bbd101e203880e88ff0c74023880f0a22085436b9108889b35bc0008d088813203c1b784078b9e3ecc67484071eae149c84a440787f636b21f9c03f25fe02e21d1c0810cc60aec10cc0cb04321afc28c42198e261c1430a80b883ef0b1452a40cb876e0f2c30b831681030aec389831b010a1c141d180cb174a12ac9b984f70a26175c1bf837b01de0abc04040cb863602140fb871307e636942eb837f06f603bc15782cd019612bc10c43f3863602140fb848b20e239642eb80011f4907de38987050cc2198c43680490c2a18242eb82e706fe0dec36386bb089a33ac0fb43a3863602141f983a3080e41b46db840120b1101e460838907ce481406182e922a6001a1f9c2bb0e260c6c04284070e090f1e2d38b7487430ecc1e342bb8a7a0aea18bc31d121e321c23742bb8ac20aec1d083ed101e42b418b920487db18ac85643a18ac20e843d386630be227cc27090b107da376465292770c5e076c0298fac87db138485890a4863700fc176431787121ed215dc03f25fe0a0669b82ea835f0c8c38886eb0e220c8c18d8317035e1bb43688692835f0c6c0d782738646225c3888ca524ee076c5e0837f094a30620d7c31b06461c441398bc106f206d407581db035e224c14f907684e70c8c13981110502225c2528e150ffe3462139c5d50e220c8c1398bc106f2445c0da80eb07da41dc0ed90630362149c79c4273864609cc44b83231c2a3ce415d8bc1222e06d41f942bb85760ce41f9d07707da0eae293906286370c8c2a98cb516250c5e3888323062e333c37691010d721aec35b831b21ed0c5e19183170da2044414080850e220eac5e08379222e03ac0ed9277036204343ec8547180e4154602851887570c8c18b81110502225c25283231c2a1ffc19c92091a310c5e3888323062e2f041bc911701d6389c1f681db00ce02fc1668e970cbe0e8e6db906d07f6418218bc323112e0c8c1398e150e221ffc1bf83dd05963a5c033865f075509ce191832d05a61b4c1af9027062d08de3628398821b1b1417440f581ea1c4c086852b080a033619180cc821b03d4086855f046e272c58a810b04e60c742368a87023239f2139cb151396042c2af8ec4846f03d4086855f07e60c7411b83a308da19dc276827302321022236c71323ea210499f84b1017e02b406081d106fa177c3d380cb059909ce4d58273021601242b186f314f10e8e2af83a300ba10248fa84b124ee378a204cf5d2286329403343a18baa198485642378abe198c11b886307410fce07a810d0abe41cc652806700ba36ca1d1c11915410e867ad811913560e8c55b42739356102454a40399c3e3d1c7a780391ea508de2af8e511541043619180bd0646225c3898323094a385408683a10ca61b443768281046e19dc5fe84cb08d908de33b8b1104e634e479c8bfd0c661fdc78882371f390e8619184a50baa41cc65e865f0502336c6dc822f1ff232fc30a82371f9d09ce08c8a7c821b0c8c05e8323112e0c8c252871304e6043436886530dda385414080850cee1c4c27683a12196131c08c8b1b0a9229cc23f89a6874313b433b871305d20f7436382d90b9e4d1c2c084c702322a5c2a48744821b1c4c1398323094a38542ea865f19b6335c44b83dd04be0764033808500923ce408c810d133628b44c242738646129470a871304e61b4432986ed050202141d090cb05d20b541f943a1879a131c8ae83a112490fce70a871305d20f7436382d90b9e4d1c2c083f28f6f0b14101827487e7131c8ae8119140e2a5c13342738cbe09cc66b889707e51d261a785d08e8b269c67d84ba87e704641f9410d912a1f3c400810d1522102602e84088d4f1f1c3e444cb8f9622521d1c59902160e8a263c05d1a710fce54e8a6d140e043445982a887470e8c886888e8503447417642738baa3ce207ac27301ea0c7419184c705020fcc26586770b4644aa263c27313962c545908a87038e2254085915487e727dc263889502161f82140c15113ca2d740e38b5d1542132c92c40f584e619dc07a828113962c5459084bb02162f7a140c0f50cee09cc2ad83f30d4e0dec1bb870320e6329493b862b056241a493e92172162133c24a906f26220a04617887a8d4f156c1398cb5222e3d8c83490b1099627dc5ae84bb069241cc52e8ca524ee12e634790ea87e70d340a882730ab641cc3159209097241a482f84cb07e62d74384884f0f963a5207ac55b01e9131e08c8ab288f7091c52544758b32162c4f7446d933a27044d68cf9138e13b42f58c5d17f90ce606191ec857707046a08bce827b216c3534117848a07da07dc11701f503b607684e4822f11b423a813d0a6614e45b38b83067231ec4ff831d098e045c33a8abb023231bc5c486cd05760b5464e871308f610942de84d70bca4be43ea851488f7365c7af841f1c550ce62528475027a14e45c187130a662d9c55d8e150232225c19c413d88ea11b44ff813d08f60c7455d81190e8a31bc2638c1b0cea045c7ac82bb05aa10943a4819b122a25dc1d783bf0e263d6c20f869117320d9c2f247498e262de42de858f2166135c0a192f90bc90aee4ff8aff189a0d1c15d8b78822f16742d38d97022e2de209ec47513fe2d9c08588950fa6)))) (q (q (ReplayFast.packedGroup 6 0x78e8fb8772837b0c8c05e40f586461c441bf40e79f6237840968f5a81cb0c8c68f806a81bf29d4661837c819b03347bc8d7904723f1a066cfe51b0e3ee201fc03f04721ce201fceb302523c5201cc2850685000e0668039220e000c18d803f0446019c18e832305d62cbc32680e70abe08bc81e8fd5046a401a066c003119600e4883831b007e4bfc033832305d6321c5978f1b015e02b407280e70abe198c130868d17da35a2001c0390006441c066832d165e13a401c8003019a333c88387a70cc606f41d180fb01be03d40248c0323aa321c18540f59b52321c703914f0cc619d48ea85131e35037e00180cd199e198c34686610be20a9401c8b2f065a441c1758c871cda0b64990812101be4bca066c039220e000c0f180f5000600e488387a7019a198c30a90e6819b03d43898003019903d601c9107000603d40f1c4a50137378404d8ee2829f0c8c88040f5807236a400191070f4e053c331866119b6084c107861701ea06f417281e3073e0aec17e80290521078e01c814f0cc6083c6d48003220e129407d86170c2a084c0f192f306162a0c8fa430b9c0e43620f1d1d525e647d405683df013212620dec00307d5053e001813e81eb27245178abf164e0d248a74003807214ac001855e80cb0d1c61d403ba2e645d41bc40398076232c07a86d9080a157c18d803f00ca4bfc1118067063a0bac6438b2f002602bc05680e501ce03a425882cf04c205940a782931c7e26344c2898909da0c2c08c9013007105e68488de11b4a10040bc90a2813704a471e403b837a03d436c84050abe00ec6f087a703c60cb47ea82ed01360124643896b01de08ec1b7903c8137078c07a86d90abe101401d81bd19b60cb423682ed0136321c1f684ae88db499c117930c83c706f466d80f50db210142af803b1bc2083c23e84a508da1b64202855f0db620b441787cb09160fb40f18abf22de2d3c23f448b8566096c15587de87db0fb44078389240a42b223ec0f50db210142af803b1bc2129423680f5037a129410786d9080a157c01d8de10db620b441787cb08fa078c55f847f1cae401c11c8d1c88fb42446f08da50802428c2708a81174910267ad847d1bc106f607a86d90abe101401d81bd1bc21024236c46d1eb611f60948ee288130c7420441bd81ea1b64202855f007637840de832d05d63b8c16c81211b610dc62008ba5214506f607a86d9007610142af81bd094a011c0a080c8837b03d436c803b080a157c204831d01923b8c0a083d300520e24090880f1eb60e7c24241419bc2424420083ed214500ee23e8c8701ea1b642028409063a3a242af87a706e20124389847d19b625ac12f8ea323aa1b6420286db10661c8c416855f01de07141b3836f127e38fc01d86fb037a2c6c6578153117625ec4d7403b8db210142af86db106a1d1c41687cb105e1b2c23f878f00ba364c6e18d791a0e36ec6d1814103c20c9c01d818311d103be38985e50bc203bc9b784ad1d0e0df21b8c40906e20d9c07a8e890db2198423e848b19b6101c12d8c2f222e157c20284af0d3201746f1437188fa321c07a86d9080a102436d831d098e0e6c744866108fa122c2af86cb0a4e448c8ea89d102420dc428745279d121b641d1851387923a4a287c82d0f9620bc287800d0f1d131e07a86d908fa3c6c381867525f9122e2f882a501371a3407a86d90abe10143d38bb7144e0a540228c8719b609840578e6d013511f607a8e890db2157c20287a70c2a439c23e447f8d961e3c6e9800d0a1626b223ec0f51d12083c30b840905ca1b64330855f080a1e9c23e9117080e0e7c61688e708fe12ba23ec0f51d12083c109861708120b9418e86d90cc217c466d855f080a11f424584c7184e13de65192f2898f1b6420286610abe1e9c25782fd0c6a0a44364810325e512be36c84050db620b436581e3157e1fc46e989071429122e07a86d9080a0d348b7447f85fa18d44e1447d863a03d436c855f080a0f7c8fa92f2880f02bc203440981ea1b642af83eb87d60c62203c0bf03b50fee06182b121150fae8a98e1487cf09fc9374395842a0b3401580b1194a422a15dd117073e0f9c17e42918c6a0e5488789c2845b0af490142198dc63e720d7c04705d9001e29e8006810312b42f0400781ea06bc15d8081000e086411680b907e60c74051851907260a421d1c31d171a11ba1c9c6c30d72230a148c5d500ba379a116c21909160a4411683b707960c5a14ecde11b2a40f2116c31d26e60fcc389824b0e0a12243488587045a1934175422d845a37fc5fb863c852311f41f98291078a186410780ef13aa439a148c04707e61c4c125870509121a442c38011051a233428a85d706fa468c000c9390002021a10cc2190cc503be0778bda81e3185428c86bf21cd001e07a81af057602041f9831d0746001c4b480b9014714641c986b90d860fac1f3920b018635da003c3f304960fcc18e8713014623041c483e7240a030c25b80070bba178c288836f053a379c80682392081028e389870501460edc1e58619062d028e1f9880f0a221c4c382831d01460bac64386bb0c9a11bc9a28d890d2203c4148828f01ad0a4622685d521360fec85440f186de035a051c3f3101e14443898705063a0b9423f840921960a4414693630022048405185e301e20df446e91a30c95028e40785cf1f66) (ReplayFast.packedGroup 6 0x92c873801b008a161c64280df00b22e7c95f401b817232346718a77061a2b2404e4003827e00040018057007615bc00d83b51a0624c200dc0010006015c01d805d0ade04343d38023008e0f4c0128029071a006c3d9810e803700ec00d405d9ed20e8201dc0570006000401d81d70e2630ac560403b863a00ec086809a804709bc20280030076008c19684e880af015c000800300222b9401d840520e1015e000800300222b9401d8405063a026a008c3cd0022161c1378d670a2900ee01d80030cc6185c176403b80060e8c33186170a26000c331861300022b94202831d2246048402b87a70e09000e25280030a36101404d4003894a000c00dce150631000e000851b007638dc29a800306e613dc0c840038002146c01d8e370a6a1e9c00d872d0036000428d803b1c6e14d43d3805d1f561c1430a82eb059e0b64090800325e60dbc29a86db10561de40bc80cb019a085c5d482f702523b92065c1191a89000e54380031be9017600d86610002146c01d8e370a6a1e9c17e86370e0a185417582d902424bcc1b780cc8077006c000851b0076075c389856f0ebe0c7425684050f4e01247d5936f09c6038c0c9875f03ae16f40af80ee8077129428d85350f4e138400d868b0e0a0f7c8fa803b00af0dcc979403b8002138434580f11a06354465489310c1a05b4068889b0731006e33180010a36032c3898535029e006c02e853500ae032401d8e8b02d9053e000851b01961c4c29a86630e0603c46d284bf029e0c741c1414f8a6a03245908a87162a13b42c885a30d2d03c627087b90956125c04684e681a30f7c270802908aa120422891611f81032e000851b080a1e9c0688705019638dc246926281970344000851b080a37dc33180f10036015c065832c81e303c4065c663000203446fb851b080a1e9c86588ab0196129402b40f181a2000428d84050cc637dc19680571b4a12ac713829c81a30004068875f1c6e12b427180e324c5034628d840509c2198c00d803b0192017618e907080771384433401ba122428c2008de080072c2c2648b208003000c1f98000800f4ccc6a4400180360c8c18e805d004e0b5c0908001000e03c4105820703d607b402b80c9146230bc47382c506ca4c6c49c400780360c8c02e866304160342000c00300360174015832301e2082c0f881eb0cc6092c0a785870002145435c920b1182203c24490e7176e04343ef400180060174078820b029e161c00d83230cc6092c103831d05ae14ac2888273221219d4241848f000e1b6c41687f71b421b5c2b0866303da07ac00a803b00020d9c2e788e71b7a310467d914f1ae60d3c6b1414f803603c4191805d0416198c013814e81e3006c02e80d18056005418b40cba12236941b88de080bb006c191831d000603c4065805d01a209fc02b80c903c6395c54381191d02352478b813304723c041b78f2481a3000c00d83a306460c743998b0504c10176001801b01e20e8c1488047119a145413f80f10522011c00d821500060b94065832304960c74139868f1bbe1b5c001829100360e8c0788047119a032c191827f049609cc33a82e5042a1a3c29580070db620b43fb8da110661d941e883890ac21c4c5cf8287051a07fc068821700ba08fa068c52b0c9649dc0438d4b0002173c4738837158a453c068818313a50a46148826f00050a46001801b063a03c406583230496158413982eb053e005c02282a5045e035c1b78290854b1b1435d864d24162c3c602429f87460bac6c4831d1736193411780d706de3214148c05d089909fe078800300360edc1e583a3062e186446680cb04961454139c01b0646439c2b040cb8646032c331426d897e3392130cc8700ad03c607880b90005088e1a782d105e905e65438a03183a2a12078c0f10036000c1d1800f0026053e001801b063a028c28c8393024217547748f610252379a003c00701f503c600d83a30646000c331821301e223342b0851680370c6c00d4141835e01ec1c58b4481072534188401b85da006c0018223008e129409e808300362f84111413d971a09b2088c4c90279043629e8e2481070edc5a2403b8cc60854128802b07f60e5200dc2ed0076006c107865f0496439c1468413103a40b201dc01b041a083c001865f0076053c04188c10222203c270868f0219044671285d52159020e0a78082821b0ecc29d8b4481072454041853d02f1020e712829f0b6642aa01dc0bd0ac1006e00d8003041a01ec5a2838b040e083403d800e8037020c1068207041e000c11181110e021c0c347841306fe00449b183d1119a1ecc1c4803b021a09840a086630c96006c15e92170bb909862a9866319a10436041822302221c0c0018701041a083c3479363040e004446687b3007604340a0866320590436041822302221a3c38180030e0208341079363040e004446687b300760f441c4810d0ac209cc82a4111822246f48734111841a081c10781110282198c252889705d20604326829700ea2e6a111ce730005050638889368223158438880f506f2101c88b81b311c20a5c44b82b48107081c13f828d05920b2c130824b21ce020c25282e904561aec3628a690c99020e00181110ac2092c5f48915092e13842528e15010611a41b590ed185e088c29e814084c30a34107866305d21b0465f422394f62af433385a71605)) (q (ReplayFast.packedGroup 6 0xec623089071b150e860eb92fc866b04f4185c00107860ec448740fba4aa03ec50342fda13e4a2a165d1d521b100ee1968c87007509869178365067900ee09e86d9007600048ff8f67095d03ee70584748077098407d82cb05d6011c7148e0901ba20fc3e882fd0d8e011c7148e0901ba20fc3e886fd0f121c9c01d84f7079a0d3c91091e5028616742c042fd937a225457142cb81f6098417582d70d8e00046ea8e09008e0bf43668ab715f20cd416542fda362209c41f87ef05fa00ec13284e504be2aca17ec9bd15ea097e29c91e081f7098475b80dd008e0bac16b800107a6487407d825f0baa0bf41d08823100e0c2c270c34f10950c2e50982a915710986175830b09c228e436084e90a7e139c51c826119aa2742130d0d9001a17ec2828261068e0d1447a44e999f622a48a744e185d6000405ccbd901710c2e17582d90d8e00041e984e909c247541858cf7087a453c21b89950766381a274c2d905ae000410e8e7e89cf139c27444f79a622a82273c4e713a21c4c348934e89d31ea4273ca39229e4d4400644e5866a26aa01dc401007627ec4f789ab13b21b341a79038807700ec36688270ef234c461d8aaa89c70d3c8a2403b80762adc5ba83c70d560d3c0a4878689c324340f48c0289bb02b4327446d85d611b45c941af8e3611f410d8043035d131e5ba8b8904b22d22257c68b095e1872234c53f1d410e3e1c7846886eb2e641d6837489632d245ba8445171112be768866084ef0b1413b44ad9a7e3e72255d1c1042a1f521ebc99107ae263a254c2d50686353c5ee4499a2122f2a23ec8a524d506760ae819c875f3da467183c1075e3a94016439f8b261644519438d89861b6c415877910661c8c8a78345071a11f41cf864514090e7e8a78345073e12363228a3a88fb2844679847c886310c42468499073e28845158ad28933288c5158ad4891b1234578432ba47646543f8832b24d112268ca87f10d9e1aa45b381790cdd06de0db84830436122405691610f2d122604e909d091112361cf8af28917010c63a4489808602e2241c71b0e65120657785d315e511fe649800086570cac86a447588ea2b7a0dbc1b7123511f63978a6288f71cbc524447595c20e7c536446d9236398c5728e3b05ca1842055c9230cc202aa234cd5705d511462a7854a87d72bbc2a783ea889b13242a78c1e886f28041a28e0e886329c43228a6a880b08845744401880227bc2c689d88803166c2c78b3a87f71b6c415882d0d961e147008ad487e727d494889ec87db195426e43eb95de26dc56883df8dba071c41a87ef1a550f4e3168655158d0f461238640879b22544d5439987322ac21e5cab5153e2ac46fc8a92876f2e1457043b3986622cc90843a195fa29e44de8ae324221a9c44a439f8dba455c908422f845e33f42924399955226a42a781c7115d0c361868d7e872b23442f243939d32258a1c6ca59141633cc50e42cb85962dd457c814913f50e2e1fc89b481d310c421b84a901d10c2e3d4853f23aa1b6c4198723100220b43e5830b21b200344ca9211145226146968a088713367475a4063858a018a178c2f11a5506de1058213001e23340db4273843609cc94a438393fe16545c1427f8cfe09fa1bac68f171a30bc5cc8d5504a6241497243718cee375a1aecb670b3227fa18dc9990b2a297218bc9fb0b2a2df2186d13517210bf6367817919290bde366860483d707ac5c442f594962ccc03f89e4859f2d842a28b7c85972df43eb8b7485774c6c74e8d6102523bca152cc03139e20b44178730853f0e3c27f408381060cfa12dc25b0b32163c520429d947227443f842918a6225fa13fc68314ad09ce02281ae84c31e1439289ae84b726342c5898e846f1644577422d8b2e2b6a10bd1152695085605f825b1a9d006e2cd807f1ad9001e00d80071a5107c620f85e483d72be41238a60835f086c04e80ad22c105e65b3847b15c5053e4808e5308862cd20a0c6c7046d03a607484e4822f11d45aa858f13c903260648b66821b228412388fe81e31a0433f8b4881df168c5c040df8d9a42ba068c5a31705032e533834913fd03261d28b4c817b217452e40bb95ee0d1452f40a3a036160204dc9e10692291a02cc15700b101761ba819280b30d74613405785da08345a2404798c22e8c4de403b93f62dd457c8c31156d0096379878b045a457a011cc8b041e1b14251401b9c0604cc0968e80800720a45418bdc8003000c00080671196074c0cb40038002000c00d8323004600942ad81d7003a319c252889724ba0642012cf69074239ca011c00100360c8c011801d03ae0bb464092628047000400d87110646000c2ad8e73017a0bb4731889705d214449b186e10d820504382802303a620ec10d8c410e220c8c17486c10e0a39cc0d78f6917361b1473182ed017a395432f828d022e0de2011c71106460ba436087051ce606bc05d80f48037000c000801b0ac2075c726801d18ce157c7399153032e06440d7925f21ce0e84642401b800600042af801b1ce20004001855f0746006c6c482eb0ac2075c615819124c61c4c18e86630496439c247848d0a32028c2f189690af2032426a8b2480370004001855f0ac2498c38981d70746006c71d8e971d6e084c41e809d0c32178c05680b1269e16f200dc0010006157c2b081d724c61c4c1d1831d0cc6) (q (ReplayFast.packedGroup 6 0x1f2c0a986fb07160a84529438b912a2c6427441538dba20b48a781530b1e292458c8a528703288c7038e6b02a60e021c2c551054d0e065118a5314220994524429d8dba0a744838501132d0a7614e83812302382c4d443819c16261214ec9bb2302261a0bec17d0b12163c4c8417d949a16544c74003803207fc14e86f90bfa05f400190d30bd6148c5a0429d8bfa000c33f914f003207fc74f8b1c82fb006414e81ff0d0a000c36e817d106a17ac3f78381163a0e14741838b040e08345c688cd0dba20b43fb8da08717113457943858dba20cc391864513e90e0600c81ff0d0a1b7441687f70c0e0e9441a87ef000605f42f58b5b0a6e149a14ec68500061b744198723053a27348a7838105aa0e141c5834907bd0e2e28b83d6870b20ac89e86d9070a0d242348a0b242629321c2c2a113cd0e0634286dd106a1fbc41987230db20e0428b83d70b4611a48ac43818d0a27348a786dd105a0e04741834914390e064e6838b07ad0a7600c81ff0d0a1b7441687f70c0e0e6c00183a5191a1b7441686cb053a1b7441a87ef0a160d245218d8b0709000e000800300321b2c2288207041a19fc1c085511a1632745c688b1123a21ac61888de8703000c00c81ff0cfe434c35685eb16620e044eb44518032114400081ff14721b7441687f70c0e0e6c7154451800600640ff8a3921a61ab4228850506920e045194505803207fc51c86dd105a1fdc303890711e9114651c914f086f241c228400380060004342801903fe1b2c0be86dd0d5e17ac41687f70c0e0e6c1d28437229e1414103820d0a1a154464e8d0b171a254443c806511ed1436415877913c60d1c57082d51bd231a4143833d069a4512285c907131914160008e0705aa2a0c41483eb1aca13a64d889e2886f300c6b28d1680070004342801903fe13a48a78003040e083434286dd02fa20b42f587f7119e181c68583a5153d000e348843718d20b5400144e9803207fc58d899f0aa21e7448a44e585aa20a225dc3a50a190f5e4c884c907ad114665785970b32262a21dc5510e260d9c0e085e503e2135c28e42178bfa085a1fdce610dd10b7e37f86f10b66179426c8c590016135c900411b85be046a07fc07701fd0fce33b92fc815302a453f43eb97ba46921e7c53309750e062cc872485ff0bfc42042dd85ba2ec2193c59710e10a96162865a8173302c0c9403180621e5200cc001065a0064289830b0db21b7441688330fee46543918bf90172372c6438531054a22347ce839b064e130c2ae91a1241a090c15f823b0d420a4c25f874b1bc610ec3188432864f1b7441687f7111a17ac5fc882b217e20cc3918801232a13948a791a10e120e041938a6b241e2b4a152c0b90a62321c0008dcb065a0c2c36c83cb0986382c1db40f38f0a14a45a040b98616006400083f1054a321c05c80f28733381457941758a7e0e641f9923b1c0a2bcc0ba8aea8173000417582ed074602e2079cbf90dba20d43a3882b217e20cc391882d232a1fdc4e8914f079e17ac4468f9d0e12483495d91a1070208ec15183270e1a1a842a18acb135e236c0798df0879f274436e882d0d9613a41e784511c0a2bcc6fc8ae0879f0edc3348a88874310942dd42a58002321c282830b17f21b7441590bf105a46541e782a507421c2495d91a1064e14fc1fd92ae879f1c4c36e882d232a0e842f592fd257619b40e8859d087a21ea1d0cc030a7e2a2470283b6833f1aec175401f8052243a00cc32d0dba20d43f7851306160e8400c8b3d0002007c6e58524803f0c2c59e8a8f0dba20ac85f8b2d033e007c6fe8ad0803f007c9528b36833f0c2c2b386dd105a1b2c1e740198742000400c8dcb07d500661d086dd106a1fbc41590bf10661c8c28982630616159c1f5816f190e371c5fc914f003219144bd8aac80332bbc47788eb0e3200649ab8d2b05820b1c0cf923087d7321c36e882b217e0c2c34083eb1d06269c6fe89f087d70c2c1f543a18742000429885050a1514c6389830b03ae2fe497e450b86161b7441686cb11520f3e4e98c8715a22fe423343a18002141434087130742142a00fc2d5079e007c961450b8d020c2c643850b134e382c4db450b9d062b7408586dd105a1f2c389853f25fa0714313850b22b9144e19680010a2604f46da43df8db211a41ef45278b463612292c25f13a5145e16280188a27241c28985250a2e28147058c87142d14965038e0b190e286228bc53f0f09144e1858a0d1c16321c50f4511874a181a287ca5b04be265a282c55104dd13fe2ce811909da111a27bc2bd06f9020604085e489d32c744eb846715a90a9636586dd054a453a273c5510729139672981e9120111d66319131213e11d2257c6772419124e0eb819081070b6c1ac8c630d2a020a23acf6b062110c60d88310883f4bd4005440b86b20ad20dfc1bf112507c621181f087a7164c60a43cd8caa102a1e1c41f084617721d8c59b08f10e362118558866b3a3c000430b8076124c01d8e350615053e3af84291af900ee643803a81f7095c39b403b865a04f401d800107a60baa01dc32d0076246c36c8f67095e03ec8ea83b081f70cd401d891b0c421c0c175838d0d8e1b6c416882b0f06465485f814f0df647540eb80fb0322165c0a18907140a488450b438da3aa4bf40eb86db10661c8c8ea86d9071a10c219ac32d0669) (ReplayFast.packedGroup 6 0x299407781cb1696075c9318191061e328c135852b171640145bb815f0a3a2bf2077ca65094a2ae45c5816d15fa0d3c0ef878910ae03bc385424f8b3e162441f86650fc6071495b41cb8002072c26c8b87171635f4101859d162d072e38991fb0d1631a457e8b8b16ee0d1433e8001090a13645b281cb0d9e093a145c53905150eae83b83ab1e71150e8ff87148a7b07449768378899f133c6ee453b8b4640dc8ad45378aca16ca087c5350ab2043a205c359063a102a298d2a31dc114a63418a2887eb0d3c1fa444d8a8a1132292c20f0615147e3438a288a3b077c1a78be48a2f0d3c148c2911b5d144e65b8a1284e7155c000425d993a145428d84f904e504c60b6825c825f04bc0988d6e8a1f2a842c88ab28a1b10942de450b87da0002171c5eb05c5045608a85d28a0b310c49f8bd08a030e9467a44f18692109a24ec52d0b461644276915b18e6213c42a87cb0fde403c7b94485877e38ea23ec47d0f8a1b9223ec49d08ca20c21edcb9f08f909ae979826b07b6121409a8d2e87b709ac1ed8d0e899f384c28f402f805e0332258cec9055b0ab409b812b1a75129e6a58409025604dc6a4439f83620e7a186c5510619089635c822489174cc428a44819fda129c7fa410d821a260a125c65d049511ee90c861e88eb12c4432421188c6084449443778baa112204ac09526410a5e32c8fb6811f18a41bb829706be023a231c68d0bea082431042118d86084446644518de221ca226cc9f228e41aa127c4ed0b4e162c653924121bd05d61278174888f119c40c44338bda3122021c04322fd10c689f906a884f1a0c8728a28876f1c441db837a85ef0e6c17b44138baa4102205c4750daa19c21fccb670b222e0a1fbce8b00d20e6c21e929a83eb33d40fa84c487af253c8a3825e811f023c06241e183c2290c2cc8990862b1c6c5e9881d204e0c5405f811e876f10c41db4297852e0a6c0f6840a86230c4420983771c46063414b43cb94ba071c4cc43c1878214621dbd2a7122d0e7e4a680a2844b1b0c363857a837f25340df8224873324cc3844313897e2e8215ac7b907ee125a14ec39f146e290a145c4f30e99089627a80a283c316446644175a35e133a03cc07900ea0a5a079c2b51c460c4a012c00303c200640ba80f30e26498c5cf828b004906de0eb87130de22e7c0cb40f383c200640ba820d040e07fc00180f31ed21e7400740f38db2130c0f0801903fe1b6c41687f71f3a17f45fc83cb24f61ab4079811916b6168c223417583c2006400185fd02ea44ec0eb8a770e26498c04e848b053905d609e86d903c2000c0b682250a5605d464e81b682eb000c0b686d90bfa28e45958d8d052205d41a28e53229d0896001816d0db207842fe8a39027a00640ff927b0db617ac41687f70c0e0e6c1128c8d036d089636d882d000605b42fe8a391ca60edc1cc83f90f0a28f20f0c6d9000607841ef800107ae130c1ef800107ae08921efc09724c50f5e7b48cd8844b1a3c000855d044a109c3d3870518562efc1b98441056635ea112c68f19de41c4112870483c3000c00081e1054f13646be859d2575078600081e10a560a9c72241e18bfa473c001816d0dba20b43fb800103c2372c0ff8f9d24aa0e021dec651082e19221c0ca231c1628420f0c5fd239e000c0b686dd105a1fdc1cc81e1183a0e041fc852909010e062c88be71c1612020f0c00107e2118c36e882d105620cc39188350e8e42fc8ca838103c214a452d41e18bf60e9c1ce8ded241a07848b792b319321c1c27882c7058207140d686a1040212845f191a8870316442c5838114b50e661cc8c1d0fd22a7c5ad8ae118b6170423d4399940e25ec50c438b95f60d1453143758d5a24f20f0c6db22de0d340f0429da2f2486a0f2c6630cba0f9421940a5a4ee029493e806883c320b43fb888d073620cc39191950e1a1a84351843d097e0afc248870306f905d636e88330e4620b48ca8bba8227176c0c8400380061b7441981130d1e188c08986dd106a1fbc001800103c20a740ba82d503ca0ee40a9888b04be0e620a9cb8d00021a3c1c5815283cb0dd40f2439985422db20f2c1e516da3bdc5ad4375971a00043478dbf071638cc5ac83bd06d30dd41b4889687172e3416a800109a6136c4958d550f45099612980c482eb000c08981e1053a0e2c36e88350fde20ac89e882d04ca222c0ba8eaa84cb1b7441a87ef10560e64132825f15e509961a3826487331b744168da903ca0e621c5c29d0dba2ac441a87ef04bd0a76000868f0dba20b438990cb219a31a447186df0efe0a740a48ef715c10a765758b530b3238120f0c0010226000c4d4887919b207844fa852913c5078634788e31c1626ea0a9ce3316b1044e36e882b217e20b400184630d9a17f48e7829d00020fc4483815303c214040898e6b25322872089d2bb0dba20cc39186a1094220ac85f8709035a483415180db105a465464c8cdf0d9a0e040898595014e119c442874083c31b7441687f702a63e742f5890700020a742fe91cf105642fc4198723232a1b341c58e6b0b524aec90685011b821a842d580db110a0784463438b800616fc1f885fd239e118c1c0ccdf0dba20cc391882d232a4aec90686a10226036c250879b108d054e14e89070bfa000c8e786dd0d9a20b4415838102a620d43f7850e82a70b5400086dd105a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc7f991f5187a000420b804100ea03cc1f2811b11da40b202ac0551e21019e1b58fe8808303cc0338feb008236047fb8001084603ba033c06701b3360475680a51f2a04a478881b122a647d2033ce431fee03cc033842f08363fcc1d48fec814b043c4a680a51b0203cc75681351fe62ed44a38feb1eee3ab40b8925b1fea04741f8842b08323fc424080d90b8604043a58e42823b03cc033410f9e22049c756410188e62fec5d340f3994a3fe2077cff3026e3ab2052c1331d59023e2f58097174212fc0fa403ba3fe000200bc017120e023a00bc017260a0004052808f0076027c8ff82570f6e0fe201dc08f0a5220648ca82a907f1005e077832300021b9c48080170076023c131819d1112047c18f8a8d045e088418140ef86460c7c052803b0de232fc345808f00021b9c077810f17ce040416282030ecd03be01d86f1197e1a2c04787b715360b4401d86f1197e1a2c08e40a580761bc400b808f04c6054465f815902da1a2c077820500020c8c18f86e7014a174c3fa87c7242203ca0acc8c9044d05460478263002e05b4119411d802e023c131816d040a043c1238711022a0d341bd837903a64c045d9901e822b1bec5f28332821f2dec2c88b5e82032dfc2c88b6281e72b7c2c88af081df005c047826302da2b842c88af2814b29b42c88a708077023c13180a5065a03bc0798101004a00ec6a940f3864632fc36082e681df2cd404780170d16041469a8d530f6e0782052cb35011e005c0ff80a50d16041469a8d5303c20b1413a40a580022cd404786f7014a354c06692550201033638886591089029605181010e220c8c65f81690109028e2528024811f0a7408a80cd1cda1a3c0478101066a354a047c961002e05443cc86f1053a033404b868f1cda4d3c18e808f0d861b1435b8821221203cc22082c900ba2efc0d1815d14ee2a2c1cb408f802e033414e868f012e054418e89610f3202947368115011e030c060845301de043c15a86d5182d023e00b80cd053a054418e811d032a258434780a300fa023c0ac897881471e6437881cd26822efc1cf83110145065604b857d032904764b08151002e08b435c86c709fa0cb414e80cd002e49fc378811c845b15fc95a85ba82a3054414e80cd1cda045408080251aa5054608a86fb02a20094287822d04660d3c11b814317ca488211bc017053a033404b819480d3113c1ec806882a3005c14e80cd1cda045437d82571536371c36d882d0f060544102822d853a005c63f80cc840b08dc56e41518de21a3c18392210486050c2208bbf00f9033608a8017045a05b406684a51c163af208ac313071a054414e8711002e0ffc378872d148a15946fb80cd022a0c8c1da83f1040a0c7c75e42058bd61bdc37a82d10766088490886b3100620143fb881b1f3a17fc35082050a061e821dac7110cbe1bba189c313071b0c8c373800086270a74228801710e639b46a980970d1e220c005843d1a6a17ac18984c4853b0a7459a86f1071a1c447d585671ca61bdc4b083230002015c5fe86e709f64654480895f08850e3698284a5004a14942b343359bca34d212bcb610b222df2119cae30b222bd2116ca4b0b222972113c227045a2b3a113c5911d4d029611382b10149089e73c8df3088107863b58ad882a329642c88a46822b296c2c88a48819b28642c88a1c802f033400b8507000605448c286f113a236a443981e1022a147a104c2bf0981005e4e8868b002e05448c286f1197d005e06689a502460d3c6888eaf230a2584383859d2206082400b88d706150826104918513a203344d28123069e34443458eaf0e0e1674881889112c227143108525018f235c22a80c6841346144e880cd134a048c1a78d11069a0ed41e48b99120e0782066c23302a20cd411981510dee0334283832d03fe434c2f58da8819b1b54119815113a246143458d0323fe17c412b82bf058a0784758890b1772118c1048227262e0e3429a8beb01990cd64dc81e91b51095e37b920c84673edc119850704ae195c0004257a30a1bc44e8825710e6078212bc69f137108ce8c286f113a21a2c65f41e38066211a0d1c069034615fa0efc659000100e61dd8000803f171416a815b1c9200e400f40ef920a01a204fc0ef15fa027c25281df0d1a2e1c5c5865d03c60cd444b41e3813e077c346865d170e17540778afd094a30bc0f182330506095a19ac5d5069a37ec1b2871704af403411a841283bf077c5c380ef15fa095c91b81e284af12946fd81df01de2bf404f865d112e0d9412b829b0e96035a12bc34d03be2e1c0ff87171715078e0778afd185e2e2c12184ac83bf03bc57e82d51916027a0e5c1c7089903be04f833501dd052e00083af037e0b6423840ef894a2e1c5c58679157219742ea834f0e12420c38b88531bf61c8c45e900c813f072c5c081df1696132453280ef13fa01fc2ca82c5038e078c28292a3013e052c5e341e3858a1a0c1a48c1483bf072c07789fd1702165453281df03c603bc1c941e381de27f40e58b810b2a29945b286cf09e1077e5c382671715072e0008a6501de27f42528ab903962bf4168834f228a1dec3c187cb25ce22540a48b65189a2dda0e5c89714ca2e2c33e84a5157204640f182d500021c4c07789fd069225f42ea82c51e4e0f3c1b2836f254609845b28c2f04ae139a077c4a51572) (ReplayFast.packedGroup 6 0x1a1403241a782923e141a3858f1eda071c18e81a7156613cc1a78786834f1c4c99541a380ee02cc05b8f691efa2e3447f887f12aa0d1c0a4858f0b7a169c68287e50f12488446a831d1f090436732848503463df45c68757114221fc4aa892f021a180a0d1c3bf160d061e9088803100246544298ca0826704cc1fb87eb188901ce242800080e30dcc0cb406f8cee1fc2036c06f0dba1294416807100de00944b6806f0a4a01b2038d195187d01b6416919500e601c4609806f004a20b43b8896d11321a0c037830b03fe01b4038827680df061c037818984e604fa037c07300e226040c4806f1286069c4088c1280df061c03789730312068a037c1891302061c64c88130f1201bc47188fc83131c0433a8981031221f40c3807300da01c40ea897312d6227c1a48c13058a09e20eac0010cea26040c4887d030e01cc0368c991026204440387770f82214c0ea889f0d1e24b42cd83b1189e0e9425f89431b2e08be2ce870683ab01b40388349184501be0c4887d00de01c41a3833705a208ba0d3c1870e2601bc03987e303aa4d3c4a9418985f606240c381d70e2601cc036847f07be250c4968981034e165c33d87bb08ee11e425f83a50bc625cc0e0896b056e458c61442fb913e26040d388170a51069e03980711bb506260c38c6708fe0c744a188d3130201bc039807118263b04408834f0fc623f40ea8e7512a5061e0c381a70312254c03981df045f12944694189827e14ac0008323071a0c7c11785550312005c17d813511710bee2d1806f00e613cc0ef874d216622d4093884c834f2594191838d063e08bc17d8188830f069c0c342fb826a22fa0d3c13f0e220004191838d063e15541a08189026a22fc24e88b4830f25941b0818710fa01cc03881a71286005c367898105f6304c4038823073e25cc736889f02da0d1447e439f84ce023c44f418792ca16540c3889f06c226041cf897300e601c433987bd068e0e6c0a988fc873f0004039892307da0c740c488d3076626021b0c07300da01c449684030f761f9c6098980830f0d242ca806f00da071c0c387590fe6097a190c3210cd610221afc4a5000504e61af8360825f00b448185b681cf039c097813885f70dc49928e6d23dd0ace8ee837e81b318f468080d885270acc68082948273352409c8f00835706ac35682fa809f013c9bb40b981720a4a11ec84b0fe208f21cbc3a51cf60bea1a0cdfb1a020de219ac4e500310cce4a58122807f3d2c6e4812d1f5100de01b8f751b4500de01b803e8643065c3a5800685cf083c1734315941a00945094313909e456a188c6cd00c90c1e2ca819d838e0672181c7eb04bd0bf629c869685471b3442441e39a2a146a091c6770dba12bc8a788331b06048c95d82a30b361c8c0f186a081070c7404140218b1a228a00fc021003d072e08581ca819f033c6664211877e084217dc597097502a638980a885a7162c5de42cf8bf215da15ace3502790aa633b8bfc81f71c4c34440b5816a03ea14ec6c7095509d6378846c84b30bec17e42579b8e0b3a129cb8d087102a605680a884774c1c59f91c0846f13241e941e381b612840f14233a4ea2aca116cc8f04b104ce3e5923b0265089e62080f2822b0d3c08a4225918a44142328d9a840b0f1400741f5840a2bd40fa80a315dd07d61028af503ea241c50e4205871a2bc4191831f14e207ee117813483eb00042928af50cb2008a0f9c7790fe9062e1dd818a83c3046453c41b18362284a0efc54d2521076e15991750529074e662884106f9058e013816283431c1c2b581a08363080c55b408f8d1e023a0d2c3471045068e000855122d6439a0cec5390b464a1208ac247022a07ea0cac5511d21063644d8d2682e307045e141598afe45820a8c25306b60d0209ac221008104ce2778574823b12944d341019b7208e481740f381e60c7c54c810125de03cc191811b845e0102087c1df01c904061c680f381e62d5c0518b5c81e72d740798525148503de19086d300020cb4169838d052e0c52079c0f716ba005c0798683229d03de07980f706422d6c00b826716ae35642ea8cbb084d03ce13180f281ef2a6400b838d06461754977822f18fa109a079c349068a39bc4ee40ef834a07ca06cd0411bce08ec7ed40a58e0649e45f7837a80cf2d9c08589fe80ab18942ea4045a6220094453404181b201047f8811d085a3fda020c055008a01040528f9501e631b40e880671b0203bc8bf8ead002604a408f8f1081df31b407980a51f2a0104022805503a2019c3898b9f21d60a3c6ba4067923e12e48e8405580821d2c0528f9501e601140ed81b100a901160778fed093e014402080a51f2a31b40b7818d1d5a3ddc07b81011b0204a409b8f111fe606c4033804505fe47d411283b70a321572022cd8101aa31b40229341177e3fa45e28fdf205a35d430b8c50808b0114079810e80cf01040528f951d5a04046c081371fe603cc63685d90e0a019c7f58045021f20ec2478c851ae9019e02080a51f2a06347bb8ead0202360409b8ff30b9e3fd42ec85bf00ce3fbc2b6847c80cf31b40528f9500821c140808d8101aa3ab40c68f7701ee05bc0778fed093e01442438d8f07b63f7c6ba8bc500cd04063a5804081df01043a58ead1b0202947ca81291e2230f401480ef1a9a3fe2077c0a51f2a36040948f110362)) (q (ReplayFast.packedGroup 6 0x7c001807302da2bac60e8a1a80e7007c36e88330e4601b4001871303ae0fcc2948a5280db149400f4063803e000c031871303ae0fcc5b9406380c62b9c001816d16d2007c36e883310561c8c85f801f00062dcc33b8645095e1c243508707166e0afc1a684bf0b3a25c2031c01f094a096a00fc01f14aa018c59d806d16ea1a14001807316aa11fc5b791c7262214e4162811080e701b45ba806316760e9400f8a550406024c0368b7500c62cec1d285971139007e0398c8703fe01b45ba80631676007c5aa83a518423a543e787fb0125007e0018073003e0ebc0004073800601cc07b8b551b96000207bcaed01ee2aac1a78063167601b45ba83a507322de207bc32d00e7018c59d806d16ea1a140ff807316aa30841d2889d0c0d024e0318b3b00da2dd4342860680e72bb400184a515560b4423f83f516dd01b64aa806d041e01cc576850b065a027c3a48aaa80e7083c7b382b70d1a0b54888800107da3a3412a81fd04b20a4a036c07314aa01b45768b79048e0d14031875316760b141678c21091231dc6b68819202901ce00186cf00e62d52036c003123201b4001816d1556024c488871300b23f846ae85e3023216741a84093800611fc0b6406d85aa000c1a6816d00061e2c19e82ab0e2625545c7863f0a1a073a031c06d16ea00e45bc800300da2dd40498e6d14aa1a0c34580630bce1af436285f30bea133411d8b5515da1b3c1a282471892439c00b406380da2dd434580031cda018c37990e702d9018e576800100da2dd4345862103fe2de47368a5523fe018c04f406d800601b452a80f715da1edc5bc411b839a3f2a07bc00309aa000c036c08f16f1008e62f8f348007008c001800101ee0c8c09f87110aaa155c00b867f0d9a08f2011c00300460c7c552838d05ba2dc2001c00300462dd433f800300da470c5b7802316ea1b344f780f700df1fc4181406d80060004037806d08020e1408b406f8006008c33f8b7480db000c03681f701ee000c0118b750d9a208c0378b3b044a2de2072c10b035501be347862316f101b6001802316ea03dc1518fd0804701b474b806d041e000c07b802300020fb40f38659022e2d5404f8b790d9e01bc33b84331032090c10486a28047000408d802301c9046e33b868116710396036820f00062d5432c80e4804701b400180f7004619641e789ee80db000c07b800100da2954086811716aa1b3c213406d800219640de4003800603dc0369223229d01b60368003014604a400091ff023504a603683890b6a0e14000406d800604a40368baa825304a407b914e8253000c07b86f71b3e1a0c51a4003894a1494094800315ce096e7058aa482fb05f45d5838504b504a617380f700020fc4094894913d20ccc5b941298a4a00045c686d901ee488c8a7811b23fe1c7c3d4411ba446495416d410f9552307450440f785f603dc08d810f0692293c0948b750de61b7441590bf066e006434790e722b62da219bc10f069203dc17d8a4f040e08340948b750dba20ac85f88330e4620b48ca87cb0df2046c5b9840b154a00044a48b8d0df612bc38486a10e0e0b04163834d06aa12840778c2f014e090c6e08c130d5a1b9429f88a70a12342c5a842fb8236321c17d812916f2046c16a831583fe0c267ce87f904710bee08d82e78816000a094c8c90237043c1a3812915da0c7c08d838d080a29ba094c10f068e03dc1af8ae6821f03dc4f4810f06be27ba087c31f02360e344d1822113d503de07b81290a4a083c1738347021e27ba173c10f15d904a6094898f068e286a094c345069226ca07bc0f7025227b216ec221023504a609480f70692294a094c0f705aa1494173832316f103de07b850b01ee0bec16a86f90252027c2528187155504a616a812881ef0bec16a86f906120b7407b8e2f131d03de1a48a5501ee046c1108a0886130c241a4838d14a90c261c689ee85f72e3416a86f90002149436e882d10561f2c8ca90bf19420b7438f82fb183a263a17dc349112a290216eca51069227aa16dca5303d22942167c10d000104ce2a28132853f1a3c04b8455075a125a132c10b07ad04ce2d08132844b17ac1124239901a214464891a081530cf4054826484572cbc1154229856213da0b0c9a7062a35cc6af40e9a1c203a205bc92b02c20cfa059c0b3016e16ea0c0c5a103e904a619182e6819f036c25080ce80db307468b404f80da013a091c06d02450136036804c806701b4019410380da46a2077c06d0e81035603687b0819f01b4918405185f608e42f8830b0caa0b3c98c9061045214fc838847b0caa397c6db841d0c3241b40289067096a150a028c0d5093e195402883f10c4a45441c387a5239646fc8f380cf05b60b740c0830900ee407482580ef1f0d033e1df8655197217c436a8cab0206087414f80750aca3964225875d00fe033a081c1031e6e04a476342398caa0bec2f88643008214fc838840d0832186c6db86750db620cc39182390d450bee32a90788517168c2c4828b24a223ca149ccfd052509e63468e6d083d09de0aa88cc82370c8c1c6811a84e71ac41a841d589463a3433041a781e6132459440599c9a075c389800100b2137c26b892b137e0df20d1c5650346069c0ca9310834f15940d181a7032a16ca0d3c1a702923e1461b8c39021a0c741b9836721963e2c1a78ab7152a) (q (ReplayFast.packedGroup 6 0x13fc55a409184260c2a045cc8d0005017e2bf8002809b224c001403f84ea06bc17540318b4e000a017c6850a2100560178701002a0a6c3a5802f0e02005414a924f00610056380802f1dbe1bcc0269321007e005483a404d8592025c3a5840f0e96017c3b4804d23161d3c0938760809b1bc4001881524fa112201fc7010de64c848c38192805f00bc3358e46805f02148f5800b005e0dbc91c402f8de200bc22e84b5089100be37886f3012e110480b821a803b0004389801d1a1a25ac346802f1a36220c13c402f841e007600e874b24c500760eb80b70f16007408982bb016e1e2c07b81c10002075c00e811307be39340268019007e173446882b9005d013605b80c90e26077201fc0f7011616bc001849b0002018c0eb80b70f16007406b843b0e26357406981f1048a16741ef8113069a006c7f0803f009a2d9c4568b32809b0e941ce83a7169a0b041a8804d04022c5a045c00100c6075c07b80b70f16035c0458e370cba070412283df1c9a16f409c80c50f3e0ae40db80b90122210c0cf83bc81af02dc3c580f7038200040eb82451c9a039c04580d9020e035a073c0f7016e075c3c5801d0226039a06bc5bd018a0ae40db80d6820f1e2c0eb801d0e26030c1f2864b23460acc11540d9800203dc05b8063019200743c583df0e260c3406c84b7086a0c7419c86d705aa0e3a06cc1d7016e022c3c580f7038239342de8139016e1e2c07b8245036e0362073c5cd01cd03de00080b703ae1e2c00e8113029e001a064d2070f1502de000806307be0b2405b86b50d7a092c064805f1afa053c20892190c8d017e378854100bd03260eb82df0ebd02de873828f24c5029600d8c9b0191006e00d84a5156d006e00d81de80430bbc0fd809e803700841e38003016e006c0b6891108fe02945b0886f156d008605b8021003502de05b8107004203da083c0b7034e27ec23a8b7d020e04a20d3c1a7016f1bcc05b84bd078e323c26341a780062df40cec1c7029b14e4145401b94c227ec44b801b016e2df4000831d034e2adc27a8025029a22045a481bf00fe132408c8e1c8037321c0ff8a61058a1a0c4fd8349000612a42c782430036433c71480fb804a000200dca61058a1a0c4fd83491692028403f801b17a22f541b292a307d6309a05bc975016e02d627a8713000237540cd8551223202d42d881d101f502d601580af016902de000802113f62d841b880b714c204561a483ce816f31a401089fb016e071408a8ab7026b042c44a853322a904566318287065902de6348713016e2adc1ac8c6305060df205bc71312ea00844fd889518aa0b543e4859d217e178c38484d709be0d3405b80a8804304d40eb8021022a38b457c411588fe38a40528ab714c20b4408a8b88826b00845be81ab033900860f3802116fa2d242c9814b04ae04d20f3c097032e1bc4865897506e606f6000829f00ad02960108713014a238c8738c2503d60c743608bf5190502960eb831d003a029407081968043075c0108c69036e0cb455b81bd03bf2be40e7c2d11b4e21443be84e2837b057c64b8289032500861e3847f07be2d840018b891692323c01041ab894a37bc55b40118a3609bc28a825d00222f643c641a7834e27ec1328b60834f06ac0d38af8835716fc0b641a78a5e2d842c88e2914c20d1441390bf22b506760b68af882c30d248eb41359692132429d41298b7e37dc4ba8129012e000c08d815f02a215c403e80c506da114c34e41298b7e005c5b081cb026627ea083c097020e00942b08cc0821f0fc40004105840e2cba049cabb069e2bfa022c3bf122a43642c68002804b00942aa813e804b12941c28129004a043c082809300060ee409a853f0712011436d882d105648ec85f81610d1e067489384bf092210f485a419d83ea374455641618a7e1b6c415913d105e20b41c486cb000633ec0b087f1252209fa09ac75718d6082c109820482530e1408781050126000c25283b92386043498881290a7204d433a868f008e242436680f6826b13cc09a843d092212fc2e382fd0fd62adc4d58e0514f104d60ef8271038e26aa087cc93090a0ee428c84f909d6146c29584a5020a024c00180450436025c087852f025244e455b8a7914261b341a2824e825307d41118ab2821f009436d882d105620d491d913d0fde043c9098aac821f162486391f10b910416049810f02520ee40828e1b206a025c0b641299926043e1c28093094a04a4345810f004a14fc4538ffe821f04a4347868b0cea024c8e1931101ee1b340878908825304a404983b9263e14646718c87095207b414e4129821a129401280930a7e1b6c1c988a71ff904461e5831b21f22972087c0f70df6043c1a4819d14b9043e06592ab133103de5be89fb062e0672066cd2103e9024e1dc8c8c80e736647cc812d1e3901b6566801880a32a7c4d087ab140d008e3638276800700040288003052e0fec066813f0aae000c09f852b002e008c24e81a70a75008e0018aa3071a000c191802280a3000c02880638aae04fa028c05100060c7c191838d00462a8c2e58aa68047000c38883410b660464011813506610146001813f0aae16cc4538003063e0c8c5528e150b71007e16881148007007c05180630006007c36e882b217e1c241a7801f0dba20cc391806d0a52043c16d8001063a0142001c06300da) (ReplayFast.packedGroup 6 0x4086801b0a5e071c29c86cd21f100ce00285bf02da09944ff4031800a27fc00cc3071705003e72e8002801b13d40014005894a0064002800106160efc048820b056a003a002c0190a4a006400684a5000a00c436e882d0f960004185853f04160ad4019803502da13a401d839b043a244c0b1800280770c2c0b691ff2266082c29f86550db20b540b688970aba098407490911cd23b8c81e90a108d6060c162898a806b00cc00c84a5001a001401886d900020c2c29f86551c0e393c2ae8320806700640068005000214fc8ff8017059500c600086dd105642fc0198019001a129418587090e0e0d34018924302c6195472b8c2f11ae30b41f180fc8067003400280190dba30744198723006607d4322803b142d00ce36e882b217e307400284a51c16456c505400d894a001400b800d0066028c4ed86dd229e20ac1c590bf183a28846d38a0e8067003425280190a4a241c0f48380801b0064292800d094a001400c816d00660ad40228907006a296a022c2b502da07a401a8c1d14b100d637980010616024495283bb00061cb40b180c680671b7441987230066241c51e864514b500ce36e88330e4607a460e848d14b100362528005002e1b2c07986dd105a20cc40080a302da01445ce87f101364844274400580320c2c0518033001a31a430a86190c1e01dc01a86f1000a0004048804523aa453c899820b0dba20ac85f86d90a7e012c1d1831d05ca1d8c5dc86d7009e08bc2c0404f813205ec0c18e391cd219ac1b785d7009e021a04cc0091dc605fc754866b06de175c6a5804f81fe10d2025ce5903063b1a019c01918f60002006c003003201dc05180050002024402291d5229e1b740068c1d1c0e0b54150400d8006006403b80a3000a0004048804523aa453c185820b001a12bc053400da29e07fc00083f10e261b7441590bf10661c8c3b2882d232a48ec2df82c70582029c38487070d4216a42d681ad05ca003411f804b0066033c3e1876d09a2111404c90d50cda17bc41c400d8dba20ac85f914f014e1c1c38481ad0b5220cc39186a1105a465491d804f0f861344006809902864702053c9971dee13a204cc44521921ab4336400da29e1b7441590bf105a1b2c703800d0e121c1c2d48ef7065606b4027834a808b1c4c3458ac307760fa426c809922fe178c0568174800b0c2c0ff80010e261b744198765008a1a2c8738ac3000a09040be40458dee1bec185820b0122000421b8d0b0aa214fc7be8875008a21aa051c525003101de00c852500ee47542304077854e0002036ccad24c500d600c8035061631a430a86190e26475436e882b217e20cc3918001120e217c4cb876307e61a84383866b097e16745ff8434806b31c400cc0010152029c0368035004a006445580a300ee3a12051c0a3004a28e4562914e80ef14fc03680a7004a00d400c871b00ee16749b481bb07d646ac47886db185e20ac1a6872880ef01b401a80a7004a006438d807718820fac541816a80ef01dc0368035014e009400c88ab0e3628e405480a308be116c0608165016a46b48a740a9814e01b401a80a319f62e34000802500320cd454183eb016a066c67f88f1185e0d3486040a7806a01b4051800107e2029c4ef8ce116be24d409140a7814614fc36d882d0f9622544fc8c1d132501b601a86dd105a01b405380a313f2132c5af40a780da029c00080a312de1544012801917e6081c68540a781461b7441a87ef16f60004012853f0a4e2d1a036c0b70de6029c36e882b217e20cc391882d232a00d405186d90e0e19dc0f486a10e12167425f834d171a000438983f3097a16b46bf81d103b2006497c82e500da083461780a904860a1c6098c6907de23640b383d50386079205bc035014e000436e882b217e02e405b80a3017626dc38983f3189a12940e28add026a29ca05dcbf907e21b7441590bf0146369c08e80a3068e3a0c490812281731b7441590bf0d1e31a405bd1f30005029e29186dd105642fc4198723105a465401a80a312ae19dc4f88707095e1a84384859d035a0b1c16084a100660d3407787c3014e02dc0008c0107e2048c26886fb185e090c60990d5087a1b940018959044d02de36e882b217e1c1c25782c10146255c38481ad10661c8c35080cf049a0b1c01987c309420bbc1ab8e83021e1342038c015012e432c03881bc806b1b74415913d006a007405180b7094a02e457b8b7b156a0b5429f921321824b1400140b9806a007405b86dd105642fc4198723014612bc33b86a10e0e1c2415f84bf0b3a0d344b88019041a148c0fa821f114d02de01a801d014602dc5bd84a50dba20ac85f80a31bfa2ad205bc3250dba20ac85f88330e46007405184af0cee1a843838709057e12fc705859d069a25c42528c010c8a2a3a01ac0a30dba20ac85f80b7006a02e4162915b14ad02e605c83250dba20ac85f91cf0146374425780f916f602ec2e0914e8173028c25784a5156900d605180b7239e02e42528035069e12bc55a40358dba20ac85f80350e1614ac2ce826d1af902e638981d701460fcc1628a5e816f1b7441590bf016e0afc05c816d00b222dc3c540b981462bdc60e8a1e816f032405180b7017205b450f40c98dba20ac85f847f02da456c0fa40b9814602dc0b68c1d15ed02de8e7853f0e26075c05183f301f22d7c25f84a51afa)))) (q (q (ReplayFast.packedGroup 6 0x112493b822911a2485c2f1401383ae004c931874b032200040a7894d000d004e0eb871324c6004c070921b016202bc0c88171003a075c0c8871324c6004c070921b06fe0344873808d011202c40dd8e4d12320c0417c85790d9201cc5e6802080e72714348401383ae064400e9263010225343a58e9b00261c74605833b06022392009d2630102062400984a5003a1c4c19c863b00760272009c1d70322004c0ba9263010206244a6874b003a393446e859d027224ac03940d19c220b0a040c1d724c61d2c5e08175003a075c389837d059a06440dd8b8f0562498c009894d1c9a26fc1be8d6b0b3a1294039c52b003201cc068803d048e1484027403d81ce4c52009c1d70e26004c1be92631c6e075c0c881bb0e26020439590e7103e00f44a6826a8027498c71b80e30e26075c0408191037600747268139000213641878cad0026049413541758002063400083a3004a31ec69381950d7e3352006c00d0a2905ae2c4858d014d059e2b2845c82c715940b540038b02000a0afc583000505762c2800282a7114c001414d88ae000a0a5c5af000504ee0af8002826713ec001412989fa000a091c6f1000500465728010823b1a141cb41178aa2078a07cc3fb01f10456389853c822706e429841118a5a14ea087c5a704590436634800281f7142c04f40d9822a02a2065c50b003502ee07d80cb01b213d405d8d27000103ee07d80ca819f0d3c01940cb819e006c08680ca819f00640878203019e026c2cc8092819f032c05d80cf0de212f2087c0cf0de2032c05d8f9d0fee2064294810f0b3212f404d410f897a024a086c0bb01f631c406740bb817603ec00b410781320d3c03340fd81fa028c6f78032804305740014005800a008200dc0050035033600280cc81ff001408840fd800a068a07cc005021903de0028fb481e3001417a40ef800a06c2074c0050465039e00281e081cb0014289409f800a027a06ec00507950366002840081af001410b40d3800a03c2068c00502f102f600280bc819f001408b4047800a011a065c00501b903260028e08818f001422c40c1800a47ba05dc005236102e600288d4816f00144a240b5800a2cca056c005152902a60028a3e814f00145a140a5800a2762051c00513ed026e0028998813300145504093800a292a048c00514b9021e0028ab28107001456b4077800a2892038c00514f1019e0028ae280cb001447f4051800a23e2027c0051425012e00289bc806700144d54031800a279200cc005003201445b34019800a00cc0278b83008a012c4ff800100622bfc00c800313060844188801a80a30014019804500622bfc00c8003009627fc3678064809f0014025830713fd012e2528005006600745c1803115fe37bc55d4045800a01147368370808b00149924031800a0064001804516ce13bc0278b830b123c4c16a804b00610116002804f1706321c0008019000600cc022814d13fe07140c783ae80630014643804f170600cc107801b00021bcc0288031169901463e481a8809f00140198c87041e006c103820d03fe000437980190006260c00e84bd264a342c5a68b6709de019c1cb404b8fb63192022c005170600640ce80028063001400c8003006612f40128b83002e2d9c09981cb13fd00660188c87003100e691a813a8063001402581ff008a00c400d80390032260c00080b5004a12945c1838301a22d3455d84c906260dd417e404b800a012c00c86f1006600040278b4d06d2432a027c005007200c400d81ff009e2d9c2768396809f00140228066809700642e2803280630014019868d18d22e0c0188b4d099200e4068912a806300cc01880188073001400c8033264a0dc4018c03902a500660028aff008a27fc1a3801906ba2d9c36786f10066012c411883f0ff61f440188713097a2d347d580e50035012e002800100660dc425283ed15761d2404f4045800a00cc4c18071000a00cc00e8b4d0f3e006400b8b671306356c00080451f0600145c187cb0fd603446c24045800a0e6c1d2801b041e0fb42318f6703a900660198019003a052a00cc00513fe0064626800080670014000804b006604341ae805080671294022800500662bfc55d82d1009627fc0008a67068a138c3bd87830f96488444a814916ce3134001404b800a012c000804f021a005c028c005000204345b386cf14ce00cc57f8345084d013e0258045800a299c00d86cd0a5e2e0c000803315fe0d141628237169a00945b3801701a20112025c04b000a11fc5b3871323de013c6be859d008a165c2c58b4d1586000a027c00508fe2d9c367800114ce00cc57f834509b22d342cb84268097001423f800114ce006c2978203009612fc26c82c5014a10fa025c00508fe2d9c0198d7d1c6e167429584ed094a001455d809302320d42022c0050d9e299c0198aff068a47942528092806700140198b830e26011400d804b1222092402c8858809700144ff8a67008a006c10186cd000200cc5c18983009602d401284a904f62d32025c005008a032c2978b67079e27fa022c005000200cc5c186f314ce04340248b67169a1b3c02289ff246e0a92022c00500662e0c000810d16ce020c55d8713122201646be8d5d02321674276886f06a22184001403b800a13548fd801a806b088463e4033800a16fc0b680cb13fe0e0c0198b67000a) (q (ReplayFast.packedGroup 6 0xbcc0f98d3c811b00cc6f7804a80930004024808d23fe1d2c1bb40b18a160112057c0670b2e020a055cb971fa1025e33b8018811b13640c5408996d60572040c68f092901f60608019013e0b54717406985aa20a4034821526e901ee003803280d3009c17081ef03da353c9ba40639942006202ec09f0866006202cc2d30ae60524018403b839607d2015c1f51e42019a001c02b05aa4524001805d007605b402c80091afa018c0588268805700ac471803b00d101e62c58f7e80d3000c89d403b8e06000c01d406385aa10945e6405d8de6439c015c16d00070074001400f8e12465c386400380c604ec001868f012e37dc02e807900d1000e031813b000602040ae80b300f9000e001834d00c604ec0a885712262322400d80d7003210f403d90e124fa3ae4495809f029a12cc015800f0d721b0c09789670ca1000e644801b01ae0064031813b067e1b1c0ae8003005610f42ce880b013d018e03180890032023408780a6811b0064644801b0bd61b34279915b109e4654412917d1b8102260a1815b0112322400d80630002029c1d780f309de0b8c00c40898b1216840a1915b247a341203ec6c7026604a40aa812e80570544898815d0006438493e9271096600ac2fb9199074101a604b811b027601f40a8857100d203140a980818276057a039c2d503fe083c00d806d86120062031cb8d05aa1a3c04b85c51c9206644a0800109a6136c1298063018a23ec157844080c7055c6a7888700f90116029868d00da00040318299042201cc04482950486014c346810d1cda00740028045013e00642f680bb0baa020433780a5016a020c40386cf03490226039800100a61a34031829904220434036801d017639b400282bf008a43c404080a5016a020c35186cf088d020600c8167088a3b72039c0530d1a238a036c05300e6083c0364073813e00642f680531cda16740a584f31a4a068411080ad063a02aa036c00100a61a34389806d0d7a439a036c68d09460f0c3104063841e014e32e80050baa3ba201bc63900d90026252800911c619d401b8059008500de16a80010012238c33a80370032010c0eb8d7d02760cfc2ce8193068620a41a68d8f0486057435c83cd013e17b4733866e8087000444b8081190d00de00d8009006e02ec04d8267003100de16a81d70276064c1a18c5105d5002600c84a50012000401281230092006c0b780bb006e1674133804f18aa024a01bc0090002009444b84d90246012400d88e30cea001438985e3038a4be40a180370692024c09a804e806f1b340b780bb030900260b780bb11c619d40028009000e004c078813509da14cc0bf8c52801305bc00280a10011004e00080f90d21001e027807f0159001600981750086000403180bb00e600c42528099023200140038cc521ce19d401b8067020e0d1c6988c110ea100de00381750002018c0398013094a026408c8005198a00dc1b7804321ce19d401880bb190e30bc0ff8243050e024c1a482c51812433a01bc897020e3ca2003c0050002018c0ba8073094a1c4c1be8007011a041a003c0050e260df401b8043057e1c4c87385e30cea12fc6e740058002018c0ba8073094a026402980370e260bfc00280890bc610a4003408997ae178a002c4a500c60d9c1b582e9000a225c08a860b0d761b141de4053806e1c4c04480af00a60d9c1768169063102be17f808981121c4c0ba800100c601cc0e880af06de076401b84a50132074c08c80b7020e321c72b81ff159a129c067809f04423c5409b8d32819f30bc1218655003612b400c40b7899e12c420a8c78815f1294174889705da0b640838169023e411c1828f28811300dc029c7130bc100de2ce807302ea000403184a5013200dc1a6805300ce0b4408c872080a700dc0e0834d0b3a0004031817500e6129404c80b70e26225c1ad8367072a14ac08c82730e4100de021800100c605d400990e700e600c401b808d00a60d1c03340378002018c0ba84a500e61c4c1be81d90b9e02246438c27185e395c5668ca3050e00dc162809281131c4c000806302ea004c1be85cf03a212940398031020e0224258874b0cd60bac6a18b950256385c0bb8ef081130004031817500e6129404c806705a2041c0fc405380860004031817500e61294389808d020e02240e885cf06de0ba417690470d761b140b4805305590226039800100c605d400984a50086439c04686750b3a02ec044408d990e0f9c61740898132019c083808905a21c840938c4a8113041c8f2407380e61b3c000806300261294085803301360224023804b01761a0c27040898002018c08584a500e6010c0098c87112e439c33a808181360b1416a8033017600644148267030e328c00d809f0416195413081191e4901ce00080630086004c25e84a50216029401980730d02027c3a4804b05aa061c00c40738002018c00983ed0036129402184bd014a00cc1d28073069a0d3c0258c2f04860ff400c40738026000403183ed0036010c25e80a5074a0e6400c40438002018c02180130f5a1b0437984a505d248fc2378081179201cc0258033159a0d3c6528cca810348fc36082e9094a1eb4379866b06ce1cf439f873b02ee033c025404380021d2c031807500261eb436086f302ea1cf403984a505d248fc1b380430e760a14083879302160cbc02540738e26) (ReplayFast.packedGroup 6 0x24406e80ff04be060c01c400d801a0012010c1210b4e14dc0b18e211c620524073401385d6022c0ff82f68023003c09e80050002009407c80d30012006c36686910026372c5f8801105ca00fc35c8c2507821464245837304a210340158ca50c95003e0028001004a03e4069800900361b34082800f00263da46e583af17e2393c01182e50212050c010816b0e1d004e05d801303ea028c39a808680270c1c046400f800a03e400c801b05aa0c546434009800a000400c8013032a003c3898005000203e400d806508de02e400482a88027000407c802519aa154435f8514801f0014000802511c6004c0028b8d032900262f586cd0fee317472d888c800b129400481cf001e00241928005008e025c01983cf013100ae0cb8a77013900160028018803b168c0484005800a007200fc0bf229500160028009003e000404b855d098600b41a282470056006c8ff85d519e20172016c00f01221274049402b868a0f4200ec00500120c94007802b0aba130c016802f003a4bec3ee93011fae402411a903e805f130c2ae8009064a003c03082bd0562129401780c7048e0b14808402f864a408c83f824701c900b6002800f09861574004802b064a007c0008131003a1754652869907ca3f1432a801b094a099c07280c701790076261855d001e00748128247018d00ae00784bf0eea04c490c801d864a007c007855d098641cc812831d048e039405e40058002003c3898e4d03ae007426c8493022623441148019000a16740a785e117ae112438280370d2100766be859d00320016002801f0056002400780930a3a0072015cbaf1ee5002600f800f012e00ac0048077058a00b40fa8005005e3dcc3e787c90e4642fc35287430e0d00be004800f0056025c0258047079d00b624e802a8013003c0018009005a0c1c04d402d80120004001800f00561b3c00f809700fa00b400d91ff0626202405284c9022100b600c801f04cd002600c802b003e00240168267003500260078091000a0024252802e805b000c007802b0d9e025c01a8031000a00242528043190e00bc01680d88063000c018802a806b0004007804923fe01f404840318146003c04b83cf04ca0d24048402f816e013a015c06700560062016c1ff054900ae00780010006024c03e801f04ce006c8ff80b5021e00c4004830701e5007e05d80030056019c00b801f000202ec0eb8713094a13646be859d1aba000c01e802b801e005c00f8049000202ec252801909b235f42ce8707109e21443be9195003609f4698804e803f02ec00186f5001e02bc00c802b0b2e02a400f84a5015900ae00c80bb000602bc37a800f0126007c00ec4a50131003e252801d03fe083c00d800f003212b438b8243069a30bc083400f805a003c00e820f003607fc1a787170031003e00e820f003607fc007802b01060b54036402b803a07fc107801b005600bc3fe87d10ff200d40d481f4806b006416a8238805b0074107801b03fe003c056802f0fee2064322808700570014276811c803b003c016850b003600ac0568c8700e2006404c83a50b2e14043ad84c9068e021c00e8032805700b401a8c8700760074002850b003600ac007809700b20064276832680b302ec0528735010500ee00e80bb0056025c0188735190e019a01ac03501e6321c6f78066806b003c01a80a7001e321c6f78082806b00b401a800f190e213c40c80970d42369c06040358a16006c2618dcc805b011404f802d010e127404c402d802e00ac0078263012e1d242e88c87010607d428b85d106a60d543a4864509921ebc178881b220a44ac35781c703921df42d2935b01aa0d2a015c00f0d9e1aa471480b5041e142c058832d013e03cc3d78098801f1a3c00786cf1c52083c285832d013e0a4c2ea80350131003e01d800f087a023c082802b00b201cc03a802d121e00a40998088805b01cc03a8105007601640158019001e10f4000820f003601e4210839b075a00b4094805f0b3a24ea03cc20f003607fc00c84bf193501ce00c803b001e10f4082868f264202040ff820f097e326c00d40598d1e083404a402b801e10f4047868f000200ac25e84d90f5a0b0c40a874b092900ae00c802b03fe083c00d803b011e02ec7ce911b0fea05cc028c1f5068e028a015c019065a00ec047868f0056014400d8b0d1b4e060438340518a16027c2d38221034100ae0198071010e1d5404c400f801e321c107801b03fe086400c400f811e02ec04b800f003200ac1a38823118a201c00d8c3301f500ae007868f0056043404780bb012e03dc48481f500ce0a4407b8bdf22b605ec43b400f811e012c00c800f00660cb40ff820f0432006a007c34f0e92027c00780ca8057023c05d868f0002025c01d802b0062012c0288049097a136400d80190bd623148b4821901562e8419481ff057e08d43a5873b065a076c3c840518062028c2d08f210fc621546e884a5006500ee0398c868057023c05d80970056012400d80190bd623143868347101a20448ca806700a21fe43f188190f7a3e7426286a322d20b4c1ce83a70402128406d82c1028a051c081402b8176025c01580f300ce16841a390dd00b100ae0158347007500ae04b882700f21f6c0a4802a811f0064736808f003503060fa84c9010502de2998431242502ce04f809103ea021c074834f05a2))) (q (ReplayFast.packedGroup 5 0xc00280bf23ea3ca4388837b0ede339a002c00300120d34388837b06f203ac0058005001a169c00782b120ed003e0018009071a1c441a6837b00160de40758005001a169c83b84b50d35003600181230e220d341bc837b01d61c14176828d1766000c1c6800b07221c442528c5f0755002e0018711069a0de4005800d00121c141bd840701d60b3414682ec801b000c388834d06f20dec0758009001a030c129801f039a003c17486c705b20562007c009001a007c0af80030012003400f8711069a0de415885a720ed00360018711069a0dec0e6838d094a016c000837901d6031400683e100ae0b32006c0030e220d341bd837901d60b34001838d094a016c000813f00ae0ba435d8141084601aa004c1890005001e09f8002800b007c2274003894a001400080f90036009400486d70026000c00380450022034c64382d5013e07fc00a90bf0fce018a003c001000a002436b8013000603e4003800f1156003437988291506348c24c40158fea2572007c00705d500360048005000203e40298001000a002436b80130006011c07c80250192006c366800d001e02ca003c0050002009407c801300121b5c00182d505ae016c5ec86c71baa00340038015008e032405d801b0d9a0a04045852b0b4e03fc0b080b2802b003400291330042022a001c00501f200940018dcb075e2fc4172803e8027001400486d7000203e4014848305b213e43998013002a1262009c0050002009407c80d30036002404f85e90e6607fc30087fd0fde016c013811709f20b6401486d70176004c00680df04be0142009c6f309310046002802501f2006c36680d3001a02ec09080110026008c026814302ca137400c834708ce209c3f5878124420072011c00d017616746e28019068e119c41387eb10d2007612f80868033039c04180cd03ea132477d4013800a04842d3853702c603f407380cd1dfd00460028121004a06d488b934701da013407e85a701ce020c7aa81f4801f02ec037400d811a028a003c005000203e401280c9000e008c03f8539014d00260048005000203e400d802501a6003c24181210022000c050800d0b4e14dc0348013000e080c786811900f5001e04d8469000d004e7108e41023203ba006c0010022000c0078005004a028407c84830242006c00c85eb01a60024006802b0026013c06e801d023238340da8e20802702ec16a80050692004a015c0030176001407c802b0035003600280010012003c07c801100060094006852b003602ec0698019004600ae133809a804700140008025017603e400d800700fe15a418180a6800f00140008025000e046407c801b0d9a) (q (ReplayFast.packedGroup 2 0x6cc07a8fc307b900060018007000200140048711027e0dec2958555038a005c493400780060034003800500122abc3888c5f19a500360018001000a195c82540078002015470a800b0c4a08c402080071e7241e42178db9025a00148268fa706d60402005c00300160abc07a876f0c16010415e81008017) (ReplayFast.packedGroup 0 0xc19184a505da000c00580010e2205a4042889706c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7616 u52 52),(R u1 Z5 1)⟩,⟨(R u20 Z868 20),Z5208,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1831,Z6176,Z1831,Z1831⟩,⟨(R Z2582 u52 52),(R Z6896 u74 74),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z268,Z4194,Z7791,Z268⟩,⟨Z1105,Z5447,Z1105,Z1105⟩,⟨Z1954,Z6452,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7051 u52 52) u74 74),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4469,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,Z5653,Z1374,Z1374⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z7200 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z667,(R Z4715 u117 117),Z667,Z667⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,⟨(R Z2344 u110 110),(R Z6808 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3589,(R Z7357 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7659 u55 55),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z5230,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1857,Z6236,Z1857,Z1857⟩,⟨(R Z2611 u122 122),Z6914,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z298,Z4248,(R Z7838 u52 52),Z298⟩,⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z6516,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R Z7073 u74 74),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4529,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1427 96),Z5691,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u43 Z2198 43),(R Z6742 u74 74),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5968,Z1724,Z1724⟩,⟨(R u63 Z2404 63),Z6834,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3635,(R Z7448 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R (R Z7732 u52 52) u55 55),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5269,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1874,Z6304,Z1874,Z1874⟩,⟨Z2657,Z6956,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z4344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5524,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2031,Z6576,Z2031,Z2031⟩,⟨(R u121 Z2960 121),(R (R Z7130 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4582,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1497 u94 94),(R Z5734 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2253,Z6758,Z2253,Z2253⟩,⟨Z3390,Z7265,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4992,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R Z6029 u74 74),Z1753,Z1753⟩,⟨Z2456,Z6858,Z2456,Z2456⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4062,(R (R Z7752 u28 28) u52 52),(R Z189 u76 76)⟩,⟨(R Z1075 u117 117),Z5301,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),Z6368,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7023,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4382,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5547 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z6664,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3105,(R (R Z7165 u52 52) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z641,(R Z4660 u117 117),Z641,Z641⟩,⟨(R u96 Z1585 96),Z5777,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6782,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3501,(R (R Z7292 u52 52) u55 55),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,Z6092,Z1792,Z1792⟩,⟨(R Z2503 u110 110),(R Z6879 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3738,(R Z7578 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R Z7629 u55 55),(R u1 Z16 1)⟩,⟨Z897,Z5214,Z897,Z897⟩,⟨(R Z1844 u52 52),Z6189,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2587,(R (R Z6900 u55 55) u74 74),Z2587,Z2587⟩⟩,⟨⟨Z284,Z4206,(R Z7801 u52 52),Z284⟩,⟨Z1112,Z5454,Z1112,Z1112⟩,⟨Z1962,Z6468,Z1962,Z1962⟩,⟨(R u62 Z2792 62),(R Z7057 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z436 u74 74),Z4484,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1378,(R Z5659 u117 117),Z1378,Z1378⟩,⟨Z2157,(R Z6729 u52 52),Z2157,Z2157⟩,⟨(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z7210,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z677,Z4925,Z677,Z677⟩,⟨(R u65 Z1689 65),(R Z5858 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2351 62),(R Z6816 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3596,Z7366,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7692 u28 28),(R u65 Z32 65)⟩,⟨Z961,Z5250,Z961,Z961⟩,⟨Z1861,Z6248,Z1861,Z1861⟩,⟨(R (R (R Z2634 u52 52) u55 55) u59 59),Z6921,(R (R (R Z2634 u52 52) u55 55) u59 59),(R (R (R Z2634 u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R (R Z7848 u52 52) u55 55),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5484 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6532 u55 55),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),(R (R Z7080 u52 52) u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4540 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1450,Z5709,Z1450,Z1450⟩,⟨(R (R u43 Z2212 43) u59 59),(R (R Z6746 u52 52) u74 74),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3341,(R Z7248 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4962 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5984,Z1734,Z1734⟩,⟨(R u63 Z2415 63),(R Z6839 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3647,(R Z7467 u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7738 u28 28),Z88⟩,⟨Z1034,(R Z5273 u117 117),Z1034,Z1034⟩,⟨Z1888,(R Z6312 u28 28),Z1888,Z1888⟩,⟨Z2661,Z6978,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z4351,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),Z5530,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u56 Z2044 56),(R Z6596 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7141 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z609,Z4625,Z609,Z609⟩,⟨(R u62 Z1520 62),Z5741,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2257 12),(R Z6762 u52 52),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3439,(R Z7270 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z776 12),(R Z4998 u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,Z6044,Z1757,Z1757⟩,⟨(R Z2477 u64 64),(R Z6862 u55 55),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3707,(R Z7520 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4078,(R Z7759 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,Z5419,Z1079,Z1079⟩,⟨Z1928,Z6404,Z1928,Z1928⟩,⟨Z2729,(R Z7032 u52 52),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z367 71),Z4396,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5561,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2082 u120 120),(R Z6684 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3118 u122 122),(R (R (R Z7172 u52 52) u55 55) u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z649,Z4674,Z649,Z649⟩,⟨(R u96 Z1639 96),Z5817,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2299,Z6788,Z2299,Z2299⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z828 1),Z5030,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1814,(R Z6112 u74 74),Z1814,Z1814⟩,⟨(R u57 Z2509 57),(R Z6884 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,(R Z7588 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z7639,(R u65 Z20 65)⟩,⟨Z909,(R Z5218 u117 117),Z909,Z909⟩,⟨Z1849,Z6197,Z1849,Z1849⟩,⟨Z2596,Z6905,Z2596,Z2596⟩⟩,⟨⟨Z290,Z4224,(R Z7813 u52 52),Z290⟩,⟨Z1121,Z5459,Z1121,Z1121⟩,⟨(R Z1971 u110 110),Z6484,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7062 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u12 Z496 12),Z4491,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1388,Z5666,Z1388,Z1388⟩,⟨Z2164,(R Z6734 u74 74),Z2164,Z2164⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7217 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4930,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),Z6823,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3608,(R Z7409 u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7698,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z5256,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1865,Z6268,Z1865,Z1865⟩,⟨Z2645,Z6929,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5490 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z6549 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R Z7102 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4560,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1464,(R Z5713 u117 117),Z1464,Z1464⟩,⟨(R u43 Z2245 43),Z6750,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3376,(R Z7252 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),Z4969,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5996,Z1741,Z1741⟩,⟨Z2431,(R Z6843 u28 28),Z2431,Z2431⟩,⟨Z3661,(R Z7484 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5287,Z1049,Z1049⟩,⟨Z1898,Z6328,Z1898,Z1898⟩,⟨Z2665,(R Z6990 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5536,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z6616,Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7153 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R Z4636 u117 117),Z621,Z621⟩,⟨(R u63 Z1568 63),Z5762,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2279,Z6767,Z2279,Z2279⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩,⟨⟨(R u96 Z794 96),Z5005,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1761,Z6057,Z1761,Z1761⟩,⟨Z2488,Z6866,Z2488,Z2488⟩,⟨Z3713,Z7553,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4094,(R (R Z7764 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1087,Z5424,Z1087,Z1087⟩,⟨Z1936,Z6420,Z1936,Z1936⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z7042 u74 74),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z386,Z4400,Z386,Z386⟩,⟨Z1358,Z5567,Z1358,Z1358⟩,⟨(R u57 Z2093 57),(R Z6697 u55 55),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7179,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z4686,Z653,Z653⟩,⟨(R u96 Z1650 96),Z5823,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2318 u61 61),Z6794,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3528,Z7308,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R Z6132 u28 28) u74 74),Z1818,Z1818⟩,⟨(R u121 Z2535 121),(R Z6888 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7647 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z919 20),Z5225,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1853,Z6216,Z1853,Z1853⟩,⟨Z2605,Z6909,Z2605,Z2605⟩⟩,⟨⟨Z294,(R Z4239 u117 117),(R Z7830 u52 52),Z294⟩,⟨(R Z1127 u94 94),Z5466,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1976 u110 110),Z6500,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7066 u52 52) u74 74),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4506,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1392,Z5681,Z1392,Z1392⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z6738 u28 28) u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1706,(R Z5957 u74 74),Z1706,Z1706⟩,⟨(R u62 Z2367 62),(R Z6828 u55 55),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,(R Z7433 u55 55),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7716 u52 52),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),Z5262,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1869,Z6284,Z1869,Z1869⟩,⟨Z2651,(R Z6944 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z4339,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5501,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R (R Z6564 u28 28) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7123 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4568,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1485,(R Z5728 u117 117),Z1485,Z1485⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6754 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3384,(R (R Z7256 u28 28) u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4974,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z6016,Z1749,Z1749⟩,⟨(R Z2451 u127 127),(R (R Z6847 u28 28) u55 55),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,Z7497,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1919,Z6352,Z1919,Z1919⟩,⟨Z2706,(R (R Z6999 u28 28) u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z343 7),Z4376,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5543,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2067,Z6644,Z2067,Z2067⟩,⟨Z3071,(R Z7160 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z629,Z4650,Z629,Z629⟩,⟨(R u96 Z1580 96),Z5769,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2289 u107 107),Z6774,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3458,Z7287,Z3458,Z3458⟩⟩,⟨⟨(R u96 Z804 96),Z5010,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨Z2499,Z6874,Z2499,Z2499⟩,⟨Z3722,(R Z7564 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),(R (R (R Z7768 u28 28) u52 52) u55 55),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,Z5429,Z1100,Z1100⟩,⟨Z1949,Z6440,Z1949,Z1949⟩,⟨(R u62 Z2777 62),(R Z7047 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4413,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5575,Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R Z6713 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),Z7195,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5833 u117 117),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2334,Z6802,Z2334,Z2334⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R Z5043 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R Z6152 u74 74),Z1823,Z1823⟩,⟨(R u121 Z2548 121),(R Z6892 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R (R Z7596 u28 28) u55 55),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z7625 u52 52),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),Z5210,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z6180,Z1833,Z1833⟩,⟨(R Z2584 u52 52),(R Z6897 u74 74),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z269,Z4196,(R (R Z7796 u52 52) u55 55),Z269⟩,⟨Z1106,Z5448,Z1106,Z1106⟩,⟨Z1956,(R Z6456 u28 28),Z1956,Z1956⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7053 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5655,Z1375,Z1375⟩,⟨Z2141,Z6719,Z2141,Z2141⟩,⟨(R u126 Z3201 126),Z7203,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z669,(R Z4716 u117 117),Z669,Z669⟩,⟨(R u1 Z1663 1),(R Z5848 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2345 u110 110),Z6811,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3591,(R Z7358 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7678,(R u65 Z29 65)⟩,⟨Z943,(R Z5231 u117 117),Z943,Z943⟩,⟨Z1858,Z6240,Z1858,Z1858⟩,⟨(R Z2612 u122 122),Z6918,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z4314,(R Z7844 u52 52),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5481,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6520,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R Z7075 u74 74),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4530,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5694 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u43 Z2200 43),(R Z6743 u74 74),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3335,Z7244,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),Z4958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5972,Z1726,Z1726⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6835,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3642,(R Z7449 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7735 u28 28),(R u65 Z67 65)⟩,⟨Z1023,Z5270,Z1023,Z1023⟩,⟨Z1877,Z6305,Z1877,Z1877⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z4346,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1194 20),Z5525,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u56 Z2038 56),Z6580,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2961 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5736,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2254,Z6759,Z2254,Z2254⟩,⟨Z3415,Z7266,Z3415,Z3415⟩⟩,⟨⟨Z754,Z4994,Z754,Z754⟩,⟨Z1754,(R Z6032 u74 74),Z1754,Z1754⟩,⟨Z2463,Z6859,Z2463,Z2463⟩,⟨Z3689,Z7513,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4064,(R (R Z7753 u28 28) u55 55),(R Z190 u84 84)⟩,⟨Z1076,(R Z5303 u117 117),Z1076,Z1076⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7025 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4384,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5549,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R Z6672 u55 55),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,(R (R Z7168 u52 52) u74 74),Z3115,Z3115⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨(R Z1605 u127 127),(R Z5779 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2294 u76 76),(R Z6783 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z6100 u55 55),Z1794,Z1794⟩,⟨(R Z2504 u110 110),(R Z6880 u55 55),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3739,Z7581,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z7630 u52 52),(R u1 Z17 1)⟩,⟨(R u90 Z899 90),Z5215,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1845,Z6192,Z1845,Z1845⟩,⟨Z2589,Z6901,Z2589,Z2589⟩⟩,⟨⟨Z287,Z4210,Z7804,Z287⟩,⟨Z1114,Z5456,Z1114,Z1114⟩,⟨Z1963,Z6472,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R (R Z7058 u28 28) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4486,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1379,Z5661,Z1379,Z1379⟩,⟨Z2159,(R Z6731 u74 74),Z2159,Z2159⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7211,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,Z4926,Z678,Z678⟩,⟨(R u65 Z1692 65),(R Z5864 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2354 62),(R Z6817 u55 55),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3598,Z7367,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7693 u28 28),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5251,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1862,Z6252,Z1862,Z1862⟩,⟨(R (R (R Z2635 u52 52) u55 55) u59 59),(R Z6922 u28 28),(R (R (R Z2635 u52 52) u55 55) u59 59),(R (R (R Z2635 u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R u71 Z319 71),Z4323,(R Z7849 u52 52),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5486,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z6536 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),(R Z7088 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4546,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1455,Z5710,Z1455,Z1455⟩,⟨Z2242,(R (R Z6747 u55 55) u74 74),Z2242,Z2242⟩,⟨Z3372,(R Z7249 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5988,Z1735,Z1735⟩,⟨(R u63 Z2417 63),(R Z6840 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3649,Z7470,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z5275,Z1038,Z1038⟩,⟨Z1893,Z6313,Z1893,Z1893⟩,⟨Z2662,(R Z6982 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z336 7),Z4352,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1222 96),Z5532,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u56 Z2047 56),(R Z6600 u55 55),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7143 u52 52) u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z615,Z4627,Z615,Z615⟩,⟨(R (R Z1521 u26 26) u32 32),Z5745,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u12 Z2258 12),(R Z6763 u55 55),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3443,(R Z7271 u55 55),Z3443,Z3443⟩⟩,⟨⟨(R Z782 u32 32),Z5000,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1758,Z6048,Z1758,Z1758⟩,⟨(R Z2480 u64 64),Z6863,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3708,(R Z7525 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4080,(R Z7760 u28 28),Z194⟩,⟨Z1082,Z5420,Z1082,Z1082⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨Z2738,(R Z7037 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),Z4397,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5562 u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,(R Z6688 u55 55),Z2083,Z2083⟩,⟨(R Z3119 u122 122),Z7173,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z650,Z4675,Z650,Z650⟩,⟨(R u96 Z1640 96),Z5818,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2306,Z6789,Z2306,Z2306⟩,⟨Z3522,Z7303,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z5031,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R Z6120 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2512 57),(R Z6885 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,(R Z7589 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R Z7641 u52 52),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),Z5220,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1850,Z6200,Z1850,Z1850⟩,⟨Z2598,Z6906,Z2598,Z2598⟩⟩,⟨⟨Z291,Z4226,Z7823,Z291⟩,⟨(R Z1123 u94 94),(R Z5460 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1972 u110 110),(R Z6488 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7063 u74 74),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z4494,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1389,(R Z5668 u117 117),Z1389,Z1389⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6735 u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7222,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4931,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z5934,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),Z6825,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3609,Z7412,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z7703 u52 52),(R u1 Z38 1)⟩,⟨Z969,Z5258,Z969,Z969⟩,⟨Z1866,Z6272,Z1866,Z1866⟩,⟨Z2646,Z6934,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),Z4330,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6552 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7103 u74 74),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u12 Z557 12),Z4564,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1469 u61 61),Z5715,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6751,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3378,(R Z7253 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),Z4971,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z6004,Z1743,Z1743⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6844 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3663,Z7489,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7743 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5288 u117 117),Z1051,Z1051⟩,⟨Z1899,Z6332,Z1899,Z1899⟩,⟨Z2694,(R Z6993 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z340 7),Z4363,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5537,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2057,(R Z6628 u55 55),Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R Z7154 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,Z4643,Z623,Z623⟩,⟨(R u63 Z1571 63),(R Z5764 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2280,(R Z6769 u28 28),Z2280,Z2280⟩,⟨Z3449,Z7283,Z3449,Z3449⟩⟩,⟨⟨(R u96 Z798 96),Z5006,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1762,Z6060,Z1762,Z1762⟩,⟨Z2489,(R Z6867 u52 52),Z2489,Z2489⟩,⟨Z3715,(R Z7559 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,(R (R Z7765 u28 28) u55 55),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5425,Z1088,Z1088⟩,⟨Z1937,Z6424,Z1937,Z1937⟩,⟨(R Z2744 u61 61),(R (R Z7043 u28 28) u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z5568 u117 117),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6700 u55 55),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7191,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,Z4687,Z654,Z654⟩,⟨(R u96 Z1651 96),(R Z5824 u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2319 u61 61),Z6795,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3530,Z7309,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z6136 u74 74),Z1819,Z1819⟩,⟨(R u121 Z2541 121),(R Z6889 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,(R Z7593 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7648 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z921 20),Z5227,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1854,Z6217,Z1854,Z1854⟩,⟨(R Z2607 u122 122),Z6911,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z295,(R Z4240 u117 117),(R (R Z7832 u52 52) u55 55),Z295⟩,⟨(R Z1128 u94 94),Z5467,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z6504,Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7070 u74 74),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z531,Z4514,Z531,Z531⟩,⟨Z1393,(R Z5683 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z6739 u74 74),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3322,(R Z7228 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z4952,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5960 u74 74),Z1712,Z1712⟩,⟨(R u62 Z2368 62),(R Z6829 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3620,(R Z7442 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7727,(R u1 Z45 1)⟩,⟨(R u20 Z982 20),Z5263,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1870,(R Z6288 u52 52),Z1870,Z1870⟩,⟨Z2652,(R Z6949 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5504 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R (R Z6565 u28 28) u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z7124 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4570,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1487,Z5730,Z1487,Z1487⟩,⟨(R u43 Z2250 43),Z6755,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4975 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z6020,Z1750,Z1750⟩,⟨(R (R Z2452 u107 107) u127 127),Z6852,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3671,(R Z7499 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3918,(R (R Z7747 u28 28) u55 55),(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),Z6356,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2713 u120 120),Z7003,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4377,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5544,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,(R Z6652 u55 55),Z2069,Z2069⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R Z7161 u52 52) u74 74),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z631,Z4654,Z631,Z631⟩,⟨(R u96 Z1581 96),(R Z5770 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6776,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3469,(R Z7288 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z806 u76 76),Z5013,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u43 Z1770 43),Z6080,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2500,Z6875,Z2500,Z2500⟩,⟨Z3733,(R (R Z7566 u52 52) u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,Z7778,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,Z5443,Z1101,Z1101⟩,⟨Z1950,(R Z6444 u52 52),Z1950,Z1950⟩,⟨(R u62 Z2780 62),(R Z7048 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4414,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R Z5577 u117 117),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3193 62),Z7197,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z664,Z4703,Z664,Z664⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5839 u117 117),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2336,(R Z6804 u52 52),Z2336,Z2336⟩,⟨Z3574,(R Z7333 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),Z5045,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z6160 u74 74),Z1825,Z1825⟩,⟨(R Z2556 u117 117),(R Z6893 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,(R Z7603 u52 52),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7627,(R u1 Z7 1)⟩,⟨(R u20 Z880 20),Z5211,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1836,Z6184,Z1836,Z1836⟩,⟨Z2585,(R Z6898 u74 74),Z2585,Z2585⟩⟩,⟨⟨Z270,Z4197,Z7798,Z270⟩,⟨Z1108,(R Z5450 u117 117),Z1108,Z1108⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R Z7055 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,Z5656,Z1376,Z1376⟩,⟨Z2145,Z6720,Z2145,Z2145⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z7204,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨Z675,Z4922,Z675,Z675⟩,⟨(R u1 Z1666 1),(R Z5853 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2346 u110 110),Z6813,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3593,(R Z7359 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R Z7684 u55 55),(R u65 Z30 65)⟩,⟨Z956,Z5233,Z956,Z956⟩,⟨Z1859,Z6244,Z1859,Z1859⟩,⟨Z2613,Z6919,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z312 7),Z4316,(R Z7845 u55 55),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z5482,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7078 u74 74),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4532,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨(R u43 Z2204 43),(R Z6744 u74 74),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3337,(R Z7246 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4959,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5976,Z1729,Z1729⟩,⟨(R u63 Z2409 63),Z6836,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3644,(R (R Z7451 u28 28) u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R Z7736 u28 28),(R u65 Z68 65)⟩,⟨Z1025,Z5271,Z1025,Z1025⟩,⟨Z1879,Z6308,Z1879,Z1879⟩,⟨Z2659,(R Z6969 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z333 71),Z4348,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5526,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2041,Z6584,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z603,Z4584,Z603,Z603⟩,⟨(R u62 Z1509 62),Z5738,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2255 12),Z6760,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3434,Z7267,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4995,Z758,Z758⟩,⟨Z1755,Z6040,Z1755,Z1755⟩,⟨Z2472,Z6860,Z2472,Z2472⟩,⟨Z3690,Z7515,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4068,(R Z7754 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨Z1925,Z6392,Z1925,Z1925⟩,⟨Z2725,Z7027,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z365 71),Z4390,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1316 90),Z5559,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2080 u120 120),Z6676,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3116,(R (R Z7169 u55 55) u74 74),Z3116,Z3116⟩⟩,⟨⟨Z646,Z4667,Z646,Z646⟩,⟨(R u96 Z1637 96),Z5781,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3512,Z7295,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),Z5019,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R Z6104 u74 74),Z1797,Z1797⟩,⟨(R Z2506 u110 110),(R Z6881 u52 52),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3741,Z7584,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R (R Z7632 u52 52) u55 55),(R u1 Z18 1)⟩,⟨(R u90 Z907 90),Z5216,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1846,(R Z6193 u28 28),Z1846,Z1846⟩,⟨Z2590,Z6902,Z2590,Z2590⟩⟩,⟨⟨Z288,Z4212,Z7808,Z288⟩,⟨Z1115,Z5457,Z1115,Z1115⟩,⟨Z1966,Z6476,Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R Z7059 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z465 u26 26),Z4489,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1384,Z5664,Z1384,Z1384⟩,⟨Z2161,(R Z6732 u74 74),Z2161,Z2161⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7212,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4927,Z680,Z680⟩,⟨(R u65 Z1694 65),Z5874,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2356 62),Z6818,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3602,Z7398,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R Z7695 u28 28) u52 52),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5252,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1863,(R Z6256 u28 28),Z1863,Z1863⟩,⟨Z2640,Z6923,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z320 71),Z4324,(R (R Z7851 u52 52) u55 55),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5488,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z6544 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4547,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1458,Z5711,Z1458,Z1458⟩,⟨(R u43 Z2243 43),Z6748,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3373,(R Z7250 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4967,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R Z5989 u28 28),Z1739,Z1739⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6841 u28 28),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3651,Z7479,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R (R Z7740 u28 28) u55 55),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨Z1894,Z6316,Z1894,Z1894⟩,⟨Z2663,Z6983,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z337 7),(R Z4354 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5534,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z6604,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7145 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨Z1553,(R Z5748 u117 117),Z1553,Z1553⟩,⟨Z2259,Z6764,Z2259,Z2259⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩,⟨⟨(R u96 Z787 96),Z5002,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1759,Z6052,Z1759,Z1759⟩,⟨Z2485,Z6864,Z2485,Z2485⟩,⟨Z3710,(R (R Z7529 u28 28) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4090,(R (R Z7761 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1084,Z5421,Z1084,Z1084⟩,⟨Z1933,(R Z6412 u28 28),Z1933,Z1933⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7038 u74 74),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4398,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5564,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6692,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3120 u122 122),Z7176,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z651,(R Z4679 u117 117),Z651,Z651⟩,⟨(R u96 Z1642 96),(R Z5819 u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,⟨Z3524,Z7304,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z5032 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z6124 u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2518 57),(R Z6886 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3760,(R Z7590 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7643 u28 28),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z5223,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1851,Z6208,Z1851,Z1851⟩,⟨Z2599,(R Z6907 u28 28),Z2599,Z2599⟩⟩,⟨⟨Z292,Z4228,(R Z7825 u52 52),Z292⟩,⟨(R Z1124 u94 94),Z5462,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1974 u110 110),(R Z6489 u55 55),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7064 u74 74),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z499 12),Z4495,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1390,Z5670,Z1390,Z1390⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6736 u74 74),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4932,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5950 u55 55),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),Z6826,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3610,(R Z7413 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7713,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),Z5260,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1867,Z6276,Z1867,Z1867⟩,⟨Z2647,Z6937,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),Z4331,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5495 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z6556 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R (R Z7105 u52 52) u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4565,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1470 u61 61),Z5725,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u43 Z2247 43),Z6752,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3380,(R Z7254 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),Z4972,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6008,Z1744,Z1744⟩,⟨(R Z2449 u107 107),(R Z6845 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3665,(R Z7491 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R Z7744 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5290,Z1054,Z1054⟩,⟨Z1902,Z6340,Z1902,Z1902⟩,⟨Z2695,(R Z6995 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5538 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2058,Z6632,Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7155 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨(R u63 Z1572 63),Z5766,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2282,Z6770,Z2282,Z2282⟩,⟨Z3454,Z7284,Z3454,Z3454⟩⟩,⟨⟨Z799,Z5007,Z799,Z799⟩,⟨Z1763,(R Z6061 u28 28),Z1763,Z1763⟩,⟨Z2497,Z6871,Z2497,Z2497⟩,⟨Z3716,(R Z7562 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z5426,Z1098,Z1098⟩,⟨Z1946,Z6428,Z1946,Z1946⟩,⟨Z2772,(R Z7044 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5570,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u121 Z2115 121),(R Z6708 u55 55),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3189 62),(R Z7192 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z655,Z4688,Z655,Z655⟩,⟨(R u96 Z1652 96),Z5826,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2320 u61 61),(R Z6796 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3531,Z7320,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z5038 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z6144 u74 74),Z1820,Z1820⟩,⟨(R u121 Z2542 121),(R Z6890 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7650 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),Z5228,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1855,Z6224,Z1855,Z1855⟩,⟨(R Z2608 u122 122),Z6912,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z296,Z4246,Z7833,Z296⟩,⟨Z1129,Z5468,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7071 u74 74),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4524,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5685,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u43 Z2194 43),(R Z6740 u74 74),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3326,(R Z7237 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4954,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z5961,Z1720,Z1720⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨Z3632,(R Z7445 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7728 u52 52),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5264 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1871,(R Z6292 u55 55),Z1871,Z1871⟩,⟨Z2655,Z6950,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5521,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R (R Z6568 u28 28) u55 55),Z2024,Z2024⟩,⟨(R u121 Z2958 121),(R (R Z7126 u52 52) u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4571,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1495 u94 94),Z5732,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6756,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),Z4977,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R Z6024 u52 52),Z1751,Z1751⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6854 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3674,Z7501,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3955,(R Z7749 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),Z6360,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7005,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4378,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5545,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z6656,Z2071,Z2071⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R Z7162 u55 55) u74 74),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z632,Z4655,Z632,Z632⟩,⟨(R u96 Z1582 96),Z5772,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6779,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3470,(R Z7289 u55 55),Z3470,Z3470⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨(R u43 Z1773 43),Z6084,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2501 u110 110),(R Z6876 u52 52),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3735,Z7567,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,Z4115,Z7779,Z247⟩,⟨Z1102,Z5444,Z1102,Z1102⟩,⟨Z1951,(R Z6445 u55 55),Z1951,Z1951⟩,⟨(R u62 Z2781 62),(R Z7049 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4415,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,Z5579,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7198,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z665,Z4704,Z665,Z665⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5841,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2339,Z6806,Z2339,Z2339⟩,⟨Z3575,Z7334,Z3575,Z3575⟩⟩,⟨⟨Z859,Z5049,Z859,Z859⟩,⟨Z1827,(R (R Z6168 u55 55) u74 74),Z1827,Z1827⟩,⟨Z2560,(R Z6894 u74 74),Z2560,Z2560⟩,⟨Z3782,Z7613,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7628 u52 52),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z5212,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1839 u52 52),Z6188,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2586 u52 52),(R (R Z6899 u52 52) u74 74),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z271,Z4200,Z7799,Z271⟩,⟨Z1109,Z5452,Z1109,Z1109⟩,⟨Z1960,Z6464,Z1960,Z1960⟩,⟨(R u62 Z2790 62),(R Z7056 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,Z5657,Z1377,Z1377⟩,⟨Z2151,Z6727,Z2151,Z2151⟩,⟨(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z7205 u28 28),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z676,Z4923,Z676,Z676⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2347,Z6814,Z2347,Z2347⟩,⟨Z3595,(R (R Z7360 u28 28) u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z958,Z5248,Z958,Z958⟩,⟨Z1860,Z6245,Z1860,Z1860⟩,⟨Z2629,Z6920,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),Z4321,(R Z7846 u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5483,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z6528 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7079 u74 74),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4535,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1449,(R Z5703 u117 117),Z1449,Z1449⟩,⟨(R u43 Z2207 43),(R Z6745 u74 74),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3339,(R Z7247 u55 55),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),Z4960,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5980,Z1732,Z1732⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6837 u52 52),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3645,(R (R Z7452 u28 28) u55 55),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7737 u28 28),(R u65 Z71 65)⟩,⟨Z1032,Z5272,Z1032,Z1032⟩,⟨Z1885,(R Z6309 u28 28),Z1885,Z1885⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5528 u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2042 56),Z6592,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2963 121),(R (R (R Z7135 u28 28) u52 52) u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z606,Z4624,Z606,Z606⟩,⟨(R u62 Z1510 62),(R Z5739 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2256,Z6761,Z2256,Z2256⟩,⟨Z3437,Z7268,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),Z4996,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1756,Z6041,Z1756,Z1756⟩,⟨(R Z2475 u64 64),(R Z6861 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3696,Z7518,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4074,(R (R Z7757 u28 28) u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨Z1078,(R Z5308 u117 117),Z1078,Z1078⟩,⟨Z1926,(R Z6400 u55 55),Z1926,Z1926⟩,⟨Z2726,Z7031,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5560,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2081 u120 120),Z6680,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3117,(R (R Z7170 u52 52) u74 74),Z3117,Z3117⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u96 Z1638 96),(R Z5784 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2297,Z6786,Z2297,Z2297⟩,⟨Z3515,(R Z7297 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),Z5029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),(R Z6108 u74 74),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2507,(R (R Z6883 u52 52) u55 55),Z2507,Z2507⟩,⟨Z3756,(R Z7586 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7633 u28 28),(R u65 Z19 65)⟩,⟨(R u90 Z908 90),Z5217,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1848,(R Z6196 u28 28),Z1848,Z1848⟩,⟨Z2593,Z6903,Z2593,Z2593⟩⟩,⟨⟨Z289,Z4216,(R Z7810 u52 52),Z289⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨Z1969,Z6480,Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z7061 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨Z1386,Z5665,Z1386,Z1386⟩,⟨Z2162,(R Z6733 u74 74),Z2162,Z2162⟩,⟨(R u126 Z3302 126),(R Z7213 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4929,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),Z5886,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2358 62),Z6822,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3603,Z7400,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7696 u28 28) u55 55),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5254 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1864,Z6260,Z1864,Z1864⟩,⟨Z2644,Z6928,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),Z4326,(R (R Z7852 u52 52) u55 55),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5489,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z6548 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z7100 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4548,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1461,Z5712,Z1461,Z1461⟩,⟨(R u43 Z2244 43),Z6749,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3375,(R Z7251 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),Z4968,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R Z5992 u28 28),Z1740,Z1740⟩,⟨Z2429,(R Z6842 u28 28),Z2429,Z2429⟩,⟨Z3653,(R Z7481 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5286,Z1047,Z1047⟩,⟨Z1897,Z6324,Z1897,Z1897⟩,⟨Z2664,Z6988,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z338 7),(R Z4356 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5535,Z1235,Z1235⟩,⟨(R u56 Z2050 56),Z6608,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7152 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z620,Z4631,Z620,Z620⟩,⟨(R u63 Z1566 63),Z5761,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2261 12),Z6766,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨Z788,Z5004,Z788,Z788⟩,⟨Z1760,Z6056,Z1760,Z1760⟩,⟨Z2487,Z6865,Z2487,Z2487⟩,⟨Z3712,(R (R Z7530 u28 28) u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R Z7763 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,Z5423,Z1086,Z1086⟩,⟨Z1935,Z6416,Z1935,Z1935⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z7040 u74 74),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4399,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨(R u57 Z2089 57),(R Z6696 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u122 122),(R Z7178 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z652,(R Z4680 u117 117),Z652,Z652⟩,⟨(R u96 Z1649 96),Z5821,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2316 u61 61),(R Z6791 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3527,(R Z7305 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R Z6128 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2525 57),(R Z6887 u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7646 u28 28),(R u65 Z23 65)⟩,⟨Z917,Z5224,Z917,Z917⟩,⟨Z1852,Z6212,Z1852,Z1852⟩,⟨Z2602,Z6908,Z2602,Z2602⟩⟩,⟨⟨Z293,Z4235,(R Z7828 u52 52),Z293⟩,⟨(R Z1126 u94 94),Z5465,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1975 u110 110),(R Z6492 u55 55),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7065 u74 74),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4498 u117 117),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1391,Z5680,Z1391,Z1391⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6737 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3319,(R Z7225 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4933 u117 117),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2365 62),(R Z6827 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,(R Z7421 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7714,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z5261,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1868,Z6281,Z1868,Z1868⟩,⟨Z2649,Z6942,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z6560 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z7121 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4566,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1472 u61 61),Z5726,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u43 Z2248 43),Z6753,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3382,(R (R Z7255 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4973,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6012,Z1746,Z1746⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6846 u28 28) u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3666,Z7494,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R Z7745 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5292,Z1060,Z1060⟩,⟨Z1908,(R Z6348 u55 55),Z1908,Z1908⟩,⟨Z2700,(R Z6996 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),Z4374,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5540,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2061,Z6636,Z2061,Z2061⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7156 u52 52) u74 74),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z628,Z4649,Z628,Z628⟩,⟨(R Z1574 u32 32),Z5768,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2285,Z6772,Z2285,Z2285⟩,⟨Z3456,(R Z7285 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z800 96),(R Z5008 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1764,Z6068,Z1764,Z1764⟩,⟨Z2498,(R Z6872 u52 52),Z2498,Z2498⟩,⟨Z3719,(R Z7563 u55 55),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4103,(R (R Z7767 u28 28) u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,(R Z5427 u117 117),Z1099,Z1099⟩,⟨Z1948,Z6432,Z1948,Z1948⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7046 u74 74),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5573 u117 117),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u121 Z2117 121),(R (R Z6712 u52 52) u55 55),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),Z7194,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,(R Z4695 u117 117),Z657,Z657⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5830,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2321 u61 61),Z6801,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3534,(R Z7322 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z6148 u74 74),Z1822,Z1822⟩,⟨(R u121 Z2547 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R (R Z7595 u28 28) u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7651 u28 28) u55 55),(R u65 Z27 65)⟩,⟨(R u20 Z924 20),Z5229,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1856,(R Z6232 u55 55),Z1856,Z1856⟩,⟨(R Z2610 u122 122),Z6913,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z297,Z4247,Z7837,Z297⟩,⟨(R u7 Z1132 7),(R Z5469 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z6512,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2894 56),(R (R Z7072 u28 28) u74 74),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4526,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R Z5689 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u43 Z2196 43),(R Z6741 u74 74),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3328,(R Z7238 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),Z4955,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5964,Z1723,Z1723⟩,⟨(R u43 Z2402 43),Z6833,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3633,(R Z7447 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7729 u55 55),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5266,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1873,Z6296,Z1873,Z1873⟩,⟨Z2656,Z6955,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),Z4343,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5522,Z1182,Z1182⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R (R Z7128 u28 28) u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4576 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1496 u94 94),Z5733,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6757,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),Z4991,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R Z6028 u55 55),Z1752,Z1752⟩,⟨Z2454,Z6856,Z2454,Z2454⟩,⟨Z3675,Z7508,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4056,(R Z7750 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R Z5299 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),(R Z6364 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7012,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4380,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5546,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z6660,Z2074,Z2074⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7163 u74 74),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z635,(R Z4658 u117 117),Z635,Z635⟩,⟨(R u96 Z1584 96),(R Z5775 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6780,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3471,(R Z7290 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6088,Z1788,Z1788⟩,⟨(R Z2502 u110 110),Z6878,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,Z4116,Z7787,Z267⟩,⟨Z1103,Z5446,Z1103,Z1103⟩,⟨Z1953,(R Z6448 u55 55),Z1953,Z1953⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7050 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5582 u117 117),Z1373,Z1373⟩,⟨(R Z2131 u107 107),Z6717,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3195 126),Z7199,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z666,(R Z4714 u117 117),Z666,Z666⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5843 u117 117),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R Z2342 u110 110),Z6807,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3579,(R Z7343 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1829,Z6172,Z1829,Z1829⟩,⟨(R Z2581 u52 52),(R Z6895 u74 74),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3783,Z7614,Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
