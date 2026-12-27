import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s30578 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764092583575559) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 8412634131997808754742) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 828752502127362080) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 1008926169741606923) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 1026932872340865100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 7674638242969750470664) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 1071975469576552484) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 1116994970222805016) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 1130493676490096662) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 828752500785184780) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457353) (lf 999903583229689918) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 1035947767908483100) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 1130517867088445482) (lf 128106595131529) (lf 128106595131529)) (node (lf 127008828350631) (lf 1044926383081701398) (lf 127008828350631) (lf 127008828350631)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 900819985864507403) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 7527172404258653405242) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 828747002958528520) (lf 6510223437) (lf 6510223437)) (node (lf 136905775456441) (lf 130854233047072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957261) (lf 123154631311456) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 1026943867457142880) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7305793433487435923464) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 1035951066443415576) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 1130494776270176282) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005191840) (lf 1071953477733056524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342681) (lf 936859785516154954) (lf 3342681) (lf 3342681))) (node (node (lf 127005875298467) (lf 8043600165833586163756) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 138002266783818) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 972878684648833046) (lf 136355080093924) (lf 136355080093924)) (lf 9328361496))) (node (node (node (lf 4899151881) (lf 1116992771199516683) (lf 4899151881) (lf 4899151881)) (node (lf 401425) (lf 9150566947541339553850) (lf 401425) (lf 401425)) (node (lf 1008921229187940496) (lf 8191075019440519381000) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 136347495776267) (lf 14027202705) (lf 14027202705)) (node (lf 12819325103) (lf 1130493675550572552) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8191291192222633558024) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 1044953871946547238) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 1035922479140667420) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 1130500274231050272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382426180) (lf 5903651740395191353366) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424613) (lf 7969885260326791331908) (lf 3424613) (lf 3424613))) (node (node (lf 58827831894059) (lf 8265060173910305767468) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 999906877268279364) (lf 44535388921869) (lf 44535388921869)) (node (lf 893029) (lf 7969930271034297679894) (lf 893029) (lf 893029)) (lf 125353386082328))) (node (node (node (lf 42334217805837) (lf 918844284475113544) (lf 42334217805837) (lf 42334217805837)) (node (lf 12349489316) (lf 1008916274808094792) (lf 12349489316) (lf 12349489316)) (node (lf 6376022087) (lf 7231871349203642138632) (lf 6376022087) (lf 6376022087)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 100066162565254) (lf 981879282806915096) (lf 100066162565254) (lf 100066162565254)) (node (lf 140750240546992) (lf 720652914045222924) (lf 140750240546992) (lf 140750240546992)) (node (lf 1008928926708908190) (lf 7453160222693544607756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 127555698294832) (lf 3522875) (lf 3522875))) (node (node (lf 15100813457) (lf 1026922976333217820) (lf 15100813457) (lf 15100813457)) (node (lf 12101460469257547055112) (lf 138004682539044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1062977070777794724) (lf 6493992586751244533782) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3441009) (lf 8191327255104513048646) (lf 3441009) (lf 3441009))) (node (node (lf 33538393350187) (lf 9150620983040286703660) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 130856782831710) (lf 114912724033677) (lf 114912724033677)) (node (lf 24696946768) (lf 6272640667264605274138) (lf 24696946768) (lf 24696946768)) (lf 112159246352412)))) (node (node (node (node (lf 548883) (lf 918828891312324652) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 8412697182392592056374) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 6494001599448057430048) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695883) (lf 1026940571136852058) (lf 1695883) (lf 1695883)) (node (lf 2039993) (lf 1117004865827848268) (lf 2039993) (lf 2039993)) (node (lf 16711885001) (lf 1071953477464621064) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 6494019617145101828134) (lf 3211535) (lf 3211535))) (node (node (lf 981886983952621706) (lf 1117002666804314136) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530505183301) (lf 101165137043478) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179297) (lf 7969732107153134878732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 909834889216999492) (lf 3244363) (lf 3244363))) (node (node (lf 6778298403) (lf 1035951066443415580) (lf 6778298403) (lf 6778298403)) (node (lf 128107668906121) (lf 1130507971886301232) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805189808295) (lf 828759098526138390) (lf 135805189808295) (lf 135805189808295)) (lf 3506557))) (node (node (node (lf 1105927) (lf 981884783385329718) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 900822187169611834) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 7969687068957837836296) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315055288) (lf 7969876233336327274528) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998013082) (lf 1117015860944126048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029609626) (lf 8191237149027105013768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 7231979452087373643814) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 125351439925272) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 138001058578458) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (node (lf 3473755) (lf 127557308973136) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 9150404810258172526636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 122058139672670) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 7305766419586253045782) (lf 136355080077512) (lf 136355080077512)) (lf 102258473893895))) (node (node (node (lf 109960827576454) (lf 981886982408585274) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (node (lf 3129438) (lf 1044926384021225508) (lf 3129438) (lf 3129438))) (node (node (lf 1237015) (lf 102258473926680) (lf 1237015) (lf 1237015)) (node (lf 860289795624386718) (lf 138001058430984) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1044953869933281288) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7969786166841337839658) (lf 3391789) (lf 3391789))) (node (node (lf 8191210140627843104918) (lf 900819985864507420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1130512368859136032) (lf 1646665) (lf 1646665)) (node (lf 130307766132963) (lf 7305604289999667413014) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408231) (lf 7969930296323065118788) (lf 3408231) (lf 3408231))) (node (node (lf 90068884532267569981440010) (lf 8265123224305089069100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1130517868967493702) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 1044953870872805398) (lf 7315693613) (lf 7315693613)) (lf 9060565016))) (node (node (node (lf 112711552868493) (lf 1035937872303685643) (lf 112711552868493) (lf 112711552868493)) (node (lf 1396149973036711958) (lf 1035937872572366920) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1540282755513466902) (lf 8191102041038283653128) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233353) (lf 94565113888792) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 1130500272888872972) (lf 1597507) (lf 1597507)) (node (lf 122610177917086) (lf 1044917586317459468) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309887) (lf 7969876242132420296752) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 918844280247222300) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1130507971215212582) (lf 110514274869385) (lf 110514274869385)) (node (lf 196819494387750) (lf 7674584207470803320854) (lf 196819494387750) (lf 196819494387750)) (node (lf 3391859) (lf 8191327260602071187536) (lf 3391859) (lf 3391859))) (node (node (lf 59926403964941) (lf 8043618185729653817398) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 5903588682303826657288) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317387923504) (lf 828755800259641370) (lf 202317387923504) (lf 202317387923504)) (lf 123154631229468)))) (node (node (node (node (lf 1335431) (lf 94565113888779) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 8486511180285328752694) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 6494019613846566944800) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 34638576115755) (lf 9150593986731289870426) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905995) (lf 936849886690279432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 7305703377987562766374) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477261) (lf 1035940071326973976) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681079912863791333380) (lf 1130514567211335702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 7453250294686092181516) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457357) (lf 127556503666756) (lf 3457357) (lf 3457357))) (node (node (lf 15369281699) (lf 125351439925276) (lf 15369281699) (lf 15369281699)) (node (lf 8560262138234951729288) (lf 1130517867491098672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076843046387410583718) (lf 8191147084731138834454) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255))) (node (node (node (lf 581639) (lf 1008906381418037302) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8412634134196832010298) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 6272613635771236352008) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 8191246169420499304480) (lf 2056379) (lf 2056379))) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 10805715085) (lf 10805715085)) (node (lf 4094009373) (lf 137997837049864) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 7674737322161552801800) (lf 6510321755) (lf 6510321755)) (node (lf 3277089) (lf 8191237165519779430438) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 136347495776280) (lf 6375596055) (lf 6375596055)) (node (lf 6912811079) (lf 1130517866014703642) (lf 6912811079) (lf 6912811079)) (node (lf 7181459523) (lf 7674728317161321299980) (lf 7181459523) (lf 7181459523)) (node (lf 3375457) (lf 130856380727384) (lf 3375457) (lf 3375457))) (node (node (lf 2617548809) (lf 8264979109117012951084) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 1130511271360757822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630362445917470762) (lf 7674728322658879438870) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 109960491499544))) (node (node (node (lf 221195) (lf 1035930175722176523) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 1116994970223198266) (lf 1532083) (lf 1532083)) (node (lf 1728709) (lf 7453223270889304653832) (lf 1728709) (lf 1728709)) (node (lf 2105593) (lf 1044928583044513828) (lf 2105593) (lf 2105593))) (node (node (lf 2080579607) (lf 123151744991256) (lf 2080579607) (lf 2080579607)) (node (lf 12819243169) (lf 1130514566271811592) (lf 12819243169) (lf 12819243169)) (node (lf 778331) (lf 5682272791614206427148) (lf 778331) (lf 778331)) (node (lf 3359031) (lf 127555698245674) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777233) (lf 1026920777309929500) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852103) (lf 1130525562998865952) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132933) (lf 7010483406417541988374) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391851) (lf 8191327254005001420868) (lf 3391851) (lf 3391851))) (node (node (lf 102816082649251) (lf 9150566939844758159404) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939107644646129676) (lf 138004682817606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 6493974574551758274586) (lf 15906480301) (lf 15906480301)) (lf 136348770959384))) (node (node (node (lf 918828891648401546) (lf 981896878281670732) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107859607) (lf 8486484170782192386124) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 7010528434717234380808) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 8191246171619522560036) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 100062672109592) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1130512367516958732) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 6272586616372495335436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 1044943977012838448) (lf 3195205) (lf 3195205))) (node (node (lf 3422904355) (lf 1117002666804314140) (lf 3422904355) (lf 3422904355)) (node (lf 128107668906183) (lf 1130517866820010022) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726957799) (lf 1071946881334280214) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424633) (lf 1044957173836922968) (lf 3424633) (lf 3424633))) (node (node (lf 90673421238059478307651620) (lf 7527172402059630149686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 6493884492663606050824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 909828290133966874) (lf 811059) (lf 811059)) (lf 126450682527755)))) (node (node (node (node (lf 1597603) (lf 837769595309211702) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 1026920777712959542) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1044917586049024008) (lf 1712209) (lf 1712209)) (node (lf 206716307144792) (lf 936849888300892192) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051482) (lf 1035947768177016922) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955624935450) (lf 130854232850440) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490073) (lf 882806693175001126) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 1035947767908483096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495683) (lf 1130525562327777302) (lf 13490495683) (lf 13490495683)) (node (lf 123709622460577) (lf 7010555458514021908492) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 972886383511928902) (lf 3244369) (lf 3244369))) (node (node (lf 3691307043) (lf 136347495776284) (lf 3691307043) (lf 3691307043)) (node (lf 50033081294923) (lf 138004682637360) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608659657) (lf 882806692101259286) (lf 128108608659657) (lf 128108608659657)) (lf 9059893259))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 8265123232001670463546) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 7305631303900850290696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1711431637323710524) (lf 1044953871543894048) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11879456905) (lf 126453166194790) (lf 11879456905) (lf 11879456905)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 7674755336560062316552) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 1044943976341749798) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 918828887084204060) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 138004682457114) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 1044946173620207628) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 8191237178713918963774) (lf 3514795) (lf 3514795))) (node (node (lf 162730942431240) (lf 9150422824656682041388) (lf 162730942431240) (lf 162730942431240)) (node (lf 1679437) (lf 1130522266477199422) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 7969885235038023893014) (lf 893035) (lf 893035)) (lf 119856096296984))) (node (node (node (lf 1269899) (lf 1116994970222805003) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 120960776290500) (lf 1044925282630533128) (lf 120960776290500) (lf 120960776290500)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565254) (lf 819749693805658136) (lf 100066162565254) (lf 100066162565254)) (node (lf 17248493745) (lf 138004279656456) (lf 17248493745) (lf 17248493745)) (node (lf 778271) (lf 6272568601973985820684) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 7969876238833885413418) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 900822184887795740) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 138001058660388) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040516) (lf 1044923084546768918) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3539307) (lf 7969930297422576746566) (lf 3539307) (lf 3539307))) (node (node (lf 837764100167843978) (lf 9150593961442522431532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 1130525566220091472) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 6493992588950267789338) (lf 131407076245678) (lf 131407076245678)) (lf 100064886702108))) (node (node (node (lf 81605370723245044590002182) (lf 112159515033676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 8486511192379956658252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 8191120055436793167880) (lf 8120901657) (lf 8120901657)) (node (lf 3326217) (lf 1044949473765752868) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 1008908577555300376) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 999876090942701580) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 828750301761896460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211591) (lf 130857454403632) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 112157300195356) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 138001058709546) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805324288167) (lf 7305658333195195957270) (lf 135805324288167) (lf 135805324288167)) (lf 3539321)) (node (node (lf 90673421238059478307602444) (lf 900819988146356278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 7674476113383164837896) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7674737332057157451802) (lf 2023635) (lf 2023635)) (lf 136347495137291))))) (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 8486421108292781178934) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 6051207670890045292552) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7969732118148251156512) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 1515703) (lf 9150611993433217990732) (lf 1515703) (lf 1515703)) (node (lf 12691900407449987383320) (lf 7969786148149640167432) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 1044957170347261988) (lf 3293453) (lf 3293453))) (node (node (lf 102265185853578) (lf 918844280247222296) (lf 102265185853578) (lf 102265185853578)) (node (lf 8338874188302428700867) (lf 1130494776001740822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 7010501415318493364236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490121) (lf 127556101013566) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 119853881704476) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 1130525563669954602) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805726941383) (lf 6494019608349008805910) (lf 135805726941383) (lf 135805726941383)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 900819990360948790) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 8043681238323460374586) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 7010456377123196321800) (lf 5436448785) (lf 5436448785)) (node (lf 136904835801273) (lf 7305793446681575456800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 1117015860944044039) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 9150612004428334268512) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 999900283486847014) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 123152416636952) (lf 2214846487) (lf 2214846487)) (node (lf 13758963909) (lf 765696606900404250) (lf 13758963909) (lf 13758963909)) (node (lf 9445746397716005126304) (lf 882806691430170636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359067) (lf 127556906319946) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 8264961094718503436332) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 114361558278224) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 999900282413105174) (lf 128108541542600) (lf 128108541542600)) (lf 94567060045848))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772475125814) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 8412724206189379584058) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1044923083607244808) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 7231871364596804927524) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 136348770959466) (lf 1812127763) (lf 1812127763)) (node (lf 12819325087) (lf 1130494775062216712) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 1044949471886704648) (lf 1843421) (lf 1843421)) (node (lf 3260715) (lf 1044957170481479718) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 94565113888796) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 101165808132128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13134604257418382426148) (lf 6051225692985136201750) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457381) (lf 8191246189211708604484) (lf 3457381) (lf 3457381))) (node (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 130855038001220) (lf 42336231399437) (lf 42336231399437)) (node (lf 893005) (lf 8191291199919214952470) (lf 893005) (lf 893005)) (lf 126452897726488))) (node (node (node (lf 80999653353768227677749252) (lf 981894679258415176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9150593976835685220424) (lf 1499191) (lf 1499191)) (node (lf 5570617367) (lf 7305658325498614562824) (lf 5570617367) (lf 5570617367)) (node (lf 3326211) (lf 999900283352629284) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 1008900880973791256) (lf 18143619768329) (lf 18143619768329)) (node (lf 140750240546976) (lf 1130494775330652172) (lf 140750240546976) (lf 140750240546976)) (node (lf 123160269373598) (lf 7674521151578461880332) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211583) (lf 7231979457584931782704) (lf 3211583) (lf 3211583))) (node (node (lf 123156108132496) (lf 1035930175722176540) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455614661) (lf 1130496976098770982) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 828752501456273430) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 1044953874094030918) (lf 3457393) (lf 3457393))) (node (node (lf 26941055131661) (lf 1116987273641803820) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 138004683014238) (lf 121510062301325) (lf 121510062301325)) (node (lf 24696946736) (lf 828753601236353050) (lf 24696946736) (lf 24696946736)) (lf 112159514787868)))) (node (node (node (node (lf 548899) (lf 981879286095626284) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 981884781439172662) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 828753601639006240) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 1035947767908483083) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 8412724223781565628506) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 882806691161735176) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 981896874993221656) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150469) (lf 138001058545686) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345490641) (lf 8191093036038052151308) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667))) (node (node (lf 6778363941) (lf 123152416636956) (lf 6778363941) (lf 6778363941)) (node (lf 8560262142083443769540) (lf 1130511270421233712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 7231916392896497319958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325))) (node (node (node (lf 73735) (lf 981884783653765174) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 9150485882748046737466) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1071941382836535304) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121531562716496056) (lf 8191237162221244547104) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5436088337) (lf 1035953265466703883) (lf 5436088337) (lf 5436088337)) (node (lf 1126002723126591642) (lf 9150621013826612281444) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224362949183415074970) (lf 1044942874816839688) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7305793449980110340134) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 1117018059967332376) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649893058) (lf 1130507970409906202) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6913040483) (lf 999900281742016524) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 130855843856464) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981531652230) (lf 7379535393577343860780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 138003608961118) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930564976683) (lf 7969849206241004863510) (lf 59930564976683) (lf 59930564976683)) (lf 102263641554968))) (node (node (node (lf 13422895238) (lf 981886982677020730) (lf 13422895238) (lf 13422895238)) (node (lf 3691405347) (lf 9150611983537613340730) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 828752500516749320) (lf 14698569923) (lf 14698569923)) (node (lf 3129406) (lf 6494019616045590200356) (lf 3129406) (lf 3129406))) (node (node (lf 30238247673875) (lf 109955994845208) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819308721) (lf 1130507969201946632) (lf 12819308721) (lf 12819308721)) (node (lf 6510338139) (lf 1071975467697504264) (lf 6510338139) (lf 6510338139)) (node (lf 3457325) (lf 1044931881982099498) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 918834384642424860) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 1130514567882424352) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 7969687076654419230742) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424615) (lf 8191291225207982391364) (lf 3424615) (lf 3424615))) (node (node (lf 96218878664867) (lf 8412697176895033917484) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132727140365) (lf 1130525565549002822) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 1071975468637028374) (lf 7315497005) (lf 7315497005)) (lf 9329000472))) (node (node (node (lf 94567664820362) (lf 109960223342664) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396146124410372118) (lf 1117002666804592712) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1540279456575832086) (lf 1044926382142177288) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795))) (node (node (lf 1261056276323049494) (lf 1116987273641295896) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4765294659) (lf 101164465954828) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1071939184081682444) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 8191237171017337569328) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 981894675969933340) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013063) (lf 1130511269750145062) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777123) (lf 7969732112650693017622) (lf 131407277777123) (lf 131407277777123)) (node (lf 3252619) (lf 1044953874765119568) (lf 3252619) (lf 3252619))) (node (node (lf 33538393350181) (lf 8264979114614571089974) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 6051162634893771505672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 828759098794573850) (lf 958563) (lf 958563)) (lf 125353386082332)))) (node (node (node (node (lf 1597575) (lf 94567328989228) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1008906379203444790) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 882806692772347936) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 8486529214475047567450) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 972878683709308936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521677) (lf 112157300195352) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 1130517865746268182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890961569) (lf 7969759128750899150860) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490125) (lf 130855038550084) (lf 3490125) (lf 3490125))) (node (node (lf 15369347237) (lf 1117018059967332380) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443769480) (lf 999895882152001584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 1044931880639922198) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8486421110491804434490) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 6493974564656153624584) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 7969903254934091546656) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 1117018059967332363) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 138001997799494) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 7969885227341442498568) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 819749693805658140) (lf 6375858207) (lf 6375858207)) (node (lf 6912794691) (lf 999883787524096026) (lf 6912794691) (lf 6912794691)) (node (lf 15504023779) (lf 7969876222341210996748) (lf 15504023779) (lf 15504023779)) (node (lf 3408225) (lf 127558248497246) (lf 3408225) (lf 3408225))) (node (node (lf 3288653833) (lf 8412553061706957799468) (lf 3288653833) (lf 3288653833)) (node (lf 981897982156300426) (lf 1130512370872401982) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630362445917274154) (lf 7969876227838769135638) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 112159246352408))) (node (node (node (lf 352267) (lf 102263641948218) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 8043699260418551283784) (lf 1466531) (lf 1466531)) (node (lf 1810649) (lf 7674584199774221926408) (lf 1810649) (lf 1810649)) (node (lf 2105569) (lf 828759099465662500) (lf 2105569) (lf 2105569))) (node (node (lf 3691192343) (lf 125351036682264) (lf 3691192343) (lf 3691192343)) (node (lf 17248542897) (lf 1130517864806744072) (lf 17248542897) (lf 17248542897)) (node (lf 6376087631) (lf 5903633720499123699724) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 130854233129002) (lf 3408183) (lf 3408183))) (node (node (lf 53328528744465) (lf 1035927976698888220) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120453641) (lf 138004682506272) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132901) (lf 7674566193072293806102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3441003) (lf 1044953873959813188) (lf 3441003) (lf 3441003))) (node (node (lf 6862972516324592599178) (lf 8412724198492798189612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 1130517869235929162) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307430383788) (lf 7010483408616565243930) (lf 130307430383788) (lf 130307430383788)) (lf 94567060045852))) (node (node (node (lf 112161729912970) (lf 1008918475777507404) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015642841255) (lf 981896876067078220) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 7231889363602151653384) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 1044943976207532068) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 1116992771199516696) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130514566540247052) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 7969930285327948841008) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 981896874993221660) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 1130525563401519142) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407277777095) (lf 6494001593950499291158) (lf 131407277777095) (lf 131407277777095)) (node (lf 3449251) (lf 1071978771601145944) (lf 3449251) (lf 3449251))) (node (node (lf 90673421184014633310388236) (lf 8043681236124437119030) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666395640378834994) (lf 972878684917268506) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 9060565020)))) (node (node (node (node (lf 106663500660870) (lf 837769595577647158) (lf 106663500660870) (lf 106663500660870)) (node (lf 3288719399) (lf 9150611981338590085174) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 1071939183813246984) (lf 5436465229) (lf 5436465229)) (node (lf 25233924212) (lf 972878685319921696) (lf 25233924212) (lf 25233924212))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455803985946) (lf 9150621008329054142554) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765561280206010400794) (lf 7231979435594699227144) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522841) (lf 891813892429758502) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038606860) (lf 119853881704472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571876035) (lf 138004682424342) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441441) (lf 7674638245168773726220) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))) (node (node (lf 3691372583) (lf 6863008545114027376684) (lf 3691372583) (lf 3691372583)) (node (lf 58829174317131) (lf 138001461477438) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915977) (lf 891813891356016662) (lf 136904835915977) (lf 136904835915977)) (lf 94567060045835))) (node (node (node (lf 1122313) (lf 100064618692662) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 7453205256490795139080) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105595) (lf 1071975469308117024) (lf 2105595) (lf 2105595))) (node (node (lf 14026940553) (lf 1117019159478976523) (lf 14026940553) (lf 14026940553)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 7969903241739952013320) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 7969930279830390702118) (lf 3522857) (lf 3522857))) (node (node (lf 14966595743) (lf 981879282806915100) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1130493677161185312) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 1071967771384430604) (lf 15504007331) (lf 15504007331)) (node (lf 3539297) (lf 7674737351848366751806) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 900814490588217388) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1130525565012131902) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 8191246163922941165590) (lf 7315742821) (lf 7315742821)) (lf 123151744958471))) (node (node (node (lf 1400971) (lf 1116994971498381370) (lf 1400971) (lf 1400971)) (node (lf 1515699) (lf 8265123239698251857992) (lf 1515699) (lf 1515699)) (node (lf 6376071239) (lf 1071946880394756104) (lf 6376071239) (lf 6376071239)) (node (lf 3227907) (lf 1044931881579446308) (lf 3227907) (lf 3227907))) (node (node (lf 10604437638) (lf 837764092583575576) (lf 10604437638) (lf 10604437638)) (node (lf 17248493729) (lf 138004682309640) (lf 17248493729) (lf 17248493729)) (node (lf 123710025195727) (lf 6493929530858903093260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 891813893100847152) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884619280) (lf 918836583665713180) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 1130507971080994852) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062977070778040484) (lf 1071944682310991894) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3285391) (lf 8191291226307494019142) (lf 3285391) (lf 3285391))) (node (node (lf 837765199679471754) (lf 8486529189186280128556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 138004682899536) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040706222) (lf 7010501423015074758682) (lf 16040706222) (lf 16040706222)) (lf 102263909990428))) (node (node (node (lf 1187979) (lf 1117004865827602443) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 1008918473831350348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 828759097586614280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 1071971071529975844) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1026922976333217816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 138004682342412) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 7453205258689818394636) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227975) (lf 891817192172601406) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 1117004865827602460) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1130507971483648042) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608413863) (lf 7674593214670058078230) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7969624018563054534664) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 6125057710773940551712) (lf 2023603) (lf 2023603)) (lf 136348770959388))))) (node (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 918834386655871030) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 8191093047033168429088) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1026940568519524359) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 1035940071595622476) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 8191147077034557440008) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 1071978768111484964) (lf 3326221) (lf 3326221))) (node (node (lf 119857371897994) (lf 1008916274136809496) (lf 119857371897994) (lf 119857371897994)) (node (lf 1613893) (lf 1130496975025029142) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 7231862344203410636812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162443) (lf 130854635896894) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 1117012562409111580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 138004279935018) (lf 119311039013001) (lf 119311039013001)) (node (lf 135805726941351) (lf 828755799991205910) (lf 135805726941351) (lf 135805726941351)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 918834388602028086) (lf 4630618117) (lf 4630618117)) (node (lf 11142112670088899674150) (lf 8265042167208377647162) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 6510223433) (lf 7231817306008113594376) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315186392) (lf 7453367399271520305184) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 1126004372998078634) (lf 1035951066711900256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675210) (lf 7674728314962298044424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 127555698212902) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 1117015860944044056) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 1130496975293464602) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 891813890684928012) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391835) (lf 972891881070067792) (lf 3391835) (lf 3391835))) (node (node (lf 819750800901554310) (lf 8412535047308448284716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 138002669437008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 127555698081814) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94567328481304))) (node (node (node (lf 9664798854) (lf 900822189384204346) (lf 9664798854) (lf 9664798854)) (node (lf 11879686289) (lf 8486511182484352008250) (lf 11879686289) (lf 11879686289)) (node (lf 745555) (lf 1071944681371467784) (lf 745555) (lf 745555)) (node (lf 1941725) (lf 7305658340891777351716) (lf 1941725) (lf 1941725))) (node (node (lf 3422773267) (lf 94560953008152) (lf 3422773267) (lf 3422773267)) (node (lf 12819292335) (lf 1130496974085505032) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1071971069650927624) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 130857454321702) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 1116987273641295900) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 138001058627616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076771388835266596) (lf 828747003898052630) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539301) (lf 1044943978355015748) (lf 3539301) (lf 3539301))) (node (node (lf 90068884478223274941366282) (lf 918828889097732140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140421) (lf 138004682801220) (lf 51132727140421) (lf 51132727140421)) (node (lf 892973) (lf 1071971070590451734) (lf 892973) (lf 892973)) (lf 126450682494987))) (node (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1026930673317609544) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375923735) (lf 7674593206973476683784) (lf 6375923735) (lf 6375923735)) (node (lf 3350935) (lf 127555698196516) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 1026915279751708696) (lf 48930482233367) (lf 48930482233367)) (node (lf 140750240481440) (lf 1130496974353940492) (lf 140750240481440) (lf 140750240481440)) (node (lf 1008928926708908190) (lf 7969669056758351577100) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 7305793455477668479024) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 102261695397916) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1130500274633703462) (lf 119310502125765) (lf 119310502125765)) (node (lf 56631493189671) (lf 7231862349700968775702) (lf 56631493189671) (lf 56631493189671)) (node (lf 3482023) (lf 130857454583878) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 7379535399074901999670) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 16846274792) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317387923504) (lf 7305658335394219212826) (lf 202317387923504) (lf 202317387923504)) (lf 119855827861532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883859898412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 7010438362724686807048) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 8191102054232423186464) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 119856096428122) (lf 1433735) (lf 1433735)) (node (lf 34638710399019) (lf 8486511200076538052698) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354476007624) (lf 891813890416492552) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 828759099599880230) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477275) (lf 1008918473160097816) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940561512800755778) (lf 1130507970141470742) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123710025113761) (lf 1044925282898968588) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 972885284000301124) (lf 3375437) (lf 3375437))) (node (node (lf 11611185315) (lf 1117015860944044060) (lf 11611185315) (lf 11611185315)) (node (lf 7969930299079227113608) (lf 1130512369932877872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266394278) (lf 7305703369191469744150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 8043699252721969889338) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 6051252706886319079432) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058409375531192) (lf 7674737335355692335136) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5436219409) (lf 125351439925259) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 1117018059967381604) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 1071964472581062664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 7674728331454972461094) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 126450951569432) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1130512368456482842) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 127555697999884) (lf 7181475939) (lf 7181475939)) (node (lf 3539291) (lf 999917876880851032) (lf 3539291) (lf 3539291))) (node (node (lf 8486322024707295297670) (lf 7527109346167288709164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 16846225592) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 7305793441184017317910) (lf 58830516477995) (lf 58830516477995)) (lf 102263909990424))) (node (node (node (lf 1138699) (lf 1008908580441292858) (lf 1138699) (lf 1138699)) (node (lf 3691405331) (lf 1035930175990972474) (lf 3691405331) (lf 3691405331)) (node (lf 1777875) (lf 7231862342004387381256) (lf 1777875) (lf 1777875)) (node (lf 25636356158) (lf 7010528450110397169700) (lf 25636356158) (lf 25636356158))) (node (node (lf 1677910035) (lf 112155286536216) (lf 1677910035) (lf 1677910035)) (node (lf 12819308705) (lf 1130511267736879112) (lf 12819308705) (lf 12819308705)) (node (lf 6510338139) (lf 1044957168468213768) (lf 6510338139) (lf 6510338139)) (node (lf 3522861) (lf 891813892698193962) (lf 3522861) (lf 3522861))) (node (node (lf 53328528793629) (lf 981884780365135900) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964805) (lf 1130522264463933472) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 1044919786011836438) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457383) (lf 1044949475913236548) (lf 3457383) (lf 3457383))) (node (node (lf 102816082665643) (lf 8486484153190006341676) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827885064449117683724) (lf 138004280164422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 1044957169407737878) (lf 15906676941) (lf 15906676941)) (lf 136348502523928))) (node (node (node (lf 112159850864778) (lf 109960491778120) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015777091751) (lf 8265123241897275113548) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1071947979906400264) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853262856) (lf 900819985864507416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5033730115) (lf 138001058463756) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 6051225687487578062860) (lf 53332690051161) (lf 53332690051161)) (node (lf 3547567) (lf 7674737344151785357360) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 1008916274136809500) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035271) (lf 1130512369261789222) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643271) (lf 8191093041535610290198) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375481) (lf 1071975472529342544) (lf 3375481) (lf 3375481))) (node (node (lf 26941055082509) (lf 837769593363054646) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 6124949611188743929864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 7305703371390492999706) (lf 958547) (lf 958547)) (lf 125353654517788)))) (node (node (node (node (lf 1335435) (lf 1116987273641295883) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 9150593966940080570422) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 7969669054559328321544) (lf 16040714439) (lf 16040714439)) (node (lf 136356019617974) (lf 891813892027105312) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695919) (lf 1026943867054456839) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1026940568922259546) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625001034) (lf 999900281473581064) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227927) (lf 1044931881713664038) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875817996) (lf 1117004865827602456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940561512599404548) (lf 972859990736568342) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709890896033) (lf 1044928581433901068) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 909835988728627270) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642914) (lf 126450951569436) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560262142083443753096) (lf 1130525564072607792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870067985174806694) (lf 1071953478404145174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791))) (node (node (node (lf 1237127) (lf 1026920779927552054) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 918836585679126586) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 828750301493461000) (lf 123709085524113) (lf 123709085524113)) (node (lf 892989) (lf 7969930276531855818784) (lf 892989) (lf 892989))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 4228341815) (lf 138002668888144) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 8191246156226359771144) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7969885243834116915238) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 837764092583575580) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1130525562596212762) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 130856783380574) (lf 3440993) (lf 3440993))) (node (node (lf 3288637449) (lf 8486340038001930223660) (lf 3288637449) (lf 3288637449)) (node (lf 981896882577490058) (lf 1130514569895690302) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355929156955920744490) (lf 8191237156723686408214) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 119852807421959))) (node (node (node (lf 614411) (lf 102263910383674) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 8265060189303468556360) (lf 12550856883) (lf 12550856883)) (node (lf 1777861) (lf 7969732104954111623176) (lf 1777861) (lf 1777861)) (node (lf 3162371) (lf 7010555471708161441828) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 7113768984) (lf 3691175955) (lf 3691175955)) (node (lf 17248542881) (lf 1130522262853320712) (lf 17248542881) (lf 17248542881)) (node (lf 6376087583) (lf 6051207673089068548108) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 1071961176327831594) (lf 3424567) (lf 3424567))) (node (node (lf 10625473221738958618640) (lf 100062672109596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933166964745) (lf 1130494776941264932) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474179749) (lf 7969714098252183502870) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457387) (lf 130857454567492) (lf 3457387) (lf 3457387))) (node (node (lf 783720904639398026) (lf 8486511174787770613804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 1130525565817438282) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 8191075029336124031002) (lf 16040902862) (lf 16040902862)) (lf 94567328481308))) (node (node (node (lf 385055) (lf 1035940071326973963) (lf 385055) (lf 385055)) (node (lf 105015642742935) (lf 9150566957436944203852) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 7305676339897124077576) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 1071965573971755044) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 900822184887795736) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 936825696159399948) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 828747003226963980) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342661) (lf 8191327243009885143088) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 1008918473160097820) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 138004682555430) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777063) (lf 828753600967917590) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473785) (lf 130857454731352) (lf 3473785) (lf 3473785))) (node (node (lf 90673421238059478307651596) (lf 8265042165009354391606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 7305541231908302716936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 999900282681540634) (lf 2056439) (lf 2056439)) (lf 9329000476)))) (node (node (node (node (lf 872488965) (lf 900819985864507399) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 9150620988537844842550) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 6051225685288554807304) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307144792) (lf 999900283084193824) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214731789) (lf 123154362876000) (lf 2214731789) (lf 2214731789)) (node (lf 11584825526706189451290) (lf 1117012562409242714) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287405265141786) (lf 7305766411889671651336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 10478164998020239958028) (lf 1117012562409111576) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13758931139) (lf 1130491477735243802) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005191888) (lf 7969786150348663422988) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359063) (lf 127556637884486) (lf 3359063) (lf 3359063))) (node (node (lf 6912663591) (lf 7379517379178834346028) (lf 6912663591) (lf 6912663591)) (node (lf 58829040083011) (lf 108864000139334) (lf 58829040083011) (lf 58829040083011)) (node (lf 136904835899593) (lf 909828289865531414) (lf 136904835899593) (lf 136904835899593)) (lf 102263909990407))) (node (node (node (lf 1677795333) (lf 100064887128118) (lf 1677795333) (lf 1677795333)) (node (lf 401455) (lf 8486484160886587736122) (lf 401455) (lf 401455)) (node (lf 1008921229322190992) (lf 7674566185375712411656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 130857454272544) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 11732412989545260630046) (lf 1130488177992351752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305051) (lf 8191264170624869285896) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 1044949473899970598) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 1008900880973791260) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 1130496975696117792) (lf 127007486173379) (lf 127007486173379)) (node (lf 1035953273856082082) (lf 1044953870201716748) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 130857454518334) (lf 3375461) (lf 3375461))) (node (node (lf 58827831877675) (lf 9150485875051465343020) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140427) (lf 138004280098878) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742797) (lf 7674755344256643710998) (lf 7315742797) (lf 7315742797)) (lf 123154362794008))) (node (node (node (lf 1663115) (lf 918844280247222279) (lf 1663115) (lf 1663115)) (node (lf 1466533) (lf 8412697192288196706376) (lf 1466533) (lf 1466533)) (node (lf 6376071191) (lf 6272640657369000624136) (lf 6376071191) (lf 6376071191)) (node (lf 3252619) (lf 891813892295540772) (lf 3252619) (lf 3252619))) (node (node (lf 12215050374) (lf 900814488306286616) (lf 12215050374) (lf 12215050374)) (node (lf 17248428193) (lf 1130485979237498892) (lf 17248428193) (lf 17248428193)) (node (lf 123710025195679) (lf 828744804203675660) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 909828291610361904) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164750401552) (lf 981886979388424220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933703852041) (lf 1130514568150859812) (lf 48933703852041) (lf 48933703852041)) (node (lf 1044961022799544484) (lf 6125057705276382412822) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375473) (lf 1044949476047454278) (lf 3375473) (lf 3375473))) (node (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1130525566756962392) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 7305649328194964455450) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064092))) (node (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 9150593979034708475980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 7231916385199915925512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1035930175722176536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 1130488178931875862) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 6272631652368769122316) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260743) (lf 909831590682116158) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 1008926169741606940) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 1130512369530224682) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526599) (lf 7969741119849947774998) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 97318390292621) (lf 8043699250522946633782) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8190984947447971807240) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 6272631663363885400096) (lf 2056419) (lf 2056419)) (lf 819749699241558060))))) (node (node (node (node (node (lf 286739) (lf 900814492802809900) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 9150503894947532996662) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 6272568599774962565128) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 1044925284241145888) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1026940568519524363) (lf 1433739) (lf 1433739)) (node (lf 16711622839) (lf 9150621000632472748108) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 1044931879700398088) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 130857454305316) (lf 3162383) (lf 3162383))) (node (node (lf 119859250946186) (lf 109958276907032) (lf 119859250946186) (lf 119859250946186)) (node (lf 55530505150531) (lf 1130500273559961622) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345490649) (lf 7305649320498383061004) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 1026943867054456860) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 138004682588202) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143297191) (lf 7969759134248457289750) (lf 131407143297191) (lf 131407143297191)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 918834388870463542) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 8412616119798322495546) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 7305604282303086018568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315186360) (lf 7674728328156437577760) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 1126004372998078618) (lf 9150621011627589025888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 7969876220142187741192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 130854233096230) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 1035953265466703896) (lf 6375612447) (lf 6375612447)) (node (lf 15369576645) (lf 1130500273828397082) (lf 15369576645) (lf 15369576645)) (node (lf 9445746396616225063072) (lf 909828289194442764) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3440987) (lf 999913478834339920) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 819749697295401004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 138003206307928) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 130854232965142) (lf 136355080093896) (lf 136355080093896)) (lf 100064618266648))) (node (node (node (lf 109960827576454) (lf 918836587893719098) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318457409680) (lf 1008908578226700346) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 6272631650169745866760) (lf 1794259) (lf 1794259)) (node (lf 140754267504860) (lf 7969741127546529169444) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5570256915) (lf 100059182235672) (lf 5570256915) (lf 5570256915)) (node (lf 12819292319) (lf 1130500272620437512) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 8191327221019652587528) (lf 1810637) (lf 1810637)) (node (lf 3375405) (lf 828759099868315690) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 837769590141796380) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1130507970812559392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604257418382180388) (lf 7010456384819777716246) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359079) (lf 7969903274725300846660) (lf 3359079) (lf 3359079))) (node (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162629) (lf 1130514570432561222) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 8191327228716233981974) (lf 7315693645) (lf 7315693645)) (lf 126453166161944))) (node (node (node (lf 81000834017446539126980612) (lf 1026930675263766600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1396149973036711974) (lf 9150611991234194735176) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1540282755513466950) (lf 7969741112153366380552) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3449251) (lf 130854233079844) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 1035922479140667416) (lf 48929945346057) (lf 48929945346057)) (node (lf 140749837828256) (lf 792710508083281932) (lf 140749837828256) (lf 140749837828256)) (node (lf 123160269275294) (lf 8191029985643268849676) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 7674728336952530599984) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 1116994970222805020) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 138001058676774) (lf 128106595147973) (lf 128106595147973)) (node (lf 196819494387782) (lf 7305649325995941199894) (lf 196819494387782) (lf 196819494387782)) (node (lf 3359091) (lf 1071978770661621834) (lf 3359091) (lf 3359091))) (node (node (lf 33538124898317) (lf 7527109351664846848054) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793800333) (lf 5534653800828964536328) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317387923504) (lf 6494019610548032061466) (lf 202317387923504) (lf 202317387923504)) (lf 119856096296988)))) (node (node (node (node (lf 1138823) (lf 1035922479140667403) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 8412724203990356328502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 1044926383752790048) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 1117012563415990362) (lf 1695879) (lf 1695879)) (node (lf 34638710399003) (lf 1008926170412744794) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 909828288926007304) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7231916401692590342182) (lf 3293455) (lf 3293455))) (node (node (lf 51129237069837) (lf 1026932871938015256) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953832472922519257092) (lf 1130512368188047382) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345490593) (lf 828753600296828940) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391821) (lf 999906881764573252) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565667) (lf 1035953265466703900) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560226109437932765320) (lf 1130514568956166192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8781695141208057757862) (lf 7969786155846221561878) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707))) (node (node (node (lf 319495) (lf 1008906378532012043) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8265060181606887161914) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 6125039683181291503624) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 7969885240535582031904) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 125353654567012) (lf 9731940489) (lf 9731940489)) (node (lf 4094124061) (lf 1117019159479009382) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 7453376393276635529224) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 7969876236634862157862) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1117019159478976536) (lf 4228112407) (lf 4228112407)) (node (lf 5302198343) (lf 1130514567479771162) (lf 5302198343) (lf 5302198343)) (node (lf 7181492323) (lf 7453340366678639755276) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 127557845844056) (lf 3318163) (lf 3318163))) (node (node (lf 3288653861) (lf 8043618180232095678508) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 16846274744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630362445917470794) (lf 7453367393773962166294) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 109960223064088))) (node (node (node (lf 106507) (lf 1026922978950807610) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 9150620990736868098106) (lf 1499315) (lf 1499315)) (node (lf 1810643) (lf 7305649318299359805448) (lf 1810643) (lf 1810643)) (node (lf 17249018081) (lf 7969759141945038684196) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238650343447) (lf 119852807454744) (lf 30238650343447) (lf 30238650343447)) (node (lf 17248542905) (lf 1130512367248523272) (lf 17248542905) (lf 17248542905)) (node (lf 794719) (lf 130857454075912) (lf 794719) (lf 794719)) (node (lf 3522863) (lf 972878685991010346) (lf 3522863) (lf 3522863))) (node (node (lf 53328528777241) (lf 1008906378532012060) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 999887086058979360) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681061) (lf 828750302432985110) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359083) (lf 1071971073677459524) (lf 3359083) (lf 3359083))) (node (node (lf 102815948431523) (lf 981879283881033772) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947084) (lf 130855172218950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 130857454190614) (lf 15906676909) (lf 15906676909)) (lf 136347495104523))) (node (node (node (lf 918828891648401546) (lf 1117002667811340360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091735) (lf 8412697194487219961932) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 6494019600652427411464) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707))) (node (node (lf 1261056276323049480) (lf 918834384642424856) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 6125012663782550487052) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178821) (lf 7969885249331675054128) (lf 3178821) (lf 3178821))) (node (node (lf 6644097059) (lf 109958276907036) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614601) (lf 1130514568285077542) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608643239) (lf 1044925283570057238) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408249) (lf 1071978771064275024) (lf 3408249) (lf 3408249))) (node (node (lf 33538124849165) (lf 9150422830154240180278) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 6272523563778688778248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 7969786158045244817434) (lf 811091) (lf 811091)) (lf 126452897726492)))) (node (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 909828290536620064) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11584834534455804051498) (lf 9150612001129799385178) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955625000986) (lf 127555697967112) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020239958042) (lf 1008926169741606936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342723) (lf 1130522263792844822) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345441489) (lf 828759097855049740) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211601) (lf 936857586492899398) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 1117019159478976540) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 138004279984176) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 855785094336987158) (lf 136904835916005) (lf 136904835916005)) (lf 3506559))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 7231844327605877866504) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 761917) (lf 1044949473497317408) (lf 761917) (lf 761917))) (node (node (lf 10805715081) (lf 126450951569419) (lf 10805715081) (lf 10805715081)) (node (lf 4228341807) (lf 16846274677) (lf 4228341807) (lf 4228341807)) (node (lf 6510321741) (lf 1044943974328483848) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 8191246172719034187814) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 900814488306286620) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 138004279803930) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 7969885229540465754124) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 15973810360) (lf 3490145) (lf 3490145))) (node (node (lf 162730942447652) (lf 837764095804915756) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982089117834) (lf 1130517868430622782) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 7674737329858134196246) (lf 1941613) (lf 1941613)) (lf 119855827861528))) (node (node (node (lf 1155211) (lf 1116994971229945914) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 918844282260521032) (lf 12282388643) (lf 12282388643)) (node (lf 1810629) (lf 8191093033839028895752) (lf 1810629) (lf 1810629)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 136347495137304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416589985) (lf 1130525561388253192) (lf 12416589985) (lf 12416589985)) (node (lf 778319) (lf 6124994649384040972300) (lf 778319) (lf 778319)) (node (lf 3522871) (lf 7674728333653995716650) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 1116992771199516700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 1130500274499485732) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497435301) (lf 8191075027137100775446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 7969903275824812474438) (lf 3506539) (lf 3506539))) (node (node (lf 837765199746654346) (lf 1008900881645305900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082829) (lf 138004682850378) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902830) (lf 6272631660065350516762) (lf 16040902830) (lf 16040902830)) (lf 100064618266652))) (node (node (node (lf 647215) (lf 112157300195339) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 8412724216084984234060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 7969759126551875895304) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 7969930278730879074340) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 981886979388424216) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 1130517865075179532) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 1044953872617635888) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013061) (lf 1130500274902138922) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805324288199) (lf 7231871356900223533078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506553) (lf 130857454780510) (lf 3506553) (lf 3506553))) (node (node (lf 90673421238057828838834188) (lf 8412616117599299239990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 7453115184498247565320) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8191210137324945391642) (lf 2023651) (lf 2023651)) (lf 136348502523932)))) (node (node (node (node (lf 2483101701) (lf 900819990092513334) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1116992771199942710) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 6272586614173472079880) (lf 5436448841) (lf 5436448841)) (node (lf 136905775456473) (lf 127555698163744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 123152416636939) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276715) (lf 8486529217773582450784) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 7674701293364533772296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 1026943867054456856) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1130493676758532122) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 1044931879968833548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424599) (lf 130855172767814) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 138001998348358) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 936849887629803542) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9059926040))) (node (node (node (lf 1677860873) (lf 1116992772206690358) (lf 1677860873) (lf 1677860873)) (node (lf 401453) (lf 981886980462428218) (lf 401453) (lf 401453)) (node (lf 1008921229322158224) (lf 7969714090555602108424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 6272640672762163413028) (lf 2056413) (lf 2056413))) (node (node (lf 14027071633) (lf 136348502524010) (lf 14027071633) (lf 14027071633)) (node (lf 12819325111) (lf 1130491476527284232) (lf 12819325111) (lf 12819325111)) (node (lf 1810651) (lf 7969930263337716285448) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 1026915279751708700) (lf 12819095707) (lf 12819095707)) (node (lf 927851487757353094) (lf 792721503199559712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1876069) (lf 1071978766500872204) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 7674737355146901635140) (lf 3391845) (lf 3391845))) (node (node (lf 32438747488291) (lf 8043699245025388494892) (lf 32438747488291) (lf 32438747488291)) (node (lf 59928820162635) (lf 138004682752062) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 7969903249436533407766) (lf 7315742765) (lf 7315742765)) (lf 123151744958475))) (node (node (node (lf 1155085) (lf 918844284206678088) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 9150566955237920948296) (lf 1515685) (lf 1515685)) (node (lf 5973270551) (lf 828753600028393480) (lf 5973270551) (lf 5973270551)) (node (lf 3260675) (lf 909828290805055524) (lf 3260675) (lf 3260675))) (node (node (lf 100066162565254) (lf 918828887084204056) (lf 100066162565254) (lf 100066162565254)) (node (lf 104465954111648) (lf 1130488178260787212) (lf 104465954111648) (lf 104465954111648)) (node (lf 123160269373646) (lf 7231799293808627335180) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506491) (lf 972878686393663536) (lf 3506491) (lf 3506491))) (node (node (lf 15100813471) (lf 1008908577555300380) (lf 15100813471) (lf 15100813471)) (node (lf 12101460473106039095364) (lf 1130525563267301412) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062975421309026468) (lf 6272631657866327261206) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408241) (lf 1071971073811677254) (lf 3408241) (lf 3408241))) (node (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 138004682965080) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 7969732114849716273178) (lf 131407076245678) (lf 131407076245678)) (lf 109960491499548))) (node (node (node (lf 1302673) (lf 1008926169741606919) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 8486529206778466173004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 7305703361494888349704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 1044953871812329508) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 102261695397912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1130491477466808342) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 6493992581253686394892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342663) (lf 972881985465417790) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 1026940568519524380) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 1130514568553513002) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 8191102048734865047574) (lf 131407143526567) (lf 131407143526567)) (lf 3375485)) (node (node (lf 130304007577771) (lf 8265060179407863906358) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 1071933686255026184) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 6493992592248802672672) (lf 2056403) (lf 2056403)) (lf 819749699509993516))))))
set_option maxRecDepth 524288 in
private def p30578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c3008261204e40bc80c82cb163e2c9c0d78ffd16422cdc11c85750355409e30082610c5e2cac02c90030116050481390c717751c963c18724a04f42cc59582cd202a409c58e80e3008a2af2861d0c31735431e268891a8ee31dcc3b8468f8d1e01e2822c2d12089409e813902f15f9431685b8b28a18740bc59450c183b62dea85fc2cb165142f6267864ca17704fc16450b9a15e0b9a85bc13d200542d602c90b38c5e18c408350b184920ad414c50af8162411a855c239212f102c2ed50579ffa425c11c905716ce06cc84d8ac89f433e8455e50578c6208e482b82c9212e09d42eb85870aea2c2c85490aaa15b13444e850ab975611945e650a9882e176a82bd097047618ec82b50a78816025a852c21904362d8a851cb8308ca2df2841c4030802420a137c631028609bc1644b55836a2d52850c0af208d427e11c85daa13b01fc042806aa13700cc02280830bb542661fb85daa12f3ff411c90970126176a84bcffd047218c414182c8a0ff41fc57e812115fd1af63bd86bca12b051c27450938c5e2dfc7e98b7ca12306bc0d98ac0a11f1abc846c76b0ce9422e01a80dea11318bc5688fd3159d421e01a90278286409a842c0af0089420e5b78fd316d91b663c786d8a103024c164507f824604a458e507d8c6218042fa8139059a09f4164507b8efa19f27cec5f30c723e743b350798c1641de326878d8c723e743c650759f061cf2839cbc920d62f6281ac5430be640d439e5071816a01aa837c6b320db1df435f506b8826417a834c121021601e403286ff8d0e1dec33d46b9880a1ae2332c6ff00f21994348465d8cba419e3458078a0cb0bac03c83350d16418e3b586faa0c300bc0188b6c8d73015c31786b8a0bf18bc274505d971e3f4c5c6505b9fa62f2a82cc405012d415e09c82e6a0ab1dac34a5053825204b458c505180a2014c592504780ae01aa81bc77b0d2540ce11a803704da0692350c75b0d41408631d80b105cd3ff631e86312042411c02b8ffd206e08d4819820f02f6076a825c16900a60f841eb8bc517ae009c176800ca06f3ff45b0903716ea06c48254ffda08e40841028b99206e3ff45ba81b320953ff601b823502e63ff40d2504f8252035a826c1b31731412e7dc8adaa0931df434e5047a04240cc822c63d0c62084410a805b0462410a81bd0210c7a18c403d8081048a40dc1088215208705d40ed5037a04209145cc90150c7602c405782e7206e2b6a820c40f09d11bde3bd86f68caf0fec018812d00f21a1c32b8715207f132c213503d8efa1a22810d021175d40ee3558156a04701e481186aaa03f407c085805715f540e630085f5006a00dc13e9018a06f09b4818c1b316e940be09f9002a04340848188b8705962e640ef825f16c140863189021175e0a0c80c82c9010240da810d02f204140de11a822b16ea2e640d9804515b54086317880b00fe051c0a1813f02722f8c58d902117ae3f4c2328bd0a06b1e3c3b3503385962eba818c631204b016c81246b987ae0eca330c6610d7140be0a3902d89a22f8a815c79120531e0c3a8502784de0362812c23103ad408e3bd8686a0432ce45a9901f0c5e124c49d501f821601ac57d501d8c5e100c200901b97a23f4c5eb50198c62022c04682c8a02f40345b050158c62404e03f901181020b22807c037046a40360b981a4809700cc0254763806e08d40b981a68cd319a43b1500b8c963e167c28618a00b18fc2ff9004a01311d446e5007816e0112802c32708b1400e318862f200301640844fff882613a27fec26d175d1b5e191866d898e11620bfc66d0dad05f60be817f0c113fee2cd86249ff312e40a784fa9fef19bc3b64ff38c223fca7fac6110ca23fce14386289fe33f0400d466f8cde1e343264fef82ea0652368c78f0da13fb604a84e68e47034c13446a38e461e3c3514699817e0b9a335c66b0d313fae020847718291b7e39587390dbd3fa63c787228ccf199c36a82688e3b1e3c38e4fe788e63f9606984689fc708bc0ea4fe18c9217843c6878f0eb91cd630c84f908831dc43b98734886f10dc04184409fbf15647eec64508b105de0bb817505553f6e15382ab00b605d411881d49fb300cc7ebc0b900893f56019838900953f4e02e840d05f20eda7e8c64f0c590aae31882aa9f9f020c04981629f9b0d4465b4fcb80720cfa023c033016e011a2b6c56d0aee18227e4c25104c13f1e044808f00353f1630685471f8718e43a087730f093f060bb81790c113efe01c840d067d3ef6328862c8c57183c3154fbb816e3ee601980449f6f02dc019837f008d3ed626283f49f6700cc1c3c38700913ec6245862c9f5f17443234fad881210fa7d5c5a90b46183c314863b0c113ea60198fa7870201227d2c50b0a02191a7d0cad109262b5a281c13b02c6194c281864689c701741798fa089bf138c04984de9f4704ec286840909c90dee01980bb06f6011a7d0c3d3080a0eba7cfc1910035187623f861c9f3b1e3c3bf4f9b8466075a7ccc5bd073e16ca7cbc60b0c36150c7cac76f0e7f1e0c39f4f938c721b2c3b287869f2317fc7c7c5d11f1b13143234f8b8c0e17e409e813f04f53e262168435012d3e1e30d864b1f0b1db47c1c78f0f193e0630584790c393dfe224801a835b05ec11781ac9efb12c42658f7b888a125230cc60b0c313de620f842514f9) (ReplayFast.packedGroup 6 0x2b74580909d02d20cfa880c00321ba410c5c39043220a42cc00190dd20a2440408f802b220601e4344877d0d7e0a5488481c303ba4442884d043220a0a54859800321ba4144880811f0056440c03c868d0eb61b9c048808b02ca437488191090349444682d910f80fe0244123510d805601e4346875b0dce1a2c3b586fb069e0bac19a910b8ac606ac884c2630579441e2328b10a20b42cc59c510384422e1a880d043065a000c86e90b3023e100c1fd8bb116722e1c7fe8be317b61ae45df813b028a2bec14a8b531636042c33ac0e30ce943be1db8b7ea0b7416c04980910bb62e62861c2b11f390e8e11082950012002c07f83a30391416e04980910bb63ff45df800321ba3ff45ad905b2166000c86e9051023e00ac5a990e702762f8c80e80790d1a1d6c37382bd036a405a83ecfd317a9416e04980910bb63ff431d814b05c9415607190549773038c86b4bb197a20ffc5eb4b978d0e01e25afc6b917692d6e87b821d16f5000e04980910bb6000a5accb970ae62e32372c29514710326317840108062ed47e98bb2800703240a1800302932dd41118bbe80071b9406481370286052404880850c622dd45a98bbf17c6000c5c381db02ea06c45b04003a1662ce4028811f0056407403c86890efa1afc34e809300fe0214317829502d6070c0ee901f01f603f4001849317ae3f4c1d983b717a20ee41799069178a2bec1a786b90cae2f6a5abd05b17a92cee0ba81b116bd2c760d88b5690a72c840d98b268dcb032409b80a316a5032606490c2829303240a290c2819318042fa80c9029243bc42982b3050242cc0d986e5163a2ca416b8b268dcb06c40d982650446047c049809100562d645a08b3b02d60a5415e86e50ed61ad40cf90fb16a52d660d881b304ca04ec5ac8bab05ae2e525acc09116b60a545ab82d716f240cc5ac4b5b8c5e18c426889e890a743bc0a48853168e06cc5cd82d71711214e04880c9029243bc83e81b3168a0b2c5a047698f061da42f9469382d60a5419fc1dd038505260a48093012205562ed8ffc8293038c05190b3023e00ac19f8149036605545958b890186435c82a869302161dec5dc8aef0ce2010c867801f16b505560a4833f2166024c0488853023e038c11181b10296024c048802b0c76435c34a876b0dca0b9415e85db052a43e20a4c33f02960324859814901c6047c048802b16422da486b81550d2a2b8c3b586e5213a2ec45b1822121830a5415e433f867e43ba821c0930122176a5d8d0e504022d545b24155a1662c8402880e30146047c04880850c62042c0aa86750d620a543ad8b630d02075c0ee801d00c519d6061805121fe03ea19fc265218203245dc8675067e007400f8aef16b6433c0d99042867f42cc59580c300a2052c064814901c6028c049808b010a00ac31f862f0c76010c338877b0caa003417483b709be2ed429382ed05de2ec45d98365067d19d65dc90b31656030c028814b0192052407180a301260214015862f2202010c338877b0caa003417483b709be2ed42758674a20301fc042801d00422bbc8828bb08ceb42cc59580510146047c01580430ce219d43bd876b0caa1abc006815705da441c5d850c181220214318816502d643025dcc14b019242cc0a4862f0692440c5db910117620d6c5dc850509bd4406859814b019244040a4510780fe02140858aef220b0f8403651018126022c31784df0a0a2ee422f91011765440e1a4809301160d4c1ac8bb317624406178833ea1ff18bc34e877d0d5a055c87ec4eb09bd43ee2b185dea1f32e1c8198b60a1ef088410c8b88a1d7024c04890eaa1eb024c04883ff17962f8c879c5870bbd43be04980910bb62dd2841c62f210543ae05190eaa02f098c048808b202d2f362c390ef179943c62b181a6a1df024c04885750bbd43b63ad86e696772cf48198b3aa1d7176c5a950b3810a42ca821cb8904ca2c1a81ed01d17c519660068079207a1962362c72f0d892d5e3188b5716ee016c82150e7a1ce2ce2819c175206543a601a814501b5439e14a8b868de71dac37950e580ae18c40fe81d6a1c708b42ed46ff8dfe01e2870c68900f1437e5bb82951711437602d90bea06718c402d81fb03b12c5e0b9903295ff2bfc58b50db852a03ea86cd08d0cfd435e06180d6a1ab12c422284cb092d403601b900ca19b014c0e1461b8c16186a85fc63121991b6e3c186daa0ab00ac051812302aa035c82a86ae963f037c31d90bf164e2c7c86a8abd03662ca4590826d05c9435601980450102426c59c4b1f963e43467dd8abc963f42fc59381b5163d42fe85f80df0c0217d486890d3850609ea868c0df0c0217d4868828304f1434606f827116511a0e362872f0d052c7e58f8b28a19f015c059820500d543360bd822f03b5409e11481a4a033186c5a6c6390ede1e0c3c040df8c5e18c406f810780b2041a57fcb4d15fe03a455d4b4d81ce039455f4b17962e2d340718ad481bf037c80c82b30c76409c57e90cd219e2af40198045017202dc17250cf81c62ca458e82d7164e06d458fc25f163d433615a88f0a19301fc0458044a04f00d406c80910126214e2ed8b3881bf409c8648afd219a2cd40a2863110a6037a866c62f0c62134451f50cb845a425a864d0b7204e400c861c0910126176c58d50278c6227b406988fea01b08a48065019a186)) (q (ReplayFast.packedGroup 6 0x3dc5c1822100f21a2c3b586fb042f0cd407cc5630bad03de31890bf0cb5003e07c800f046e08b410b8095010e124c09680510c5e19f47e983b30d720f4c1db82e915d217542b180f70056100c32e8af295d3029404d8ae895e700ac37d8335069e2dac0d98b8a95cb2ddc348c1b316c519f611b822d01910e660f08f9c81f3003c11b822d042e025404384930c5e03247e983b3077203e4102cb7103662e4207ccae501ef2db40d98b8c81932e3c0d98b6e801f176c0078493082a10445e3820508ca03ca007d097001d01de318805b03b6004433e400f979a01dc1108399092604b40078051005603cc5e980c3014e0ff403c86870d121a2c3bd877d0ed61c5434e86bf0df603ec2ed8bd307fa029c044808f010610545e3835301f203dc0e14077892618bc03b80c900ba104400983b68cfb18f4318805b03ae076c04b817516b90e6601a81bf8006036a07cc02b02ca002c0b5833521e22dba07bc1dd00d62f4c1fe8af300c240fa064c49300ee1b04587909280ef18c45bf805b217e1a42007c0f501f206fc0078077047219f45dd40779632000c318867d17760b24131905516a20b345d5400f81ea03dc028802b001e01dc20c8b3b042e08b411c823307322dec0648b89013600740f18b4b8dfe018a32bc013012d01de00780510c7e18bc31e807700ba10441d983b707720bcc1fa805f1676085c11c83990cae444a59dcbcd00ef003c24981bf01f203d4001863101e62ed411c82c904c641545a582cd1741003e249862f0c620a5403b8011001e004c046808f03b643ba0dfc1bf0cfa2eec11c826f84de2eaa33ec631052a2e0c02d90bf0466196e0ed8b3b16e506fe01a8077037e444c11c9016837f00d403b849301f203d407b8051005618bc2018b5f203e106420590ab07322ed404d801d00ba0ecc1db83b905d2019433f867d0ed61df432d8689001a06fc03c501f892600d403b863f0c5e18f4102805d08220ecc1db83b905e60fd402f9017042e08e45728398a02f124c1028bcd8822176a102cbb5047208125afcb5f08162d2484f8b7a96bf00d4001863f0c5e18f45af805d08220ecc36083b716f60bcc11c826f07ea025c5b0c0b320412d7e5bf8bb5046208161378ba080ef124c3188295040a444402d90bf0466076c0ba86c100ed2d7605a82148d8318c402d823303b600643178411076d01de03b8b6e840b0a5424980f501ee0144001802b0c5e100c5ae86c1083202fc2058b4916fe081402e83b30136007404b83b900ca085c37f46c18926000c31f862f0c7a1a7c02e841107660edc1dc801905e60fd436080b115ca025c1198b8096bb100c2498051005618bc587841908162d245bf8b3d040a01741d980a3003a0ee483482170bb52d262058b118466176a587c493000618fc317863d0c621a7c02e841107660edc1dc801905e60fd402f86c115ca081411981da95cb014432bc0a706a6195a360c631042e087404b81db01662dda34fc63116fe016c85f82330d23076c5b7817500ef06c45ae40038122024c00185db2209000e049809100ee04ec2ed8be30d3e18c431786910122024c00180a70bb601dc09b8b1b17b611742678bdf0a3228e2348c6c10122024c2ed807702721a4234fd0430006029c04d8ae50d3e2f5a572cafb0d722f6a34fc0770276410c33ac49317c50e665dd8bb715de124c5af420597062b945c084930d722dfa03bd0eb0007000c85980930122440403b8b2d21e6441203bd1012166000c86e9051023e024c048802b00ee0e6409b81390276081483e80790d121df434e869f21e62e1c58d8675177d1a7e5878b7d176619d6061829501fd0e6608f8675028e0514821869f0732446234fd0430cea05140a38077220242cc00190dd20a2047c015862f0c621b045888b1b177e030c14a8a3f01fe1a7c5a9901b0ed6042c07183f90736196c34a8afb21ae2f6c516904b202d2c4636090430122024c00191010cea051c102807721664374828811f00fe00ac03c86890efa1a7435f83a08d83410c88c4675800619d48218091012644047fe82048ceb410c001910120fa01dc85990dd20a2047c01580791ffa1a243be86bf0d3a414408f867501fa2e1c348c295177d19d608f807f170e0e865a98bbf203e0a540ee80ff000e070a19fc69100f101de880807702764452079cb1909262c4203bd1010006047c0498091222e051c0a28077067e03cc8798399977e0a5458d867516a503ce0a28147220242cc00190dd20a2047c5a48b0f01e6038c87f433fa1ba2df48798b86840b08141108bb321e62efa102d0dd16f62df4879910281e72c3c5be8bb30186436a03bc33f20862d4c00190dd22022e1c82d90b320a201fc015810b00ee03cc07a86312036407c57d83f907420e640ee820517b628d40e38b6120961b043b5865a867f445c0a3800321ba2f3419f8adda2062efa19fd117179a42cc00190dd20a2047c01580790d0e1a243bd877d0d561afc5a980f5028a416c859800321ba414408f862f02160cfc07184df09d6056a19fcadd219e0cfa88cc00321eb43745c34bcda202000c0498091179a177a83ec093012218bc2ed901d179643d483e5117a20244568218be30926406e317901aa22718bc5d98bbb1fa6124c5da5111a126124c5c15101a0863ff48809043177d442682890e701fe030c58d433f960a) (ReplayFast.packedGroup 6 0x1486e800f00a200ac31f863b0296148c2b28079056e13cc5dd822117050ade317863114722a3c0e082b716f515960028229076f03e4005c68b0ed61bec344877d0d3a09bc32d869f17690016002800b07ee0552005c00b000a055611581548743182c7c3410f85960b445a2400b80163ff4002400b800a0b2c2058ba5000a0b4420b810f082a0b2c0058b9e821f04b40908b50801700141658b67000a104411582cb00a2002c10f80f917420bbc13782cb001e014437c877d0e0e0e941e08b79161e2bb2005c003045618c41648263005601e4345876b0df61ad4087865b0016067a087c22b01f1001608780050d25052625d8f9c800b00140878bb708161bf2087c0030c5e043c1fb84e9207a0fdc871410f821e001480b410f876e438c5ba812b00a200ac00283b721c6052403c810f065a04ac028802b00f21a243be87070d7e1a74007862f0c622f6c5c5901b01820a540b583a3074a212c07e81c3077201840ee902c821f052400285fd0bea16545e886890efa1afc34e812b001e01443178631156e2f6c5c580c1052a05ac51f80fd01fe070c51e83a1018e03140ee82b10b7e15947ce810f215e2bea1dbc005076e05245b64bbf97a2101c5ed4b6d96ea04ac028802b00f21a243be87070d7e1a74007862f0c622adc5ed8b8b080a2f5c14a816b074628fc07e80ff03862d5e1d285ab0b5a12ec06380c521850ede0028003081610545ec8bc908ca435c5894005876e0014001862f177e13a2578c77d0e0d0ede1db83f707f60fe4871901a876f0014001862f076e13a2372c05b044e025a1d9c05d07650ede00284170292105c0478051025600ac03c86890efa1a74007800317160a5407f80c301b62c6a002c005076e1a4e87186fc8d0f18bc1fe83f916ad0ede00290e3037e0b5c5d740f7817a058a002c0f7000a2ecc20a86fc800b0fdc07b800f00a200ac0958005029201e4037c6890efa1afc34e812b00a2406c5c583a30d121df438383f701060224007805120360e941dc83c100da2bea002c12b07ee025404480510c62104420a8bc716da088c03c86870d121dec3be867b0d3a1afc383806f074a00141d18b7d161e075c57881dd00cd01be1118083011201441dc83c115e22c3c5be869300dd03de07b90e30dfa03dc871814907f6003c02880f1000600ac317812b00f21a243be869d0dca02f45ef805d076e004c04b822701b644225efc3fb001e436c344877d0e0e0d4c028862f0c622f8c5eb8b8b08b60e9414a8bdf07762f94511837d1789436e1778bd68dcb438c0dfc4190c7618fc291800f0c5e18c45f18b53171613cc37240f781ee2eec5b4812d0dfa02541fd800f00a200ac2088bb505de06fc580c0f904dd06fe37c86fb0efa1dac383868b074a01e41e0821f15de2c3c5bd40f787f6436c0a480f7011e06fa07bc051025600ac03c86890efa1a7404a8089001e03c488480f72066119458081b11605436e095808f07f60144001802b21b601e41118b7308ca036c58150db882202541fd86890d161df43b5869d0df61a7c07c865aa1af023c06d469f8256003c028800905de03fc14a869e8193427c37e400f801e18bc00180c909d142fe3178bb71f462d1a859c5db04722bca83fc0f10c62048483f8b47215709d416450938c5e3e8c1688bb6a0fb18bc834c05d076d40e681c8096a0b706cc5b6505583662dc2064c0c9001e2efe20b86fc8193003c06480a3014e029482a8bbf0c5e438c5ed8fa316a541563178b411f462e42826caf7161e2e02825cb87161e2bea5dfc0c9014e2efc007504196d6406a102c62f081e0acc31d90e3040a40fe7d182e4819318bc007800320820322810c359084d3ed602e862f076e0bcc00983b30c7a08a432b809701663ed2064c00f000618bc06483f709d1407e11b90f29623423c0ad40c981922c425dcc2290bb52c46317800f00062c442744b598baa06cc5ac4b118826105c5e841c78106025412340c9801e03240e38bd7082e2daa064cb11203e03223a8c7510f061e443244b11801e408411481c721522f5a0e3cb1104420144095802b00f21a243be86bf0d0e1dec38a8295001e000c3178631202e2ee41dc839f078221540e384e903ba020c20b902d80de2bea810c00f203e2cec5eb501f96220884028812b005601e4344877d0d7e1a1c3bd8715052a003c80b80030c5e2ee41cf81c909d205ac20b8b74a02f000c31784e9177f102420b8bda977318bc1a990fd084d2c460078b11170e016c85f8b75209a2e2e5c3805b217e2dd40d890f89623105c5888b6b846e176a588c41716762c445724b5f96be2f1c5be83f916922f225afc3ff07f62dfc5a48bd296bb08741118b649677105c8714b0f844e4392007c00f2059195e02e862f080a030432b83b695e72da40d98b888dfb3ff45df46b9a09a2dd234bc01d00cd085e0d98ba105962e3a007c00f042e1a5c5e64217801e1a5c84b800f042e1a5e11682370cfb2e5432ec1b316e5085e10b85da84df0fe401582ef04dd196e015826f86a60cd210bc00f17aa2f6404484151796196c5dd80f71706085c1379052842f18c400182c906a6003c5ea82ef07f200ac10b826317aa0fe4053805100561bec37e876b0eb61a2c34b80790432087c5ca8b7305a209d45a88bb901e5196e007841517960d4c177808907f2029c028802b0256))) (q (q (ReplayFast.packedGroup 6 0xc31882c9037e425c5b8827516d62c4c0aa84650291031e0e086fd056e0704004812d00a200ac0638005019243745ad80790d121df435f869d001e18bc3188295109603fc00381c303ba078c5ed907115f50ade0e090f501910706004812d00a200ac0638005019243745ad80790d121df435f869d046e070415b8bb70816177c2ba8bbc856f08dc004800f00a218bc3188295109603fc00381c303ba078c84b8af716d6020c03541c1846e43745c0840b0bbe15d45c240c981922dd40dfc1b3018d032600480c9025b04ac09090bf0ac9032609680c9000a43dc063800f00a200ac317863100f21a243be869d0d7e06cc5b48295109603fc00381c303ba078c8388ae2825b031c0648b490d210326063800920a9031e0028b99018e0acc00480051722102c06440c7800a2e640028b89025600245c88b49025a2dda004c005000600241fb83fb07f21a1c820800b20d60fec82d40c5852a09944f4400b8c5e4172004c0091ffa002a037d06b1729002e005800900de437456e86fd0256014401580790d121df435f869d21ba00241db406f80160024818400b800a2e64004c009000618c40058239059201bc5b5826d038101be002806f056e427a037cb8d082a427a005c009000a003c028802b0c5e18c4005806f21ba2dac5ad8417082210542b28ab3178e2ecc5be8079052a1a2451f877d0b5616b434e86bf0e0e0e8c07f83a5000e031c06283bd0732070a037c0090016000c31782b7037e002400582b7000a01bc5ac8b6880df014401580090016087403c86890efa1afc34e806f0012002c15b85db04661a4215bc41520b5002e0028b8d082a407c5ac8b648013002c7fe8009000618bc0df800b0dfa002c15b90dd15ba014401580790d121df435f869d000a2e641dbcb8700df0a5403742b7800a1ae4005c009213e00140048b6b001604ac859400b800a0144015800b21ee01e4344877d0d3a1afc096806f052a06cc5b4412d80a200ac00290f700f21a243be869d0376003c001862f0c62437c42480ff0186036c583400b800a04b40058b5d04362da2005c12d0012014401580790d221b0411990fb001504b60028b8916ee1b0411982b68013002410b8005025a43740048ffd17322b74028802b00f21a243be869d0d7e2e1c03782950df901be007805101fe001c11f81c2801304b404a80030c62105c00485652156414a004c411082e04b486e8095000a000c3188009059209b413a806f0cae08641db465797561a4c88343b7972a1194583406f865a428c5824009882202540028051005601bc208812d21ba0254002805100562dec5bb821d0011085e09586fc825b001435c8005082e085c096867c842f001432b81bb042e429410f8b64842f02541db84110d26085c5b7469380a200ac03c868b0ed61bec58046578c620254044800500a22b940ed81750d26195c10d8b548caf025400286568d270254208802b00f21a2c3b586fb0d26175c2b181b304de2dba349c0950caf2c745b243b7882202540028af3056f0014028802b16ba0022037d0f700130edc03c400580060014114800907ee01bc2ed901d00062f8c8358bd080df01bc1fb8229065a0ffc20182b70cae438c5d842b78c5e2f645e98fb509c901be1fb862f07f60fe4343901b09ca407c7da8bc680130014114800300de0024095907f05a2424c2b24009801201bc002822921ba00dc00780030d26176c37e8b870c5e18c415b4693977e055620584151791002600481550012001400182290c620b2413a806f1ffa102c0a484e388ca2c4a004c005045200242ed86fd000a08a403780090bb600dc00780030c5e18c45c582b7852a212c04b80c117b5052620b840b17b10026037800521ba003c01582b715ba1bf4028802b00f21a243be87070d7e1a740378005045200dc007862f0c622e2c14a8a3f221a03fc07e8bc50012001c06380c5156e2f6c27181c317ae0ac42df85ad02920e9215bc0510c5e18c4208840b17a62edc55a8b8105de088414a8079147e1a242d585ad0efa1a7435f870701fe1a4c07e41bf89d21592037c06f037e0adc001862f09d22f8a0dfc6e70dfa01bc002822921ba00dc00780f1000618bc31881bf017a025c873884a837f13240df46e780de0ade5dc800481c30f04438406f80de0b2c0708ffd038310545cf40e180de3ff403782cb082e2eac0378005000608a431882c904ea105c20c82d10c7618fc29182b320fe43740078051005618bc07082b700f2196c0e0869f899e2a3a32dc62f0c62133c51c42b7882201bc0028003045218c41648275220e1a2c3b586fb000a08a458040e188ca2c12037c0e100de04ac2b28413176501be15b86fd000a437415b8add00a200ac03c806f01c30014001865b025604a40708b0c8cb70adc37e800521ba0adc56e8051005601e4346875b0dce1a2c3b586fb0d121df434e8229006e003c5c5829501fe0024885865a81c32e6c01b827101c10ade00290dd001e0144015862f0c62105c20884150aca0adc5d98ab316fa2f1c14a8221147e01e42d585ad0d121df434e86bf0e0e03f407f83a30d270e9425d8007018e031486181c28acb04ac0968bba856f0144015856500f20adc349822117351a4e00290dd056e2de22b2c4110ac90ade2088417000a4374028802b056e159403c82d7168e088459e42b78832) (ReplayFast.packedGroup 6 0x3f40058005045242a2070c00315b1002e002800b00060384565400b800a002c07ec0e100ed002e00290dd2196038400540f3882a407a070c0b9018b00dc022400b80062b1414a800a800b03f4002800321a1001e02d8f9a800b001407e80031f762b2a002c00501fa000c7dd8ada800b18f4003800500b608cc31881d703b605d410a801101c24214318823300b6076c0ba80c481c3000c8428ac6818b000c8488ac2800b410c0038003000a2b447dd80f2800b038407e81551f7618bc7d1800716ba04ac0288003018a2b5c20080050efa1b8c01a812b2182098c06c406f800618bc3188fa100de2ae20aac0031f762b12087c68d00f1038600380e11f7603f2084c39f135903fe019908481fb001c079c63b05c903865ae812b00a2000c5618ad3158a2b1c01780ad07f20a540b580790d121df435f81c303ba078c55c90af052a18bc005841709d1001e00380e1219201da070d043000d002e31d863f0a46000c31786311f422b5c5698abf09e628e2003c631000e016c11381db0022002c7eb807681af03042048096801718c4003805b044e076c00180d70106002c0708abc8017001c06b8415010618c402d822703b6000c00580e11595035e11385da8017014400590cb000e016c113863103ae07745879033037641845af80d721c6020c318805b044e03840ed40d78006035c56840e18022011206bc00315862b4c5608ab90446008c1e080a101931bfc0334007800e002c10b8b38801703245958b3b0015032659d8564800f000c003800f9fb22b2a003c00717ae035c0038b390c0217d400782810192417c20482950c5e18c407080f313d1038614a807701c203ce5ba826516350386041808f0c7e18f431889ed073e279c1f58fa717c9032614a86010bea0a040628033019219d40df40d7970e001e30085f5001e0a04001863f0c7a08b48658007163e2cac5978abd16422bf459880330172099406b8415012e015c07f815481af2bf459d8b2d08ca2cd2003c00f01fa001c01c832d082a41ac865822d0c0217d4140863f0c5e18f406280b9012e015c1f880d7176a444c5db80e115dd035e3178631052a206c4258855108e03cc1cf826516dd001e30085f50502001c8288b3b018a035c5d98bbb08ca2c3206bcb3b21c6432c14a80d7037e03cc084810e837f18bc31889e905ae23dc0a4c0d31615042631f863d0c6203cc2498b73179609944f6839f08be279c5ee8fb707d5035e830863f0c76148c08480f301ae043e5e3846517a90426317863113d2196c5b982651631035e1fb8631092603cc5b98b510292030c13280ab13d601e4344868b0efa1dac34e869501f6053c06b40c58c0217d414080030c5e18c45618abb15963e8406240fda19608b430085f50502000c31f862f0c7a2b145bd8b7f16c62c1401980b904ca03f420a809700ae20f441580ff87e20e7c41340fd960a2cec851400f801e01dc05c80350089032605c863f0c762f8c2498be5070e148c5ed862f0c620a5451c84f316a501de0018ada800b1c1c35f869d0926000c5618acb156205ac14a83a30392001407f8b5701f9003e86b90e28013000c55f80ab15a5001e0038221043e2da2003c10f16f500160e1800702d603fc5b7849316e5000e004902f0012003c0018631046a0b2413680051651003e0e080770012001400186010bea18c411582c90596431413e4009800a000c31786310192002400781090c5e01740018204821310445b5400f801e0024317805d000618c40848076801306fc0e0800916d6003c03bc00510a5002600780030c5e18c40448109000a105c005840b00ee10541fb8095164e2cbc5988b2d043a00220e0c62f0c6201640e0400f801e06fe0019003037d08163188109037d07060018108837f001459c41558c7e18bc31e805900ae017456f83f101c22cba087c22316c5003e00280030c5e18c400780c9a0022caa007c22d219601dc00785da80ef001400180a720062cc2007c005082e002c20a841107ee022403b8221219608b4001862f0c62032400781091661003e00280030c5e18c4004800e80ef432c00280030c5e18c403b90dd20022c92063c6f70ce101de8718155000a02242088417082a031c06480770016088c08741558136029c826410f87ee08b400280091662052485b84e281930014001862f0c62042459640c7800a000c317863102122c8203bc005000618bc318800f82122cba005c12f02662c6485b8b34801303e401580550cca09ba002c003000a026405180a5014e00240058ae916822e4402b8ffd0472102c16690388017002400280a3021d002600586fd00120014052800b1732001404d904b0017002c20590e3000a029400180a700ee00245c4400b800a029c04d80a517222edc8268009852a0014007862f0c6200fc47b4005800a3ff400280c707ee427a002c0c7000a18bc31d8009203a032481f8be28013031c00482372131002600480050c5e18ec81f81550cba002a0aac0c7001606cc841406f83c626ba004c0c70012000c3178bb700de2f247e98bd3080241ca037c0c707ee2dac00483ff08062f4c1028bd88017031c1fb8b6b000a2e24063800302aa2e34005840100dd05560638009000a0ffc2018b8f040a2e52064c00917b501de5c88b77046601da063c0c701923ff2096cfd30b29032606382390012)) (q (ReplayFast.packedGroup 6 0x191a595c60b00a2013c34a86a7164f046c3f84b219642222c3e28b2711352ca63b8861a964f1914320805100aa014c45b85b30ea61d5c81487710dfa1d7c593849896432c843e28b1f11352c863208b210f8a226c25e805500a622dc2d987530de240a43b887950ebe1924593c4c90bc2186420c846d0a392c863e2889b0b6e2c7e25e862f15992c7615982a696371a9c34a4b198d9e1c32589c73309f11f16586847f0f892c3e1938fde961b133c583c619160b1db4581cf830c912c06266849895fb108457dc5c3079d2bde29b853500352bce22384a495df01540298aed8b7216ca574c5b70c8d2b965a6861895c709441524adf82ea075256ec5cd116e2b6c4554ad380aa013c5694adb80aa014c5674ad98b6e015402780530c6e12dc43a85d10b9a203c45b88ab0a5a16d43ac86cd15af062c0fb4ad58ee21d4a569c421079d2b4686a87270ee21862567c52d0b692b363298646959708c415190ba9593015c0588096958f13042554ac585e20d947e54ac3814e026c0528d1a9583087455fc68f02120af2063c021069e067c0638042957b2aec777835b1dc92aee1a783551dd12ae667d83c91c492ad6116840b0bb12ace2e883f2894312840824525810602042ed451f8a4a190c28f4ab181723ea251cc13502051d1e178874693db028401283c900cd279e1238095087526b61c2804891ef050c06d4853828e139a424c0c1048d1e3e20484e68afb15f42c186088f17123c27447898a7a18223c3c0bd215e082403684c705b90bf617e82fb0c110f8e857820907c60b7203cc0791df90b7616e86468f0b093c130478386e601223c0c413037d1dfe1688e168efb00d40a180968ef70514845477385b2191a3b5d03720751d9e11682468ecb0dbc024475b85a6191a3aac4c70c8d1d3e14a812b01f51d36161809681af08ac0a380d68e57105c395474b88260d123a3c4131f9501961e480648e87101c7e54741880e10e2105c20b0c8d0f8e05a83e300d91ce636c86908e6f0064195472f9f820652395c2390bb91c8617881be8e3f0944155471b85d6067a389c5c10d251a2e38a8426866b3f0c19a42f78286422a17ac2f705ea182213fc0e30d1509de13b85fb04fd1b0e36190ed0579032602780c88e23029c810470f8c623f6a34bc04f0d2d15161ae8fcc808700ac02143358c1a151207dc05101f5019e0278066838b014c0e2419f80620cd2031c04f00c500be017819e874b01541d24065809e01922a3c60d0a8d150630685408a8718342a1470b8ee61d2a383c7730e3d1b563b986d48e0b1dcc3a046938f061a4a381c7830e1d1b263c186c88e031dec5cb46558ef61952376c77b0e09089637682248dc31bb437046cd8dda1b3235dc6ed0d751aa637686a88d371bb434d46ff8e721cda37ec7390e551bee39c87128deb1ce438146a78e721a9a378c7650ea91bae3b2874c8dd31d9438846e78eca1c02371c7650e8517ce3c785f28d9f1e3c3a746cb8f1e1d1a35fc6eb0e411ae6375871a8d6b1bac37a46b18eb61ac234ec77d0de118e63c586388d2b1e2431c46938f0218e2348c77f0c711a363c386388cc71e1431c45f38ece17ca112c6cf04490036331800c8cbf197c00646558caa0032345c0c3005a413a344c037204d1a1e02d8fe2875f01741d7407380ae01ca0d2c03703490ec602e83b0876b01741da41a9806e06a20d3c037034d06ae01b81aa83b7016c0ed41d380b6074a0eac05b03a9075e02d81d683b3016c0ec42a78c620a9a253c62f094d12a631784a8895718bc25544a58c5e12921a0c039068101b602b806c80e3015c03840db806a036a024c03300910aa631882a8854b18c4152410580b20412081c059020512b631784ac868700e41a1434580720d1233ec3fb0d0d19d600190888ccb0be47df465d81763eca0d6c0370359196e0018ad68caf000c56a45ad80062b4a2d5c003159d15960018acc89c7000c56343f780062b121dbc00315850e8e0018ac08733000c55d438780062ae21a3c00315790ade2e6864684eb04dc84542718eca1b2a06ec03501b909be16d86470b9a0652035c0b100ae01b403581c302c5085e3298f8c840b174410740d9806a432406c41c38ca63e3a0e0c5d107d506fe01c834682131cbc37440f98c860b82062cedd0366323a03cce9d04ca3672037c6eb0e15011600782cb00090026027809f03da008c0314005800a01bc31d82e5001200dc002900300fe0114004800315b606fc0704009800a0024037c1352005003e0018ac880130024001800e801300147ec8008801700b40178b02801342dc02c800315862b4455f8abb044604941328adb00aa00bc0018631045a432c569800907f201e4345876b0d6a002c0cf816502d6076c562400b845a03e2002c00500162ce411b85d70aea2cda005c06f000a002c00181c3159501be005806f016e0314002406f840a0a540e0800b00ee001431d82e121ba01bc05880570c7a04240b9820f00d5042600180f3159e08dc01b81a504e242a455d846515ad01be0018ac715a218fc317863d0c62084455c806f03c63e8c4db89af07e20422102c00b000a437401b8003200e2b120e0c00b000a00dc05e80450381072605e8229048d070e01b90068383000c16b8ac8837f08a42ba85d6801718ec00582e482ab05cc0ca40fd80fe020c274400b800a) (ReplayFast.packedGroup 6 0xf240868bb897971f6c5df884b096a015c02d8bd70eee1bfc12f87ad0426053c23f85d109fa108442344f585121b745ea84f517a6182c3ed82b11796213425c8b4d969a2f5e238861897a716fc42a4bcb8fb6194c5df84c31096191c25a82b10b6e2f8a27acb9f09ea097c5e98bd700b2016c6eb8087002a069416582d717952f4e0438015034a077403d805b17a62f645ee8c5d036a091c7444bdd80ae016c0d88cfb180e2fbc16582d718e230c4132810b0fb12f6603d8fb897a70774043807b00ae016c02c8c1d19e12f1630582b51f0d13d604381dd00f6091c27a4bb999a233bc1328cf6976f18e4354811a89eb13d43218087010a2f6402b82cd19da0a545dc825f17c913d614486dd055a07745ea84f505ae3eec5e98bdd037a2fa45db8bc497bb021c00a81a500b601646f08de70366307a5e9cfbb05ae021c00a81a500b62f4c5ee8c2319f631740da8e8899f706c40d78c6e9847021c00a81a500b638fc72581b3188d2f765e982db0c8e0b5c00a81dd032a154c02d823f1d952f4e16682d7055a077402b81bd052a2ee45f28bb7976e1fd25dcc1e503be34625dbc2db0c8e16dc00a826f10f22d4625d8be289eb0a2436e8bdd18462ee415681dd17a62edc27a80f5177e220c3f4c4b917c513d6156805b0fd208fc30d8be31c221dd427a8b5097af016c11f8e4a97972f2c5eb87d8977306f45dc4cf38112021402e805909ce12a25dccbbf1771308e6118bd319db2fa412f8bc49847021c0ee807b00ae016c02c8cf104be375c60ec1ed048e379a5f4c05700b207940ef8cf297cb340c0f18e5497c7182c80c4bdf848e0b925eec65303ba2f6e043808500f6091c5ecc2c905c92f5e02b805b19fa042c6fe4bd5810e021402e82c900092f4e0ee8b9a97732ee43fa4bd18b7e21e25e5ce4d1abe099471f4bc9873e12525dfc05d00b212fc5df46dd973e216c36e87fb01ea224c25f885b173e1b743fd80f51126017402c8bbe978b015c02d805919da375c0f18dd8977f111c25546dd8ff6097c5df86dd010e00540d2807b00ae016c02c87d11f722f146768ddb1a86375c60e81e305960b340718dd0978b016c02c88c3037a307c0d88de08dbb0abc4218249102e0ad403d805700b6016414c86dd0e0a1f445e28211041a16dc2e78187116a230c5e3c52d0a852f1616582d71a8e3ee46e980e3184515ae2b5860896471a3433485e08e73016c02c829d16461ce25dfc2b510852ef634686e30a812eee0c982128f1b1e343254bb981ea22325dbc5b90b8a204a5dac5c10b7222ba333c6670f252ece103824682ff09a430c817f0ef12ec62df883c975710fc1f84ba5803a010c86c86969743016c02c8df31d9e0a5477f4b9f810a422a5cdc08700f6091a5ccc6690d192b963058ae4834f08bc0bd81a6972f08a45c54b958bde119a0c1c63b030306040c18608972318240c182aa971f1c9439984fa971b014c10c868e971705cc0d34b8989ce01fc21e4b878a12139a5c2c0c108792e0e04f80a917d12e061dd83c91a5d2dfe09f82a302052df609c809687b313141ec864696f702f409d809696f33c341ac8f2496ef10541a24b75844e091a5b9c40708752dc611381fb02ea074a5b7cf7f16a92db62e0888a96d73e5430d4b698bc62d9633487748d7f1afc33c400d80de003207dc129018603ea5b1c6ff0d292d7e11a81a496bb0f9421e4b5b82d207948664b558a722cf630986089677157c2e685cf00e52ca609e908a963316c4589c2b303760a9256dc6fd0f2e192256cc1bd1da922ee15f82550549134e2698648916f0ad4455cff70c31226e11582c8911714ac2a148758e7e150a434c52b2069203e85e84fb0fe31bfc3cb46a589862b321e6c4c308b1045602780510d4a22ec3f883cd167a1d6437886a90f2a1944144811502960b8c374c2b30c950f363f886a5117612ec25c84b510ea226c4458487088e1b5c1e646c788b212763018558883b111c36b43d1888e11621e6c8690d4a22ec1e6864f1136109432183d108b2111c24e888b0e4a12c4266846f16250f36434805100aa013c1e6889b0d8e12bc26384bf10ea1fc4445841d16021ca439686e90d520f3c31a811a8d8f0f4435288bb0d8e203c22c85f90bfe189432385cf0b451b1e5aa83cd11360f4422c8b190bfe22ac3238ad916510f361e6880f16aa1b1a1e6c4c307a20f3445585cf15b6191a1e6c869098601540278b3b0c8e16dc2e88875116e0c241e64b1988b21274394827116312cee1e88adb8bfe1162363c055009e014c2e2823f03ea1b1c3678b3a87a30f4419488ab060a22dc2dd852d15b62d662a08b578e0a1d4a58cc5c9009e014c56b43d190ea0f4425d87f0879b107c56d8b1907990f46182804f00aa21d42e183d10e1a1b3c59e4b5585621fc25a9c68d16a319a42f44b478ca2191a5a2c0b500e12d06302855e967b01540298b3b95da22da59bc4cd096213ea595c5bb15b5127602880550886111c44584d109392ca602a80530b6e173443a88b715a62c642d94b278ca6147256ec68d0de216d2428c6cf0d8d1f16264864c8d4b186c35287f1097621d43e2888b0c5e12bc319876f20522b74428864696430ca42af48518d4a12e4329889a8f8b1a9425a87f08d4b014402787c50c6a2c9c59486a48f8b1f1444d8b2116561fc415788511663194c3188b2d8986)))) (q (q (q (ReplayFast.packedGroup 6 0x2f465ac8473174320b40ce889896b32d643d344a989522e045d04bbb806a00e4047807d087e3da45d8cdc308be3d6a5d0c03500723cb478d845f1b452e7e047808b006a2e7c5d080e709ce368a5d0c08f0116139c7964b9f811e022c01984e719292e1e64980e5181512a62548b81811e022c273483781c63872254c4a905122e82254cb870116023c2738bb1006a2eec1448b81173e12a441b4bbb811e02342b185dd1eed2ec631183831e4d2e8641c8f2696072c0c3984b9f811e023401c80370c1e176c2c94b8788da1ef41448651170e0acc32687970dfe13e425c879e970f022c03e816305c52e063088078907b20f47f34b59833a1f0a5a0c0370066330c75e81b11cf12ba601c80350066366c64680e31c292b660d981b11ca5231e2e7819316820982454c037006a093c13e4883806a00cc6cf8c9101c63862427c1b11985213601c8033191a06c472e484b807200cc64681b31db520f638e87309073023c03e843e906b0e2402448318c06181c0c2482b827a036a1a0c4150681208e0ff8246903705f40d24813859a0a92406c3010c11202e10f802e90070cac22a83928fb702bc02447d98d1a1bc42d747c78de21ca23d6c8d900c2231a3cec76f0e7e15023bfc6310c8d1ce624486d68d7714b42a0439d8b7213341ce85ef0ea216ba1cec4cd15b60e72341c5331015177e2e0852d16b216ba1cec4b1099a12520f3c52f0b5d066618d801a807f0f1402381990ca200fc41c81e7106a0e7429585c100ae016c5b68541030e084c2e88261104e17ec18486290912208a1cec199007e079c41a85c10ca21cfc3af83c5010e0214164839b85c208ec2f141e797ba011a0dbcf1319320d3c78f403f973e0f140db87c7010e00fc042805b00b2034c6c28d45052a0b246cb41b998be3a641a78e9a836f0f140438015034a022404385d9033a3a9a0ccc04703322f742d04199810e0f1404485d91e6d032e3828760818b183c03cc6510c4d00fe42a804717ba213c2e080cb030e1eb440d81dd078a2e7c02b805b0a5a150c3a286bb00f20ee42e88211047606dc0dc819b033200fc0628d8519ba43343418696818b1eb4069881a80f301745cf83c510361eb40438015034a01ec7dc8079108e0e7c2ef40799b3a3a746478079018a038c3bf40cb8f5a1e7440d8047078a2e7c043807b00ba015c026805b002a016410986450ba206947dc884710aa032c13086070956212c1cf8e9d0362323a065ce5f1c8234046b18c4b073a0e6c0cd8199019e032c04d801d0cb1011e02387d910b60f1430d87390c16200c5e9876f0d26200c043807b00ae016c123823f1a2e079c76347398fb612d42efcbbf109507a638e8468808f0f140f487390ca6011c24386290112021c042860f0bbe0b2415a8f04808f07a40238089010e021402d88170592176c3d088c28e73011c3ec81e9049222a44618bbf112612c440b85bf037a2efc44982ad0e7203d43fd480b8b321562404c55b0c0a09823ffc18b0a8d1fb620f85e08fb319441e28087010a01ec164824705c11ee63dc8ce30776337a3dcc3c1078636c227ac2b51e0112a60698da283d307a43f684a90fb113965b184fa895303d441884b1091e1ffc5d882ad0112021402c84e121aa132c37e8b330d2907a60238843078a12a43ec80f503d21ffa254c651078a0224043808500ba016441584bd095212ac16485f90c522e1c1714047878a13d402384e50fb11b76581869089cb2efc41580f503d3016c02c8de9037a20f2023cb9f17aa0f1427a84e5177e1b7402381e90d4a220a0f4c60b010e015c02d801500b212d407a8249055a37a467a8d4503d218e4370829904ca06946f1404789ea2e7c1e286dd04920ab4305805700b216dc3208047096a03d431c873919ea351437081e3053237ac159826505c607246f14047973e0f142728bbf0112005c44188090f72202c242851910c63f2c02380d31b36302c1a98d9e9017202c23c8ba09017021c04282c8901319045ed47e7848e0b9a3d2cf830c951e8615a8ad889cb13d42728bbf055a182c3f387a1096218743b786930b7e1fd236ec089010e021402d82c90bb60ad456c87f489cb12e427a82ad0c160f1427285c91699139625c82ad0c162d3402e80570b6e172c5e884e5098e0ca41f944e589d602240428059177e222427280f5099a37d227ac7ff078a2e7c5df880b00b21e943ea80f501a635121e2cbd5173e0a2436e84f5109a0f143ff87d517760abc404880d0ca62ba45df880b096a2f8a404c08900f6017402b84eb09722e042db881310120fcc1f88323087d2eee3ea82af0c1612bc5df84c71016202407a8813177318e437090b0902716f44094b818c161a4c3b7861d0f490f1602b805b078a2eec41a85c10fb20abc5f184b50fdb2efc41543c597b2021c00a81a5059608ec5ee8be50b6e17441e282af177e2f8c25d84b510e10f1602e805700b21fb43f187f50c3614b43b787750e7e19a42a085e9078a0f245c08be3051e2ee25f2c05700b6097c1094bdd80ae016c5ddc5cf17752f6602b805b1797097c1064ab9890a1162426cb9f05121b7440d84f510061f6c5ea808700ba015c02d801500b22efc42584b5034a2f2c42686530986191c2db85d10b9e211c42a884f04be0e7c296820d0c362f8c11d82cb05ae1dbc3ba873f0cd215042f483051572) (ReplayFast.packedGroup 6 0x331c65a834d1952115c3298033007232d4663834d19520d44660865b0692023c03e847d8c8e043e1ef843a801b05bc1a48033021e003428285190a22145c64a8c41199a00cc32d862308fa3214697864688fb00d40198c17024602a4047807d087600cc32d84551952191c1dc8033006e31a410d8039196a02340148011066217441f28cbd03aa2ff41ff8c79004a02ae0f180c8801b043c019847d001a33041a58455195100360b7810f08fa0d2428484ff0a0e00341a5803310e602ac22a8c8a90e700dc019845518c102ae055887300fa00cc22a8cab0c4616a42e685cf0aa601c4626802317e502ae01a803310e611546558c0f186e048c055862307f600cc0148bc118e6014c10f87010cf616a4047807d0066004c2e685cf0aa601c41d88c4d17e6328c0f283c100cd2f06046801103aa173c2d448738066191c22a85648bcb023c019801320fa0112006c16f0a0e13fc01985ad0c8e043c0198c911986188c1a4887308fa043c0198c9108aa329401a8c13006e3194047807d00261794247825f00da314c5fc802702ce00341d88cb8801b013c175802907fe0f0c3d983a5019a00325caccb907862fe22f2c08f011613a223ec033021e00e401a8c11191a32dc311846701a611f441f803300720a0c646447d88da2c1a233c7cd065f2c1430d410f82de0d2401c8037021e0c141ac834f090e130c226832f000611b401c80350a0a146428b8dbb1c62038c3e686190eda1c7423384450f6e12943238331811e01f41ea843a865f33d4759816d84be06c4736410f82de11ec5e085050a12141c6da84ff08fa000c236848708aa191c3e6860b0f32028c01c8037006a00a42db8b951e7e36c47568331065e118c30c87750eda19a40b6810f043617925cac5b700720d4c7a286190ede1db439f871d172a15043e08553011a01f400885cd0b9e1ecc03887a303aa107c6988ed703ca39aa6dac03908aa323e71183531c4d2f065e08c8f06a611547a585191c55323e01c84551e852f0601c803717823c6c75b825f036239c25e0c0a308fa11b401b80350052121c22a87990f9a36d45e08f0f1d620cc419784630c321db40b6810f0446086c79c82cb1dd52eee21d88738b9a16a223ec455007200d443983531e8636b4284847c90e721cc7a58db10a12038c71348738a0a14646da80e31c5505be647816e8cc30d24246416f8cc20d24047808b02de0d4c2738bba82df023c045803302de139c66346618cc2373423d84a910e600e40198cb7069216a2439c03900660d246468cb7011e01f421f8cb1083e21cc2e68dd184be350a6e6c0390066374420c845517ca05bc6e64dd18b2637420b7c47b095205ba6e8c039006e00cc78b8eb31962115467d4dcd99663c6467dc25f036233ea5f2c039006e3ad45f28eb299f739bc1ae8e6c8f7b3d741ae8f628cc311ec02087bc82df1ef424088a4821f048c087868f0d621984091802f01a6056a0b6c16f02da17ca2c9c349107111ee2758cfb084a164c23d8349011e01f4019843f04be314a6cec52d0b76150a67dc08f00fa0d240198593084a10fc648447b8b260d24047807d087e11ea37ac6f50eed11ee21284a9006633ec23d8cbe99f700cc2128187069212a422a8cc319f632046978d438b52169c299855e9a5f023403e85a90b9e091a67dc033006e06bc6324593884a0d242c98cfb1a5e0d3c22a808f00fa00dc21f81b11d5934be047807d007200dc21f81b11d6533ee1a48cfb084a34bc1a7825f011e01f401c843f1cd934be2c9834908aa1094697825f19f534be047807d087e39aa68dc52b0a81164e2c9835519f610941a4808f00fa00dc21f8d039d76097c0d88e768b2712a423d84250692023c03e8039087e3d622c7c5930bee163a67dc4251a0610941a4808f00fa33ec01c84250692023c03e8355087e3c5a68cc3551e39340e1a4803908aa20e467a4cfd9b32038c7094cfb887e3c9267bc4e71e1d33d678b8ced869e3c2a23ec0e31c4511ee23d847d0f99323e1a484a90919308e17783a4973f12fc3234b818aa20caa5acccd11919207e069819d1ae912a614484a917011ffe2e487fe8953207c254808f011a00dc5cf859b16b217647534b59903e307c5ac4b9f98461eba40fcc1f173e323c31184a919da207c1a9835900721154783481f973e12246478623103e034c432808b00fa00d40b187dd19df053c6a74ced973e12246478ced19de207a676cb9f191e188c254842519d933be0698b9f0c4600d40198c0a99db20b401a803301a6302a671c73f19bf1d7c2f14cd186a60d647834c8f85122e065c08f3298e31844143807897a3173c3234b9f8952106401c803500662f446388ff5173e0e4c3d7881f1702034c6e34b9f98e2323c5cf87ae991f3fd45e880370b362e7c5ac8b811d7d2f660d881b317b20b5c72c4b9f85122e7a638cbd109522e046384c319862308a638c0390066331c1a98f60986300e401a83531b72038c7174c23884a1ef25e8c039006e307c32882890c522e7c5c0860f17aa2d645e8845f1d6d307e30882851151031e17580c6983b00e401b803318c62fa672281b51d212f9601c803700660d441ae8c6297b706bc0d88c8297b300d40198d6b18aa038c7014bd597aa11cc23b886497ab1ef423787ae89530a242544bd38d3a0c3a5e8c037006a35fc5e8859b1b99)) (q (ReplayFast.packedGroup 6 0x31fc10d80c903ba078c0ea8c748a17154c2d444398066142c28c8c430c46145c23d84c30692191c26484388a17119428543e58662000c0558027007200cc6468c8b186a0d2c28c8c908663000c0068331006600e4646803508ca302a198c16d000602ac013800d069200e401984c3066232dc01c803319420f945fa8025013a16ac093814b0992179428b851a87cb188c01980390b56052c26483e50a4619046e843e58a2e0f94323451b8c8e023c046807d007200cc014801108760ee42e883d503aa32bc63a8401043e03240f1824718fd0cc601380ab00060034232833087cb023c03e83e50875142e01a8033181e13fe1a58c1288f700d40198465073110e632086450a16148a1afc61916ca1782198c349006a00cc1cc8c0f0696304c60c85110a2e188c198416d800602ac0138349007200dc0198c6318be31841a58c6518d6144428b8623006600dc1db83308007009c1a48039006e000c23d835f06b205b474d8eb31d72188c41c84530a2e0cc6285864682db009c0b683310872145c28884fe8873164c198c16d06be0d6423d80ab004e0d2401c8f171eba097c3118d4282db05b41af802106b211ec0558027001a0d24047808d00fa00e401a8029002233d46cd8331087204c421d8f151c2a0ee42e883e50802028c0ea8d251d9a087c06481e3048e3b6a0b6c47b02da023403e8039036606c47788bb31ce505b6013835f06b211ec1a486231a5e05b4285c08f00fa2eea0b6c03902d9019e0f6806686bf11ec00180ab004e00341a480391e0e0d7c7a286230a16198471185130a36191c01c80371d5634bc0d98ee48cc313240a584530bcb194c291450b80723d14280c6230cc10d7e1a4808f00fa10fc055847b007200d46d680270a32388c07184191e0e11b47a2835f0c461b9c3e687750c3111ee055834f001a119401b80351b3235dc12f81b11ac910e628c883881571154013c0270986009c1a480ab011e01f426384388157003401c850108f602ac67d8be488f7116c01b847b06a6340a0b6c1b31dd9009e0b6800d006a009c28583550bca1e8c0d98d8e8f470034232850a8bcb00dc01a84651af9142e0068039006e00d42858eb508ba35e2285c16d004e00e401a850b03663632285c00d02da00e4285845d1ddd142e0d9802687b306cc76f4027801a00e401a8033004e0f646594027801a00e401a803308b6009a0b6c00d007200d4019816d0a1600e401a85e51e3211746cd45e5806a0d542328da08a0300e42f2850106aa0d4c79245019e320d7478b416d801a0b640b6447d9e8a0d6c7b1416f869e0d547a9416d89920b5c290816c803f0d5400f416d869220e40b6816f17aa11ee01a803307b3119460a416f806a0d4c1aa84651b8105b61a48839007202ac5ea8c311eb102ae01c8035006632cc013c45d1821007e1a98f6a801b05bc00680270ca6007c1a9834f06aa05b405583d91e4a0b5c29343d986920d4c1a7835502da194c001808f011a01f45f6843a82db115c7a885011e9102ae013801f02de0034329816d06aa0d3c0018349011e023403e8037006a00a40088647021e3d446d98eaf1576143419880a5043638a421d8f4702460ee42e883e507fe075469980ab1db105b61aa8353006e3aec0d98ef2803f05bc00680270ca600e423d8be5003e0d740b68f16803f2f9401c87bd00060d2401a802900263c646dc8f5906b2029c7a0845704be149c737801f0c8e154416b832b1dde0ee41ec85d107d2086c7ab8d3707f21e8a23dc027001a00e423e80371d6a3c640d8847a821f023c03e810e88fb009c1ad816f001a11f4280865300060d24047808d00fa00e421d8b8317822af45f6cfaf048d2f0601c803703663aaa055c01d01552e0e03e8349011e10ec0b7800d004e11f4280865307be13fe001864688fb194c0018349011e01f401c8f6106b60d747a18f5b08ae11f223dc25f1cdd009e006816f069200e401984ff08f6009c2f28b8319662f946588cb706ae328432980330072097c6278457006a304465880290026149c323855105ae0cac63f83b907b20fa42e880ad043632bc5fa83f900461e8e0f687a301912e0e2f28033006e2e0c6338cbf0696329c22b825f18aa194c29382d717811e8e06887a2978306bc6414b83806600d41a8845f182521ce7fb861a8bcb00e40198c8d19260d446484027801a00e401a8033004e142e6468c0b08be324a013c349011e01f4013843a83a732dc1a68caa804f05bc00684ff03a6097c1dc850d0a16140423d8349011a01f401c8035006600a400885e51966305461f8c55194e048c0138647066217441f28cbb048e07545fd83ff19062ff404e88730191179612f850b0a0211ec2f28fa5006600e4627803718c6023403e85d1048e1e6e0d78c7e8bcb023403e803700660d346308c4d0c8e174412381af18f911ee047808b20bd074e1ef83e107a60ee40b7800d09fe1434285850108f6097c3bf81d31f4a00cc2f284e283a708ec10a8bc100662e0c0468039006a00a400881d30f362fb45fe8c5d189e300c62a8c2d18a2048c62983ff2045317601b80350066008c03386810d6206bc6338c2f180a314e072812302b52ff601b80330436086462e4bed806600dc5f581af17d92f060468033002207740e9887317d6077c5f7487383c607b4623450783ca31ba27fc0390066) (ReplayFast.packedGroup 6 0x3746324902b0b6107862e4860d03c21a4c3488dd10ebe1b3c2f181df1f6d3e560c58bc687cb08641f24bc78c323e545e3446981a6132c2344fd7888a11a623484968f4b1e943ae4fcd8c6a07860c58bc7019607825abc64920ea2f1a0f5c4b108e62e3c7be41e18a5a178c0f081eb16ae3eda4eec5b913b93f0e58184fa9f7f32147dbc52d0b612e463188b911c611a6e34d873a9f6b032c2f44fb38a5e394e0ce856888d3394c2344fb1882220348344d2f885234ba3e3c7c70b5d380e17a832a9bfb37f47014e57888a132c72b90d49f530bf40df4fa7846e206a41ec83d09f13e96049843c9f470acc0dd8ae29f43394c7be4f9d8b8a3c4a7cdc47f1ec53d4611f85e30ebe3d443ae4f8d881e0eca7c3c23f0bc53da620283b29ec710847b0c23f15753d6e07882b315093d5e1cb830507d53d468148f8316313d2e7f48496894710842514f47899a19227a2c44509963f9a2f3c4210bcd3d0e21087349e73103c1d84f1582ea3b1a350c5330ab9197e350865e967b14cc59e4f13847e3a22783c40f09cd2eae02b805d00f602245d547af80061eba76bced705493c167e5858e87b33a841ec8c92874f0e9c1fa4efd81b609da775c52f0b610e9e1d3843e9dcb00cc01c807d011e10f41c74edd88e623aa154c05900b60aa276cc47908ea241276bc25900353b3e29b81849d9b12dc258890a9a6f34dc1f94ec7844e075275cc2f307613ade31882590a6e18224e2c5b913892c662978b190c953ad62dc85c5139d39ae2dc8e6a9d633ac42de85bf138d3ac64f185cb15113abe26784711abb35743244e9188861162744cb690c3539de2c8858d082a3f2a660c5cd1981370e2108dc29ce3133c2388b069cdf13443244e6d8e7a0acc3d243cf884201841e74e6b8b8a278a72fc4cf1ff11b2e2958b6d0e7a1b8c7c186cb0eea19242b3845b0c31397625c84b712f1395e39387071fcd395617983b4938b170c2e289c49ca71c1c39349dd8b8a17044ee4e4d897212c44c14e4b8c2614ec3044e458166411a71fce3f152212d44c64e3f896212e44c24e3185560a9c11881d49c5f38bc4bd84b7131938be25d84b914f92dae5b584b7097225da5b5ca770976261a58ec64d01e22c723a8c5bb16d61aea0f3c75103cd38ae2e486929c4f06ec1554e2583163e5a711c4cf0c913876365876c9c2f14ac7cb4e138c2609f2589cb130c95203617f880c9bfb16ec6fe4e1184aa0afc1534e039c0617242e389c49c0727742e58a809bfb16fc2de89c29be718e403086a9023937ae7c981f69bd3101428e4de7816a01b26f0cf950c3114f6180853c9bb710141d84dd9899e13926ebc2f9081a0ec26e8c52d0b7637367e185428fb314b42dd87d89b7724c423b8a6a9b7303d454e4db58c1e16526bcc08320d1359626890769abb1fc427c4d37a0d210141fa4d33888213ea437c00310dd21ae001886a9a631b7c14e4d2f8862025a681c0131a052b3e2dd8ace9a4b1b3c3ae4d03811e41a267dc4190bc131e6297876918f133d6208823303b600648344cc1864a1a0a65ec27b027b04f40824cb9817e10fa58dcb1b023932d621284a2995f1d7c2f04ca996da178c0d78568991b034c6d34c8781a63faa5bccb79192511062208618990b1bc43ca864a98f31dbc30d4c6b8b822f8a62ec52d1f2d2d5e5ab85428fbb000c3ee4ad595aa2bb256ec60d15b930fe1c18c3e98a305ec11781da987f0dac2c7479b833a1e6a56ec5bb0a5a2b725c4c5c1155909fe051827e80d718f4035447d88122e220a9c41902a5019e011806682df05bc23e4b5d816a2d72032c0a100c92dce0608b72960312c45804ad38b862b4a55cc4c315711a1e1fc86868873050421c4b39826e036a597c5b903cd1a5e04d8696964b193c7d846c180a201545978053164a1b0459c447b811600cc01c85ab0c5e023c23d84e90cb51876305861c894305042504c398c8a19045fe4c31882e08cc04b4c13884213e25fec4850a392fee0b981a497db3e4c0fa4be98c8a190422c85f90c512f9618283cc97ab121422383cc9783062c2e4888a977708a40d54b8d82e606a25c1c5c10a812d8e3028590957717a45b28618950b0944153480b82d6202a3dec5b90b86170454045458b822db42a1852d1509054e1a98152803f007c66185451991007e00f87bc815f02bc0364839888e129a41ac14102051e8e30482f50f3b14ec00d476b85e21d0a343c2ed07760e921a0c5730681175e0bd868681932fa40d980c8816f02dc41a427f8252038c3b5827e8bab175404a85d68f37192c3c986d50e16099c2f885688deb2b340b140b9817220d2373c5c70a811b16295879d0c3519862e38f968bcb10f41c645a5836606d46ae45938aa6169228dc08f011a176a28bc5c10bc114462e085468a0331ac64381af18b1128e5b184fc8873128c08243e5a19a1b145c64361890e16a2198c5170a22191a0a9cf4506b23d72064c1b11cad02ae3cd8c4e801b186437a836080070d24047807d001a10fc001402782a6419a001c003015600e40198027191a322c1a58c90804f02ac00180c9001a1404013421b811e02342ee416d986e30f41a58c38819300e40198cb719560d2c661400d800602ac013800d011a022c01c8035006600a4008816d06620f9421c85ab194230e46088519026232c403583fd17ea009405083c905ae))) (q (q (ReplayFast.packedGroup 6 0xf7c24182e305ca0a0c060877d06c61afc3bd90d7013a432c86c8c011a8e43440928b108d7f0504081837b15c602344114483a182436c1ef85b70986194c0a584550a4210240888113021602ec2758483021e437c3be82e705121afc372477d818210ea372c289210e435c48446bf8566132402f805916fe035c1738bcb0dc9120e26186530296115429081470566430486d83df0b6e10242648111022602ec2758379086a0d8c35f805902060b0415f874d0efa2c9483c84830f9a034c41f4b2585123f42241cdc91832027424146bf8296194c290810b013a13ac86f8b2521964364600848381d2434435f8482964b051c3298035210e422c59282e70522035c103887d00c2205a86fc6530296148415985b7099204440899078a1b3027407290d88dcb41e437250dd86c61daa86dc4c30ca6052c22a8521021602ec3bf8835068e191a86ccc530d5e4234868845f184d435e86690caa1a3007402150cd81d2039460050cb813a30a46a5801d0246038c5d0cba102b5431603f80930875430e2028eb8a183052c32984c308aa149a372c9bd00c2296214cc24905310dee3728ae28177052c32984c306f602ec2938485009542fe029805119e10dee0a5865309860dea77dce9b04ca3bea1bdc37b00920dfc29349ad817626b284cc5cf0ab108be0bd822f03492fee5fd80811f71103620682f9037d40662f086871f6d08de11b81aa9bd3136c6f484a49f0b1d3457186e505c132be11d85e889cb12e42724c7988e23e12248ccaf1b390e6e44584910e7e0acc3af839a8613107c18485e101961b9a55fca43056a283a416c3a1105a3a2244bc64b105b0acc41646c3898e0fd22b3c13307fa2afa248c64b20ea2db21dec2af0d250e9630582af09764062148c2830f090a36305852f0c360e841978e891f3a1dbc3ba8133047a090481486eb0cd22bbc59785b10ace15a42f0840100620bbc0ce833f213205c4037828d18f2406424883bd074905c614881710d864332371c52d0dc61bc444b8542a17740f4172823b1d111b7e36f84968ccf199c3265059826a016405f9058a16f05f40d44839897e20e2859c0e31ad542ae3118d588d070c9c2e786829b2306cc6c850a58cce42f2254c4cf0951428e2678f2ca11f17ec15348379b4620dc64a4c13896e304a7a6c0f521a93b9625884b90fc92e86847804296cb00e4019838f07aa3b92454c34f1e9922962678286913b2d9430d4899806e00d430285f704f9225e59081870376083a432c44d0c11146e30988a8850f146c143482d84760b82143c82d114a12a40018865007200d414388970b3a373c2328f64850f000c432889d113200dc654864b05660a1c5d082891d4d0a1e01b8035050e09da654c52b0b821e443c987950e7e1c2c3348ca8a12306bc2f1489d807200dc2cd858e905b424444c861b0eda3e0c3ba86690dd61dbc8148037006a1924325813305663e7444e82b5105a0a0c13b489d8052227484cc5b9165e14bc2d885e11d1210042b4816b212542460018865007200dc014858f0b32225c84885950c2620b444e861b0eda3e0c3ba86690ede40a439f85c10a5a192c3248e251b3a3a242d885e1178a04cc26b8189212702b41f250918006219401b80390b1e166444b85c1006614a47cb8e8918db06d40d78c6ca0a3184c2ca5007864e1a0a7dbc5bb200d2c862dd8fb68d7716ec35d409f8b9a2c82033c09f00cd2dce1b68b7295a712dc5694b6f8b9e41421e8c4bf07a12b0600c8b6e87df049456043ed87de19141f6508986b200840214e2b8c1a38aa3f8c4f90fe21932842c2450486025a841c4b30cc541fe2428520a0fb0eec71a5077817e429a839c1870a8d2dee1168b7aa0e316e42e18a88a0d70854109824303b5418645d82bf03f60b9282fc05700ba0fca82ec16f1991416e29a83210ab1415e16880048b0b161430450558c2616425a6c4b71699414629b818f0ab5413e26884cf15213b0673f8cc903623b02826c24f16a907c60de81f09dbb3b744ec504ba0ae138a764c32907e9393e02c805b0555344e0a382a69a1334247648d1d03ca3962684cd0903be07b46894d099a12078c72750418cca163a81fc22703ad40f615983a080cb0094032503b82ea076281cc2cd150937166e284f31ab540de11881da91ef09f447b82789e0f3c1c2554eed87560faa640cc811dce0d3c77650359e7212aa63dc613205e1822625c2f120652b6663d8c4b15b2390276cc4711db140ce129801aa05f095c00d4c7ba05e31ea818cc1908ca32da817c1b5035e317a770cc971dc240b60d98ea4a057133c268891698f73a3456c8c7aa04f18543045023833a2a9a6b2c4b31ac940862e18be28e9b0b043a6501f89a20cba80ec47911b936c656f8ae29b5b36c460783531b59406e2d48f2e900b000c402501785e20d0a803c52d0b5d3f962688fe4a007034c6d04b6996d218627f2c4451fc93d2e3298f4a995f1cfc6574ef59dea3afc0d98cc69e97174c32348519e961a420fac85103e92bc614482e28e2f2bc438b500188f2247a7fbc5bf1e252d363058b4c9caf286c72b892a8f3b14e43ce4fe99c96006a7f1c4d116393a461828e90963b1dbc3b687251f062c7424b4e258a5a16ec7124de19bc2150a7c2cf85217907a60f4876c978f16ec5e34ad188e22b42234c44508d13f6e2e485bb13c5) (ReplayFast.packedGroup 6 0xfac1f980b5208d37be82786489bdb18142fb82789bcb131c0364ddf87fa04cc3804b7d84722df21edc3db1ca937766ee8ecb03ca396a6eec1ed03c639426b3c43b1ace10fc6d5c5d11599363e119858e8e370fec1a5871a86830bc41a04d8d81821dcc2e882469acf10ec262843e8b0b03046b345818b021624304457f8afe16126c3c36d0e85359e11690a69a9b028c07480429a970d2c83245718302076a092c125043a1c020f8c40f03e115ae2b8856a9a9316642e78d4286830d9c1a04d139a26329c1a98f489a270d2c1a78cbe9a2306d473f4cfd9c3630d40738d4e99b733f40f281df19b533f666a81e31ac132ae67e8c8a974b026c5d24c8982022a12641ce651d4a06c464b4c779d4635d42328e9a98eb0aac09f82a498df26b42804c5986a60d2c65544a3896e128a629c42109f916f62e685bc989f06f43e3c05d00ae016c02c80611a2233c41cf80f510a916f6263832920bd12561cf85bd0f8e12523ecc60d0fb131262fd86050b15311e24286d697e3111424b4bef8e3e00fa5f5cbef188e2fac0ef8bf0988f078c0f28c4896c717ec5b141578216055a38fc05b00b21c7a5f7cbef188e07b46374bff97fe32240f68c5a985717ec1304c298b9a156240dc5331035309e6aa90ab1a9d2b1e2258ac7106a1292606c01b039e3b5a603c31d07562aca600c5cf15992f2e25b84bb12bd2f261098b9f816601b25c3ce4d131612d45474b7f856212e43494b7b8b82178a5bacfd905cd2d6e492842112292c5e1cb8fb6962317045724aff839a0a92147c28f092d1bde37b86ee87c30f8403640a7814e4222140c61305011e3615a82af0f19227632590751b39208e7528da504ca3c0a371c23b0dc5206e11785948fab062c6ce449f846a206a0f8c2ff093e41a20d2c2ad03e105f6304859502fa0692139c18d0ba5069611a827303491df6344900d0ed7094c13046e58b9e156a35ec4c70652116220bc41716f51abe7da85468d03050468945018a021a040d981b11cb51a0672481b51d2900c6015802d0062304233dce7507f639ea310c62f173d141e2658734890711145e442a38b9a1582150c05b046641da087c3ab060503ee11981da8177101c1a240758a3a02fc2904063913a17a2004c0bb08aa0a8407d815d021e13ac00481dd0dca027401180630cf61a0435e86b102b2047c03a81250242048c6a3810305162d6c24180e91b0e0a8c6d54483981a2dfc60340098176115415080fb02ba0024372415d970e03a40718da08013002407d82a10986194c0a584550a42149c05d862106f213ac05d810f08aa052c32984c30a4e148415080fb0012008c0ae81e50182120c07180e516ea31da241c48316ea301a241c0e91b91057604e87d30faa018c06b86810d6205640928123181a03a46d540098a0e03ec150814b0ca6130c22a8527021e02ec24180090d5e05740f68937036a0de460c46af8296194c356c25f05cd002604e80bb08aa0a8407d810f09d6048c07180e502b200246494507829602ec22a82a101f6194c26185270a42043c1a486af0ed6141a004c6ad04be41ec004815c8dcb097c0ae4483890603a40718d8e8907120c60446af869218860a58aff08121afa283c5070ca6052c04e84eb05ce097c0ae80090d021ac40ac81231fd505760ae80e92165141e5e580e309070394641415d98aa039460140fb854202ec37280fb0ca6130c22a86470cae0e6422f85aa81f71b9435786210a0e13ac087809d02ba1ab483d90490542052c32984c308aa149c2908409017618f41ef86bf05ce0b9458b828b057e0b0421d825f0efa00245e580fb10460a8c58884829797363c60483551b191df61ef840908760a2c8248455013a1df4565882301f635ac60183551acd1df683d8bcb06561544292877d00c6007462d4bcb80be083419085d29703005c1954b178986194c22a85210a4e114441a84ab162d1df602f877d1a112c5e1ef840901fa10ea3becc5906aa39ca372c6210296194c26184550ed6149a357c10f11961886275810f013a0574357908d0542052c32984c308aa149c05d834906f20d8c8688c191992117c65b45078986194c0a584550a4e0f4e1e990c28543130c22a82a08907008c004850700c50a86329814b21d2148210cc48f0209043e60080bb02161b9424183492182052c32984c309d6115429084090d7e1df4145877f05820afc17383df021e421c411805916fe0a843a684390ed62c4458b82191832154419582f50c4216a210cc09d18a61ab4836821908be31fa10cc45f18ea08645ad825f189d2c5e04e8c15196632ec6418c77005a048c1ff81e307ca05940b581a518cd2c4602f8525162215442ab8b171de206d47394b1786aa3dd2588cbcb0ba5208e1a484091622208c1788fca962310242ed8c2a8efb130c329814b08aa148441a90c109060d2405d810b0dca300420486bf0c8e0b9c1ef90870efa1dac4118c2708be30a2411c82306aa097c58848239bda208c0d98b171bc91df61a4877d05e22e046a64d47a19a30a40718d4a9803052c32984c3180211542904c018ca6052c26190c109060d2405d810b0dca102435f82e4964b04946a34b11985237bc0da8dde9047309c6ee81b51bd91df66008d4b06aa3522372d0b5068d1afe32383df0ef9120e860810b0176052c32984c309d61154290840921b6)) (q (ReplayFast.packedGroup 6 0x186c3b7873f006e00cc2618fa70f82365c56c81871b3a1f226cbc5c108f6023403e80350476091c16882dd00c617441048d970f921ecc66e83c90ea13e9e329847b007200cc26183270c8e2ae41c886070aa6098277fc7cd1a8311ec01a803302ba194c2618647007200dc00880d31dfe35d4605850d036206cc1c68d631a820c9c7c5c2070329193e244864f06f20a243164d73806e00d46b081b11ae512a62548286996f00dc0198cb69ebb16e47444d1f8ee2182c01c8033071a0c8c68f88249dff00e401a8d9b1b42116c6d14da98c321ddc37f87d708ca3fe2655c035006632aa6cbcd97007200dc77d826508be3a826cbc0351b52365c22f8efe9b5300e401b80351b513d0630786289deb20cc35d883a9b533bec6d44bfd89862ff276fc4c30a393b6e2dc85e09c7700dc0198ef4998712d41de4cb7835e319e0da8c6698b3111c0824c49855a0abc4a248a982a6330c4548f5c8b2318142fd86010c0e16447d38c48926f0ab41578936933708c47a04947812a0b220a9c15318b232da363c99b0562251a312c59d064e122431286410c861b1a1e3c3c70bc138662fb85f909122c3a6decf331e3a11946d246f789a225f20d2c6cd03490c461e4802506960bac38d86f70621338602c8f8b19c204126c4c4d11309354607e851e9a83354476f4ce18c5e18245fdc44b00351ee66a08bfb0506362217fc2ff209907b63dc81ed1b7a33826e9c5db0b1536267dc808121362fec7dc80811716184c019824f04f63ff45608d889b7b0f246de4d899f7201ec0b990cc9aa33b6c22f8d889a83432406d4ccd8a4e04ec28e4b258c361dbc8148e8903be16c20e2c14f12cd04be0b5821f038904ae0418e18825340c4666412381ce38ea090c1210252048c0978dd282432c94090812b1aa12c965928d409863016c618476781821d9c2058d66a1a301fc049843e878f0f1c1dd85aea19b00cc00d50cb8b3e3cba861c06119d1430618b8740a17f030421f4a639db2298c23989088b1b17ec302858ca17b42f454185cb13bd42f62e485c7138d3f6e7ed89df0b7e2ab2859ce7b0b2942ae35e8603013d2c5e8148b16a14f18342e083bc84ff042c13f46df8dbe0a62517ca2f0972256a7dfc20d034e14027cdc5c10b7224a27b1c22304423a2a7a0c5fb0c02181c2b84f3f8c0a17ec30086070302314407d858c9e2f357c2554eed856a42f2725c2b50c99055e090815681a312fc0684b7d817e2df2603c4bf180d2b1e1d58ac69bd316e42d841a58b7e0692241c4b30905374625e8de898470ffc6114d1384023fba659c09b21a12bce25f8af29963013c85f43e18bea17f42ea8591082a18bc7e9909f000902d605a83e09583005c5604ca58b763efa5abc5bb16ad32862dc8dd0879f12e41e74afd8b963d8a1f7c0a907dd296e2e28f9a8e8313047764717896e2bf212bc2571c951a1e2678a5a88030d8c3a04157813a055a1abc5550b4636d42d4435188020eec27986870e2e1c42119c23315bd0d361ab8d1306aa0d441a68ca486af32cc650835b06ae32c2650cf3f06ba3282659ccb31e812d665ac8f168c9f130c243864f0a392e3e2fb86050bfa2e3a847c32507d53ed63288fb4a11308d40d5444188fe11047fc4c53896e314a3f8c4cf0fe137760698ddca0db034c8365079a1aa043459b50778b3603127d6c489083938de7d684091c3301fc27346239c6e188c70c4d559aaa3bae09d8eeaa0db0ad412490a49c0f170c7034ca999521922832c2490e4507a60f4861890a312d407a8850a09319940e04caf8b52007a1e9c635195e0b9a068c3d107a62bca066c0d1019a1962331c2b10b8a198a5bec40b16f93d660698cdc996732cc7ac472f8c5e111c397407580ea10ec28e4feb8b722da27c9ce211b4e038c64c4ce3881610fa66dcefd211507e6158806109763e4c0fc4cd9847e338a3d2c7a50bc1017e02f8cdb19b13fa6115824700fe226a7f1ce0b1aea038c62f4fd18aa2168a7dac28904c217ec3144ec3890e3f4275ec2490ed1394e3b0870b1ca537b66f6858c9d070e0c21b4af18ca22bc211bc575046d36be19282a29b070ac415789b8989700e46254d5f8206041c0a084a4989b32941e08ca283db1ee46d7405f80be336c6af81ed1b05008e00e8023004a313273dc2fd1f9502c605880708e9f194c3bf465f80a205a432f874e9c1306f473f4dff849e41347f44dfb95ee064c73d4c33826a0412617c0b100d92e3e17e8342892f12c42668b8f092d30b66168c2f186606c47044c2f836a06bc6174c2d9bfe30b40d98dfa99c717146718bc09cf30abc5724e0f95ee1572703c4210bc131a67628e870362333a621cc6909e63192427c84f1c0e3a0c2798e78909f213c62181b11c1e13cc7614c43988613cc666484f909e3af27a4c64307e9377630c80eb0cd61dda68fc4bb0b86198a0e4c24f05060b8417181c904f10a062eb82809a2b276421089c683d7132c0f54d0d9bba347c68681df1a293c0e32082e09de3133c5464eeb9f9e139a659cd1306b232ca765c82b04f52c6e5708b1a99fb174421d415d82ba33f274ac61316520bdc8474deb8562172c03084bb1bd539fe2dc8eea9cf7173c2af4e75888a3f8a739c9b11fee291a732c2b5049205fe069847902fd396e0de8249056a0ab414b4e51837a2c823f6c5c30fd9393632186411c93) (ReplayFast.packedGroup 6 0x2d0410483bb079234e2013c5b700023c4c40240138f5e00061378287000212bc013847117ae1dbc3bb87250dfe004c26384bf0f661e7c3db84cb15a23df459b8735021a0efc5a64013804e09bc143801317ae1ddc3358471000200a414384bf0fca20a40a780d301d500a65eb87770dfe1db438e8471099611147fc8fe70fad009e009800104de0a1c047808b006a1f3441f847301a612fc44784e10996114c6e34013811609bc0478283006a139c143807d0066004c3e684cf02c620da009c035050600dc13b82b304de31e41434001811a02ac1378287011601f401c8037006a00cc009851b05ba058c1bb846d070600043e687c10f4e1e7c25c8027029a05440148d751816366c6cf8d99033a0fec06340298f4e00e401b80291d363bec426884b05a61fca014c7a701aa18643b7860b0f320a1c047808b08ca118c39a8cf707f600dc0198029007a317c0ce819b1a9500f617583fb0052008405380c70ce214ac32a824b0ed1009e01c80351c2a353c2328d32800309bc14380ab05ba01f4045816300260ddc236808d0a3600d45748001107e1f5c6d48cee800301f4137808b01560b740b18cab011a004c57482eb050e0ddc1c1888307f600d401b80331fc60d24014819d03361c6c37c906320f61a741c883b9061e000401e8c0b186a033c0134391850e023c045807d00da0e44273803310321ff21c8c287011e022c008819503ba27b42738cf909e634aa16ec0ab002609bc045807d006a00cc1be82dd02c6057216ec7cd050e023c04584e708e2428a009c08d04de023c03e80390066004c16e8323087a200a16ec035015600dc0198ee108f6320c008808d032a081c3ad827703f62b8c16e826f011e022c01c839109ce11b445288370f561f32046c26f01560c9c4638287011e0234045807d006e00d401982471dc216640b184e70bba0b7c159837708da0e0c1d78883106e13cc71043afa0161f321bbc039006a00cc0ae83d1071a1f343db8ee5083211c428340ab84de023c03e80390066097c055832706ee42ac2f2437784be02ac12d826f06ee1664141846d0706113403e808b02c60a1c23d808f006e00cc27386150f9218242a48773185a053c2f487ef033a1f5a055c37704be09bc045807d01560df41c1816308da0a0c047808b0026139c1e983af0a270ec457943af8116023c273828700fa00d400988a5075e20cc289814f0fae1f8403681ed81a607b2289c7cd0f663b347a143d38116023c27382870a26229441987c91a06053c1f585d107a5144e23d808b006e00cc41c81030a2617443b98c2d0f92053c73887f68f932c343e64513811a01f401b80330022091c0ea83d3185a2b8c0a782b3099e144a055c07d04de022c12f8163050e11ec047808d006e00d401984e70f9210f46c688a5015638ec22f8c171b2235fa3e4c4cf006e00cc41987c91cfa331c0d88ebe906700dc0198e05104b31040d88e0c8f9300e401a84f717610dde137803700661f24412847b007200cc00882d70ee60ddc1c783271f160a1c047808b006e00cc273884e904b023c03e803900660e441c9832308791fce23d808d00fa1fcc3234819807200dc01a8819036231da40cce011cc613cc73047fd986a32542798c908fe72ecc1734377811e023403e838306ee2d745b28247156610f23d5c7ab116e1e9a3f5cf831c951f4e04780130ba20ec2365c2af10a117a601b80330bd2038c62145e9806e00d46bf84f31af516962e6908e87a71fdc3e987eb1c4a1fca137c26f05060f4a289c8730f990f4e137865308f600dc01985130986191c2e783d30a363b82289c65308f6023403e8037006600441238ad90bd2065428986468a37146c2d043d39132023c0468039006e00cc10385db190641442d0426f87a61f5c1e9826f0b4a1ff436588328ffb16941e987a7107e20ec24284790a5a17046f08cb716d11b2e329847b0b9e2cb22d2c28304de16940c387fd10321f3428d81930f861b2c3e04819806a00dc3fe82770b4a09bc019851b03261684770848505a205723fec5a504de0f4c41f87a70ca611ec01b8033090a130c323820708f20f622d2c3d3006e00cc6418785107e1e9c1308fc90c0e206424283cd055e0de468f8f808a2b0ac45f1426f84de194c23d8b2c8a27194c01c803700663b8417385550a2614541c6426f8b4a0f4c046807d048e09bc2f4c0370066004456c8ee10aa60652137c283029616dc03e9047011a091c41f87fd0f4e182c158826f104a12ec6f9426f8ffa19142db847b011a00d4019801104de173441d81d517d6017c41980e71f2916962db808d00fa091c1e9865305ce0a0c41f87fd0b4a173441d8e25106516963fe82b1107e2d444124467847e018a055c039006e00cc06480ab18390f4e24283d30ca611ec23384c90f9a186c26887750f6e19a425e86470a3a16dc67d446788ce0f4e24283d3006e00d401980d317b20f4c329847b011a01f423c84c30c8e16dc2d2823b05ae0b2c12381ff0a4e173c5718419117e22c442b860d0a5a17a43af873f1d7a1aec2218be48b4b034c01b80351806097c2d28d72980700dc01a8033180a30240d7825f18052f6660a8d7d04be2f623e4c25f0a010f4e2428eff1a82186c3ba86690ee21f243058653006e00cc2618527083210bc1e987b30b86420c03187b704760f441bc8ee08f93))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134442849ab8b6e1d543de496d935612ec4b64069898217441fa83eb00d20ea413683ae893b173424e4af7896225d2574ca0f09722542568c2af0e352b260a784fc9583112455c4ab395fe025a546c8d30976243a427c4cf109d26d62688ef092c7258c4a082af1369258e15882ad12c51eae7e482510f5529be09f810294bf297c25c84bb13fd23be04081628f5b1eb447748f988f223e252fc94b096e253a52ece5d131528a6242841c944f12cc25b8a8c944b02547e549fd8642006a3f0c64915da13243f049f78ba21d524fac321049527ce25d84b513f926ae4bf84b312ed25b625a8a6e8b23312c2c849598b7217144dd449b8492126a4a4c091058636c2476c31f185122fe04784589163001482b904a81af0b8c29080d70a4d15862ae85610c063f72452c2291091226604080950879200e401855c911f068c2ed4883a096001234ccb850d3210f2437c52519c521ae25a84bb14e1219e036821090bf0354148449d8652127435e485d837637aa272c14f0562139242bc0190329213e2688a8a881f20e42078832909b2ce413b484b849e0a0c148815504f120fe0ca82909077093c8694833888e12fc78b482982aa208606d827c903b057c171428184aa0afc70888bb027a0a0240cc62f088e1822402c33910092026268869e900b023c1c848038f720e3a3fbc82b15091fce2738141828212aa3f7c6030a720cac1e647e584aa3b2c15347e1872e2bca059c0cf0166025a3eec255057e32f47084799845a163a0fcc5cb03f1137625e85270a42137406747698c2608ac1168dec8a37146c1e945b3858e025a15dc61b057616cc0ef86e91f3a26ea374c76d1f061dbc8148b211f46192a2b3c7990ed225aa220ca57097625ba15dc1df0b66186c3ba86310576174401c896f042e298448384cf08810aee0ef85b30c361dd433485c10ace1ddc37f876d1f061dbc814873f03ba0a2c15d896f14ae1ba4530890708fe1f5e0a78c528577170419787511b3a2c843258fb716f617841fe8169057602b41dd885d07c91ba60ef84c30e9e186c3b68f830b52012c3eb86e915c51f5e10181ff0fa708bc28047cd829e387a2b3c28b103a20845bd83a1065e178410e80ad0acd195613683568b67186c0ef86550eda3e0c3b7902914ca192c32482b309922b8c0dd85b3072e2bcc2688a5c8f9304e480881628f830ac471547b7855a38aa3d3c4d10d0d077e0ef8a6713f628ac30685c112e20abc38d8a5f1212199e0698249056a199c3914299856a3e0c36c82990c991be606990a48ccf1b4c33386db0533132437c82988e8b034c26886668df303c441c41df8df22f140ef471b81ea12d45dc46f983be1edc4fb88ed0f4e17044a486f90c322b9431784bf0ede12ec3a28acd205227c42e8899d1ca227e20efc7b703be1b8e23c88f483bf256451385c10f82186425784bb0dc61c6c3b78a210c5e40a43298faf135628a45e38b6903be2c823dbc7b7178a23d423c87b711ea186c3bb86ff12b218d43e486530052052c85d47c99cbe28923e1c2b50c951f065888a268f6f279415789488df31be4588449b837a126a3d9c60d17791ebe0308f5889370e7c22280f51a62126a3d5c1050e1d1e9e23c89fa88d303d423447a381a636923cfc73d0d9e2c823cec60707991e6625a84bb14a51d36226874c8ed312cc4b4474d882e18223a2c949097227d238dc9590972289237cc949096a27ca371c959096a288a338c671097612e452a467192da12dc4b446558b8216e4532464f8aea23da0f2ccdd1ac607946c2461d8c3a039c0728c3b186e0eec61e461d8c3a038c6538cbf077632ea30ece2920fa38ca2f4cdc11b660eec6df45e58bca0f062f483c10776348a2f4cf090792349a008c011172a0eec1e48bf68bcb34a479083c31e1517763018607216502ce0b0852680e302cc0384001800230c22c2c00119c1146e0008bfa8a0f00047f844a980022df223dc0011c1d118e0008dfa882f00043ce43d3800237fa1dfc0010b090ebe0008c0c8723000463d437b80022bda1bbc00106f50a8600082a086af000476b42dd80024212169c00120b10a1e0008f8484df000420b426d80021d32125c0012065086e000902e834b0004697419980021e8a0a8c001033105360008ac0821b000456440d78002035a06ac0011f3d025e0008096819f00047c4401b8002006a047c0011efd023681487488117132c699407d8ba22d1a01bc0371b3900e633485c10dc6178a01bc1a50e8900d6136822e80670c743364011989a2fca000c0010022023c2438fb48023000414480010ca211ec045807d006a00cc0088c1f011a033c3148fbd02ba17e40b184c3079a191c1828555006e193c2648195040e0b84159864d0f221cfc6a08ef4806f0004328807d011600d40468033019e05740b18fbd0c5217e41e6860f0bee00e401b821b06ad033e0678000811b000404680cf890e12a2046c001095200047de86510c52183c2fc818708f6130c1e686470aaa16dc04640ab869e3ab2047c4a90001023600086510f860e6c3e0403d85d60c3a014c4791bb9009e0c985cf1011004e67e82468007173410b4001800221bc009800100060a1c30e87770dfe11fc72f87dc8007000c000847b011e01f401b80330ca6130c323802717a217443e98cfd10ce16a4435885f0ea214b433081870a02) (ReplayFast.packedGroup 6 0xf56092893113322aa42678b031ff10526193859904be1a82092c28920ee19441ea846d1f6a3ef42ce86290bf217d42a68ff5171a061c06e86d713561e8c239814909860f34566831907020de42e9815d199a06340b08b5d1f8e049401f47a3873624a22a6c46d125a22e42398aa50dae2ae42618b5d04e62b321eac28920ee122460440b7816e0f546dd420384060aaa1eac46d051219447de8ff51f6a18a406e85f50c1e32dc2a685a30c52183c2fc85530aaa064c35e804b0c4210dc03983d48a9b241c237892287ab05747e7834507660d342f28a56816f02dc1ea82830a9a287c535893101ba1e760258c868a9b24c453583d500820a0c50f854d01a6189e06e804b183115364988a6b07aa01041418a1f133216a42d38533091a034c06f85530b9a154454480dd00962cec5f385cf00c2278a06fc4c30ca61d3c3108acd14a236e406f43d587aa3cbc2a6865307aa29ac4618627155a2e245d6874d0522061c22683d307362aba3a6c931143e03743d146278986266446389e3175a2b342e68a89083e01847948b451a5915361ea8a6b133224c45548425029e3ca415b8e1e87ab0f545d3854d09862b342d485938aa615443ce82608a9b29ac4cc8931155210940a78f25056e386a1eac8c309fa15341ea829109863f54226800f07a6164c566454d943e13f44f1893107aa130c06e80d316162b342d485530aa215241308fc904a6076459d81e489fb231c2d443d5955229ac2128999097224c40a784fd0e6639ac4f182b116fe15345a140b78ca20a2405b8cba856f3f3c65c40b98aaa1af40258bbc816f0a2405b89070172031463885d501ba32344fc40b990da194414480b90522093c0c38fd5089a114c0078b550c8e0adc53485530736299205cc96f197a298425c8907029e0a2432880dd13f2034c5848b0b184e0adc7e78cb91b3e108452b84c700fa26ec1588dd8816f0a243288cbd01720a44127861118e23f542268453001e3f043238553107e080c10385a311760b9c5aa80b7114102e61448651197a037405c80c50c4e17d42fd82b704c2061c22986470e9a26443fe83d50972248c3d18a128ffb191c103804b0c3f2e3477043d5851232f432886270bf6098422a85f508a6191c3a682b7018a187c2e9870f129204141ea819500320d0c60143d587aa38dc579474d8b9a10dc6638f288c3f0a2432880dd197a2e7215bc9ab118e1d520a4c9231426207c55240b98512194406e82b7017228644d581491f3502e615b861f0b4602e431886238e3e09443a640b9856e32f405c898b148e0abc5d140b98512194406e8cbd084a02dc17382e30172226c537814721a220e43fe86231e4e2f646cf40b7884a3bac7e780b719723c9c6488a39107201048154cb584a23f2438789490e5e04122a6c14b1f9e32e42a64ba39542262c4918a13148e18344288667151d15362128ba319690ade30f82890ca2037465e85970a9a231c65580b7001e1d545ce84af056e29723aac5b70eaa2712463c455118d153631882511f9215344324b9d97ee32ac0a58eeb1f9e33841a28ba9161211945ce4ce18d223e0c65a8a130f86291a663c425083e29ea65ec6510512121c65dc6290c1e302265bc2890ca218a430785f91f7a130c1e68fd10c8d26464c8839b132932ae1738fe905c5329e7298e0694e3387430d4a27944e29c42588a7892fb12dc25984bb12f9325664a84bb096624ea64ac939096a26fa516ca2d097612cc4ae4a2d945a12d44ad4c7b8e7e40a435d8f571f6d31de2238c3505e612aa626c4b5096625d25aacb550723105c1c849f393e6252c259894c989710341f54c4380b6015c1094c418b7e2b9261ec08300d92f7654584b5130d1f6e3ed8ab104290c6e0c98bdd118e098418d824a8be710341c645418a5a150474885f2987709640e78c37855631d408242a38b9a350c1514c35888e40d441c4c318b722f8a588c5bd21562c4435e4c1f88e2234260ec32708c5110e1828442863f173418f8740982f092c1304c1586520f42221c44315713036807822f15c530262ea8f30980b03746e44af78b7e2dfa563c08f039e20c24cdc09f0b7a0dea4b9caf712e51da65ee85cf20b62dbc00d422984521da215dc61705750a362dc828c91db170468d45cb8b3a386224ac4c1158d0dde29a88ec853f0a7c4cd40cd8b824062016c02d01990a1e1368376824b1c7c14340a981520492184c4b3092908862e3830882e308840b844918b8212421e7c5cb079d118e5ee8462875f0aa41d7435785520d5a50cc5c10b722862601cf111e3a0d2c7944bf797ee0ac4156896497f70abc4994bf7936e0abc4a14be588f223225ecc0e32055244e48984bb11a92ef621b8b78881f20cc1d880930206103a5dccc2f05cd2ece07d858e9763186c01c8774972b2d7455c4b7d860a1aea5bac4b1097225fa18bc31715412da64a884b51411225e3af8791112e178a251c14f09452d965398983096625e2539c4b5097629ca52ece5d14ba12ec53d4b5d8632006a5a8d06511891a6634c838f169b3eec5ba4b41930e0ac44e949b39682258415889b296830ab4157893e966f234c15888e4965b14cc7b483b3100610442c7444b88e2400218bc4b91321043e29c8339062e112c0874b1188920352587cb0f0a6a006a57fc48507a210742238dd110660c641d84851888a)) (q (ReplayFast.packedGroup 6 0x279a2bec2e507ab0acc3d241e5817209f4261801300960a0c32983d503ca0384454864704be096c2cb86a11152199407084c30ca601ac293844d0afa1604634464f8ba639141f6406b82be0b5c03583ed0bbb174c3e9820c8b2f0a0c329874b171e3b7c30a886483cb194c0f2804b08aa007a1eac0130b4e16a4299827d0ca606dc1ea86650aee164c31e8005008a350c16686ac8b27130c12d88651cf615be2098b2687ab0f542d68565069616aa1eac34d0506130c329864700062f442db855301ba113412d80730ad60f5429184c90ade2454503804101a6306a2b7c41f1fc10f561a682d70a120f542b78397083e0e7c5798c810aeb08fc4e843d585ae0f540dd856f15da34943f6456f922a271c0208bfe87ab0b5c1ea841f1ebe33141a78f4e87ab24544e3804117d506de2618551159a115432b401384fa130c329804b001e191c0ec81b70e86101c86e844908b2146417382e3018208ac00941b78096003c0be865307aa417428c82e705c6030411582471ace102c0db43d58096003c0be80b51e5e34b428c80091c3d05f632984c30c8e169c2d485930006154c2a4851904c20b9c17186070bf61d9c5b9817c83b3012c13e865303b220fc0f282819e52325c1ac8f1083cb0bc47e5841308aa3b7a0ecc27d0ca6130c025800f0c8e169c2d4800317a215442a9828104c21e147e486650ae6094c06e81d91e5601cc1e08915138e079450342c989a22a5a0f2c0d303c90a065ac828119da324213ec27d058311bc23b892484fb123416082830096195c3d582c907aa007c7ba84150b0609f21eac86f1ee90b2624687ab0b7216a429983d5086e3de41648cbf0a4a410c2ba816301b63aec3d28e351b82099407188f287ab097c04f42c9886e3de47b642c1891a302479785a90096324c1608f190ae63cc2160c353069e3c947868329086d09f612d8e7a81730a2432880b908da3fcc7da86291f7a03742fc85f50c1e32dc2ea804b04fa32646d380e7120a133c22f8f350e963c7a13ec04b0b46064c2aa86bd086e0d341a280bd812a193a05cc651051215bc05c8cbb0ade0a24160804b001e02f4092c2890c1e188c06285970ca21494821816315e20b9c414827d113502f62b782890ca2049457882e11dd602f40b1813510721e9c79a412585120b0430780c50096003c31185970ca220a4537827d01ba1f24092814705ce0b243be80850bba105c30483d51f262412160c5d50ca20a241608af105c23f3c77580bd068a3cd40b18f1f026e11946d342c185122ebc328881d01ba207c6d38fc905860b042298b470fce3f3c327820705cd1f9e27387e6903f0a2406e8da7103e2bc47e78eeb0fcd207e09281470fcf3cd41a2868788ca3c7a327c0831f9e1f9a2b7c289090e2e9c65b40b98ca20a242b78fb50c523ef42fc85fb0bee02e47d5456f8512207c307804b001e19442b78af105c23f3c77580bd217e058c0428091208604dc09a8417048e20ec41c877d1b6a19945628f3520561a1c06984530f0e3ebc2f284cf13fd15be144881f0c1e0314025800f0c46165c414885f04fb0a4412782c7029a036c13e818d089a193c7e38fcb0ade05f242fc28914de03743e48125028e20e484f8f351f2640aa40fc6510512207c57882e11f9e02f485f834502c601240488247118e168c41fcc971e520d4c78e481f8baa1944144883f0c6209447e482c3009611342298455168e207c10382e7036e3f3c1a2481f809617543878105103e06da41fc289103a03743288125028e0d143e48cab118e168c6de42c991360b2447782e6905319441448829196a20fa414c291049e0b1c414483f8f9232aa40fc6650e96129240ec2890522093c30882c5058e2e2c41047fd9212037480189fa8f5717542d38f748f47175479b479b8362399a3a6c2b50f351a1e0208c0a8b3f133c7f0454d8ba21bd2266c0d3142912b62cf8f3687ab181c300860502fa19942568f35099a1a1a140ccd10696322a0a3c095210104960a3894710a5037e2098fcb092a138205bc0d1016d02fe05f843c81a31534092899912620f542398aa905020a0c50f80dd01be034c0688c1d029217344f185d5151201cc0308cea81a3266414180df01a216dc50f84c30ca6230c556860d1952207455782510e9a0f4420e831918ee2d7412f85d3075e2b2c29d8185059a08d426e474d8986194c3d1868109d210b43a685268f47130c329852102be1d3608290388503049449883d508e62aa4329899911861d34148824f030e1eac5568b890c1a0e6c55784170c26206454e844509a21b2c3d18a511672418414047ab864e2b0442f47a38522061c12788c3155a2e24306839b155e105c309881910762a7415f86cb14a11d36092893107aa11cc55486530a9a26644618a1f01ba037c06980d10f46368c12886810f56164c3a647ab9f92080c1e8841d04e62d72101cfc904a2041410187aa87ab04942a6899912621ff41418a1f01a60f5432984c301ba037c58a85b701a2371c40e82510d02207c1e8841d06320c9c3298dc906f2174c1d782cd0a4d207e3298a9d09d212d47eb842d01e240e4293481d9332294457f82af0e362a72068c4c909a230e40688a9c8ffb230c6048ba70ffa093c309814d0036068447b47fd926203748018a1e8f4726645288aff153a03d46a28a6f103a040a2a6c46d090a) (ReplayFast.packedGroup 6 0x81c30f40c580f606340c985a3024a03143f380bb202e080c00f84370ba2140a101ca630baa3dd2062c48d00f220ec6388f0302723bac3e48af3040502ee3f380ba80f3123406285f500f104960c9807b0b4606341038045018a1f9c05d90170a0610dc00f8a63219502ee1e8810d058202ea086ca630f4e137c7b840c590de123203dc0c50cca01ec0c6805d00360bcc04783cd090e194c27e80e10d4a0f4c1038f030f32410411c847680f703140c6805d00360bcc03d90cf024901ee0c6805d00360bcc0478281091a043441d863d1e0604e4322807a85030f4422c866d0766190c7e782e6824b09141218207031a017404784170cca064c12e801b179a049421b82811f56162c2c7861320190a061cb848d08a619445a386210cea15942d68f8d06961e9c32d4125898e0e9a062c0c5031a064c140857f0c7a19042e88f0305ce2e04195808f07a60bc43cc812508aa0adc2d4858f095208e48548ede824b0314140857f0c8218f40c985d1031a2e0404783d30f32049415b85a91dc1049606282810afe1744320863d032606345c0808f07a61e6419582f1082e12340928db48aff06342bf86530d4a0b9c170904500ae30bc18e801a8aff06340c9810d056e16a41ee80e1056e06340c9825d0a06380c195861305e2007c15d8a630ff9140e22b8502850303140c681930bca18f432086450ba23c0c173813900f609741408be9079a1fbc2d482318bf2112404782311f8e021c6e942819e06190417381390c7a121c28485190b522bcc101844d04ba15fc14081de8aff0bf42bf8f3680f706340b1807b082e023c12e84590c12183c24645e5818a06342f2865309861a9417382e10e9e17fc8228b61206e0f34433851907d51796062818d021a179402b808f08b219b43218bb88bcb064c15b85a901c209740c6821100b6023c5aa822f1dc10ade3288f40821b1234328883b0c1e0b842c48fcf0272043410890450c4640da06fc2b7086e20ec263905f091a22fa062c18d03f6081c12290cf1136031407086a5091a037c1ee820703f6064c22b825d0eb60fc45718e030656184c178884487bb10dc1ee8503863a2eac00d40df818a123407090cf07a2228421b87b101ba22e40ae85e505a2140c57184f501be0b0676c82c0917312341e884df20563cca3d8c24f0c26053400d8231010a0d3406d816302ba1ec2450c4c707e5226e10381930b5219443078629008a21be2298b4683cb079405b485f89be217a073cea101ce35d2436c2bb121113d64f88a2109ea134452948639a3a3ba41888eee90c315e440d47f7a10e1fda42fc7a71e59211600f81de907f237446588f51212171473c483b8512194417348299c7233240718dc890430a246158078903f2de40ef481d8d122d7c172481b90362f6c62a81b31cb1206e7498c671c8d15be7e5856f1f9d201e48388cb11ba24241588c408fbf21b44308845100e1f7c62788628fdb3c046d182651d45076610f82231da902ae05581d88fcf0a247de47d397ee2b923d5c96f1376256428a8a6a8f3b0abc4284799a01a403c17040bb9ea6332482e835901763daa3b3c1b51575037e6648f5320ba0d647b5843721a20adc3a1908b01be38e424a8dc917b23dc23a3c3590e863daa35fc2b32015163673c82b111b51626040809102c50cf62c68b63067a176a2b0c095045a3c1223bc5390b1e2f34181443b83f63c521eac195048e006404185251e090bf612782a38c2609e4163824f0c26208213ec57704630bf47e38e7a83b33194630834b18c502ae055835906a63aaa055c0ab1d65074e5f98bf906962fd20adc0a302b501ae1ac834f1b6d004e2dc8a670ba60fb458b8896801302e413e86530986002423680130506012c11883cd0bfe112412f864703b21584035874302df05bc0e9406b8ca6149c59381f100d5076623684c304be0f3422486030bf20f4402582830b4e16a46a482a316760b743a180c1218a0d540ec8beb0542206a1aac46d06b60d5455e81b51cd10b761e686030bfe17e40258593069908c623682830986012c0948147016a097c236814701c206dc280822f041a34340ecc47711d506de32982d70d7e05f62048520828f2c9c3a3801e82530a0c26186530b520ca42a88acd0c421dfc72a8005059a40540a3843b0a4d004e236827d00960764007817d00260f342248743006b05bc64b40138096437468c8c96801302e413e865300260a0c02581e5036e002407086bd04be096c1ea8f8f218a379c3b38035080e39ec16e85890a0100d635e865301c23e3c6f3828301ba417428c8505006a0efc7b28f55069e04a201ac20d05ca00d411890970b1d1d9e3b38fbf08162eec63443d5801206dc35e84c308f6096c14186530096038432385b70ba610cc215876707aa39ec2c1858918d10f5620c865320ba14641ea82e5114a1e6412347678ca60d1482e857d8a321d2c5dd857c8e9731bc84482e48d7b0a0c38f83c4801306dc02580b504be0024194876901821154356ccc91a223bda004c4c30096194c070864707be174c22a8d3d001238e40b08cfd08163dd22becab518d106de261804b0506169c2d481b704be118c15180dd1cd643145a280c10afa17e42238449089a1ab468482a10e86206a150c6530542102c27485208d5b23ac3ce89a88afb1064261865308b214642be40c18182))) (q (q (ReplayFast.packedGroup 6 0x23c03982e908b215ac304846d091a15e401780c301de0b5c16580c11d8e148c57184c9160e29ac4de87a1145503be22c848d08da048404f80b982421234236809d0242030c246846d01ba0b34284815f01de02e2090c9bd14b225c411f80611a4103be166814b0186186405b876f0eda1ddc51c810520523e0c33582a50376048407787e1120d0486561802106261ad433c80290085030e4fd899d1fee27e205cc0b918c2326c1328c0e817302e40618d8b036635da061c2651c8606d474740b981723aa205bc6190eda1c7481c88390ace2b9441f893713ca3f94511402f80060a242d386bd0b5201e46a1864504b618f42a4808f0c1215e422c848d08da09f400d83030ad60ba44cd8d4900e619042db85630a7e0a0c06e80090c321ddc33580b7015600d4017809d02960b34061807b03a605ac07782650f59030e16680dd006a32b405c8265008206cc0d887ad19fd02e60d98ee2813b0b9429182b3099222aa017c035015613ac01882d705963b1c29181d90872048405c80c303a6316c0b6802302ce02740b58265005e1acc35b869d0d6243b418a8159074a0af20b5cc9d0696327a092c7ad04ca22aa061c34f06b23cec69a8df91c5a099413f40b9996202ac0ec80b903a6326c6128c7318b605b401180c30216197a05ccc8f0146038c0ad86ab0e0206c433d40b788da030404fc51900fb1afc172407b869e032203cc25f0005002600480b68007012c0014075905609da013c425083e2432009c9f114aa28844b4846914a5000e0018291004e011c130801313ea01e42618601159a094c00d831d0ba5004e001801300ea2b62009c02700f2000c1488fc904c2181c1e6807b090e181430084c30ca632ac3c3807d0aba004a03ec02700f2000c14886531f9232ac0b08247045a02541308607079a142451c883905a218043c3807b090e16a44cd83b300fa13d41e08f2a80fb009c03c800305223f241308607079a180403d823b08da130c56685b71d12079203dc6530a3232aa03ac0790006098430386010bf60a44329877d093e0b82035c56f0a4d00d66d6806b0171002e2688a748007009c001800b008e027c013800b00f2000c22a86530f32065412e845102f23eac76180e11f82185403d8ee08017000c03c84c3001615542ab80e11599002e0138079000611543298ff302d5000e03c8653004e049400583cd0892000c02380d50069011e38f8046806b0f3422485f90c06194c31484c30bfe2b34001850b0f3239dc1a181951fde004c2e98015086610ac32a803503bd000e32983cd0bf211242ff83d10986097447b81c902e60b1c7e384e900ea000c0ca400b80fa080c00580790986113424380270ca6049412e87990026064410f80e1159a153c813421f804e01e432984c3002614cc2ac863d0c123cdc2c1821f179a08b411c82e0843f0c0c00d8b9b1dc1004e32980e1159a174c1f6866511520aec0098a6a8407002c03c844d004e0974101821f0f4508ae3b18b9705c1087e2998b3d0c7a1562101c48702d7055417e85d5095901f6013807d00f1002e03c8487004e194c261812500fa080c06e83610322154c3cc874f159a188481d8047020e32ac36083470aca16b41c3839900160edc1fb801b0a12414c01280a10cfa030c10f816b05d21962103c4d11239080e2d4853f0aa6169c566856305fa15942d68387062215ec2d54125a19e42e203ec6530a320b9c171822b109101e603c826104a6009c1488fc9008e006c03e845505e227d418e8fb503be10dc657410d9c7e23ac4e889a913722764234894480fb01e403e8fb501be0984303866d086e116432286050abe3f24148881e8177350c7a98cc906b23daa05cc4ff182101e603e80b900f2009c2d380bb202e04340c8849d064210dc00d801f177e1c7c3ef410d81be432a062c0c50c9d01e603e82b701be009c03c810d0aae06442aa832106520f7400d8089177e1c7c7e5801f0fbd043615b901a81bf0b04531407980f201f4013825d021a064429980df0ab23f7c31e823081bf01f40138079021a064412e82b70aa6037c0928203069a298c1ec42038cca220c13e41258a660f442bd8579069a298c32b8609011e1c7c2de87de821b0adc2d481551dc101e603e82b7004e2e6c03c807b013f06444fe407b8b5206540aa80190ac20f5203cc0271736105c867807d056e0f4404f8079018201ec0c8808f1fbd027e03e8027056e433c03c83d1018201ec0c8825d013e0d34531885e813f1994022827c80f716a40ca8155021a22a400c8a2507a901e61e884c70cda17e430184491a6e17342d481551ced009e03c829104c21804129807b0352009c32984c317a2168c641402784c2094c1488fc9007e006c04f8fb50b4e009c05d81df202e0c7421b801e813f231c24685a3104101ee03c826104a618047e4829100f6194c2618f8f17a2027c24384fd1e7e04941738c2f0419049630285fb04861a2419e8e7680f701e4130807b0c8a173c2e8807d013f181c1488fb508b216a45c0859080fb02e4246407b84c2094c2fd86010c0e3f24835807b041e0a7c2b8858905bd01ee130825300ae006c30286010522090c1228689173e379419e809f00fa16a203cc07900f6064c2d180e10d4a081c78187631dc1031633288a880f301ec0c681930b46031402e801b05e602ec246807918e2) (ReplayFast.packedGroup 6 0x1164322855e8007101c21f40018096000c12f8011000200240018283005e03741448455001a21b415d89fb01a635bc3138c05036a03a40b6400d88aa115c06e8b6f065214dc2ad80730c82004c00680c3003e24244b88a59137a034c861401f9fee4072009ccc91b921ab416b80c11c72149c0718671100d0046000802f04a6000c14485a90b4e06442a8854b08a2115c22a802d01be195c00886088003002401780030002097c001828301ba006435e828908f6077c43682bb13f6299c0698d6f0c4e06d40c58d93137a0b2c1d740018012000c141802f01ba094c00c82890b52169c0c88d49133614dc59d855f12b2191400f83d108b2159c2fc801301be00046c390c501820414011817b055600d44fd8909137a034c02f400180060a2406f85a90a6e06442af864508b217e44cd83d10ace190431e85a71a92256459d82530506164c76f8527199a128416b81612072000411b8121006b2f8c49b86e2802700bc00182890b5214dc0c8855f0c8a007c22c85f90032266c1e882830012169c6a489591676094c00984191b0e431421b80c1004605ec11b8e811a12332c3b389bc804706141508594802700bc00c8003051216a40c8899b003e0f441da80090ace14dc2af864508b20a0c2d38d49167614fc06e8023100e00d416b82cb00822b8c009861d0bd1010681f8227150a091c03f8c58806b158c40d857b046e3a0466581b510c63bca011c003051216a429b81910abe191422c85f90c8218f459d899b0b4e352412982830b263b7c2938ccd09920b5c0b08001046e2c1c0904001830a00042ca401f80060a2400485a7005e16a40c88d49133614dc2af86410c7a2cec129846d091a11342b5801f0a32030417286bf0241007e017825300060a242d481910a6e169c2af863d10ca15e40c281bb05063524004844d018615ac246846d133600343228641167614fc06e801f05ae0b2c81f82270a462a14123843901fa008c48481ed14b1008e30c876f0eda40a47c187e0803f123423689590242007c04e848d08da14240af8af3020a02da00fc46d024218643b79029001a25641cb80b90a6216d2006c4410f550026001825f000600bc144800d08ae1154011801f00121cdc1ef80e1042e1dcc06f86ac8013003400f8419004600bc22a8b6f065203044e280090d5a1204031823f2011007e0118003005e003422a845708a2094c1448147003e037c80b86570b023b02011c003005e003422a845708a20a242d485a70aa200b406f8022805b0a24094402384a61af432b819900231dcc430400d805e00640018289001a004401180df02de130c3a1865300d6007a011cf5320ba1d1c6644011801a000c144802f0d7a03841418253091a1134077865300220024011857d03b1008e2e8865308da038423d8019005a1d0c28c8023114a01f2016c8a9018a059a011c53b0b1e2d240c24011801a000c14486bd01c2123432982830022076428c90c50e962eec1014011801a000c01786bd08f6038407785b7089a11b4129801102f6160445481531bce174c10681e5001100460178253001a038429d801901de061428081ff044e091c06080831f9622a2006c02f00060a2414185a90b4e35244cd807300120034008817b0af608dc1a680c100460d542408beb2011008e6658abd036a3a02008c0030512350c322800d08b200bc00c85a913360f442d38d490a92094c0c280110e863f2c16e80950106091c06f881a802317e41a68595218a0a8421b400d80060a242d48009133600bc2d38d4900e6350c32286410c7a158c2a4853f05060374129816508da123422688650ad615e42bb818500f20b5c16580c1207e089c2918a85015600d412384c90872026402081d30022013c0118125001a05ac132899f1fee2812006cc9b1946003411183ff05de00b2020c0410362049433d8d07018e341203cc46d013e02ac03c80c900f606cc1a98ee680f302ac0e98c5b035e320463e831118fd00be001802f016a097c03c416d9ab20b5c6c940bb920610844824079800601e435e8289050603744fe81c8816b000c12f816d00061af4017807901760384141801b05e20c7400f80b5086e115c0db85dd159905b622a802e8177000c01786bd13f901e635e828913fa16a2017c0030d7a0a24141807901ba00bc23d81c9005e000c14486bd00f20384141816d0352023c05d866d01de11b424685b703b2002420c850103cb08ec55d40bb805e000c14486bd00f20384141816d0352023c05d848d03b243140f28203877e31a20f2c1a90a010766001825b0512165c454416d80061af403c808f005e0a0c06e82890d4203840e4816d04b619b4246865303b2140440e85810a3222a20ecc0030d7a0a0c144807901ba00bc35081c902da0384047866d08da002407785d10b6e08ec06284191575072643682bb13f6034c6b78627036a06c46c986891b0105b60178003051201e407086bd011e02ec246816d0ca6130c16b87730b6e42ec004417989761f0205dc4590c8a02ea0b6c0030d7a023c0178003051201e4070828304b602ec320864508b205b440e850082db123407085191152059e2c0850082b30ad412487448177000c14480ef079a037c21b80ba81df000c144848d08a62b32017c07900061af414482830b52169c6a1853f133635242a485b70c7a1904322825b0036)) (q (ReplayFast.packedGroup 6 0x2bf44bb4269927e1f5c4e14245898600b430b8047000e174c3a742399c0e280211ac23905c9088e1bd881882fb05f429341ed94ba25e41de8a3483cb121417841d9888e28e402f413d917638440d3813c83af20cc1e882f3081d01d612a82bf1176175c03a41c989ce144a09ec13d04ed06ae1468962832f051441c4185896e2d4a0a8c37906fa1472086c32701c3166435040d1818601b404081da805b00b460e80008177074432a402d852200b2035cec705960a92016c02d1f92094431880470c2e00041bd83270292157c32086450c2a219440c81c9186e074481e837f150900b602386171336001a009c4bd094d001e016806b000e094c3038001172a42f400f80130c1a24ac50d8a4b0cce02ea009ce2f0d221a5437f80d100260a640ec88f3017a2852068c9671202292405ec4731cbd01ae003802d0002181c1298b950c3606143b68f8300d60d1c15782ad1dda24f2035cdfd17c62f1452f402d800e1814129800102a2157c320855d0c0e002405b825b00360dc405e8cab06063bac51c88390765001e03980dd000e00b4068819701c242f400f8833072e043471781d90356075c15a82c31a2a01aa0ecc8d70cce255a0ebc1ab05321c34348860d15460f3c54141ab940e286c4798a150c1a11cc2514197800e00b40688dfd021a06140cb8637068e0abc1568249056a24f417b86f90581065e5f18a5f05321db430d41859bfa182c18886190ede1ddc3b886ff030a2f8c0cb86630b1a397c4d84197830a232449a895b14b60a7a0c2cbcb145d043632982ba81a303442cc800081a31a84190840e805b0374039802d01a2007c85e801301c327bc4b38901149626e451b80d30316018466a4013866a004c4c9898512ae25ec30682b51ac9004e009860d0d221b4407088511419038612482b50e36088c13440138026286c54b82c90bda0ad407a86de81a3001c01684171bfa0004068810d068e186c3b686d10e3a038415782ad16a104366fe8be313e628b4124861b0ede1db436d86d1052e099c0dd8197030a02dc4399065205503466fe80d1068e186c3b6871d056a03860708be5056211e446d40e18c6e03842c682b11fca26ba070c8c91fca2572068cdfd17c627cc15a8a2c805b001c000814904c1001e30a80070c5e0792003c0e1000e37f40a98001021a00b45f182a101a1043608682c304890386003861506f60004193855f0c7a19043048235011e20c40eb903f204a0a02003c0010ca6001c26184850096130c2d080e11e95001e3298001000e0c9c24280b706f64014767855f0eaa065c0d58091012a13a461c841905fa00041c980d1066a07b429785690e161d8476d4007800206ec0398327016e0dec2af80190b6e001c0eb83b5012202542748c390832076417ec01f068e0bf45fb41d980020e4c068833503da39fc3a9870b1f6626a40ec8a0687272f8c2338c9480ff01fc7d2438b952e2ab42418a8282a72dac0a9818b1929048607f8fd90419012e090804a85870b0c76e438781260ec21c0c0ff1fb20842097d06f025d0dfe0828c3300fe2f7a0f9c23f03e50d863cf8d9c86ab094461b43539f821e2217ec2fd12c50c7647d8a4308fe0c721a6c42108fe2b221a3c6c7055a2fea1a1cc1d0b4e1da219ec19d14790cd619a8985096625ea19ac4bb096a29d2195c98b11aa3d144c1431d9486258451888fb0c36053c3bb86ff18a50c565df8b5d07a10c4623888f8821b3b74086408b8116284a046cb2f011a3eca17ec61b1c3a3eca0d4c1a9171a1daa045c8f11416255423f814f01150bde23c8c1e8487090c16b82f1819e149a177c261031a006a16ec40d07150a8675882a0817702ec54b8a4b01ea264a161c47108f2238a160c58d11890aee2e98620846b2eec0d58235050104867dd81211f710a8671781ed0a5e0a844d489d9194e271a0f6c01f03d90a8611f85e30ebe1d84814870b1c123ecc4f7429f930e24f43db895e85031624172427f88f2248a13ecb7517b9091630c87750dd62b943e989631eba3ecc11f88d9126609f40a7824482a738bc0a98b6a84fb18643bb86ff0eea19a474485e1047e091421084fb099626fa122c9b11cf224f211bc99909722aa20bdc5c102f506962e8871f15c60ebc64481cd034a1d02118c5b91711089e4a284b913b1088e069891c843f20341f9420f932612e455142038c1a0cd20f6ca4f132e2a6c50e8a87093627820f2c40f101a20ca0efcc2f1bce149a0ecc957141a287c030839f1a7502ee5518e57152d009e01380ba80eb01d415341d3870211620e4c01b05ea22fa0dbc41918f506662f983ea82f717144e9416f8b8e17244e0416d9c620594082416b86461b0a0b3c8d7097224920b2c09103aa31d20a9ce17144d051e6288bb2825312ec0308bec824b14b46504121886a149a077c6bb1a3624b2063c5c50b822392062c5f90bee0c0a061cbc9041d030640b81bd10b502e62e185c1150502de0478b94816b12e453640ab8c1a373204fcb2905ee0a9a04ec4cf155101f64f182b1133101ee24a84c119e6006a03cc097019e0cec1c9406b8fe22762031c84d05bd017e78384a68083190c32090a1135a0dfc1fa4035992e387c0718da4805f0b0c542402d936607845fb4023a0260b9200fcc491b06259a009c993152e292c5688a1a8023096c1bd8608801b1c3c4a481048013) (ReplayFast.packedGroup 6 0xc8c46a8eed18f23d144b282b3034a260a066c5d1098a1d3c4b28e6511a901a6860806880df186c3b68f830ede00341dc860d0a7e27740bf800106923e740e381e90dd201bc6618f47136101be197861b0eea19a42f083fd0eda3e0c32581331d120874056876f20522cac3a8860d0392033425c806f077a200419f41e98c361dbc39f81c71b3a14b47ce800102fe14fc4ee876d1f061dd433490290c1a07a466184d3065e3a243748de90bc21354056880102d20f920f4c00d09d60d2429f89dd077207263a8861b0eea19a43b79029065e3a242f080cd015a0ff4376868a838f05fc7ce853f001a277430d860d0ede1db40e381c90eee1bfc14b41c984a2000430d81c90c6e28a473a89ce83932f8c25a8a29139d071e4db8bf7198626dc4e78299134d05fe30d817f1f3a1ba44a1417f82fe071c7128bc512a9071e5e2893282ff25947128934818b031425884b5127903164e484b9127500360038187018a18d429f800d03d23e5c2968e7114f5031629f81e90b822f8c003818718ba2972006c007001a061c2e381e90c3619843bb85290bde17c429686ff14ba071c1d281c9018a030c0b740c58c6209440c6871f011e18240c3861b0ede1cfc2a383050eda1c7470b8aa51426248c061817f01a60acc23583af054a0cb474a80c5039a097c5e68da68393291c1a688fe838f186c3ba86691c0e262a006c00710ae01cc0f481870b8e186c330876f0eee14b439f86ff14ba151c5f1830517ee252400683d104be11b414b81c91ec208fc0e383c91a2d07a600081e9000e182c0f6818d0b82121405b83150e3e209c43887e315a2211a0f6c007098600040c38dfd0c361dbc39f8547060a2ae42ff8f4a83d300042e38007030e182c330861b0a5a1dbc39f8547060a07a45f181ed031a121418a80b70e3e22343fa879d10a907b60008bf704a225243878bd5020907a65ea8b64801b094400641db84a21c3a0d8c4c320fd066e4be897282a712fc61a413589623132019c449006504862e58624800b18ec31f862f09be149c2178f69000a10b484a41138c0e1612088c5bf164903be2cc8b2c819316e485d40998b820e6a018c1351071008e11f81f8800f00b408987bd0c361dbc81487750522001c018809900723a245908641047606ec0114099852200b43de81110c361ddc37f876d0e3a1dd4334876f000e182c52e81ed17c6022c2078019013208ec2f3898b214e291a04cc0c90131022e061808b06561c948538a4720f228fa064c0d103b640dc3208280818711c413f409981861904011c20d00da30bc01140318226044430d8001000e094438f86e914ba03bc20b80311876023c5ae801b06720c0c1d98093020a0a9c159812110e500c600381130e3e185c0168111036203bc20b861b0dd20a440008031207a2b8a018c1e908aa11b425f84470ac6094404f871f069206ec11781cf039a006c174833908ee0c0c1c483ad0062026434084e68133186c3b7870302a61ddc3358779094e040404b8099065e133c509892301a6136426b80ed0192067c83190670572066c11e822483d312fc1e8831518ee0c640e78101039230f410640ef800e186c08886e914ba185c01682510f7a0a442d0861501de0cbc090ce750d3d03be30d86e904a21dbc39f8001005a03bc40c8455065e13245798dd70a7a0c040e78ddb02420e3a077c2510522027c7e4800107a20c5418281cf0d8a03bc4098121154a11fc41441b184a21c7c7e4863100020a4416c82cb1fb20a9c57181ff045e073c3bf8621158e2d74229810501262e141ca838d0ada16820bcc71f0376073c567801b072e0ce40624153913e2b4c43b4111822208ec01687bd1d110446329861b0ede40a40008291000e04442618aff090a077c106804b037608bc590881b02a605e453990a682f311e446a415388f223fa088c6530002001c261848503be0442068c0d120d5044e148861b0eee1bfc016811302a60aec53b4153822606c430d87750cd200b40bc844b0c361ddc37f81530eda3e0c3b790290c92192c159884f15c606ec3f041b18c361db47c1802d0b8606c41d289511dda261a0d8c02d063905e6703898682a72a843eb89288227001c01686530226280400084c3090a077c0888bc51461044e329861b0eda3e0c003802d0002170c261848503be04440eb8113074a2f144a841139cde28ea088c0011f921c7c05b8019039e0ebc165820c800f0a440a9824501ba01cc134860b0c361dbc00385c902222dfc17b8113119a252c0c584cf01a63e5c2f781e88227186c2e487750cd20a7a088c111121a27fc4ba818b01a600a43e0811319a9044639f817911a20bdc4a780d303161ffc66a8d6f1ad60f247418d68800f186c3bb86ff008e185c003841700e6094406e81110542185c161861b0eee1bfc0b7c4cf1825044630b82c30c361ddc335876d0e3a268c4e0816f11c624f40698fe5005212ec07689c917c620640888cd519d206c42bc8cd684d300b413442bb921e02f44bb42a191be02f449c429f847e179a0a9c245005a185c30d876f0e7e011c00382511bfa09a414f8e251782062c7cb85290bde185440c8153136a1f0458e8982853f186c3bb86ff0eda3e0c3b79029053e27544a080bd11cd0a7e1288b19052f275c47480bd128509a66fe861b0eee1bfc5b58be316822cdc23f82690562)))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c01d8e0b0402058c09b8d750276119475140cd80b603fc000805b0076382c8578c2f18be06b410080e7026e03340b140e780b6317c07383711dc2433c64141ad80b600ec705820116ce30bc1f383e90dea024c09b8ac501cd016e100805b1d323ee462f803b1c163a94000837d02972ce4073405b8402016c1a48359023f012462f405b9a1e0f2418284190076382c054814b023e0b4402d411f8076382c0a18c5f00560f24050804f05a23a5c0d681dd13da1a1483d86b90e2213ac07b811f027604dc8708ea31aea039c7b1846503f63a6c6418371000106b6100819f848e08b4753405b9d2e016402d805d0552378c74583ed052a211a0a5c0a918be343c74680670de602a40a58d0e80cf0f2433f869700ce07740f1414b9d1a317c1e480250076382c816803d1d362ce4073837103f9050e1fe8ea704de3a8a01dc201007604d67dc8c5e815308047dc403b829600ec0748fe31d4206f475182330152037406d882b0546024c6f18721081a0d1474c8e9d06d6124c1a88e9e815308cc01d814b01d23a840de8ea31fc63a6c1888265035a115474c81b90042050c74b8de300a2049c051802b150a09840c380a9219e443c5b88d0f03ba3d8c0858b4a81530bac0108051024e028c0158e8d043a02a483386ef20c600f4189819f0b8e118406e813504c60a4c1f741ad8076052c0d642658076052c4158fe2846700ec0a58fe3049e0372100c5251d4d07fe2b98ea683c7078c7208e8b04663a9a0fec33f1d4d07465d2806703ba078c72082331d1506f68748fe2835b036c7f14037847e062c01b418f851241dc00040fb828a1e3a065c0cb073501de06a802c808b17f402281930dc9011631f86310b9e06b4022818f0aaa080407d83f50cba01da022c631035a18bc30085fd0bea17fc2e783d9064a1f6c1d181bd042a011467a8076837b18c462883b703fa06bc27141ad8bfa18bc2e7819304262cec10283db1562011206ccddf0d1502c62ce800080e30c94000406b80e2293c03581bd016219042e78aab155e168406c908903a2027c49740d980d602c42e785a1155617540388a4f037a2b8c16081ad03fe03620e8c5d505664224165889d01b33b140d782a0816302c45558071149e06f450e81d115c606b42d082c10baa3cf40c38ec518d2099406c8dce83a306f484480b103a201c4527806b0b4224bc04f82cb04be085407f8500813f09445a6809f1dc20b4401a41d1932e2aac32985a1154e07440c382c1059e0b543e6892e858301c45278ae3155e06ec1b041d18ca62a9c0388a4f1f920b6c497814f0baa38f2058c001183a01aa038c06b068606f45558aaf0b7628742d085d5056a192c79e889d0f2a422433490911d8901ae0358aa703a22a1c21089e1132e018425c892f047e053c16080b1221e01c407b8ae0858308fc2e282b116a507460358997154e12e44f081d1155e175419485cd098e27842e2806b132e2a9c25c82b1047e178c160875f0bd62adc81485af0c8e0e5c72641d195560784557406b93c206f450e806b149e092415a892f0e461b4c36d8e5b155d01ae0de8615000222f4128806b04c21c3c4a48105088e02dc75b872e80d727840de8a1d125e034c3fb82510002194c45e85d5047e365416582d7221e01ac57181d103c906f6148828307e62abc0d38a4f080627840de85d51da5100e0c983ff8baa0fde2d08f3687e7069c1f8cc5105060a440ba843b206e018a0d3c2bf11760a0c14881a70876018a122c47304890f96179800087bf16e47f043dd9e6a1a1c6d343d98abe18f430443d584be31ba171c44505c50f3e1bd8c288783123c26f413d857e0a0c09e43b38b8a3e1a1d3c19300590e6e2e48f86873333741328d0e87270ad4480437f8c823d221bcc48b000104b67d8812c869b015c02e83f084d309a432443478d060002065c0cb0fa902c659f80b115cd0cfe2b98b76865b0fe41dd871086570e3428e84131f51074e1c481d2850317e4140431d8baa137c8278f3486233a6c2018ea2818303044614309a12e200a17ec1930f0909ee127861104f61e12178c2f1011e2ae2179c4891fe90bc62e78537031e157a171c4cb0611079626181e485bb0c9c55c42c18b8a2e647c342b9899e3572150c5d51df10a7e13b8b3905c50a6615f813d827a184c3ee427b91ee1d8c5c5827b0122036a14bc9d911d6053c4a240319dd600c2140c60711ed065e415819700bd09fe30685c104a909a683a88ec84ab133c36e405f897e017a122c445092d08962638e48816b25f405a405f888e017a0cdc2551ce904d63068868816b066c09a80b483f32f1c5c341f18c5e146a0f6c2dd038107262f78874836f192c3d281b70f21071e2d485a106760e32045c3a907d901be21784c506462ff42428ab90a4e07c485783ec801b003430d877500de174401c808a819b194c7c88ab8811701bc30d87770dfe003400080cd034a022c128832300d22e1c0f68e75039101a638f80010ba2071c03441ed9cea2a3a0e4c0bd1235071e38f8251000210a4218826d19122aca045c00d00de03340d281c70c361ddc37f876d0e3a1dbc0e48b87011631aa0e4c61b0eee1bfc3b681e90392291a0f4c2af0531072605e88fe838f069430d8a130eee1bfc05e88f0834b00040bfc6531f22311a066c00100de186c3b6871d1f0600344aa80cd1316) (ReplayFast.packedGroup 6 0x2a672780a882cf0c9c178415b8b7615020abc5b9112d052e2dc83c6828b0b6412140d7897e0762059c653016502ee06b82e6810f021c05d41438c0e05b2077cfd301dd0506210818481b302b41fe80d88277408c50a4139856a06da09bcadb090504d630d876f0e4a0a3c5f141318fb22c8c1dd87b2824b0c8c2178ab9090a01bc1bf8447208e42bc6a840d1824a29240688a43001a0a4430d81870ede1cfc6ce8a46824f0a44141808f02e60a02068c125149203447394125831e291414483e513d6047e0d4804881a300042e783a7032629242ce8b6f1b5e0342085c5070306084a07cc6d10e79038648080d313dd029e05389a880bb3e847a2405b80b612242428925099e016c244805d090a235c070893111d624ac306892515ee03ea070c05b09121214492846d01f224540708c1281f3016c244848511ae059c02e892b01f2042c480832300d1042e49290a701f71e4471140f980b6122402e892b0b82183446b8485124a247422284cb0d9624041288c3703760494498405d890a122402d892500ba2474193816711ae118c26f88eb0b8a0ac411f80f90f2237ba07cc4cb0e4a1a4c86a8b931c8a443c07b8af902162d3a02ec05b09121214492805d01c303ec398405d80b612242428167124a11b407087d10322006c2678c1309f2017448a40e1864e016c244848501c201ac492829111e624c4297899b194e245202dc485023e248c23686190eda3e0c3b790290f7e1eec1a48e6f00b619247f5864b122e0ff4264821d015a2bcc6ef83970e2a3edc21383b901f1047e2368b0c81f73e0c71140f98c161214486891f064e00b40c3846311c6008c46840e7857218cc7f040cd933226141cf897a801736248568061001502c629a855e815309b415240a78316286a052c001098612148028acc814711cc2678fc2813702dc00c818d182d019e69b90471af2089202ec419063d016e2dc835e80930674001403d94e215a201dc1a90005009e058882080433be466781b51d0d00763f984de8007000c00e805b00923a6c0108d75004e0f4459c851f028a3ffa013c0491d36101c0138fcb00923a6c02d801d00060bec1e6402780923a6c1b68ea48043016c74c801d1d420804010834906b6047a010c05d1bc6009c01e8e0b00b63a6400e8ea1000613ac01d8201004219dc35881571a1e015c823806d0066010e12582ee804f016c74c800304022d9c04d8ea30a1e143474f80271f76317c02180671a1d026e00e80a680cf411c7c7806c80bb016c00e805d07a230ca02ec05d1d4604c400e8ea100923a6c02d8e99000613ac01d82011c16147c3b28c5f014a008202ec05b003a000c25083cc804300846a6405b80b63a6c024c01d00923a8202dcea706823a92021c03b003a3a841ae8cb30cf21ae433b86b10ce641ec04d800309d6109c1fe83f91d463a9c74e843900ba07446f18e8d02ae050c705401d8002016c1008fb918be02a4687801d0136028c01d834906d60d940218e9f1d324234033819f1d19016e0548d0f014608047dc8c5f007607740668e9f00b60d241b28ba507923a6202dc05b1d3a1994051405b819a3a7c1008fb918be0fe402d40cd8402000c0518b67080e0dac67e8330815308040018b67208e01b42e880a906623a7a054c003040201b426290470146106424284552091028e1008fb918be3a6c0518e9f07f6016e02d80a88147028c054c4551d31028e00185191c161414751812704023ee462f80a31d3613ac01d834f00422e82052c0a50ced016e00184eb0076016a053c45d1d410296358815a80b7029c33c86b9004e1c4201ec0a918bd009e10083b90199000e00080271d42000c74f8ea5014a3a641e8805b00760dd462f80a70cf21ae401e832d1d3a07fc20640a59d4a009c750836700b73a6c024c45b08be3a8c8748d74807b13dc2788e0b1d4604ec20984e0804f000c74f820108aa3a640248027077204d402d803b0042029c339869d007a029474d404980063a7c02483b901cd01260018e9f08aa3a6402d803b0402012462f8021014e19cc34e803d061e3a6c17686651d39016e100834b06b23a6c3c18c5e804f115474c80031d3e00ec0138349014a3a6c17580e70152317c010805b014d039e22a8e99040203361e4806d1a1d02961b88ea4804f000c0138e9e80b72f4c33940278076009a001c0cd00060f4402d400380061134229805b014a2bca001c0030402039a02dc03b09be016a073c40508790336001820108023a6c22a8ea108b63a8c204843c814b05043c740038006029474d80331b0e3a92057d04f001a213a052c0031d42029422d80fb1d4502960018ea108be35d2001c3b900762d9c4d6845518be3a640108003015e3a6c0dc803d0d6a19e465980431a1e02941f18e8c815f0dac2038cb880073a644d68c5f0402382c05180af019a000c0dc40cd814602bc010803b008619cc34e803d061e3a6c1748742815f008401d834906d6010c74d86730d3a00f202dd02b1d4500ee01d8e0b015e317c0a5803b1c16016c74f85190402033421f840b1d4d033602d8e9f07063a92057c03b1f76382a02dc0af00b600ec7058201019a058c262806c819b02bc02d803b1c162d9c09c878701f102be02d803b1c1642bc5b382010076382c02d80cd02be02bc329820b0dea082456c40af815e153485040cd819a)) (q (ReplayFast.packedGroup 6 0x236024808d1166066c052408d833623043fc804916561d643708171102a0234598885882e32cac3ac86cd0b7605c20cdc6450c7a16dc46087f9009201540278053033622cc600881505622bb411f81f4833700042db88c10ff2012402a804f16561d643ab86f10d9a1bec3ca8171102a174443d84bb15f6106461c84c90c9105c6027805305622b5a046c7f90092194c028804f00a60a2c157829b053a0acc1248841163e0a0c3c2810705c2433c0fd8cf0809304643e7808d00920464448805100aa2c043928733017a1fe2024c8a70512063c1f281a900920452046c11901190126024882e823302642448000811b1fe445384b9023220540b888c1011a22cc02a805315ba177c157830500d22162046c00100aa0c6c3418283022a210404688c082e30154027805310f61c5c38686cf15da230208cc2b10972014402787cf029e0464354873b017905761e985a082a3137c4da8f32826b003409a85c903ba14fc1488283049e061c0aa8e17054639c44c441358316003415885c903ba14fc5f181350972093c14181551f2e003470b852d05462a9209ac2910019045e08b86a317e1047e16285b281bf30742d040c98f72003a061c65303c900866348bbb004102ee13a877b0a410266144809901760adc7fa811e81333ed40c380bb0ca2026431680010b3a18a42fc8ff50186283c71187950cd21b5c11c40c39f6a061c05d8651013218b4000859d1fea18a415b8bef0bf2032432480c3079903263ca86690766026c4d240c38992133c2688a0f141212f40a840bb9f6a061c328862d000216743148ff5056e2fbc05d85f9079a130c0618b9501361ce4182815102ea37f403984c90192285c4c7892713b61ebc53f40c98a221cf47c181a90c9a0acc1708ae30476258c3578fc50192280c25d89528193392c1cc83cb1465030e7fa80dc8177194431485f900021b5c15b8ff50176280c53c80dd0186244205dcfb5030e194431680010b3a0adc7fa80bb14222a7c306898901ba2d34490802301a605744ea8eeb031a368c18a89b48177194431680010b3a0adc7fa84cf0176285c2e084211fc102ee328862d000216747da82b71fea06a406e84cf08420f7c05d40c381a611cc6d040bb884212dc05d862104e60c5205dc4cf09be1fb4159892d08e61fc2002c63b000a1482037c0df0c2e04d4061806f08960e9c17b82c30b7e1452037c0bb00de00b431a825f0ca620b205dc0c301be30c2037c0c301be30c409a80c30192000405d865302be01bc0bf800708da194c31a818d02d21af4416406f80de26cc082815b83b6001a064c6530191030e061846d000204d40ff8327079a112401684790f96035209ac0df18d6056c05d81e3001a037c31a8479088a431c30d8873026a066c47f415b83ce07740cf84c30a5a0034131846d0c16186c197876f0eda0e8439f902902b604cc0b88de883cf037c0f080bb08f2407c470419f81760cbc23c902a8177000423681e707a2111c5df84bf06320c9c00d81fd0896067c003818d04be3fbc32980bb02c2374432a41fd88da0f44182875103ce11b41e88001064e07f40ffc479125107f630d876f0e7e0f445df831900360c9c1828007031a277483941e788da107400041e388f2246a06fc1e703c6037c257846d08f211d430d876f0eda1cfc7c181fd11aa1d446ce8305030e0f3400385ff03fe36ac09241ff9cde25aa0fec479096a246c25a861b0ede40a423a84790c6e2cac3da80d883cf079c0f1846d08f211d40ff84b50c6e08040fe88850413221c06c4201896a12ec48541ff919e12cc46688d303fb00cc2de807683cf078c23c891b096a23520f1c00108da11e41e8841d060a0c9c48987511519037e0f1846d0c2e037c1e88305083a0c9c52e875116d5078e19784ed0c6e2e1c37b84b508ea220443f80d883af075c0628ff7170d075e26786f703ae0ac457285bf1011075e26889c883a3064c1304123988a048c6ad41bd934a00344d440e781ce170c210859e81cf039c0de81d103ae03ea073c18f01cd0766306879c837b0abc25c84cf03c6074473881bd1c461e5c37f80bd125506f60f381bc81cf039c738806b037a07640f3cfad0001078e30685c10db9076607381d103b21ccc05e89270c1a17043ce891883b3039c0e882af09721c940da8f4d1525075e1578e7109721c940da8f4d152d039e0738e230f2212e4157827f0e4a3d340e880010ac606f4738828b099e13ac2ea81d70b72079c12a8be109be12543c08bcf0666308c38486f3061a0c8c5e141d7952a3eb455641d1800204840de80011ce2388c3cb86ff017a1e443928f4d123a016c60a41bd837a0002051c14f014506f671187930f2e1dc437f8bd7017a245425c82af04fe388c3cb86ff02420aea073c46f01cd06e6239883c8223044402d8000836f183c7fd41b58c1a1c4a088c111036e19440da41b78fce04420dac00105123ed40c7859d030e23f404c88fa82d3130c5ae88be822306dc47d81b50eda3e0c3ba86690ede40a439f89010f5223fc29686491b3a2c845bd851709ae13640888169212506de48081b7036a1dd433483b2836f0e9c46d41b58c3624020d6cd9d030e0a420cfc4470dae075a0c2c18d042903662dc861b1eba2f8c3ba87e907420cbc10e84bb0cd203642f040e7884a133c0734183850a09ea077ccc101dd) (ReplayFast.packedGroup 6 0x61c39f8d9d130502861f28011031e25340ce8980804f02840a183a7032605341578027130905360138a40828704c449d82af135d04c615682b112b9028605089830262028415889ce8263028412883a703a20a2454e40a182620d1c098813704a218d4050806b034e015450640a184a20282098c13704a218d40a18131029a3d4449d414d856227441f28011033a26820a1c1430562063c4e84143831e261209bc251005a0e9c0c8816c826327341588980825f186c3b7873f030e3674097813d147504be12783a7032226bc3188143167a069a08ac9cf051a2732089c29103262ed4148818d00360a0c2db811303e20a641f88283049e05341c0800e82270a440c983e505060ffa088c0090001043605e802281df0ad439140e998ae38140718d6c81cb14b409840d98ea61e4c5898b20819b08b411a40cb92a206f45b4866281830bd410f40b186460fb2056c5531e5d028614481d0812f04bc4054053815a0ff4029403d8a56170401e8e89035e385a046c321016101162628045180100960008283004902267fb8b64810b173476440498092036203ac0491bbd0196024865880a7012434740258f0a1664032805300ea102c299802480eb14cc2cc806520aa1ee4193838e80cb16640298587067601941b9807480cb01942cc836900a6161c19d80759dc208a42ed40658b3218ac03280531982375c79180751e52161c19c833b0c263c441dd887d0436427c13c40758b0e1664660853306d60dbc1b1862b21323c445a28d2d07863b8443e910f077d019602980650a66166482a81a3064e0c22032c59900a614cc2c3800300de3cbc1b283730ab2325c2db86190eea19a40d985e280a7166479b4051899e12c41228f5b101d00963099055111e162a008c289031e00ea005c48f00160094264904f0136130c242816904be004416d82d702fe2c9c0af816103be083421681cb012d009607a82af096a123c011802509be03f42428fb921d2351c08b4025804a03d46fa8b33166a002414182db059a27dc6fb82b51436281c2e3879c804b03d40118df5055e12d46ea814f0506004450a8445056a1b7a008c6530361002e02c808501122efc38f885b0ff6224c15780f5096a13a42688bf10e5a1b848588843050637d2004cc1d00122efc38f85bd102e1fec449887d01821f1a004c327183a00241bd85f90bfe181c2238449089e113406a8b11021a2cec2af8eb10baa0cd43208c170022012c1958419004a3f84264800b0a4208fc16b8d20804b42b47f040119d62413c26f8f731d0a34fc5f082c303de1b72004c32715720024827800909920c9c55c84bf094a065c02883ab075a0be4008825f004a401c2cc86410d3100962ea83dc80230c9c55c8009097e13242528051013a30741d58eb1072e11ec08681d300d6175429785af0ea61c2c2b480110f363262004c009004a014606a824b00220982012c327157200240cb84bf06f6008c60e853f00a211ec08681d30baa014c008802480a70c9c55c819700463bac0088f9280a30c9c55c8197097e008c60e853f04be00940288303066e0072028c327157204ac77583ad10a60144273402585d20f4423684bf15720d2441c84a517523c3c1d582f91d6201cc78d8d2b004a0c4c379867f0e32014c7938d1507f602841e4806509ca109a029c899070a0b4c41b4009864e2ae471f837b183a137c02980d5133611ec0868009076a3ac42ea8e831ece2f847b780cd0dba0ac468a4053864e2ae426f8e3f183a006403a805313363ac42ea831d17c2096c0b6801f0db901d6193833901de0c0a029c3271572097c18e4011850600042238bbf0c5e052430a801080a32bc40118fb9032e410c7c9404f81220b1c5c58276804700dc48a80511256183402788eb0316008a027c0010fa2013c4798291031a02dc02788f30522061c028892b006e2d6c2488930809f013c1c98051125600dc48a85c7000204443e187a50f222d6c029852d1261014e39f860d1d7a110c3734051809e044402888eb00ea014c03540758002043400087d10322166402d808f161d0146000804f00a2044201bc001009e044401b892b198201ac03a88eb03260a443a688f280eb000401b892b198201ac027811100a70ecc3af90291c1224c201bc04f022200dc027811111ae06940738924806f23ac01b8930809f014c49589310a5a032c4758075122a0884484805b009e0f4418283190d7639b41d7407580a624ac49880cb11d618c42e880390f2a085c71189248047008c46b405380a60a0c17e807480a70004479893100a6094402a806b0d06166447583b30eba3e0c32582b315c60a9c2eb8b290292208a02acfb30e921bac81487951631014e2dc893080a30c6c341806b0e9a0a0c479404f9262245448e8207026d013609180e501d2306a024c0490c3601343b78051009200344568049074e013a028d02915dd013e3b7902900aa014c5768049001a1dbc36488ad10221714024802d030e013a026c76f0d9201341488187033d01363b7873f011a17048148b2b102205c4026805100aa0a0c1278291031a061c4458543022a14a430986090336044c6f8419b85fe006a046c76f0d9201240cd83a70522061c0cf808d1021067e2e2804e83370234456404f809e014c0f9408d809201540298ad50c350126024808d06f202620b8d0b50d81))) (q (q (ReplayFast.packedGroup 6 0x5c660805f0c1a00f400e8fef04ba061c4ee846d054a0acc021804900c62274554401d802e330401e89dd083a121402d846d001e037400e802b00be1834021804900c62854069818b047e3582031c063046e062c2678b5680c738ac07d4049852e089c6ec89d88087017c31b80430562028c4ec404380fa3f344a2402b802e330401e841d090a016c236800f0692003430c876d1f0600a47118b40805318643bb866b13ba2f8c57483170052034c076802b008601244c3404389de2c1a00ec323007a391400e823b002e330420e8485021e016c00780dd177e443c27380f71f923f6414382cb086214941ab85d70086017c0318077942a2764069818b1ae1018e0318957128a2664069818b1b8a2d5a031c14f099e2094074405f9546264c10780a280872774744403d864601a4317800f083a12144fb8017021e330402d846d177e00c4020803d001a18643b690c90036092c0c682ef05b208146288c2d00be053c0218951116e258202fca0f130e07a4068404389de13cc757403d883a121401884c7001e174402d803d002e33040218057838a0342021c2310086285455181391551010e0a7906d12ad0106081805e806300c406b403d8c5e10742e889f7002e00f416c804102d60614108836b0706051a020c62f13ee00f416c8017021e2efc007801b031a081407f822f185900f600b810f177e010a00ec4290115005e00b841d070600741d58bbf0b4200d603b8008803b131c2d285a0802f10742428323098e005c07f801d00ae0e3a00ec41d090a111c263842907ae00745794017883a12142238323177e18bc00784c70c2a005c2e880690c8e301c085807a802f0c8c5df83cf001e107424286150baa016c06e872f002e3eec8648fd90082017c1728acb1a1a06f40698dce802f0c8c263841d090a015c00780dd071e10c421480170062058a00bc4850c5e111c30a90b700b62efc01a83d5221e017c1438102801f003c00b842908620c8c1488283007a16f41e78383162100f60ca8155002a047c77e910f00c5003e00b842f08620c8c26385d120be30747dc82f305220a0c0898187031a009c007808f117e01ec1e9838309be0c7408a8f331c2e213a00bc0170ba205ac07f8323098e020c0cc803d071e122406f4083802e17440b580ff098e0c8c82f81c1010602147e9838c810b093c2268b550506003a041c0170ba2131c191905f0c5e111c860839080af111c2068af30826007200bc291002e3eb42238bbf0c5e093c12f8b550baa0fdc18f80d4802f005c2638057010a1694041906880af005c04480cd0646015c7e99069071e024c2d080db011b093c148828302aa384a02bc0170646131c1f580b10c7a02340728057024d039602b8390811b0c8c0588017011203342d0838f037e020e0419046802f005c857803300b611b404480cd024a03942e6808d04be044426f909d03ae036c41b40e590ae0a4200bc449002e02240668323098e05ac04283ed0c7a3f4c0ae838e81130224072832301fe0fb483484c70892074c1418f3681cb020c7dc40cd86461ce422480cd01fe3ee46bc83ec819b122419183950b36060a044c323098e022439c84890c2217fc3038fb107d619040db85d4818b093c14182a28113022419184c7018a05ac04283ed0c7a168420882ff20d103162929046811302242928fb881130c8c2638395071e11347e9841501e60fac05883e10c82015c85780cd0bb2105c12b8804807b0c8c263836b189500e6429813f094d009e14181a7057e184c3f240118232009c01e8a970b82009c01c8e3f152200f454b860d130a00443498733021900e60138001011200e419a80a182fe0492044c027007a170454b4039804e02242ba8011004e00f454b860d0d1a00e453a80e5153900e62e8803915390226013803d152e00440da8cde807b009c000800902420002013c03d0022009c75a8be2804f022401e80a1018a00046608026818b022401e827d024a0002050c089007a000406281250269022601e80a101123252050c0a100222f8a050c03d002218cc81085c5137d00f6098801117c604dc050812f0ba200f45d88a98825f00f44358980814300445f181370c361dbc39f80a1025b001c0c38d9d16c90286050801117c612bc0978001085e17441a68613049e12140b484170dae0c8c0d085ff025a070209bc0a1049e000409783a70c2e0044444813117c612bc4b6842f064612140b48459038204dc20b81a10bf217fc09641378b4207b2098c11301430e9c050800d14762f14504412f874e0284097800d141228ec54582b518f104be1d380a10c16186c3b7812f147625fc13e8113077904be00885c117c60a44037818703f104562d08150818b03140928c94814304c40088001069204dc442897f04122a52013ceb51e260452008c12f004e004405082b11396046454b86310c361db47c18143000e174410b8e231515050e05082b1004e04bc4e5818d02322a5c30d876d1f060044000871f0c9202dc427412f82860464008813d04a218d454e8c37037608bc5908361025e32920a6cd9d0e0a03620a1c011026304f4006412f856640a4542875f020a178c82190c918d90266244809880230284157812f14820f94008818f067a27a2097c0a1055e009c51d8131001a0a440978a3e8143009c4bf80a1130a003430d82910ede) (ReplayFast.packedGroup 6 0x61c01680130062007446180010052003c0138023155208dc04e8a89143e108407d81c9037100b600180250b9e2c7c554802d15121084018809d1fc100b6012802d003900c6001801d004a41c4118802d80e201a200ec00314a2266400e865315fe0002012c0030002002400189e30026009466c806a804b01240168003004a294450f82490046266400089e3055a194c07786d30db642c407a8aff002100b600189e3002618347ed8aa90002009452882ad047e05040078a88804b000c4cc89e3005a004c0c5860d0002009455488c30052003c1aa885d151100b60018110804b000c275807d133208dc00180010012008c0098fdb029e11cc3068dd8803b039c5544007888e0042001c0030062009401881a7000e00c400e8003005a0a0c0cb804f0081001e00e8007006a00040078032806b069c018c003074e000c000800f005a00c400e8617006a00fc01e8033816a27140198be2807b18bc419819104ba006c30a880c806b00c40018617006a2efc30a8251044500d6001802d032200d2018c003000200b400e86830b3201bc0188053200e19042cc8683064e0f445df805b04be1e6404f803c8063000400190070c821a0c00e805d029200c4655405d80de0004341859900a7075c26f81491e6500f62cc8c0d15c6035456f83391b1d00ce0d58bf6803b000c0168001014a1214037825f015900362428314800f0e9c001c001003a0034007800710ae000c01981528007000c0078dfd12da2f8a019c06f001a003c0038033099220d47f7861915c61db4159866e80670034007800700662bcc0828949020d00ce02c800d001e001c42b8dfd003a000c1da83b10126040c0148b6b17c50076006800313661c7c000800f000e056c4a4810500522d047f78ae3056631e2006c00d003a000400188af001e001c0c680b6803b000c30d87770dfe2a84000800f00de05bc540400d801a186c3b68f830eea19a432485b90bc2132420c803d00010036738861b0eda3e0c3ba86690ede40a400188950b72261c3248f5d0bc2192c2648241047a0ff403a82b30e2a00340008abf0692109c57181bb15da3e641cb8af30021003630d876d1f0619247ae823d0006225432581330eea19a42f080530212090403a871507fa098c15e83a5003a109a001c0330b8e003430d876f0e7e00dc00381871b3a017422384490c0e000c09e805f0fea0e9442a405f85060bba02ec00d0066171c30d876f0e7e00dc00381871b3a150c294888b004e01444ca83a51499014612782830c26031406486088067003430d876f0e7e00dc00381871b3a009c0198979214e28d2019c00d006e001c001818d0c361dbc39f81871b3a1514096887903e1000e006861b0ede1cfc0d68033001a186c3b7873f04c614fc30b82910506061c0aa8fef16da000c04b8ed10b420126309808d10960b1c06d4043894a0042019c135001a186c3b68f830a7e00041488033032a0acc16382c5002a033c3e2803d8ca62ff2019c65305220a0c170815504ee443c66d402b90720042009c0130056292c164803314360a0c0118993002212d415780f5020e37d408b80fd21d23ee46a280e3184100ce0158a4b04920ad400980110e8a008a009c013143624ac0158a4b13260abc333401380560a0c1488033007a194c115829f14de0a04009872b07ed00ce1488283049e22d4151817303e100ae019802b007b017c495402b8c6200ac0e182c915b60e2a01cc14f08e6014201bc00f000100ce1288001006630dc0dd800f13be08fc2e2899305622a0c039806102522b9c57582cb221e0414542403393be17144c982b1004600ac551820f029e003c0398a8300c2108458d811d1f9e02fc3548af50c7100ae45a8029888e194c25e8001172a12146e8802909ba057c059402980320204043401d8692000200bd0290e7e14b40a586ba801f026400780a10052003400e801700220c8c263802b089609f405786190ede1db43928f830066174401b873508320fac1cb8f7a806f03447258a0e8067112c30c876d0e3a1dc43b7827d0c1600444d980cb0d26031c7a2817a8057028400b84df0052003c19185bd1982173458883431336185423681910036023c112830106ee09740eb83890cb61822014c0a1003a005c008800f0646131c71f80230012413c0148473005616dc2e8801f0dba183402f402b888a00ac1cb83eb083213e40dc87331436255c85389ee805701740f5814f12ad00a606881591429007600b8323003a121409280330ba200aa00ec017001e00742e68029001a01bc4278b06805300742e885cd0b6e005c71f904f0046017c30680430db9007600e803704a2131c0148017209e38fc26f8631001e0c8c61b822f005600640198035039a017c01c816b0182425c61f8614807300cc236800f006e131c3bf801700220c8c6898fc9059e2a140788105208600e41f583831eed00e61288631072e203424c86150e4e1ca438386f102f23f9450f403584a205b2015c4c720be006c61d80668053002400ec00f001a005c0378619003a213c582401d898e0c8c82f8631001e330430a8343006a09444068224802f005c660841d090a016c236800f098e0374223803d003a20cc0188041075200e4014805f0c1a007c4ee804900be410c887806305be097c03b4029869200344d98028803b00ac20e805b090a)) (q (ReplayFast.packedGroup 6 0x2403780dd00d6007400a800709a20f0401280550151005631886151722005405682190302059200ac6150c62182400e8009001e01bc0358003002a0acc57181810a7a075402d8042802b192c3c8873f00aa2f040194013800a000400480210002001400f8009001e01bc001860d0046004c00a802e802300040028bef00d6008c004800f0c0e09441298b95002600440ca807304b600ec680819d01050066011800f0012000c30680710026003406e8019003600dc01580f1020601fc01682af077a1a4439986d9216200c201bc02300260034264847d005a0abc1de86910e661fac018c0bd007900b6011807b0072015c06884211aa5006e06e802309a20f0404b808700f6015c6ab401981ba008c0078eeb1f9e28e405f802b010e134403d80391b86034200ac00d0d2a1bfc05e4013805a0112008c001001e0064011801b00c211cc0274005800a00040048003001e008c00980dd002a01cc00884d1078202940128019031635b406980a8803301041618018804b008c6738d0b01a6020a008c001002a004c007807300120374001801d00e200140118011004a00c4019807700ca034c6698eeb19cd00c600682510c1a0ac4346869504e21a9c08d818b01e2389c0fb4025801a00240128002802300040028013001203740078073002211b4001800d003a006c012c1e10081006e000800f001a00240018023003201843e0804f0e6602f200cc0230002003c02980d3007e01dc01840118012000c0038075001a0074296800f00e218340118459060a0c6400880f10032006c02980d3004a0b0c03b80651aaa371a012c18b0562080a00dc041004a01140c580d308e635ac12f8da08033003401180190036009402280d308e6339200dc2b1176d006601180330586034c67240158002003c0048071000a000c30680150045004e000800f001201c400280030c1a008c0098015801a005406880450f1a00f200ac0370059004e004801d00061c7c1288013002e061c0a640138046005426882510e3e023c0048003003a14b4007807116ba006c04a841706720c0c0dd83970b621d5c37e839d0025005600a8253031a01f400c800900060074296800f0052025c0438088805301d40038028800b000400784c3090a020400e8063016e00640028007014e022a002c4c3000212143298005003a018c02580b7001e002403880bb0046011c05090430099018e0408653000200240018035078a018c0338156808f057c0b080010012000c29684850986003c00a818d00da026c0a2820d0376072c2d880cf00f202cc3a981c70e0a2df2002c001098600240078047016e00647a58485001e01a400280991f7622c2040c4c30002003c3a7809d0e3e02dc128818d00fb073c04a801680cf14b4306873f1d7a110c35d4065899e00fa02dc0911fd900be035803f01a200f403e82b50492099c07c8bc0805b0094836802c8053029c0084017802e023401740178102005a008c0931e72004200bc00100120944130801d00460a44000800300ce14b400780af0162016c01e8085009e00a406c8edb002e1c1436a85e30836108c3c88b831b3a06bc11e8649060e0c2c0c4826b09b2093403240b184a2000405b80c3039e204a057c01d0a5a02bc0dd8b210de21e5471140af89d600040078251000e007413082a505660b2c106806d0256010c1cb8c850b5d00a63af875d20523e0c01440ad84a20252052c2510e1e02940b282188153014c01240a79abe0e1c08140a584b205dc0ba8c750431028e58c801c814314840be878a8117001c0158093079a022c75c409598ea08641554081839a025412880810151027e01085cf013e310c0b38000813f064c010c5a10baa3cdc261865300020a0c12f84850096008204ec0010012174a029c03300c2014a021c0750085013602681231b96038c6654099891e0ed204bc48f020d00462538010812712ac008408d82020042045c4db002101d625f801080d318bc008405f849e017a01bc4b90145001631f8004801304840044029962637a2006c037012612ec0348075177e023431b800d0046014c33380290115024e01b8075011a01a431b8023001a0094333809300590036223862f0002095c0064093806e01d45df802900d1023601b8069011a01d422382dd000102360358003006e01d403486330002111c55c83051a3609a439e84c90d9e2bcc1cb8b2f0039022e01c84bb005901a601b8068811303441718038810f002c022906d0049004e241804e8007000c00940858006133202bc00300ad002e001800a8013000c00440238006008a041c003014d01f6001813a80f7000c070406b800601aa03bc003052d01d6001833480e3000c05c401f8006007a037c003217901a60018e2e80cf000c11840638006210a02ec0030ff5016e00188a280a7000c503404f800629f2022c003131901060018944807f000c4ec403d8006285201cc003146d00d6001885a8067000c4d4402d8006259a012c00312ad00760018025006a2aa40198999000200b4528801d0022230c0b381d9002500d60018999005a039c5284033800600cc02282308067000c838402d8006007400088c3005a009461d80b6805b000c011899900062aa400e803900210076001802d0522287c00e80231332230c0148aa901a6053c2398031817a1a6c075402d8006) (q (ReplayFast.packedGroup 2 0x14e40284007800a009c000800f00be00a402c803500160172002c0010012000c007800517de001c04f801900e2168400880170baa13441e08f76802309440358187002a3e0c36780a2800f00040028615001200440038857002618c4387894918b20d4a00ac73d1115001e00880050002004c040800f00e6) (ReplayFast.packedGroup 1 0x119000200240018005000e0124035852b004e007c007806f001a0a440c380aa800f001414180010012001c22483ff0522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30578 : (runProg 6 (evenMask 217) (s30578,get4 s30578 0) p30578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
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
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z485 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z486 74) 90) 106)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30578 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4197,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5458,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z7401 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z5739 u117 117),Z1393,Z1393⟩,⟨Z2262,Z6834,Z2262,Z2262⟩,⟨Z3376,(R Z7563 u55 55),Z3376,Z3376⟩⟩,⟨⟨Z641,(R Z4824 u76 76),Z641,Z641⟩,⟨(R u65 Z1704 65),Z6180,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,(R Z6949 u28 28),Z2482,Z2482⟩,⟨Z3656,(R Z7738 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),(R Z5031 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z6476,Z1860,Z1860⟩,⟨Z2655,(R Z7225 u52 52),Z2655,Z2655⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4323,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z5521,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),(R Z6769 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3106,(R (R Z7452 u28 28) u55 55),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z338 7),(R Z4660 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,(R Z5839 u117 117),Z1485,Z1485⟩,⟨Z2334,Z6856,Z2334,Z2334⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4884 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1746 106),Z6244,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2503,(R Z6991 u55 55),Z2503,Z2503⟩,⟨Z3732,(R Z7754 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z958,Z5214,Z958,Z958⟩,⟨Z1885,(R Z6548 u28 28),Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4363,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5564,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2082 u120 120),Z6790,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4715 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1581 96),Z5976,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2382 126),Z6875,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z7628 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R Z4932 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z6308,Z1814,Z1814⟩,⟨(R Z2581 u52 52),Z7173,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3778,Z7799,Z3778,Z3778⟩⟩,⟨⟨Z1038,Z5261,Z1038,Z1038⟩,⟨Z1928,Z6617,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7283,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z267,Z4472,Z267,Z267⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5689 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u43 Z2200 43),Z6810,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4776 u76 76),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6041,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2449 u107 107),Z6911,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3596,(R (R Z7695 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u96 Z804 96),(R Z4973 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1842 u52 52),(R Z6400 u55 55),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2612 u122 122),Z7204,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3828,Z7827,Z3828,Z3828⟩⟩,⟨⟨Z1078,Z5305,Z1078,Z1078⟩,⟨Z1963,(R Z6705 u55 55),Z1963,Z1963⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z7320,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩,(R Z4078 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,Z5482,Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7412,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4628,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5748 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u106 Z2282 106),(R Z6838 u55 55),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3384,Z7567,Z3384,Z3384⟩⟩,⟨⟨(R Z651 u73 73),(R Z4847 u76 76),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1724,(R Z6193 u28 28),Z1724,Z1724⟩,⟨Z2487,Z6955,Z2487,Z2487⟩,⟨Z3665,(R Z7742 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z868 20),(R Z5037 u78 78),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1864,Z6500,Z1864,Z1864⟩,⟨Z2659,(R Z7238 u28 28),Z2659,Z2659⟩,Z3878⟩⟩,⟨⟨⟨Z88,Z4338,Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5528 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,Z6775,Z2057,Z2057⟩,⟨(R Z3120 u122 122),Z7464,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1497 u94 94),(R Z5848 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2345,Z6860,Z2345,Z2345⟩,⟨Z3458,Z7597,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4890 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1755 106),(R Z6256 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,⟨Z3738,(R (R Z7761 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),Z5220,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z6557 u28 28),Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z7258,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3993 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4390,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6795,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z7499 u52 52),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4737 u76 76) u78 78),Z493,Z493⟩,⟨(R Z1605 u127 127),(R Z5992 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,(R Z6879 u52 52),Z2401,Z2401⟩,⟨Z3528,Z7639,Z3528,Z3528⟩⟩,⟨⟨Z754,(R Z4954 u78 78),Z754,Z754⟩,⟨Z1818,Z6324,Z1818,Z1818⟩,⟨Z2587,Z7181,Z2587,Z2587⟩,⟨Z3786,Z7808,Z3786,Z3786⟩⟩,⟨⟨Z1049,Z5285,Z1049,Z1049⟩,⟨Z1937,Z6636,Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z7288 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨Z289,Z4495,Z289,Z289⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5698 u117 117),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6815,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3335,Z7539,Z3335,Z3335⟩⟩,⟨⟨Z564,(R (R Z4780 u76 76) u117 117),Z564,Z564⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6915 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3611,Z7708,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R Z4991 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6416,Z1848,Z1848⟩,⟨(R (R (R Z2635 u52 52) u55 55) u59 59),Z7210,(R (R (R Z2635 u52 52) u55 55) u59 59),(R (R (R Z2635 u52 52) u55 55) u59 59)⟩,⟨Z3835,Z7843,Z3835,Z3835⟩⟩,⟨⟨Z1086,Z5423,Z1086,Z1086⟩,⟨Z1969,Z6716,Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7333 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4239 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),Z5489,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7423,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1458,Z5821,Z1458,Z1458⟩,⟨Z2306,(R Z6843 u28 28),Z2306,Z2306⟩,⟨Z3390,Z7581,Z3390,Z3390⟩⟩,⟨⟨Z666,(R Z4854 u76 76),Z666,Z666⟩,⟨Z1735,Z6212,Z1735,Z1735⟩,⟨Z2491,Z6976,Z2491,Z2491⟩,⟨Z3675,(R (R Z7746 u28 28) u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5043 u78 78) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1868,Z6516,Z1868,Z1868⟩,⟨Z2663,Z7245,Z2663,Z2663⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4344,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5536,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,Z6781,Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7471,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4686,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1520 62),Z5874,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z6864,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3472,Z7609,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4899 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u43 Z1773 43),Z6276,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2524 57),Z7011,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3758,(R (R Z7765 u28 28) u55 55),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z973 20),Z5228,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u117 117),Z6572,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2741 u55 55) u61 61),Z7267,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4403,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5582 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6800,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7510 u52 52),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u43 Z500 43),(R (R Z4744 u76 76) u78 78),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u96 Z1640 96),Z6008,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6901,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3572,(R (R Z7650 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨Z773,(R Z4960 u78 78),Z773,Z773⟩,⟨Z1823,Z6340,Z1823,Z1823⟩,⟨Z2598,Z7193,Z2598,Z2598⟩,⟨Z3803,Z7812,Z3803,Z3803⟩⟩,⟨⟨Z1060,Z5290,Z1060,Z1060⟩,⟨Z1949,(R Z6652 u55 55),Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z7296,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R Z297 u78 78),Z4524,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨(R u43 Z2248 43),Z6820,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,Z7549,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4809 u76 76) u117 117),Z599,Z599⟩,⟨(R u65 Z1689 65),Z6076,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6920,Z2459,Z2459⟩,⟨Z3633,(R Z7716 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z828 1),(R Z5000 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1852,Z6432,Z1852,Z1852⟩,⟨Z2644,(R Z7214 u55 55),Z2644,Z2644⟩,⟨Z3860,(R Z7849 u52 52),Z3860,Z3860⟩⟩,⟨⟨Z1098,Z5443,Z1098,Z1098⟩,⟨Z1974,Z6720,Z1974,Z1974⟩,⟨(R u57 Z2946 57),(R Z7356 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z5495 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z6762 u52 52),Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z7448 u28 28),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R Z1470 u61 61),(R Z5828 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2319 u61 61),(R (R Z6847 u28 28) u55 55),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3437,(R Z7589 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z676,(R Z4878 u76 76),Z676,Z676⟩,⟨(R u106 Z1740 106),Z6224,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2498,Z6983,Z2498,Z2498⟩,⟨Z3691,(R Z7750 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5052 u78 78) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1873,(R Z6532 u55 55),Z1873,Z1873⟩,⟨Z2695,(R Z7249 u28 28),Z2695,Z2695⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5559,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6786,Z2078,Z2078⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7484 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4696 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1571 63),Z5956,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2364 62),Z6869,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,(R Z7616 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R Z4926 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,(R Z6292 u55 55),Z1794,Z1794⟩,⟨(R u121 Z2547 121),(R Z7025 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7773,Z3763,Z3763⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5233,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1924,Z6588,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7274,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4415,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6804 u52 52),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R Z4769 u76 76),(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,⟨(R u96 Z1650 96),(R Z6024 u52 52),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6905,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3589,Z7663,Z3589,Z3589⟩⟩,⟨⟨(R Z782 u32 32),(R Z4967 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1831,(R Z6364 u28 28),Z1831,Z1831⟩,⟨(R Z2607 u122 122),(R Z7200 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3809,Z7823,Z3809,Z3809⟩⟩,⟨⟨(R Z1074 u117 117),Z5296,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1956,Z6680,Z1956,Z1956⟩,⟨(R (R Z2874 u117 117) u120 120),Z7309,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4540 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,Z5733,Z1389,Z1389⟩,⟨(R u43 Z2252 43),Z6826,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3359,(R Z7559 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z4819 u76 76),Z618,Z618⟩,⟨(R u65 Z1698 65),Z6089,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R Z6936 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3644,(R (R Z7732 u52 52) u55 55),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5008 u78 78) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R Z6456 u28 28),Z1856,Z1856⟩,⟨Z2648,Z7220,Z2648,Z2648⟩,Z3864⟩,⟨⟨Z1102,(R Z5450 u117 117),Z1102,Z1102⟩,⟨(R u7 Z1981 7),Z6726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7378,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4115 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z5459,Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z6750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7407,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5741,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2268 u42 42),Z6835,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3378,(R Z7564 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z4838 u76 76),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1706,Z6184,Z1706,Z1706⟩,⟨Z2484,Z6950,Z2484,Z2484⟩,⟨Z3658,(R (R Z7739 u28 28) u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5032 u78 78) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,Z6484,Z1861,Z1861⟩,⟨Z2656,Z7227,Z2656,Z2656⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5524,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2046 56),Z6770,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3117,Z7461,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),Z4665,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,Z5841,Z1487,Z1487⟩,⟨Z2336,Z6857,Z2336,Z2336⟩,⟨Z3451,(R Z7594 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4885 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1749 106),Z6245,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2504,(R Z6993 u28 28),Z2504,Z2504⟩,⟨Z3733,(R (R Z7757 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨Z961,Z5215,Z961,Z961⟩,⟨Z1888,(R Z6549 u28 28),Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7254 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z163,Z4364,Z163,Z163⟩,⟨(R u96 Z1210 96),Z5566,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,(R Z6791 u52 52),Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7493,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4716 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1582 96),Z5980,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6876 u52 52),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3522,(R Z7630 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4933 u78 78) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u107 107),(R Z6309 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2582 u52 52),Z7174,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3780,Z7800,Z3780,Z3780⟩⟩,⟨⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z1931,(R Z6625 u55 55),Z1931,Z1931⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7284,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z268,Z4484,Z268,Z268⟩,⟨Z1341,Z5691,Z1341,Z1341⟩,⟨(R u43 Z2204 43),Z6811,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3327,(R Z7528 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z551,(R Z4777 u76 76),Z551,Z551⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6052,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6912,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3608,Z7697,Z3608,Z3608⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4974 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1845,Z6404,Z1845,Z1845⟩,⟨Z2613,(R Z7205 u28 28),Z2613,Z2613⟩,⟨Z3829,(R Z7828 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z1079,(R Z5308 u117 117),Z1079,Z1079⟩,⟨Z1965,(R Z6708 u55 55),Z1965,Z1965⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R Z7322 u28 28),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩,(R Z4080 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4224,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5484 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4631,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,Z5817,Z1447,Z1447⟩,⟨Z2285,(R Z6840 u28 28),Z2285,Z2285⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4851 u76 76),Z654,Z654⟩,⟨Z1731,(R Z6196 u28 28),Z1731,Z1731⟩,⟨Z2488,Z6956,Z2488,Z2488⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5038 u78 78) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1865,Z6504,Z1865,Z1865⟩,⟨Z2660,Z7240,Z2660,Z2660⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4340,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5530,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R Z6778 u55 55),Z2058,Z2058⟩,⟨(R Z3121 u122 122),Z7465,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4675,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1498 u94 94),Z5855,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2346,(R Z6861 u52 52),Z2346,Z2346⟩,⟨Z3469,Z7605,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R Z4892 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u66 66),Z6260,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u57 Z2509 57),(R Z6998 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,(R (R Z7762 u28 28) u55 55),Z3739,Z3739⟩⟩,⟨⟨(R Z968 u84 84),Z5223,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R Z6560 u28 28),Z1902,Z1902⟩,⟨Z2729,Z7261,Z2729,Z2729⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4392,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u57 Z1250 57),Z5575,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z6796 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z7501,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4739 u76 76) u78 78),Z496,Z496⟩,⟨(R u96 Z1637 96),Z5996,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u43 Z2402 43),(R Z6880 u55 55),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3531,(R Z7641 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z758,(R Z4955 u78 78),Z758,Z758⟩,⟨Z1819,Z6328,Z1819,Z1819⟩,⟨Z2589,Z7184,Z2589,Z2589⟩,⟨Z3787,Z7809,Z3787,Z3787⟩⟩,⟨⟨Z1050,Z5286,Z1050,Z1050⟩,⟨Z1939,Z6644,Z1939,Z1939⟩,⟨(R u62 Z2792 62),(R Z7289 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4498 u117 117),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5703 u117 117),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z6816 u52 52),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4782 u76 76),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u1 Z1663 1),(R Z6061 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z6916 u55 55),Z2454,Z2454⟩,⟨Z3613,Z7709,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z4994 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1849,Z6420,Z1849,Z1849⟩,⟨Z2640,Z7211,Z2640,Z2640⟩,⟨Z3854,(R Z7844 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z1087,Z5424,Z1087,Z1087⟩,⟨Z1971,Z6717,Z1971,Z1971⟩,⟨(R u57 Z2935 57),(R Z7343 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4098 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5490 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),(R Z7445 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,Z5823,Z1459,Z1459⟩,⟨Z2310,(R Z6844 u28 28),Z2310,Z2310⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨Z667,(R (R Z4855 u76 76) u117 117),Z667,Z667⟩,⟨(R Z1736 u42 42),Z6216,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2493,Z6978,Z2493,Z2493⟩,⟨Z3677,(R (R Z7747 u28 28) u55 55),Z3677,Z3677⟩⟩,⟨⟨(R u90 Z908 90),(R Z5045 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1869,Z6521,Z1869,Z1869⟩,⟨Z2664,(R Z7246 u52 52),Z2664,Z2664⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5537,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z6782,Z2071,Z2071⟩,⟨(R u62 Z3191 62),Z7475,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4687,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z5926,Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z6865,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R Z4922 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u43 Z1779 43),Z6281,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z2535 121),Z7012,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3759,(R (R Z7766 u28 28) u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u20 Z976 20),Z5229,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1921 u117 117),Z6576,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2743 u55 55) u61 61),Z7268,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4406 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5655,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6801,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7512 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4745 u76 76) u78 78),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u96 Z1641 96),Z6012,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u63 Z2415 63),Z6902,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,(R (R Z7651 u28 28) u55 55),Z3574,Z3574⟩⟩,⟨⟨Z776,(R Z4961 u78 78),Z776,Z776⟩,⟨Z1825,(R Z6348 u55 55),Z1825,Z1825⟩,⟨Z2599,Z7197,Z2599,Z2599⟩,⟨Z3805,(R Z7813 u52 52),Z3805,Z3805⟩⟩,⟨⟨Z1070,Z5292,Z1070,Z1070⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨(R (R Z2821 u117 117) u120 120),Z7298,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4054 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4526,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1378,(R Z5728 u117 117),Z1378,Z1378⟩,⟨(R u43 Z2249 43),Z6821,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3352,(R Z7550 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z606,(R Z4811 u76 76),Z606,Z606⟩,⟨(R u65 Z1692 65),Z6080,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,⟨Z3635,Z7723,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R Z5004 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,Z6440,Z1853,Z1853⟩,⟨Z2645,Z7216,Z2645,Z2645⟩,⟨Z3861,(R Z7850 u55 55),Z3861,Z3861⟩⟩,⟨⟨Z1099,Z5446,Z1099,Z1099⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7358 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R (R Z4106 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4316,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u7 Z1135 7),Z5497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2033 56),(R Z6763 u55 55),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z7449 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1471 u61 61),Z5830,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2320 u61 61),Z6848,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3439,(R Z7590 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4879 u76 76) u117 117),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1741,(R Z6232 u55 55),Z1741,Z1741⟩,⟨Z2499,Z6987,Z2499,Z2499⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z922 20),Z5208,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1874,(R Z6536 u28 28),Z1874,Z1874⟩,⟨Z2700,(R Z7250 u28 28),Z2700,Z2700⟩,Z3907⟩⟩,⟨⟨⟨Z141,(R Z4354 u117 117),Z141,Z141⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6787,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7485 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4703,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1572 63),Z5964,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2368 62),Z6870,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3515,Z7623,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z740 71),(R Z4929 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,Z6296,Z1797,Z1797⟩,⟨(R u121 Z2548 121),(R Z7026 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3764,Z7777,Z3764,Z3764⟩⟩,⟨⟨Z1023,(R Z5254 u117 117),Z1023,Z1023⟩,⟨Z1925,Z6592,Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z7275,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4416,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5680,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u43 Z2194 43),(R Z6805 u55 55),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3321,(R Z7520 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u107 107),(R Z4770 u76 76),(R (R (R Z541 u73 73) u76 76) u107 107),(R (R (R Z541 u73 73) u76 76) u107 107)⟩,⟨(R u96 Z1651 96),(R Z6028 u55 55),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,⟨Z3591,(R Z7690 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u32 32),(R Z4968 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨(R Z2608 u122 122),(R Z7201 u55 55),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3823,Z7824,Z3823,Z3823⟩⟩,⟨⟨(R Z1075 u117 117),Z5298,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R Z6688 u55 55),Z1957,Z1957⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7311,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4547,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,(R Z5734 u117 117),Z1390,Z1390⟩,⟨Z2259,(R Z6829 u28 28),Z2259,Z2259⟩,⟨Z3372,(R Z7560 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z620,(R Z4820 u76 76),Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z6100 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z6940,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3645,(R Z7734 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6460,Z1857,Z1857⟩,⟨Z2649,Z7222,Z2649,Z2649⟩,Z3866⟩,⟨⟨Z1103,Z5452,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7398,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z5460 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6751,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7408,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4625,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1424 90),(R Z5743 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u106 Z2279 106),Z6836,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3380,(R Z7565 u55 55),Z3380,Z3380⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z4842 u76 76),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1712,Z6188,Z1712,Z1712⟩,⟨Z2485,Z6951,Z2485,Z2485⟩,⟨Z3661,(R (R Z7740 u28 28) u55 55),Z3661,Z3661⟩⟩,⟨⟨Z859,(R Z5034 u78 78),Z859,Z859⟩,⟨Z1862,(R Z6488 u52 52),Z1862,Z1862⟩,⟨Z2657,(R Z7228 u28 28),Z2657,Z2657⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u55 55),Z5525,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u56 Z2047 56),Z6771,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3118 u122 122),Z7462,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1495 u94 94),(R Z5843 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2342,Z6858,Z2342,Z2342⟩,⟨Z3454,(R (R Z7595 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R Z4887 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,Z6248,Z1750,Z1750⟩,⟨Z2505,(R Z6994 u28 28),Z2505,Z2505⟩,⟨Z3735,(R Z7759 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z964 u84 84),Z5216,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z6552 u28 28),Z1893,Z1893⟩,⟨(R Z2716 u84 84),(R (R Z7255 u28 28) u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4376,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u96 Z1222 96),Z5567,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6792 u55 55),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3207 126),Z7494,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4734 u76 76) u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1584 96),Z5984,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2388 126),(R Z6877 u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R (R Z7632 u52 52) u55 55),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4935 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),(R Z6312 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2585,(R Z7178 u28 28),Z2585,Z2585⟩,⟨Z3783,(R Z7801 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z1046,(R Z5264 u117 117),Z1046,Z1046⟩,⟨Z1935,(R Z6628 u55 55),Z1935,Z1935⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7286 u55 55),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨Z269,Z4486,Z269,Z269⟩,⟨Z1358,(R Z5694 u117 117),Z1358,Z1358⟩,⟨(R u43 Z2207 43),Z6813,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3328,(R (R Z7529 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z553,(R Z4778 u76 76),Z553,Z553⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6056,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2451 u127 127),Z6913,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3609,Z7705,Z3609,Z3609⟩⟩,⟨⟨Z811,(R (R Z4975 u78 78) u117 117),Z811,Z811⟩,⟨Z1846,Z6408,Z1846,Z1846⟩,⟨Z2629,Z7207,Z2629,Z2629⟩,⟨Z3830,(R (R Z7832 u52 52) u55 55),Z3830,Z3830⟩⟩,⟨⟨Z1082,Z5419,Z1082,Z1082⟩,⟨Z1966,(R (R Z6712 u52 52) u55 55),Z1966,Z1966⟩,⟨(R u56 (R (R Z2901 u52 52) u55 55) 56),Z7325,(R u56 (R (R Z2901 u52 52) u55 55) 56),(R u56 (R (R Z2901 u52 52) u55 55) 56)⟩,(R Z4090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),Z5486,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z6755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7420,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1449,Z5818,Z1449,Z1449⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6841 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,(R Z7578 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z655,(R Z4852 u76 76),Z655,Z655⟩,⟨(R Z1733 u42 42),Z6200,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2489,(R Z6957 u52 52),Z2489,Z2489⟩,⟨Z3671,(R Z7744 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u90 Z895 90),(R Z5040 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1866,Z6508,Z1866,Z1866⟩,⟨Z2661,Z7241,Z2661,Z2661⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5534,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z6779,Z2061,Z2061⟩,⟨(R Z3123 u122 122),Z7469,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4679 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1509 62),(R Z5858 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,(R Z6862 u55 55),Z2347,Z2347⟩,⟨Z3470,Z7607,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4894 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6268,Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3741,(R Z7763 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z969,Z5224,Z969,Z969⟩,⟨Z1908,(R (R Z6564 u28 28) u52 52),Z1908,Z1908⟩,⟨Z2738,Z7265,Z2738,Z2738⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z194,Z4396,Z194,Z194⟩,⟨(R u57 Z1251 57),(R Z5577 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6798,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7503,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u43 Z497 43),(R (R Z4740 u76 76) u78 78),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u96 Z1638 96),Z6000,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u63 Z2404 63),(R Z6881 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3534,(R Z7645 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z762,(R Z4958 u78 78),Z762,Z762⟩,⟨Z1820,Z6336,Z1820,Z1820⟩,⟨Z2590,(R Z7186 u52 52),Z2590,Z2590⟩,⟨Z3789,(R Z7810 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z1051,Z5287,Z1051,Z1051⟩,⟨Z1947,(R Z6648 u52 52),Z1947,Z1947⟩,⟨(R u126 Z2815 126),(R Z7290 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z4500 u117 117),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1372,Z5725,Z1372,Z1372⟩,⟨Z2242,(R Z6817 u55 55),Z2242,Z2242⟩,⟨Z3339,Z7547,Z3339,Z3339⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4801 u76 76),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u1 Z1666 1),(R Z6064 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z6918,Z2455,Z2455⟩,⟨Z3620,Z7713,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R Z4995 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1850,Z6424,Z1850,Z1850⟩,⟨Z2642,Z7212,Z2642,Z2642⟩,⟨Z3858,(R Z7845 u55 55),Z3858,Z3858⟩⟩,⟨⟨Z1088,(R Z5427 u117 117),Z1088,Z1088⟩,⟨Z1972,Z6718,Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z7346,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u94 94),Z5492,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z6760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7446 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4649,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z5824 u117 117),Z1461,Z1461⟩,⟨(R Z2316 u61 61),(R Z6845 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3425,(R Z7586 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z674 u10 10),(R Z4857 u76 76),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R Z1737 u42 42),Z6217,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2495,(R Z6980 u52 52),Z2495,Z2495⟩,⟨Z3689,(R Z7748 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5047 u78 78) u117 117),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1870,Z6524,Z1870,Z1870⟩,⟨Z2665,(R Z7247 u55 55),Z2665,Z2665⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4348,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5538 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R Z6783 u28 28),Z2074,Z2074⟩,⟨(R u62 Z3192 62),Z7479,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1566 63),Z5934,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2358 62),Z6866,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z7614,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R Z4923 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z6284,Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,(R (R Z7767 u28 28) u55 55),Z3760,Z3760⟩⟩,⟨⟨(R u20 Z982 20),Z5230,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1922 u117 117),Z6580,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2744 u61 61),Z7269,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),Z5656,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6802,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R Z4747 u76 76) u78 78) u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u96 Z1642 96),Z6016,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u63 Z2417 63),Z6903,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3575,(R Z7659 u55 55),Z3575,Z3575⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4962 u78 78) u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1827,Z6352,Z1827,Z1827⟩,⟨Z2602,Z7198,Z2602,Z2602⟩,⟨Z3806,(R (R Z7817 u52 52) u55 55),Z3806,Z3806⟩⟩,⟨⟨(R Z1072 u117 117),Z5293,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1953,Z6664,Z1953,Z1953⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7304,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4535,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1384,Z5730,Z1384,Z1384⟩,⟨(R u43 Z2250 43),Z6822,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3353,(R Z7551 u55 55),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4814 u76 76),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6081,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,(R Z6922 u28 28),Z2469,Z2469⟩,⟨Z3641,Z7727,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R Z5005 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R Z6448 u55 55),Z1854,Z1854⟩,⟨Z2646,(R Z7217 u28 28),Z2646,Z2646⟩,⟨Z3862,(R (R Z7851 u52 52) u55 55),Z3862,Z3862⟩⟩,⟨⟨Z1100,Z5447,Z1100,Z1100⟩,⟨Z1976,Z6724,Z1976,Z1976⟩,⟨(R u121 Z2954 121),(R Z7359 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5501,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6765,Z2041,Z2041⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7450 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4658 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u61 61),(R Z5833 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2321 u61 61),Z6849,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z678 u10 10),(R Z4881 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u106 Z1743 106),Z6236,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2501,Z6988,Z2501,Z2501⟩,⟨Z3716,(R (R Z7752 u28 28) u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z926 20),Z5210,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1877,(R Z6541 u28 28),Z1877,Z1877⟩,⟨Z2706,(R Z7251 u28 28),Z2706,Z2706⟩,Z3918⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4356 u117 117),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5561,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2080 u120 120),Z6788,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),(R (R Z7488 u52 52) u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1574 u32 32),Z5968,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2377 126),Z6871,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z7625 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R Z4930 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,Z6304,Z1803,Z1803⟩,⟨(R Z2556 u117 117),(R Z7032 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R (R Z7796 u52 52) u55 55),Z3775,Z3775⟩⟩,⟨⟨Z1032,Z5256,Z1032,Z1032⟩,⟨Z1926,(R Z6596 u52 52),Z1926,Z1926⟩,⟨(R u62 Z2780 62),Z7278,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4469,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5681,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u43 Z2196 43),Z6806,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3322,(R Z7524 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u107 107),(R Z4772 u76 76),(R (R (R Z543 u73 73) u76 76) u107 107),(R (R (R Z543 u73 73) u76 76) u107 107)⟩,⟨(R u96 Z1652 96),Z6036,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2431,(R Z6907 u28 28),Z2431,Z2431⟩,⟨Z3593,(R Z7691 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z784 u32 32),(R Z4971 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1836,Z6380,Z1836,Z1836⟩,⟨(R Z2610 u122 122),Z7202,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3826,(R Z7825 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨Z1961,Z6692,Z1961,Z1961⟩,⟨(R (R Z2876 u120 120) u127 127),Z7313,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,Z5736,Z1391,Z1391⟩,⟨Z2260,Z6831,Z2260,Z2260⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z4821 u76 76),Z623,Z623⟩,⟨(R u65 Z1701 65),Z6172,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),Z6947,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3647,(R Z7735 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R Z5029 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z6468,Z1858,Z1858⟩,⟨Z2651,Z7223,Z2651,Z2651⟩,Z3868⟩,⟨⟨Z1105,Z5456,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6728,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7399,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z6752,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7409 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4627,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1427 96),Z5745,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2280 106),(R Z6837 u52 52),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3382,(R (R Z7566 u52 52) u55 55),Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4845 u76 76) u117 117),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1718,Z6192,Z1718,Z1718⟩,⟨Z2486,Z6952,Z2486,Z2486⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z5036 u78 78),Z864,Z864⟩,⟨Z1863,(R Z6492 u55 55),Z1863,Z1863⟩,⟨Z2658,Z7234,Z2658,Z2658⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z5526,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6772,Z2052,Z2052⟩,⟨(R Z3119 u122 122),Z7463,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1496 u94 94),Z5845,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2344,Z6859,Z2344,Z2344⟩,⟨Z3456,(R (R Z7596 u28 28) u55 55),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z4889 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1752 106),Z6252,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2506,(R Z6995 u28 28),Z2506,Z2506⟩,⟨Z3737,(R Z7760 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),(R Z5218 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1898,(R Z6556 u28 28),Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7256 u28 28) u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4380,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5568 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6794,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7497,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4736 u76 76) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1585 96),Z5988,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6878,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3527,(R Z7633 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),(R Z4952 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z6316,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2586 u52 52),Z7179,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3784,Z7804,Z3784,Z3784⟩⟩,⟨⟨Z1047,Z5266,Z1047,Z1047⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,⟨(R u62 Z2789 62),Z7287,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨Z270,Z4490,Z270,Z270⟩,⟨(R (R Z1363 u28 28) u59 59),Z5696,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6814,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3333,(R (R Z7530 u28 28) u55 55),Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4779 u76 76),Z555,Z555⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6057,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6914,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3610,Z7707,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R Z4977 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R Z6412 u28 28),Z1847,Z1847⟩,⟨(R (R (R Z2634 u52 52) u55 55) u59 59),Z7208,(R (R (R Z2634 u52 52) u55 55) u59 59),(R (R (R Z2634 u52 52) u55 55) u59 59)⟩,⟨Z3833,(R Z7841 u55 55),Z3833,Z3833⟩⟩,⟨⟨Z1084,Z5420,Z1084,Z1084⟩,⟨Z1968,Z6714,Z1968,Z1968⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z7332,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4235,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),Z5488,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z7421 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1450,(R Z5819 u117 117),Z1450,Z1450⟩,⟨Z2295,(R Z6842 u28 28),Z2295,Z2295⟩,⟨Z3388,Z7580,Z3388,Z3388⟩⟩,⟨⟨Z661,(R Z4853 u76 76),Z661,Z661⟩,⟨(R Z1734 u42 42),Z6208,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2490,(R Z6961 u28 28),Z2490,Z2490⟩,⟨Z3672,(R Z7745 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z897,(R Z5042 u78 78),Z897,Z897⟩,⟨Z1867,Z6512,Z1867,Z1867⟩,⟨Z2662,Z7244,Z2662,Z2662⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4343,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5535,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z6780,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7470,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4680 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),(R Z5864 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,Z6863,Z2348,Z2348⟩,⟨Z3471,Z7608,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z4896 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u43 Z1770 43),Z6272,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2518 57),Z7003,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R (R Z7764 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z971 20),Z5227,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R (R Z6568 u28 28) u55 55),Z1919,Z1919⟩,⟨(R (R Z2740 u55 55) u61 61),Z7266,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4400,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5579,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6799,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u126 Z3302 126),Z7508,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z499,(R (R Z4743 u76 76) u78 78),Z499,Z499⟩,⟨(R u96 Z1639 96),Z6004,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R (R Z6883 u52 52) u55 55),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3543,(R Z7648 u28 28),Z3543,Z3543⟩⟩,⟨⟨Z771,(R Z4959 u78 78),Z771,Z771⟩,⟨Z1822,Z6337,Z1822,Z1822⟩,⟨Z2593,(R Z7192 u28 28),Z2593,Z2593⟩,⟨Z3801,(R Z7811 u55 55),Z3801,Z3801⟩⟩,⟨⟨Z1054,(R Z5288 u117 117),Z1054,Z1054⟩,⟨Z1948,(R Z6649 u55 55),Z1948,Z1948⟩,⟨(R u126 Z2816 126),(R (R Z7292 u52 52) u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4506,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1373,Z5726,Z1373,Z1373⟩,⟨(R u43 Z2247 43),Z6818,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3341,Z7548,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4802 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,Z6919,Z2458,Z2458⟩,⟨Z3632,Z7714,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4998 u78 78) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1851,Z6428,Z1851,Z1851⟩,⟨Z2643,(R Z7213 u52 52),Z2643,Z2643⟩,⟨Z3859,(R Z7847 u55 55),Z3859,Z3859⟩⟩,⟨⟨Z1093,Z5429,Z1093,Z1093⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z7349,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4102 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7447 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1469 u61 61),Z5826,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2318 u61 61),(R (R Z6846 u28 28) u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z675 u10 10),(R Z4876 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1739,Z6220,Z1739,Z1739⟩,⟨Z2497,(R Z6982 u28 28),Z2497,Z2497⟩,⟨Z3690,(R Z7749 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z917,(R Z5049 u78 78),Z917,Z917⟩,⟨Z1871,(R Z6528 u52 52),Z1871,Z1871⟩,⟨Z2694,(R Z7248 u28 28),Z2694,Z2694⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),Z6785,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3193 62),(R Z7481 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4695 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 Z1568 63),(R Z5950 u55 55),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2362 62),(R Z6867 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z7615,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R Z4925 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,(R Z6288 u52 52),Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z7018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,(R (R (R Z7768 u28 28) u52 52) u55 55),Z3762,Z3762⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5231 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z6584,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z7273,Z2772,Z2772⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4414,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5659 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6803,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3318,Z7515,Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4749 u76 76) u78 78),Z514,Z514⟩,⟨(R u96 Z1649 96),Z6020,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6904,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3579,Z7662,Z3579,Z3579⟩⟩,⟨⟨Z780,(R Z4964 u78 78),Z780,Z780⟩,⟨Z1829,Z6360,Z1829,Z1829⟩,⟨Z2605,Z7199,Z2605,Z2605⟩,⟨Z3808,Z7819,Z3808,Z3808⟩⟩,⟨⟨(R Z1073 u117 117),(R Z5294 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1954,(R Z6672 u55 55),Z1954,Z1954⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7308,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4539 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,Z5732,Z1388,Z1388⟩,⟨(R u43 Z2251 43),Z6825,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3355,Z7557,Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4818 u76 76),Z615,Z615⟩,⟨(R u65 Z1695 65),Z6084,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,⟨Z3642,(R Z7728 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z5006 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1855,Z6452,Z1855,Z1855⟩,⟨Z2647,Z7219,Z2647,Z2647⟩,⟨Z3863,(R (R Z7852 u52 52) u55 55),Z3863,Z3863⟩⟩,⟨⟨Z1101,Z5448,Z1101,Z1101⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7367,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5504 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),Z6767,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3105,(R (R Z7451 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z337 7),(R Z4659 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1484,Z5838,Z1484,Z1484⟩,⟨Z2332,Z6851,Z2332,Z2332⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4883 u76 76),Z705,Z705⟩,⟨Z1744,Z6240,Z1744,Z1744⟩,⟨Z2502,(R Z6990 u52 52),Z2502,Z2502⟩,⟨Z3719,(R (R Z7753 u28 28) u55 55),Z3719,Z3719⟩⟩,⟨⟨Z943,Z5211,Z943,Z943⟩,⟨Z1879,(R Z6544 u28 28),Z1879,Z1879⟩,⟨(R Z2713 u120 120),(R Z7252 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4362,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5562 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2081 u120 120),Z6789,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),Z7489,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4714 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1580 96),Z5972,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6874,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R Z4931 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u107 107),Z6305,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2560,(R Z7035 u55 55),Z2560,Z2560⟩,⟨Z3776,Z7798,Z3776,Z3776⟩⟩,⟨⟨Z1034,Z5260,Z1034,Z1034⟩,⟨Z1927,(R Z6600 u55 55),Z1927,Z1927⟩,⟨(R u62 Z2781 62),Z7279,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨Z247,Z4470,Z247,Z247⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5685,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u43 Z2198 43),(R Z6808 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3323,(R Z7525 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4773 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6040,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6909,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3595,(R Z7693 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u96 Z794 96),(R Z4972 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1839 u52 52),Z6392,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2611 u122 122),Z7203,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3827,(R Z7826 u55 55),Z3827,Z3827⟩⟩,⟨⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z1962,(R Z6700 u55 55),Z1962,Z1962⟩,⟨(R (R Z2877 u117 117) u127 127),Z7316,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4621,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,Z5738,Z1392,Z1392⟩,⟨Z2261,Z6832,Z2261,Z2261⟩,⟨Z3375,(R Z7562 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R Z4822 u76 76) u117 117),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6176,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z6948,Z2481,Z2481⟩,⟨Z3651,(R Z7737 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z5030 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z6472,Z1859,Z1859⟩,⟨Z2652,Z7224,Z2652,Z2652⟩,Z3873⟩,⟨⟨Z1106,Z5457,Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R Z6730 u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z7400,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30578 ok30578)
