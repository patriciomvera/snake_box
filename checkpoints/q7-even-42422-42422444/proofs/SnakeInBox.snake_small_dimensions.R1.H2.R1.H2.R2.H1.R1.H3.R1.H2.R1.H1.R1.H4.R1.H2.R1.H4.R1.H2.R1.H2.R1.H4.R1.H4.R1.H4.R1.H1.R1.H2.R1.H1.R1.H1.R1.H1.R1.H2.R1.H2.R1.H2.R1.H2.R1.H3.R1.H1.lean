import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s42654 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178833) (lf 8781532965983954173972) (lf 286725)) (node (lf 1351717) (lf 1008892085149630492) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8855392024062220468288) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1103500667102363686) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3473785) (lf 7674593222366639472676) (lf 1155211)) (node (lf 102815948431523) (lf 9150539916047970631720) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 8855446078252865290324) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 1103503968992739416) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 116560313245780) (lf 8781541988576371720240) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 9150539918246993887276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 137999716098084) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 9060532324) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 117659824586838) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901717) (lf 1103473178103300116) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 7453160222693544607756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7674593214670058078230) (lf 1204363)) (node (lf 810740302977712260) (lf 7895981175048344272936) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117661570228358) (lf 8634085138372831739968) (lf 117661570228358) (lf 117661570228358)) (node (lf 65428391780391) (lf 1130534359763107882) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 6494019617145101828134) (lf 7526974222789667537028)) (node (lf 33538124898317) (lf 1053934678895804456) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465223) (lf 1008923970986836054) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7674476113383164837896) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626131) (lf 136351522422795) (lf 1044946176975650878) (lf 99516339626131)) (node (lf 132504104607917) (lf 1080958476085919788) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 1103473177297993736) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 7453340364479616499720) (lf 2056413) (lf 2056413))) (node (node (lf 14832345229) (lf 1117024658312331376) (lf 14832345229) (lf 14832345229)) (node (lf 4094124077) (lf 12080431204) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 1103512760522489876) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 7674593209172499939340) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 8191237156723686408214) (lf 10000343173)) (node (lf 26940786663433) (lf 98967321624616) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 9150539935839179931724) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 1130514569895690302) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 92368037167144) (lf 7969903258232626429990) (lf 1433745)) (node (lf 1062946280693907620) (lf 1080962878159061036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 1053965465221333082) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7231799291609604079624) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 105562176798784) (lf 8191327255104513048646) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 1053944579466543162) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1130522262853320712) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 8191264170624869285896) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 864790094971142172) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 8633941019886220738618) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034719) (lf 1130496975293464602) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 1044957168736649228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7453223280784909303834) (lf 1368199)) (node (lf 128104984289417) (lf 8633941009990616088616) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053955576127045770) (lf 1117004865827815500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726061) (lf 1130522267014070342) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 864785695515344940) (lf 1044942877098541098) (lf 3288473609)) (node (lf 11879702695) (lf 864785693300752428) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 1117015860944076896) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 32437673631771) (lf 1080981567642140758) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819161239) (lf 1008918478797406284) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 8633913981795782049820) (lf 1335331) (lf 1335331)) (node (lf 6644392003) (lf 8855491099955487916090) (lf 6644392003) (lf 6644392003)) (node (lf 122609909481630) (lf 1103489671851704356) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227975) (lf 1044925283435839508) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7969903248337021779988) (lf 286739)) (node (lf 10773096719422698307588) (lf 9150593952646429409308) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 116561924366530) (lf 963875880085143616) (lf 116561924366530) (lf 116561924366530)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 3375485) (lf 7231916400593078714404) (lf 1155085)) (node (lf 129205167022243) (lf 9150548923247225389096) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323589) (lf 1117009263874310228) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913600174) (lf 1130534362850115672) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10403094675) (lf 12080414727) (lf 8191291214212866113584) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 963864885103083564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 46734814781461) (lf 138001997799494) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1044928581165465608) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 128649974824967) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 1117010367412633686) (lf 32439015923739) (lf 32439015923739)) (node (lf 991321) (lf 1103478675661520916) (lf 991321) (lf 991321)) (node (lf 3227941) (lf 6493947545257412608012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7453250300183650320406) (lf 1597587)) (node (lf 10846892702916925472774) (lf 774711501729923112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294601) (lf 1053947873035321408) (lf 4765294601) (lf 4765294601)) (node (lf 13208400238163494748198) (lf 1130512369932877872) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 139275) (lf 98966516588572) (lf 7674638259462424887334) (lf 139275)) (node (lf 11068316686594672508964) (lf 9150638995239772962856) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 132506789224625) (lf 6051198663690790535176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108525670533) (lf 102263641899066) (lf 8191246189211708604484) (lf 117108525670533)) (node (lf 132503030800529) (lf 1116987273641771052) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002018649834406084) (lf 1130500272620437512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 7674728314962298044424) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2080595991) (lf 8264898035527627112476) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 128654940913766) (lf 4094009373) (lf 4094009373)) (node (lf 1558295504352788506) (lf 1130494776001740822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7674638245168773726220) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 2751766537) (lf 837761896379007016) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307900137643) (lf 138004280098878) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695883) (lf 92365822165003) (lf 8191291208715307974694) (lf 1695883)) (node (lf 1433647) (lf 7822257251347178405932) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 128649974808666) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 7969669054559328321544) (lf 2056437) (lf 2056437))) (node (node (lf 1543675913) (lf 1116998269764829248) (lf 1044957172897398858) (lf 1543675913)) (node (lf 1466531) (lf 954868686199095360) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 138004279656456) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 8191291192222633558024) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 98966516219932) (lf 15100797085) (lf 15100797085)) (node (lf 4362592317) (lf 954865382429720634) (lf 4362592317) (lf 4362592317)) (node (lf 6376087639) (lf 1130512368456482842) (lf 6376087639) (lf 6376087639)) (node (lf 3211583) (lf 7674521155976508391444) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2751602697) (lf 3506545) (lf 7453340374375221149722) (lf 2751602697)) (node (lf 1044931881915957384) (lf 7896125290236420390952) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218401956012) (lf 1130534361642156102) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1187981) (lf 94567328858156) (lf 7674755355251759988778) (lf 1187981)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 9150666047623862812768) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 1044925282630533128) (lf 991349) (lf 991349))) (node (node (lf 85231410240267290920763402) (lf 6845841419) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252682358950) (lf 1080976072835465292) (lf 135252682358950) (lf 135252682358950)) (node (lf 5973401685) (lf 1130514566540247052) (lf 5973401685) (lf 5973401685)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 8265006121918684200988) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 7896125303430559924288) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818512) (lf 1130517866685792292) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457353) (lf 7231889370199221420052) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1044953870738587668) (lf 1106053)) (node (lf 99517413499043) (lf 1080949679992913948) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366468) (lf 9150548936441364922432) (lf 116561924366468) (lf 116561924366468)) (node (lf 55531981545509) (lf 1130512369530224682) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 1044931881579446308) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1080956277062582312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 8855491114249139077204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 138004683096174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 12080431115) (lf 1071984266475061296) (lf 12013723795)) (node (lf 132503030849709) (lf 94564711612460) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 1130480481410842632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905708437720) (lf 7453277314084833198088) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279055281468375052) (lf 131948912361483) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11584825526706189451290) (lf 128654940913754) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 1130512368053829652) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7969786155846221561878) (lf 1409359877)) (node (lf 11342766243) (lf 837768498012176424) (lf 11342766243) (lf 11342766243)) (node (lf 5973352517) (lf 1116998268758048832) (lf 5973352517) (lf 5973352517)) (node (lf 16108036264) (lf 1103500667773452336) (lf 16108036264) (lf 16108036264))) (node (node (lf 253963) (lf 85768752300043) (lf 7305793449980110340134) (lf 253963)) (node (lf 97318390292645) (lf 918833291573428268) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1117010363385938006) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367650955440) (lf 7453151213295266594824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954848892909928580) (lf 1053944576715079738) (lf 8191291225207982391364) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 864793395116638266) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834291348) (lf 1130511267736879112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7449862207) (lf 8781532959386884407304) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375596055) (lf 6862963500321660567580) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 1117021362528911466) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1130512368188047382) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 7453376395475658784780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3539307) (lf 7969930271034297679894) (lf 13221798021)) (node (lf 92919941079177) (lf 9150422822457658785832) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455107) (lf 1117004865827717196) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 1130517868833275972) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 1053934681110429736) (lf 7305703380186586021930) (lf 1433759)) (node (lf 7449485359) (lf 837764095536480300) (lf 7449485359) (lf 7449485359)) (node (lf 7583965261) (lf 131948912361562) (lf 7583965261) (lf 7583965261)) (node (lf 2056439) (lf 7453178234893030866952) (lf 2056439) (lf 2056439))) (node (node (lf 5972877321) (lf 1117004866834595916) (lf 8781650092559614853200) (lf 5972877321)) (node (lf 99517816152213) (lf 105565196681280) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1103463281961631756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 1044953869933281288) (lf 3383707) (lf 3383707))) (node (node (lf 15101075613) (lf 1053941279321047068) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702576) (lf 102261427224634) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 105784551419033653416149022) (lf 1130522264061280282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756683911430455428) (lf 3424627) (lf 7674755346455666966554) (lf 756683911430455428)) (node (lf 58827831894059) (lf 8633995053186144632872) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 9150548947436481200212) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211047) (lf 1130525565817438282) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 1080958477897957420) (lf 8191291210914331230250) (lf 11879456905)) (node (lf 16040583343) (lf 8633995055385167888428) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 1117021358502264932) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007253) (lf 7305658325498614562824) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 136348502523994) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989973884518550) (lf 1008922876843917396) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120901719) (lf 1130525561656688652) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 7969660049559096819724) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8855355995265201438784) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1130496976098770982) (lf 15101321433) (lf 15101321433)) (node (lf 3293515) (lf 7453277320681902964756) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 7453223278585886048278) (lf 1597573)) (node (lf 99517413499013) (lf 6862963506918730334248) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151171) (lf 1080969471202115648) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604253569890156580) (lf 1130522265135022122) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112710479093893) (lf 3383707) (lf 8191237164420267802660) (lf 112710479093893)) (node (lf 33538393350187) (lf 8634085125178692206632) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 117654590013526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723467824) (lf 6493884492663606050824) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 128654941184106) (lf 7674737351848366751806) (lf 1220629)) (node (lf 106114751766697) (lf 1116987273641672748) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307530437) (lf 1130485978969063432) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 1044931879700398088) (lf 2056379) (lf 2056379))) (node (node (lf 86322065875085) (lf 136348770959462) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 123157382742112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354006221012) (lf 1130517865612050452) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162411) (lf 7231862344203410636812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7305793441184017317910) (lf 2483134469)) (node (lf 26940786663461) (lf 963869287578779688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477229061658427460) (lf 954875277900152908) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1925227) (lf 138004279984176) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 98967321894952) (lf 7453376409769309945894) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1008905284121002028) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 9150639020528540401750) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 1044916486537379848) (lf 958547) (lf 958547))) (node (node (lf 954862087519248516) (lf 963875882433953856) (lf 1071984267817238596) (lf 954862087519248516)) (node (lf 1466419) (lf 102266661716026) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130514566271811592) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014103650366) (lf 8191246156226359771144) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1564831) (lf 8633850931400998748188) (lf 1564831) (lf 1564831)) (node (lf 106115691405487) (lf 7896071256936496496698) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008927826794610844) (lf 134705744887830) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211577) (lf 7969903243938975268876) (lf 3211577) (lf 3211577)))) (node (node (node (lf 319495) (lf 3285391) (lf 8191327228716233981974) (lf 319495)) (node (lf 128104447402121) (lf 864783493472190504) (lf 128104447402121) (lf 128104447402121)) (node (lf 927853687049044106) (lf 1053954470105088076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224435015574619766954) (lf 138004280148036) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187857) (lf 98967590330412) (lf 1044939578563608618) (lf 1187857)) (node (lf 4228243495) (lf 7822284272944942678060) (lf 4228243495) (lf 4228243495)) (node (lf 7583965201) (lf 1117024657037197402) (lf 7583965201) (lf 7583965201)) (node (lf 2056419) (lf 6272631650169745866760) (lf 2056419) (lf 2056419))) (node (node (lf 729109) (lf 117656804606038) (lf 1071984269159415896) (lf 729109)) (node (lf 134152566636692) (lf 1116998272784728128) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571270) (lf 1130488178260787212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 1071984263790706696) (lf 3293453) (lf 3293453))) (node (node (lf 123158188507292) (lf 7527109337371195686940) (lf 123158188507292) (lf 123158188507292)) (node (lf 4765294659) (lf 1116994970223149114) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 1130494776941264932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522881) (lf 7305649324896429572116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 3375481) (lf 8781559990880253329434) (lf 106507)) (node (lf 90068884532267570048622602) (lf 954855486690852904) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 1080980466318393428) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960527) (lf 1130525566220091472) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027202705) (lf 105565197000768) (lf 7453367408067613327408) (lf 14027202705)) (node (lf 62125695672361) (lf 954857685714108460) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1117024657037197414) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1044926382142177288) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 123152148201483) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 991273) (lf 1080980470881976404) (lf 991273) (lf 991273)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 6051207673089068548108) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 8265096213702441074752) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 1130512369261789222) (lf 15101305041) (lf 15101305041)) (node (lf 3440973) (lf 7453367392674450538516) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 7674737328758622568468) (lf 286727)) (node (lf 55528357404707) (lf 1008892085283848220) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042021381) (lf 9150539929242110165056) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 1130522264866586662) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 3506553) (lf 1044926384021225508) (lf 1269899)) (node (lf 129204227498147) (lf 963862685274521640) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849485) (lf 9150593983432754987092) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436268750) (lf 1130525566756962392) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 3422773267) (lf 116560313278548) (lf 7674755358550294872112) (lf 3422773267)) (node (lf 91882494649641645491191848) (lf 963864884297777196) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134467) (lf 137999850315814) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 7453250292487068925960) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 6845923339) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487963) (lf 117659824603222) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120967257) (lf 1130494775867523092) (lf 8120967257) (lf 8120967257)) (node (lf 3522845) (lf 7674521151578461880332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3211615) (lf 8191102048734865047574) (lf 1335435)) (node (lf 810742502000967812) (lf 774711500924616744) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 8855446067257749012544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 1130507971886301232) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7453250308979743342630) (lf 7527046280383705464964)) (node (lf 33538393350181) (lf 1080956277062680616) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 1008923971121053782) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856721) (lf 7969624018563054534664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108525670547) (lf 136351522578552) (lf 1071984267414585406) (lf 117108525670547)) (node (lf 132503030833297) (lf 1116987273641754668) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 1130494775062216712) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007277) (lf 7674701293364533772296) (lf 2007277) (lf 2007277))) (node (node (lf 121506572181645) (lf 6346436651858344083484) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124061) (lf 128654940913764) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154224275530) (lf 1130534358286712852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375405) (lf 7231889365801174908940) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 1044942875756363798) (lf 11074084997)) (node (lf 2751782921) (lf 1053941280126353448) (lf 2751782921) (lf 2751782921)) (node (lf 58829979623499) (lf 963882477154910284) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 1130517868430622782) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 92368037249064) (lf 8191264187117543702566) (lf 1695889)) (node (lf 1062946280693907596) (lf 1116991675178090540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 1080987063388209242) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7305586267904576503816) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 105559961894923) (lf 1044953874094030918) (lf 14429642899)) (node (lf 12148170915) (lf 1080966177230815290) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1103503963624030216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3252619) (lf 1044946173351772168) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 918833290499686428) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 9150449853951027707962) (lf 12819325087) (lf 12819325087)) (node (lf 6510338135) (lf 1130500273828397082) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 6051207677487115059220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3441009) (lf 7453232287984164061210) (lf 1630343)) (node (lf 792726454291169416) (lf 8855301938875533361192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 999907976779907142) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 94564040146951) (lf 7453376411968333201450) (lf 5435957257)) (node (lf 12819243183) (lf 8633941012189639344172) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 1117015860944093280) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 7674584199774221926408) (lf 1728691) (lf 1728691))) (node (node (lf 50029725442067) (lf 1117010364392734806) (lf 50029725442067) (lf 50029725442067)) (node (lf 16577454247) (lf 112162266447948) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348821) (lf 1103486371706159116) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9150639005135377612858) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7453232284685629177876) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 7969930269934786052116) (lf 548883)) (node (lf 10773348921001831055364) (lf 85768752889884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 954875284410613892) (lf 963875880219361344) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 1130500274902138922) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217805837) (lf 3391869) (lf 7453277329477995986980) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 92365688356904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1053958868151615572) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436039342) (lf 138004280361054) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013707411) (lf 12080701540) (lf 8781587024572645507120) (lf 12013707411)) (node (lf 91882494649641645356941328) (lf 8634040091381441675308) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 48933972254741) (lf 138002668888144) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 8781415865796572561416) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279055281468424212) (lf 128651921014886) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11584834534455804051498) (lf 123157382692954) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622509781) (lf 1130500273425743892) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3440993) (lf 7674611229068567592982) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8633850937998068514856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352519) (lf 1080969471202197568) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803241) (lf 1103492971191943216) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 253969) (lf 98966516621340) (lf 1044931881713664038) (lf 253969)) (node (lf 11068316686594672508940) (lf 9150666016837537234984) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731147) (lf 117654590095446) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919587536) (lf 6493920521460625080328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136348821) (lf 102261426962443) (lf 1044943978355015748) (lf 117110136348821)) (node (lf 132504104607889) (lf 8855491092258906521644) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406036) (lf 1103486371437723656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986864223) (lf 7969876220142187741192) (lf 7986864223) (lf 7986864223))) (node (node (lf 4228112411) (lf 756690506016423964) (lf 4228112411) (lf 4228112411)) (node (lf 11658630518499585654812) (lf 131953475846246) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12765570287405265141786) (lf 1130496975025029142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 7453340366678639755276) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 7674755344256643710998) (lf 13221601413)) (node (lf 3288670217) (lf 837761896513224744) (lf 3288670217) (lf 3288670217)) (node (lf 99740291179273090748661770) (lf 112156897656908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 1130534361105285182) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 1053934678895296519) (lf 1044949473899970598) (lf 1302663)) (node (lf 3288719403) (lf 7896044227642150830124) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 131948912345178) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 8191029983444245594120) (lf 2007267) (lf 2007267))) (node (node (lf 188437) (lf 1116998270033264704) (lf 8781650089261079969866) (lf 188437)) (node (lf 1466515) (lf 963875885453852736) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1103512759717183496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 1044949471886704648) (lf 3416479) (lf 3416479))) (node (node (lf 15101075615) (lf 1008905283047260188) (lf 15101075615) (lf 15101075615)) (node (lf 35738356260913) (lf 9150539925943575281722) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376087631) (lf 1103492969715548186) (lf 6376087631) (lf 6376087631)) (node (lf 3244351) (lf 7969669061156398088212) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335881) (lf 3539313) (lf 8191237158922709663770) (lf 335881)) (node (lf 1044931881915941000) (lf 918826689000734760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 963886875335639124) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130517869235929162) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 94564845453323) (lf 7969903260431649685546) (lf 11879456909)) (node (lf 16040452267) (lf 7896125292435443646508) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 128649974825060) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958565) (lf 6272640657369000624136) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 9328967770) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252682358934) (lf 1117004869854494796) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510288983) (lf 1130517865075179532) (lf 6510288983) (lf 6510288983)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 6644129827) (lf 864776897073512476) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 918839883140268096) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769360) (lf 1103500666968145956) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490121) (lf 7453250299084138692628) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 7453178242589612261398) (lf 1138821)) (node (lf 99517413531813) (lf 9150638988642703196188) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1008911876090445888) (lf 1630279) (lf 1630279)) (node (lf 1603345245797105732) (lf 1103492970789290026) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293082253) (lf 3506557) (lf 7453340379872779288612) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 1116985074618417192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 9150639019429028773972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317723713616) (lf 5460866824533992112136) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161207443) (lf 128654940913671) (lf 7305793463174249873470) (lf 14161207443)) (node (lf 106114751783081) (lf 94564845830188) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308434414017740820) (lf 1103463281693196296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933528) (lf 7674638242969750470664) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537361557) (lf 131950724382822) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 131953475846234) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570708) (lf 1103492969312894996) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 7674539165976971395084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 8191147084731138834454) (lf 2483101701)) (node (lf 11745435815) (lf 864790095776448552) (lf 11745435815) (lf 11745435815)) (node (lf 5436383241) (lf 8855491103254022799424) (lf 5436383241) (lf 5436383241)) (node (lf 16644907176) (lf 1130522265537675312) (lf 16644907176) (lf 16644907176))) (node (node (lf 253959) (lf 1116978478555529244) (lf 7453367402570055188518) (lf 253959)) (node (lf 97318390292621) (lf 954862088592457772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1053959967663243350) (lf 14027448523) (lf 14027448523)) (node (lf 1085497268139327664) (lf 7674512142180183867400) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954862087519248530) (lf 1116994971498381370) (lf 1044949475913236548) (lf 954862087519248530)) (node (lf 8855301943827497320592) (lf 918836590645182522) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 1103490769484300296) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 7453376393276635529224) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375858207) (lf 7084324429206577840156) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 1117024661063794800) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1130514567211335702) (lf 14832804045) (lf 14832804045)) (node (lf 3326257) (lf 8191246158425383026700) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 8191291199919214952470) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 7527136365566029725736) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206509478091) (lf 1008918473428697164) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498250) (lf 1130522266879852612) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695903) (lf 1080956278606266408) (lf 7453277332776530870314) (lf 1695903)) (node (lf 3154468903) (lf 8633913990591875072044) (lf 3154468903) (lf 3154468903)) (node (lf 5436448785) (lf 136347495743578) (lf 5436448785) (lf 5436448785)) (node (lf 2023651) (lf 7969687068957837836296) (lf 2023651) (lf 2023651))) (node (node (lf 729111) (lf 116557293076564) (lf 1071984268622544976) (lf 729111)) (node (lf 134152566751396) (lf 105565196697664) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976533143) (lf 1130484879725854732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 8781623031379431981064) (lf 3178765) (lf 3178765))) (node (node (lf 15101075601) (lf 1080962877085319196) (lf 15101075601) (lf 15101075601)) (node (lf 12953575601) (lf 1053944574500356154) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162959) (lf 1130525562596212762) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375425) (lf 7453178241490100633620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368171745412) (lf 3473779) (lf 7969903251635556663322) (lf 92368171745412)) (node (lf 58827831861283) (lf 9150503887250951602216) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495237412451287052) (lf 116554944168020) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211023) (lf 138004280197194) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 1071984266072408106) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 9150503889449974857772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653840) (lf 1117024657037197412) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007221) (lf 7453232278088559411208) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 136348770959450) (lf 102814874558611) (lf 102814874558611)) (node (lf 532521) (lf 116560312959060) (lf 532521) (lf 532521)) (node (lf 729175) (lf 134705744805900) (lf 729175) (lf 729175)) (node (lf 3490073) (lf 8191020978444014092300) (lf 3490073) (lf 3490073))) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 1130500274633703462) (lf 15101321425) (lf 15101321425)) (node (lf 3342667) (lf 1044931880505704468) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 6272640665065582018582) (lf 1204359)) (node (lf 6641602578041397330052) (lf 7084324435803647606824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583311200390) (lf 1116998268757950528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603345245796859940) (lf 1130525563669954602) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 112711552835717) (lf 3408255) (lf 7674755351953225105444) (lf 112711552835717)) (node (lf 26941055131661) (lf 9150593959243499175976) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 1053959967663145046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704425491) (lf 131953475846155) (lf 7674755366246876266558) (lf 5704425491)) (node (lf 97318390276241) (lf 1008900881242652716) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307530389) (lf 1103466580228128776) (lf 119311307530389) (lf 119311307530389)) (node (lf 958525) (lf 8781442887394336833544) (lf 958525) (lf 958525))) (node (node (lf 121506572230805) (lf 1117021359509012586) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 1053965470187470944) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136354476007638) (lf 1103500665894404116) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195179) (lf 7453223273088327909388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 7453367393773962166294) (lf 4630618117)) (node (lf 2751782949) (lf 98967321526312) (lf 2751782949) (lf 2751782949)) (node (lf 1477229060987322376) (lf 954875278034370636) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 98967321927720) (lf 7674737338654227218470) (lf 1187979)) (node (lf 130304007577765) (lf 98967590043692) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 9150666042126304673878) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8781316786604770230280) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 105562176700480) (lf 8781560015069509140550) (lf 1237015)) (node (lf 3959840803) (lf 1008908583192756282) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 1103496267042521096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1044943974328483848) (lf 3187075) (lf 3187075))) (node (node (lf 1826975) (lf 8855211860285916020764) (lf 1826975) (lf 1826975)) (node (lf 106115691405471) (lf 864793389076840506) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 8191264172823892541452) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3309935) (lf 1044953870872805398) (lf 581639)) (node (lf 97318121808009) (lf 8265006128515753967656) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 1080976068271964236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444022773874507946) (lf 1130534361507938372) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1140957193) (lf 98967589584907) (lf 7305793452179133595690) (lf 1140957193)) (node (lf 7449468967) (lf 864785692495446060) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 123152148234336) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403))) (node (node (lf 729097) (lf 1008923973335646294) (lf 729097) (lf 729097)) (node (lf 12819259559) (lf 954875283268862028) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061571222) (lf 1130493675819008012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880251736208) (lf 7822257242551085383708) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5033730115) (lf 1053944574500454458) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340830) (lf 1130496975964553252) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3408249) (lf 1071984264998666266) (lf 221195)) (node (lf 90068884532267569981440010) (lf 954855486825070632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 1117009263874228308) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 134705745363024) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 112162266251271) (lf 7674728336952530599984) (lf 1204243)) (node (lf 62126769446957) (lf 954857685848326188) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8781397851398063046664) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759242) (lf 123154631278688) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 171531867521064) (lf 1117009267901005908) (lf 171531867521064) (lf 171531867521064)) (node (lf 6510288981) (lf 1130485979774369812) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 954868680830386240) (lf 5704884293) (lf 5704884293)) (node (lf 15101272273) (lf 1103492970520854566) (lf 15101272273) (lf 15101272273)) (node (lf 3457357) (lf 7674728321559367811092) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286731) (lf 3375445) (lf 8191246162823429537812) (lf 286731)) (node (lf 55528357437477) (lf 8634085118581622439964) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 963875879414054976) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 1130525563401519142) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 3187075) (lf 7231889378995314442276) (lf 1400971)) (node (lf 129205167038635) (lf 8265105207707556298792) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 1053958868151599188) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 134705745428568) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5570256915) (lf 117659824873558) (lf 7969903263730184568880) (lf 5570256915)) (node (lf 91882494582086001678942224) (lf 8265105209906579554348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 138000521404464) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 7674611221371986198536) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 136348502524004) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064422427) (lf 1053959972629332054) (lf 33539064422427) (lf 33539064422427)) (node (lf 794713) (lf 1103475377126588436) (lf 794713) (lf 794713)) (node (lf 3178789) (lf 8191029985643268849676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3318163) (lf 6494019608349008805910) (lf 1597579)) (node (lf 810742502202318980) (lf 8264916056523206393896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399685) (lf 9150593972437638709312) (lf 5436399685) (lf 5436399685)) (node (lf 13208400242012121219142) (lf 1103489672657010736) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 9060532235) (lf 1044928583178731558) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1116985074618515496) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8634085150467459645526) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 8190984947447971807240) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136283283) (lf 864793392096739386) (lf 7674737355146901635140) (lf 117110136283283)) (node (lf 106114751733905) (lf 1053936877919060012) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311307415701) (lf 1130496974085505032) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 7305793433487435923464) (lf 2007261) (lf 2007261))) (node (node (lf 990878240020267148) (lf 810740302372732956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 131953475846244) (lf 4362575917) (lf 4362575917)) (node (lf 1558297154224275482) (lf 1130488178931875862) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391789) (lf 7453250294686092181516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 3288670245) (lf 1080962877890625576) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 8634040108973627719756) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130522266477199422) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 92368305684520) (lf 1044946175365038118) (lf 1302667)) (node (lf 1062944631225090188) (lf 7084387488397454164012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1117015860944044122) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 7453160220494521352200) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429708439) (lf 1053947874981527616) (lf 8781650087062056714310) (lf 14429708439)) (node (lf 12148170899) (lf 1116994974249844794) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130525561388253192) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 8781559980984648679432) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 954862087518715932) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 8633995063081749282874) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338127) (lf 1130507970409906202) (lf 6510338127) (lf 6510338127)) (node (lf 3522875) (lf 7305586274501646270484) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73733) (lf 3457393) (lf 7453250302382673575962) (lf 73733)) (node (lf 1044931881915957412) (lf 9150449844055423057960) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 1130525565549002822) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 94567060422700) (lf 7674737340853250474026) (lf 5436219409)) (node (lf 16040468655) (lf 8855301941074556616748) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8855491120846208843872) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 7969732104954111623176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 1117010364661170262) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577454231) (lf 112162266464332) (lf 16577454231) (lf 16577454231)) (node (lf 5973401685) (lf 1130507969470382092) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 7822284264148849655836) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 9150666026733141884986) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 1044926382947483668) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8191291198819703324692) (lf 548899)) (node (lf 95119098552483) (lf 1116978477548732444) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 8634040102376557953088) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772442787) (lf 1130507971483648042) (lf 15772442787) (lf 15772442787))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 7674638258362913259556) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 92365822574632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 1080980466318491732) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344681134) (lf 1130534363252768862) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14161191059) (lf 12080414731) (lf 8191327243009885143088) (lf 14161191059)) (node (lf 97318524526761) (lf 8855401020266358947884) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623812) (lf 138003608412254) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775456473) (lf 7231916385199915925512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1279055281468424204) (lf 128649974824971) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11584834534455804051482) (lf 12080414810) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 1103486372243030036) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7969759134248457289750) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 8855211866882985787432) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436399625) (lf 1116998268758032448) (lf 5436399625) (lf 5436399625)) (node (lf 16644964585) (lf 1130514568956166192) (lf 16644964585) (lf 16644964585))) (node (node (lf 385041) (lf 1008892087766876188) (lf 8781442903887011250214) (lf 385041)) (node (lf 11068316684945203691532) (lf 837768498280611884) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989319) (lf 1053959967663226966) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587504) (lf 7231790284410349322248) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283269) (lf 1053944574500093959) (lf 1044946177378304068) (lf 117110136283269)) (node (lf 7084346957107568115856) (lf 9150638997438796218412) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9002984002601856041108) (lf 1130507969201946632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986864191) (lf 8191237149027105013768) (lf 7986864191) (lf 7986864191))) (node (node (lf 6375596059) (lf 9150341751067296202780) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 136351522422886) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130500273559961622) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 7453367388276404027404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 7969903249436533407766) (lf 11074183301)) (node (lf 10920688686960707141640) (lf 8633913988392851816488) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99740291233317385855918090) (lf 1053954470105006156) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 1130512371275055172) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 1053934680841994280) (lf 1044953871946547238) (lf 1433735)) (node (lf 3288719399) (lf 837764094731173932) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 136347495727194) (lf 7583965263) (lf 7583965263)) (node (lf 2007251) (lf 1044917586049024008) (lf 2007251) (lf 2007251))) (node (node (lf 5972877333) (lf 112157031759883) (lf 8191327260602071187536) (lf 5972877333)) (node (lf 12550824099) (lf 105565196599360) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1130534357481406472) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 8781587002582412951560) (lf 3482023) (lf 3482023))) (node (node (lf 12953297041) (lf 98966516301852) (lf 12953297041) (lf 12953297041)) (node (lf 4362592305) (lf 9150548933142830039098) (lf 4362592305) (lf 4362592305)) (node (lf 6376087583) (lf 1130514567479771162) (lf 6376087583) (lf 6376087583)) (node (lf 3277119) (lf 1044917586854330388) (lf 3277119) (lf 3277119)))) (node (node (node (lf 756683911430455428) (lf 3359091) (lf 7453376403172240179226) (lf 756683911430455428)) (node (lf 1400875) (lf 8265060171711282511912) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 8634040113371674230868) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 1130522267282505802) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 94567328956460) (lf 8191264189316566958122) (lf 14026940557)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 131948912361572) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 6494001586253917896712) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897477251082) (lf 128649974726663) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135251876954262) (lf 963886880570130516) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769431) (lf 1103500665357533196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 864776897207730204) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 918839883811356736) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 1130525563267301412) (lf 15101321437) (lf 15101321437)) (node (lf 3195211) (lf 1044928581970771988) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 6272631657866327261206) (lf 1204357)) (node (lf 95119098552453) (lf 9150666010240467468316) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912925767) (lf 105559827890240) (lf 6912925767) (lf 6912925767)) (node (lf 1603345245797105700) (lf 1130514568553513002) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 112711552868493) (lf 3539325) (lf 7305793448880598712356) (lf 112711552868493)) (node (lf 1417261) (lf 1008898682219397160) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9150666041026793046100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317723713584) (lf 6051162634893771505672) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 128654941151338) (lf 7674728344649111994430) (lf 12013756563)) (node (lf 132503030849705) (lf 1053936877918961708) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486509076) (lf 1130484879457419272) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905574121688) (lf 7969786148149640167432) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10537361549) (lf 136348502524006) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 136351522422874) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866687700) (lf 1130514567077117972) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326247) (lf 8191048000041778364428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 8781442895090918227990) (lf 4630585349)) (node (lf 783718705347707014) (lf 918833291304992808) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973254153) (lf 9150639008433912496192) (lf 5973254153) (lf 5973254153)) (node (lf 136355549880488) (lf 999895882152001584) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 385055) (lf 774711497837576199) (lf 7674728331454972461094) (lf 385055)) (node (lf 95119232770189) (lf 963869287847215148) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1117010363385954390) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 7969660047360073564168) (lf 974965) (lf 974965))) (node (node (lf 954862087049461892) (lf 918839886160166976) (lf 8191327254005001420868) (lf 954862087049461892)) (node (lf 8855301943827497287824) (lf 954865387664212026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232775721031) (lf 1130512367248523272) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652350) (lf 7674737322161552801800) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302683) (lf 774704904525938716) (lf 1302683) (lf 1302683)) (node (lf 11732417495893935505438) (lf 7527136375461634375738) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 1130517865746268182) (lf 14832803997) (lf 14832803997)) (node (lf 3277107) (lf 8781541968785162420236) (lf 3277107) (lf 3277107)))) (node (node (node (lf 73735) (lf 3211631) (lf 1044949472826228758) (lf 73735)) (node (lf 97318121824393) (lf 7822284270745919422504) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206375243971) (lf 9150593979034708475980) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498218) (lf 1130525565414785092) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695919) (lf 1116985075625295912) (lf 7969786166841337839658) (lf 1695919)) (node (lf 4228243499) (lf 9150422824656682041388) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1080992560946430042) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 8191047997842755108872) (lf 2023635) (lf 2023635))) (node (node (lf 172041) (lf 116555078336523) (lf 1044957173836922968) (lf 172041)) (node (lf 134152566751380) (lf 1053947878001426496) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068439) (lf 1130485979237498892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 1044957168468213768) (lf 3195149) (lf 3195149))) (node (node (lf 105563720745104) (lf 1116991674104348700) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953567408) (lf 1080966172667232314) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162911) (lf 138004279803930) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 6493992585651732906004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368641532038) (lf 3506547) (lf 8191264180520473935898) (lf 92368641532038)) (node (lf 90067113590792198824411146) (lf 954855486019764264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920055308) (lf 116555078385748) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584210991) (lf 1130534361910591562) (lf 7584210991) (lf 7584210991))) (node (node (lf 1450129) (lf 102266662117434) (lf 7453340386469849055280) (lf 1450129)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1080992560946430054) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776339) (lf 123154362826848) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705065) (lf 116560312975444) (lf 8120705065) (lf 8120705065)) (node (lf 8120901719) (lf 138004279689228) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 1044916486805815308) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 8633995046589074866204) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7896161332227578953792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 1130507971215212582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375437) (lf 7453340371076686266388) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 7231871356900223533078) (lf 1335431)) (node (lf 810742502202319010) (lf 7527046293573482151976) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113263053914246) (lf 1008911876358930496) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029808365607) (lf 138004279935018) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552966797) (lf 3441023) (lf 8191291207615796346916) (lf 112711552966797)) (node (lf 33538124898341) (lf 1053934678895788072) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 1080981565830021206) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704491029) (lf 131953476067440) (lf 7969903271426765963326) (lf 5704491029)) (node (lf 132503030833321) (lf 94564845912108) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330785989) (lf 1130488177992351752) (lf 121510330785989) (lf 121510330785989)) (node (lf 25502318652) (lf 7231979435594699227144) (lf 25502318652) (lf 25502318652))) (node (node (lf 10537312397) (lf 1117021359777448042) (lf 10537312397) (lf 10537312397)) (node (lf 1126002723126591642) (lf 1080987067951743072) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136354476007636) (lf 1103503964429336596) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 7231871351402665394188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 22542605918217) (lf 1008905283852566568) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477229061658411016) (lf 8634031101774372962380) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 58830516477995) (lf 1130511271360757822) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 864783496492089384) (lf 7969885243834116915238) (lf 1187975)) (node (lf 130303739076749) (lf 98967590060076) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 123152013983834) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 5682272789415183171592) (lf 974931) (lf 974931))) (node (node (lf 5838659603) (lf 105562176782400) (lf 7969930297422576746566) (lf 5838659603)) (node (lf 1378133375235407890) (lf 102266661797946) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 103367511432038939215151126) (lf 1130517864806744072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 7674755336560062316552) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 864793389747929146) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 1044949472155140108) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1044957169407737878) (lf 1122439)) (node (lf 128104984289445) (lf 864783494143279144) (lf 128104984289445) (lf 128104984289445)) (node (lf 1053955576194228362) (lf 1117004865827799116) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175177963) (lf 1130514570432561222) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 98967590363180) (lf 7453367404769078444074) (lf 3288473613)) (node (lf 7449600047) (lf 8265006130714777223212) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1053965465221365856) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 7231862342004387381256) (lf 2056371) (lf 2056371))) (node (node (lf 1261056275651919880) (lf 117654589980683) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819259543) (lf 963882482523619404) (lf 12819259543) (lf 12819259543)) (node (lf 9076770979996205891734) (lf 1130494775330652172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507280) (lf 7896044218846057807900) (lf 123158188507280) (lf 123158188507280)) (node (lf 5033746499) (lf 1080966172667330618) (lf 5033746499) (lf 5033746499)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162439) (lf 7674584206371291693076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 3424633) (lf 6494001601647080685604) (lf 352267)) (node (lf 102816082665643) (lf 8634031081983163662376) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1008922871475208276) (lf 121509793849541) (lf 121509793849541)) (node (lf 110620845065368920025317422) (lf 138004280246352) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 112162266251275) (lf 7453376415266868084784) (lf 1812111379)) (node (lf 62125695672337) (lf 8634031084182186917932) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 137998105485324) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 6494019600652427411464) (lf 974951) (lf 974951))) (node (node (lf 837755303000948874) (lf 1117015861950873696) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 117659824504918) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1130488178797658132) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 6493929530858903093260) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 954868680964603968) (lf 6778626117) (lf 6778626117)) (node (lf 1013431976714764496) (lf 1130514568285077542) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490125) (lf 7969876226739257507860) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548875) (lf 3391829) (lf 7674755343157132083220) (lf 548875)) (node (lf 55528357404677) (lf 8855446047466539712540) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 8265105220901695832128) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 138004279902246) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 3219847) (lf 7453250307880231714852) (lf 1663115)) (node (lf 102816082649251) (lf 963862686079828008) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 1080980466318475348) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080995317913600174) (lf 138004280311896) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10134659219) (lf 123157383012448) (lf 8191264192615101841456) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 963864884968865836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 963886882651390098) (lf 138001460928574) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023639) (lf 7969759126551875895304) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 136348770959460) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576050203) (lf 1080981570393604182) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 1130496974890811412) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 6272586616372495335436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3375457) (lf 7231889371298733047830) (lf 1335443)) (node (lf 1368103) (lf 774711501595705384) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 105559962189888) (lf 5973270597) (lf 5973270597)) (node (lf 13208400242012121219110) (lf 1130511270421233712) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980775231620) (lf 98966515712007) (lf 7453277330577507614758) (lf 7527046286980775231620)) (node (lf 33538124849165) (lf 8855491090059883266088) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214727) (lf 8855446079352376918102) (lf 5302214727) (lf 5302214727)) (node (lf 132507057660081) (lf 5534689829625983565832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626117) (lf 102263910252602) (lf 7969885260326791331908) (lf 99516339626117)) (node (lf 132504104607913) (lf 1080958476085936172) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330671253) (lf 1103478674856214536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7453367386077380771848) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 7084306414808068325404) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 136351522422884) (lf 4362575901) (lf 4362575901)) (node (lf 1558297154224209946) (lf 1130493676490096662) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457325) (lf 7453277316283856453644) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 26940786647049) (lf 1116991674909655080) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 8855401037858544992332) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407546245347) (lf 1130525565012131902) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433739) (lf 92368037265448) (lf 7969930279830390702118) (lf 1433739)) (node (lf 1062946280693858444) (lf 7527109346167288709164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 6845923418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 7674521149379438624776) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 1080969472745799744) (lf 8191291228506517274698) (lf 963857191810515078)) (node (lf 1532083) (lf 918839889180065856) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 134705744773128) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 7969930263337716285448) (lf 3318163) (lf 3318163))) (node (node (lf 12953313437) (lf 963869286773473308) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 9150503897146556252218) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 1130511268944838682) (lf 6510338079) (lf 6510338079)) (node (lf 3309885) (lf 7453160227091591118868) (lf 3309885) (lf 3309885)))) (node (node (node (lf 139273) (lf 3482023) (lf 7453277323980437848090) (lf 139273)) (node (lf 1044928033423917192) (lf 7822338313941447966760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921869) (lf 963886874530332756) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 138004280164422) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 94564040146955) (lf 8781541985277836836906) (lf 9731940489)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 9150639026026098540640) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 8191093033839028895752) (lf 2007157) (lf 2007157))) (node (node (lf 50031738740763) (lf 9060515930) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465551376534) (lf 1053954475071193164) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426882133) (lf 1130512367516958732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 7896071240443822080028) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 7822338327135587500096) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818520) (lf 1130514568150859812) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408201) (lf 6494019607249497178132) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8191327227616722354196) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 1053928081826037788) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 8855401031261475225664) (lf 116561454579844) (lf 116561454579844)) (node (lf 128658095751330) (lf 1130511270018580522) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 8191147092427720228900) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 1053934678895706152) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 1117009263874326612) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 130857453920366) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 12080734308) (lf 1044953872617635888) (lf 10403111059)) (node (lf 106114751783085) (lf 9150548925446248644652) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623764) (lf 138004682154094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905708437736) (lf 7305703361494888349704) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478020865789331144716) (lf 128652189450342) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455803985946) (lf 12080431194) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 1130507970007253012) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3490145) (lf 7453277321781414592534) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150359772062875484200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973270537) (lf 1053947873035337792) (lf 5973270537) (lf 5973270537)) (node (lf 136355549880488) (lf 1130517867491098672) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 647185) (lf 85770967482396) (lf 7453340380972290916390) (lf 647185)) (node (lf 11068316686594672459788) (lf 864790096044884012) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731143) (lf 1080981565830103126) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919390896) (lf 7305577260705321746440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810733704834072708) (lf 1053944574500093963) (lf 7969930296323065118788) (lf 810733704834072708)) (node (lf 8855301943827497320616) (lf 9150666019036560490540) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9003002017000365523092) (lf 1103489669972656136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986733119) (lf 1044942874816839688) (lf 7986733119) (lf 7986733119))) (node (node (lf 4228112407) (lf 810742501396021276) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 1080992565509881962) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 1130507970141470742) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8781532961585907662860) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3506539) (lf 8191264178321450680342) (lf 13221666949)) (node (lf 97318121824421) (lf 8855274917277769089064) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233317385788735498) (lf 1080976068271882316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1130514570298343492) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 1053934678895296523) (lf 1071984265803972646) (lf 1695879)) (node (lf 4228259887) (lf 837764095402262572) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 128649974825050) (lf 6510223437) (lf 6510223437)) (node (lf 2007219) (lf 7305604282303086018568) (lf 2007219) (lf 2007219))) (node (node (lf 188425) (lf 112159515000908) (lf 1044953874765119568) (lf 188425)) (node (lf 12550824083) (lf 1008911881727639616) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 666609718516678668) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 8191327221019652587528) (lf 3514795) (lf 3514795))) (node (node (lf 15100780689) (lf 98966516318236) (lf 15100780689) (lf 15100780689)) (node (lf 4362575921) (lf 102261293006906) (lf 4362575921) (lf 4362575921)) (node (lf 6376054815) (lf 1130517866014703642) (lf 6376054815) (lf 6376054815)) (node (lf 3309887) (lf 8781325800401094754324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 8191246166121964421146) (lf 79174032212100)) (node (lf 58827831877675) (lf 918826689671823400) (lf 58827831877675) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 8855401042256591503444) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211051) (lf 999910175803162698) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187977) (lf 1053936880133685292) (lf 1044946175633473578) (lf 1187977)) (node (lf 16040452263) (lf 918828888695078956) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 136347495743588) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 128652189450330) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135252682260630) (lf 116560312877140) (lf 135252682260630) (lf 135252682260630)) (node (lf 6510288983) (lf 1103503963892465676) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 8855301932278463594524) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8633995066380284166208) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1130534359360454692) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 7231916391796985692180) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 6493992586751244533782) (lf 1335429)) (node (lf 99517145063557) (lf 810742502201327656) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 1053947873035239488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 1130517867088445482) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3359103) (lf 7674728330355460833316) (lf 95118293049477)) (node (lf 26941055131685) (lf 1008898682353614888) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 117654455795798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792661942320) (lf 6272523563778688778248) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7748434236364146507923) (lf 128654940913675) (lf 7453376422963449479230) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1080958476085837868) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237843) (lf 1103464381204840456) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056427) (lf 8191147077034557440008) (lf 2056427) (lf 2056427))) (node (node (lf 14832345243) (lf 136347495743499) (lf 14832345243) (lf 14832345243)) (node (lf 1126004372998078634) (lf 123157382725728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117015867454570708) (lf 1103496267847827476) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522857) (lf 8781343810401557757964) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7453340372176197894166) (lf 1409392645)) (node (lf 1384489) (lf 954862088324022312) (lf 1384489) (lf 1384489)) (node (lf 5973352457) (lf 9150666030031676768320) (lf 5973352457) (lf 5973352457)) (node (lf 136355549880488) (lf 1130525564072607792) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 647199) (lf 774711504212951080) (lf 7969876236634862157862) (lf 647199)) (node (lf 130303739125925) (lf 98967589961772) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 8855491115348650704982) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 8191020976244990836744) (lf 958563) (lf 958563))) (node (node (lf 7822230220957683957892) (lf 954868683179196480) (lf 1044953873959813188) (lf 7822230220957683957892)) (node (lf 8855301943827363070096) (lf 963872586918969402) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 48934106488855) (lf 1103492968507588616) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640521278) (lf 7969885227341442498568) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302679) (lf 774704904660156444) (lf 1302679) (lf 1302679)) (node (lf 12953575611) (lf 7822284280641524072506) (lf 12953575611) (lf 12953575611)) (node (lf 14832738461) (lf 1130525562327777302) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 7674755338759085572108) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3244399) (lf 8781587010278994346006) (lf 188423)) (node (lf 128104984289447) (lf 7896071247040891846696) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509461699) (lf 112157031956556) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234301610) (lf 134705745264708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581133446) (lf 1116985075893731368) (lf 7453340383171314171946) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 7527136367765052981292) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 1117021358502264922) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603))) (node (node (lf 5972860937) (lf 1117009264881107028) (lf 8781650096957661364312) (lf 5972860937)) (node (lf 1098977826827436180) (lf 1080969475765698624) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1103466580496564236) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 8781650052977196253192) (lf 3244301) (lf 3244301))) (node (node (lf 123155906789520) (lf 7084387479601361141788) (lf 123155906789520) (lf 123155906789520)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 1130534358689366042) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473729) (lf 7231862348601457147924) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1044946174559731738) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8265096200508301541416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1053958868151517268) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 1130522267685158992) (lf 7449960551) (lf 7449960551))) (node (node (lf 1712273) (lf 105565196968000) (lf 7305793455477668479024) (lf 1712273)) (node (lf 35737416605737) (lf 954857685043019820) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1117021358502264934) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 7969741112153366380552) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 123154362843232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 991297) (lf 1053958873117704276) (lf 991297) (lf 991297)) (node (lf 6510288981) (lf 1103512759985618956) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 8781316788803793485836) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 8634031075386093895708) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 954868680159297600) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1130511269750145062) (lf 15101305049) (lf 15101305049)) (node (lf 3391821) (lf 7305793440084505690132) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 7453232285785140805654) (lf 1597575)) (node (lf 774711505958748292) (lf 7822194198753371848744) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117661100425350) (lf 1008911876493148224) (lf 117661100425350) (lf 117661100425350)) (node (lf 65428391780423) (lf 1071950177655177258) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 1044957170347261988) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1116985074618499112) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1117010363385856086) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 7453115184498247565320) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981046450943836164) (lf 136351522545784) (lf 8191264200311683235902) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 1053936877919043628) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 7305766411889671651336) (lf 2056429) (lf 2056429))) (node (node (lf 14832345237) (lf 1117024658043895920) (lf 14832345237) (lf 14832345237)) (node (lf 4362575931) (lf 1117015864970772576) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 134705744871444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7453232280287582666764) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 7969876227838769135638) (lf 9463472261)) (node (lf 3288670247) (lf 98967321608232) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130512370872401982) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 954855489039663144) (lf 7674755353052736733222) (lf 1302673)) (node (lf 792728653582860428) (lf 1053941280394788908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 123152148201562) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 105562445217856) (lf 1044949476047454278) (lf 5838725143)) (node (lf 1482931) (lf 102266661814330) (lf 1482931) (lf 1482931)) (node (lf 122610110882003) (lf 1103500665089097736) (lf 122610110882003) (lf 122610110882003)) (node (lf 3219847) (lf 7969903241739952013320) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 837768497206870044) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 864793389882146874) (lf 12953575583) (lf 12953575583)) (node (lf 6510338139) (lf 1130494776270176282) (lf 6510338139) (lf 6510338139)) (node (lf 3326265) (lf 8191327223218675843084) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1237127) (lf 3375473) (lf 8781650060673777647638) (lf 1237127)) (node (lf 128104447385737) (lf 864783494277496872) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053954476615417994) (lf 1053954470105104460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726093) (lf 1130517868967493702) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957261) (lf 864785690750451719) (lf 7674728333653995716650) (lf 5435957261)) (node (lf 11879702699) (lf 864785693166534700) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 1080987063388242016) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1053959969877868630) (lf 1269787) (lf 1269787)) (node (lf 12013854871) (lf 112162266366028) (lf 12013854871) (lf 12013854871)) (node (lf 9076798001593970114710) (lf 1130496974353940492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 123158188490896) (lf 837755299309240348) (lf 123158188490896) (lf 123158188490896)) (node (lf 5570650179) (lf 1116994970223165498) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926440472734) (lf 1130507971080994852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211591) (lf 8191093040436098662420) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 3449251) (lf 7453232293481722200100) (lf 614411)) (node (lf 129204361732267) (lf 8855392010868080934952) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871749) (lf 1008922871609426004) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 1130534362313244752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 116560312827911) (lf 7674737344151785357360) (lf 3422724115)) (node (lf 62126769446953) (lf 8855392013067104190508) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916739) (lf 137999045009434) (lf 14295916739) (lf 14295916739)) (node (lf 974935) (lf 7231889363602151653384) (lf 974935) (lf 974935))) (node (node (lf 837756402512576650) (lf 1117015862219309152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399019) (lf 1008923976355545174) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 1130493676355878932) (lf 729173) (lf 729173)) (node (lf 3440925) (lf 7231799293808627335180) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 85768618590236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778691653) (lf 8634031095177303195712) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 1130517866820010022) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 8191237155624174780436) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p42654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da492f51b5810e46d292fc057028214cc0a9925f0bad1da61e387690e761edc1bd81532469496638c808302fe04240a58da2959736ec02b81b901621c6436e86c90b922b2c2cf8dd7010605fc92c8015004e03ec0848e211b4605041aa876904461cec6f7878503ca00f4104476f80ae1c641e282c905da0504704876f03ce49b6114926b8e8e1e4a582c39f0e392b2e2df85c90b7606e45838d0f0e321c5c36d86d11cea021c8ea92590abe38845828acb1616180c31f88470ea222249358dd702f605fc014846101aa07441e2526b870a1c72934c3c524cf0bb41b65265a49a111439c863f24c7226c424c88d109149763c980b90e8e1d8a92bc71924ad496638c8717044b0ba414740b3a30e3a32058c719016602d40d380b11bae06a46dd822524ba49941e287ab06c20f4c39d8e091c761e2c114926324b2078471088b723d908960588dd7035236ec02f8237044a0d84704823b048637bc6a6804d2481089611b86dd0d92499c1aa821d843a005c11252678e321b743648357156e059c55640b1834e02c40558719010605ec0bf81930302065400a810f1b4635e46dd8037011a1d5439f87ad24ca08dc0a480731a9949960d380b501561c6492e83c5078e0f4c1808e3aa4b7020c92b52598e32069c11b925d078a0f1c05a80b101561c5c18087ab0f5a1cec39f878b0eaa496c064828f24b2388474684b7097a39fc73a92631c120d846dd81a91bae05ec0c981951b4635e423380370121498e05a80b324c3079c114525b834e496c6eb81a9035a36ec74685e1230e151c2a98e7f1d1210ac734525b834e020c92d92590bba3a3292ec1a7016a02cc05880ab0e32031c06a82ed05c60ba492c8e091c76388474681e70bc21774114878b0f1a1cec39f87ab0f360c0413a925d1bae05fc08781091b76368c0a6925f8be23a2292ec6d10d9206a40b38dbb0a8e1c441bb8b18a4b71c640e8817aa4b31c640d881ad1b76375c92bc10f02fd4956180925381721eac442875aa4a31c5c07283010f561cec3ad80b9093e1284925524f808e027a926c717095a12a4925ce6923aa39d2039c05d00e5492636886c90e1d491e03082ed03da08d2922c89f10cb1a543a6c74d10c948d637b9234a48748fc6eb524181de01b291fc719247b020c0bf5211898217f2583cb07164648442c48e88a46f1b74368836ca423158491b4b07a4222c1c74685f10da21b243884b0796221b4436485c9160e48ee2c78710a4232c4458d85bf24223a3291cc7190e2e0bc434680d3078948de1d68b1d0dfa1c5c58f8677246b1cd4919c8970ea221e438552318e3e1c5c1de83270d5a1acc917c4b90d19479e2c184d723cd48b6378858d0e2148ae0fb81f90dc91d3e3a78882a4531bc439452278df21c2a912c1650315488e37b8736a4431c2c374874b10f5222e379888aa43f1d4490ec8890e394826315832c8a771c0420a853a91170cfc1aa45e98e3a17a4904888aa4371c1490352198bce485e414874b8e96222c38e5211875a16ec9088751112e1cdc37e8b1ca42b482c2f35211963616ec41385e7163648442bb8af8a423175c38392111635484e8dc802ca4231bc42b085830e222c8a907c6ef09fa1634095852aa41b1794905c8072413223441452078dde1c42438c8710d89206627386ae8eff1dfc404c87f10111dee40c88990ef5481625b920381ee035a3b9c74f0ee5480640291ff913220628fec819113221e28fdc0f5065947e6402880f9132203a8fbc71907320e6c1a6828ca3eb0cac18b80d6a3e7009c014860ea3e307f4175828ca3df1b64365917ca3db0ba414551eb85ce0a328f4c7330d26225c44c885ea3cf1c2c2f284f390fa21fc41544eb89d6030c27951e58dda159427b850ca3c70054014840aa3c3013c20841f183e207bc1ce51df87320e7404281ef05d20a322a7c5530a9e045a8ecc5ad23b1477602e825f00e5476e2d791d983b2075c0dc83d4a3af0d44085812ea3230fac8c851d5810e12ec1f58460a3a71bcc1a951d1820e04ba8e7c12f004e08828e6c30523971e2c8e4c8850f550e7638c839ca38f030c06981d6a38b10ac79d51c380c610723b6c8590ed947061a08352a37f0324067802ca37b1bac30d91bb8e3a20dc43f888ea37307c40f986e4a36f018c25d841aa36b12f423051b381de06dc0ea51b1898a035a8d7c5af092d46b636986df0ab546ae24f84daa35316fc2f451a781de06dc0eb51a581de468e02e806ea343461c8c6519f820e04c20efc5af093507660ef80bf03b1467633387288e2b1bbc38a519b8be6466625b84f0a32f0174078825b00e1465602e825f00e1464e172868aa323021c25d8458a31f17e4394518d9a72167c6a245ed8376075c2f68728a307021c1f29182a31712d42edc06307c610722ebc5db01a6175a8c4c05d01e601c28c3c1bb0be612dc2ee518580ba03cc037518388ee12cc22c5181896a106a8bfc6db0d9a45f62db8728a2f7110c2d191798e3a20648bbc899111145d60fa828aa2e721ec41ac88d106945c6154871d0f4e219c448516f8db61b348b6c66722d716bc3945169888616a28b3c899112d2b9660083a515fd27be1d383a915c926ee4f783a51375459627f85010059458e17d8698a2c316f427d85a2a2b715ac267915aa2bf0bec154470b8dd21c2a8aec4d109ae31528adc4150871) (q (ReplayFast.packedGroup 6 0x28ac06b863b096635a26bac2451aea356c8cac04323294b0607284a5258d1ec63d880b8a54706a46ac88e90326052c6a9529d878e0b5c03e80610e3e1c5c14d80dd253a369c45b8a2b14464a8c33785cd145a36dc90286ae9b4f0184960824501de369c962c04300e14a8e38b8a2b116a19e492a529d81ba0a6c1e382d700fa018402b929d02be06a496f824b048a4a8c07b80ef2592129469e52a385360f1c03e87172546035c009808711de18ec0368d38a54706a402b849d02964a8c96584b525914a8e0368041008635fa94ec0dd00c24a7496f824b254634746de80ef00864b1296fc3c70e3e1c5c45b8a2b0cde19e451680030d5e481495e529d878e1b74364923f11d2064c00a8027030207341aa806d04364a7494cc0dd00724a6496ec08d06024b6e3aa92d9910e1eb296bc36125ae36b2955c8e903264aaa96bc14b029e362c69492d5808201ca969c0870966035a94bc1b9252d4b4643b876aa59f07b4966c06104694ae60308070a5671dac43b875ea52f0bb4074929703da0124040927900c202c438c83c501ae0f1c1b0928725660a5495c823704694b2e02b849d0e2e1b6c3688d351a4a4b2425984b7234234e42af8d450c7614e464d52c985a24ad469e92c781721a443d8c763060e1d1e3a387b0a58b08dc6e1824b00e23472961c24b1a394b061258d18a5731c7c38c871725724a9495792bd230e12f435792c1035236d46d986910c762f840b38cd4a5831c5c6e78dcd0d2218ec55392bf84a6375295ed2bd1ba606c46d252bd835206b46db52b9a57236b495e825125754af603080712577053c69452b9a56e12740f680610006038495c8d2504a208d295cc0e1257209441298d48a5730384030871700e2347495a84b3234234e431d8a8e80070b4438b830124aa1eac001805700b61cec6d58db10f32475413b863b1b654ade03d807d1b814ad607280e11a794ace0f680490dba1b24954835504454a5e176808124f202c438f86dd0d920b041b0835301d24a5c38b8abf256319dc55e52af9b8606a46d652a59b8206a46d552978e3e0b0495492ad252e4a92956cdad2557052c6c552a981020674927529781020a5c6d59297013e011c94a52a58e3e0b040408da7254a027c0ce929ca54f1fb422552a5808e4a760a58d7ea5374a7401f929aa54709146e152a18a72050294fc8590eed4a7611b806101d201b494dd2991bba092c68f5299848a09246945297833a4a560a58d86a52706e406b4a4b8e3209bc33b8a4aa5071c5c5158677145149e638c8717252502c638f87190e2e02c493c8081250649cc176925105824a4e0fa8292a4e74a0c6f78e0904764a0c6f78e0903c6016405882950e3e1c6493980ab016a069c9288e3b05820ba41e29291878e4a02939d27324a238ea939d2831bde38240f19279010202c438f87190e2e0bd416082e90526005c01382711bae01ec939928d01ca038473f91851a994a3e2ac8146a4e71c64174871724f20204149801d24e6127492680d7038a3a32946c2cd25170164944d23b01714a163c78228a50706e493c80b1057238ec9418d4d00aa0ad471082cb24e60a5438c9289078a0bb4704824124c21e2c39d9284a51349e49438dd701620ae471d92831a9a038402a82b51c420b2c03e808124e60a541e383bd0ed2092c94280d70e7612743c5925524c206a470483611b754a1e0ca88e8a50b092c07087ab06020f1c0ea819d02aa368a941d27900920174939806ea5030c048e58228a4ff22143c5527d80ba01b293dc8870ee949e60589277a4a249d638f87190e2e0b0c163808505d249ba939c0b10e3e1c6438b80bb017e03041e2831f01d20b0c938c2c724df07bc14940b18ede388405892511c760a6c6bc80e90ede38849288e3b01620a6c6bc8081052e37bc0248769013e06746d1804902aa01bc6a6526d8e2e4754240847b1cd2396c2128e7e8fbb22143ee526581721dd492fc8870eb949460dc871905c6490e1e983c4a47749b43b14acd807e01c2474c71911cb020c0bd47698dba1b4402f806106d909c60df923e816309c405882370ed208746f7824507a638ea3b4c0b1046e1b74364835306aa013410f81ed1c1208fc1218d4d232e38ea138c1b90e320f1405882ed05c6382411f8e3a816302c43b78e2100fa1c6438b86d10d921da44718b15159a09cc13881b911d20f1456d80c101aa0bb41718e091c7608a43c787430ebe239458181dd06ee48ec58c48e591ca238c29985e11d1a493492180b891d323a43b7925f1c4123a66dd83bd078e1dbc71087190ed22b3438b8b1504e2239447488e3016201f436d86d107a638ec9288e7f230e03dc74680d7096a39a42af853916051da63b787691c411dbe38c8717044b021411247698ede1da492fc3c706c2382402c81e705a608a43c5873b0f560f4c71d830101b2017c71d924381ba03846bc8d4d160f00fc0374acb88f611723b7c769037202c458387190e2e0eb41e28361018e035416482e305d2382492b8e3b1c4201640f382291bae01f43c6878f0e7e1d0c3cd875f04ee180c3b78e8d249a167c05c8e7501ca037422e8e7f08f635e23b7ce0900b2499405c918701ca39fa3b4c1b901621c646dd8acb1d1a1da41e280d505d2178471085330ede03ec0809242a4b3461c73f476995963a346dd81b901620eb492c8dd70202) (ReplayFast.packedGroup 6 0xc0588e830e22129425884af1cbe461c7324e8391da017c36d86d101b2039407080dd1ad634448c392f300de469c00a85fb251d1c4693a8d5500fa000495d81c111da02c400182d1046e1c6438880c101860f1497581d3053617749734711a4ea355400081c111da000c11b80b10e3e1c443578b270536359c6ac8d6b0d2210b450892f31a212c9e38b8b250cde2c9a388c07d2576070447682d10db61b44364918725ce0a6c58992eb25fa1c442ac8b29161217242b88e82a5cf01f46ae8d591ae24b9c05452eb85a21c6438b8b1315a22c9433792569aab000495d81c111da02c400182d1046e35549708df11b82384469284af01c210b421784291c2e386470791831c2a03dc8c392fd25d6386c2cf896aa5fb07042fd83bd03b94bee3ad88850ea54b8638c8717010a0ba414792e124e9355602f87190e2e355404282e9051e0a4c93a801725ef039c0374d5580024aec0e088ed0162000c16882370e3e4adc6f88dc11c2212bc6aa80f325e64bdc50886ad04be0b046ed81e304561e2c39d87ab25f2357c06e82a506094be6040803f013d4bde16882370e3e1c5c70e825f0582376c0f1822b0f1e1d0c3af92f525ee19bc50752f782c2059405c82fd16254bd638c87170cde2f6a508c71919a22f740b28a10a5e7017c03792f18e4200fc02081a49aab02c470884af038223b495b80012576017c00182d1046e1c7c38c86af1c2e03943488cd117ba495c21280c11aaa383a565c4b315954bbe25584af1cb94bb63a1816725c51d2605c87490ec94bae0e088ed1b824adc02f80d7096e4ba61168e1b25cf1e3c0d692e58e864b8e3af80b8a5c3020438c871705d20a3c15a8262a5bf21dc3f05257838223b438c83c5078e0c243d5873b0eb61e2c05c822d24ad4b5e3c988250fc54b1638c871719ea2f741378304a577016402d8df8a4af059c6df48b783c20a4a054c1e70455000e00080b1116e000c06c92bb00be2c1c6f981c125be382c0f388ed1b860364054808105b608dc69480e31c5e461c1318e370092495c39f878d2589495e04092a30f361fb492b8acb1c5a18ec2cf8277089a0a54964c46301452b2e040871715954aee6d692bb116e000c06c92c780ba2c1a960c26f17b94aae1ee8539082d000e45b808101624a8c0008df305b6016411b8003034e06fc6e1807b258d000e45b8081000237cc05892d725be382c97080cd01aa000c96092c88007079c95182db00b208dc38b88ed1b86000c11586231c5247549558e2d017218ec3ae873f0fda4a5c71b859f089e0f5c20e400391da370c95182db00b21e3c3a1875f017206b471b9187000638ba970c0011be602c445b92df1c16079c04092d725460b6c02c82370e321c5c36e86d10ed203a41b6822901ae23b43c78dc30e861d7c05c81ad1c6e130425e8e291c5a188c31d8bdb02ce333a96fc0810e321c5c174828f056a0a4c00b801d01d201bc13152d78e321c5c03d807d1b86382c91f82e92597009c14952c9a5460b6c02c8237258f02e43af87430f1e4b1602c87190e2e08a493081e11c160ba414952c1a50e4aba955c8ed1b8606b471b92978aa617826aac04500dd22de00080b1037222dc7178df324ea1dbc70581e705b608dc02c82290f1e1d0c3af878d0e7e1fb436e86d11aaa4a5c1b652a38e2e12ac25792999c5a4754714529791da370c02f92750ede382c6b08079230e03dc71b84b10172036c6949257252e0ef406b801323094a5e476872123664a940d25257896212cc25a8e2d1c5235d631d83dd0b3e113a6aad23711da370c0d691871c6d22de6f992750ede382c0f382db046e0164114878f0e861d7c6b0807901be129405c81a7246e23b46e181ad116e38da476c08324ad22de02c8079094a0b6c3c787430ebe037c05c81a70f1a1cfc3f68003097a13047168e290c76119c1ee844a800717742f085f10aa638cc2158e28800302c438c82ed252e49d445b8d750006069c1e28361000236b495592ae80030f1c0d380ab05ae01f411b80611aaa0a6c47683010f561eb439d873f0f321d5494c918701ee4af406b88e9032612cc0c0808d000200dc13b863b1b294a660d3871f0d5e2c9c3488db51cfa06a412982591b9e37a4474818125312c9e38b8b270cee2caa6aac1a725463552001c0b11aea22dc11b929724ea1dbc17680610e3206e41e283c706c24b140018d5525820a5c6ad8251029e3442960cd5500ae0b5c03e87170db61b4447692c11ad6461c07b8d7101ae12cc25a8d691ace157c31d85391615000e1e3829b0006127425284b111da035c07b81d30bba39e2476c71711de19dc47652c59b5a053c69492ad254b01048d2400380fa0a6c06e8002a52b47547324d75916e4a5c93a876f0162382c6af8d7501ba01e411b82ed0e3206e496283c5078e0d846d58003029e0a9469282511bb535d694b92750ede069c1b08dab254a23a40c99294916f4a5c93a876f00c222dc1b08dab029e34940778d74a58b12942588e17230e386a94ec0fb020209c46e04d75829601b40208d86949f37248ea8dcc916f4b5c058929724ea1dbc17680610e3e1c6438b81b9078a0d8494e8d55116e0a5c6ad8d750d5e35ac34891891a22092c553826f149d462607792c49aeb053c6888043231122de02b83c705ae01f495192c11ad603dc45b824b1aea344245bc717116e))) (q (ReplayFast.packedGroup 6 0x1c6438b8711000509ce6fe86231cb9000e13981c111da02c400092b710ae174430e85c71bfa19dc0014755a5b6024239dc8870ea91886929830480070004001873b0162381c33886208e77039406e8dff15963572310c0b100021c5c8ea8df9095e4aec00182d1046e1c7c41183050f561cec3108b1519aa49d456586ae90471c5c8ea8df9052e0a6c6ec8d5d04be2b2c691842d1bfd171e0588001038223b413985d10c3a215c95b8003046e171c058862303ce016400182d1046e39744118d550cee02c2411c0b10c46399c00182d1046e1c7c14b829b1bca359c12f8acb0d5e397c95a84a50d2219dc02c87190e2e33545f081670e8702e439fc75f0c3f1d0c3c792608c3b1c5c6df8dcd0c4647546e445d190ae070447692b704e6000c00080b10e421c7c38b863b0ba236fc3118dd51b921d446e9861d052e36f412f8d1d0ce2187c3578cd50b9216fc65b8ce50a9617f230fc05f096a462c2108dc70a9610d46e8461d83ce016472745d18162215c0e08273000600041d6861d11da4adc31d85d11c0a1d446fc861f1a0618ec38f87190e2e4a9c14c838515a60b041098b408ba312ac02f82d10e421c7c38b86db0d9206b42cf867119aa1abc66485d11bf212d48c584211bee152c1ff8b068ba31c5c4b683dd082a113c3f6873f0eba208c05c85d101b203842f18d2325e6469a310c75b0f3209dc13c81e502ce376405c825f01c2348a30ec0b110ae070447692b704e6000c1d686210c4618747418299254e34243a88d0c90db1b1438e917710d94a9e92b8736a51f1ba491192578e3a45dc44b51cda2ce20ca8d0ce5f0ea239e2741c1e700b218ec727c2d1046e355267ac79b0e7e1e34930461d84e602c430e885703ce016431d81c111da4adc00182d1046e1c7c38c87170b3e2f4c338838519aa1ab43158cd719921ba467a8d5584ee1e6c39f878d045133d614b8b27a3761852447c88f0e392c1e2948c7690af070447692b704e602c400182d1046e000438b8df11b8201643118e1123aa1d445838e151c3612ac0d6859f01721d743af873f0e861fb43c782290e2e188c70891d51c2a12ac0068677089d0bf6024809e84e7070447680b100060b4411b80010e2e09cc8ea875105fa215c6f88e1b1b823854258807f160e01640e0875125d12c1658280b8960f017c06c80e101ba34945838d5e960b1d7c3a1878f0459215e38c87170e230214174828f25c249d402f803f25ed0bf60e082730ea223b4058800305a208dc00082fd0b8e18ec42a8dbf0e22381242ac07d00b2079c05482770f1a214e443879a8e2302c40008237000609cc2e3863b0e2e167c66745c780fa07043a8871723aa23b402f8dcd1bfa39c40d681e709624a3406c80e101ba34e45838d6885fb01f43a8871723aa23b41688237052a0a5c14d87110d1e1a4417d82fd0b8e37346fe8e71035a016405484b124b9171e11b8717095618ec42a85c700b2214c4b645c7846e12ac31d885500fa1c5c97380810b8e1d0c3c780a91bfe36fc6ec80ed096a167c02484f110ae305a2e3c0810e2e1d7c05c81ad0b8e17346de8dcf1982305c02480ed10af074404f485580fa35c46f68e051cf20204024805901da028c054846309161e3472a873f07b64a9a388c75111da0b4411b8711095618ec33e88570e861e3c42a8e05131301640544855846e1c5c4c48ccf0152214e2cf8dbe8e230a6c14b829500fa1d4438b91d511da0b446b48dcd1bfa379c73880590152012425881ad0f1a1e3c39f87430eea1d7c42b80b90cfa039413787111cd51d4626092968e23020438b91d511da373407684b5013e4a5c0c08e71035a05a407e92a91b2909ce0e088ed0162000c168823700021c7c6aa8711010209cc14a82970532214c3a886ad0d5e03b456588550c7639746f3804904be028c69c848b0852393a42ad2ef00fa4aec38b867d19d6215442b873f0e861fb43c780a91bf237f41ee844b07fa46f2429c297052a01f495d82d1046e1c5c34892f505fa09bc66788530ce603b45658b050172059c2e691871ba52c16040807d25761d743af873f0e861fb43c780a91bf237f46ec83dd08960124964485380fa4aec6ff8e5f1b9e02a425792ed0f1d1d4638c8717258233d2139c7111aaa01f400092bb038223b4058800305a208dc38f82731b7e079c054878b0f1a1cec39f87ab0f3609dc31d8dcd15961abc6e780e50d224b12139c71f1aaa09b413982c104021c4403e8001257602c400182d1046e1d443578853160a2c9c3488dff03ce02a43c6873f0f3619bc13b4b278102070447682d10e321c5c5088cf519a22f7404992f3013a19e495a845d01aa495a582c07d0e3239ac9778dfd01ca1a440f3928d19a2059c5ee47518e3e3554136827305820804388807d00024aec0e088ed0162000c1688237075a03b456592ef0ea2214c6fe81e701521e3439f879b04ee19bc50892f3164d214e38c87170c762f6c6678ceb070a05948de8a0f07fa027462f47518e3e09b416082d1046e1c6438b868f0d5a18ac12f8b270c762f6c6678ceb19ee19f42cf86eb10a6488c39d88970f561d44181888916092c9e6fe8d39015203848e642738e22355403e8001038223b4001823701621c7c38c871716262b445928b2704e618ec33c86af01da2b2c6fe8dcd02ce059494689b701c24bcc8d047118382) (q (ReplayFast.packedGroup 6 0xdac0db81072482051c68e815b1ba2151c6e985bf153207442c5919e86170e3c38b80af14861b74364835506a6013408c8719149a2a3c46788cd1196234492881b9116e4b6408392411b86051c68e83bd06c2056c0708dbf1ba20b3418585470f26374c6d388250b9633d63b180b8871f1c5c0578a430dba1b241aa81190e32293453083af125e49440dc88b7078a4b641b080c105920ba46e18dbf03aa37041c7819d05363562497cdc511da36ba477cd7d1a3a010492048b79b4a4b646bd4807902e20c4450433b911a201a057c0af25d60cea3ccc79923920c0219dc33b015e1b74368823306d122263488be08f831c5c38c8ad3075e2b8a1c7c0591b824adc0f38d54867702bc1c7833b11121f046df48899b8a222438b871924f222dc56983af07aa2b8a45bc71f257e0b023e0c2270f81222638f8717010a020416188ee8f8302bc388c6dd0da20da2185c0590e2e1c649308229116e3702057c38f000648e41c7833b0f82370c1858dbf059a016405792750102000c94d87170e320f1c3b480e90372035c25f84b91b9a373c03f80e50e220c046e087af052621dc0f09284861702bc93a8081253649e418547c1a5361b7436887170e32020c47692d904e2009c1b6829306164ab21c7d25125d61b7436892f686771c5c38c833b071e222494d87c1037e0f141938be117b61a1494147c191120a543b7838f0e321c5c19d892f125a37043e08dbf05a6079c67a827a8f831b2436e87170e321f02444c38f06761b2436e86d10e2e1c641b487c1849e0d4c5a0438f871e4bac19d838f0e2e1c646e28dc307aa0f345e0448b8e3e138c357438f852a1dbc1c78dc11b860a5c14d8dbd1ab20124245438f852a1dbc47692d924624ab219dc38f06760a543b792a88917487c6be8155234a347219dc33b0f82226444483a1091533fe37f85c30e6d122e67f871c871f0e3c6e2848b071e37144768daf0212052c6c752f39c8212ac725448b836a48fa1c7d2f3075a1b74368838f11da0daa1c7c2950e2e1c646e0848b010a0784148433b87420e3c1d692f307220cec975848b852a1c5c38c8dc1010a0a441478017005607bc0fa80c101aa0b2416f82eb08c236f46df8dc31bae37341528059045201fc2558d590f26028c41284630ec61fc422583db1b8e122c6e780e5076602e2979c3ad25e64be436e86d1257e0da297cc6dd0da236f414b8dc325ef0da412b8dd4a5e70eb4975c8ed25931b74368836a871f0e841c7826d25924bac9548d1d25da356414f829b1b7a096c6e152ed807e039c8d152eb852a371469692eb1aca039c0ca92f8a5d70a7c14d8ddf04b6388a964c7192592371404188ed1b5e4ba60da92e782fe04240a48d8e91db06f447652c984da1c6494d92a9259206e41e252c987a60a546e1829b1ab2487c0aa8d7ca55306fc96c88ed24624944956529b85e20b8c00152838ce202c2918c1bf11da1b7436887170e320bd400182f1078a0db434292872462094c2e3521f81d24aa244bd21f0f811ec644c889724451dae057876b01621ec4941518d9b8218ec6e647b185ea1dac00080af23191dae05787b10ed6463611f8245049637646918a23808601ca45ad18d1a391dae3b7876b0da21b7417887190f620db447692b711e20f141e380af0e2e286451188b50d1a127425f84b9098a369c92a80e51cf239ac2cf8dce9b4f059c2e68dd28f630bc43b580af0ed21dbc36887170db60d84342868d046a1a3c24e84c30972131401381ed0abe09c495b92bd0f62288c5108a290b92105473247b18e320d8417a83c5078e369c94d8057048a376c6ad8de90596037c3d8529d96321724587476b85e21c5c069868c815f1dbc18582f500060bc43b486dd0da21c5c38c836d03820f141e380af09861a32057c8ed256e23c411b92bb0ed6036405780dd01ca4a7495080c9097e12e426292b51bfe35ac6e78e791cd6397c930803f01460f742cf879308c620943f88448a5431c5c346529d9abe385c0408e1d8972035a478c2cb059a37c23b5d2bb11da4adc11b83010f5e21dc3c7876b1c3a49846df87170d1a4b2426288f09c3b4aec11b8df10452078c70e825f1bb51dae11b83010f5e21dc3c792bb256e0bd438b82690ed649846928e110d0a1a7468cc42d1c2d1dae95d87171b7e37e4691876b0d1e1a2424e84c524aa23c60d68e048ed710b46ff80f70d3a12e447880d686170bd400182f1046e1c5c91c83c706c21a14346868f24621a7426184c504a6096495a8d1906161ebc43b87410ed64a7416592e6a53b015c70d8e11253a06c495052e780ae0bc438b868d098a130c25f807d25924af40d882711cca35146f68e7101f6079401983dd001d34666da8db1085a3462970c0e725f14b660848270a49f02fc062924ea5931c5c342868d0d1e12743d852c58172497c3cd4d03910a1e622e3cd030b8e357a8eec04323b94b0638b8e1523aa3842959c05905a21d0a946c08505d21c6438b829303c24a328bbc71708ba208c231802f011d3a0e0f38623045d393e02c9261045a188c7084e0790ee1e3a681c2a50536376a672c717095612bc6fe91d51bf132de02b80b925660502583c66f061125b607b85fb03b9215e1f2849a90471c5c04391d508ba359c23d8e5e8e23079c02c8d548ba31e6c96c83048b8f0a5c6ad40038006000491b40038002) (ReplayFast.packedGroup 6 0x1ec02a8e7901c6127c73382c905ca0bbc17882eb1c6e38147238e1b048206ac3a14e679cce4a82739c2410612472c9304e679cb239e4261842d1cc939669a1936b01aa031c2cf87171ce6475422e847726da1a7473384291cb14dde02a84ad25ca4dda6b0c0e101b635829bbc0550f1e10a46fb8e2703ce0904115530f8b3e4c3a739c0d526da1a747395371853221b29b6c7170d054d0e9b582ef05ca0b2406a80c70b3e06b403d871726864dc48ea846107ca4db42169375886639329b6d36d1cbd4dce12083e0a6e301547358e2d1bfa038c251936f83ce4a261209288a6874dac17580cd0b3e4d0a9adc71726b54db62148e50a6d74d9c9b5535b810e118400f935aa6ab1c5c38c8085052600749aa535b8e2e021c9ad845ca6ab1c7c38b8719010a0a3c14980d703de4d529b5c71726d612fc346536b8e2e1a342cf8e6b098610b472e5343a6864b029b4c01f01ad4d9e25c92a0a6cb0a5c3b55363a4a238da9b0c4b926bf1c5c9aec2f10d194d6e27380d6a6b303a406b5357a4a238b29aac0ed058d4d4e38c80850e2e0bac149802b097e11829a1c59f07121c8438f87172602021c25f845d08c20f9424d80e9085a035c1758e16a68312e4990c71726330bac3465301885a39aa1c4c06707114be674685391b754b266bc8acb1cfd35d67238e431aca167c99043df9c36357c70b859f159638521c4c1b501a6034438b8d75071237248ea92a126810e266ba81b5263249a495b81a701a6034402a92f9036e06e40dd934f260202e43ae88870eea1e6c3f692a1071205ac9a992c887131c5c9ab91d526864d549a8810102de0e8c1c383891a0e391c72083df26714d566dd93551c954d5e6d88e111c7e4d56080838702dd4d4e0b5816d02020e1c6d753519b5e36cc2239338a5ff1cc497f5343a66a38323b2c76501714be66ba81b5263249a495b81a701a6034402a8717036e06e40dd934b269e4cc4980838701721d7444387750f364be49a891d526a64d549a1810102d14d0e68687311ce134361c3863b0b3e168413c827b1a1a1cb41d49342a6ab36dc2cf8db2a6a73a342cf924aa6a339a43988e64a65349a49509328a69f4d3c16a82d72542392a9a7d2691c1a4a8497e5329a58212ac7105325a5fa4c92980c0d301a21c5c950924d1cca4c04994524b8e2e492a9a5c7171c7e391c8ea859f1c814cc6960859f1c3535d66ba934aa65f19dc5e852c9820236aa6bacd7525924be4209931924d21b4438b86db037206ec9978e0d1c964d3c6d7855f0a72390431d859f19354c9670682d71c9535d6964933125f206d498c9269256e069c02a813b03824c947068e4b05ae02e43ae88870fda4d3c6ba8e40a69f4b2406980c50e2e11849a6c42907ca38f2964c3ad036e4b2299ad3351c414d2e97c81b501a6031438b9341262a11829a4c46308b94d1e9348d18a68b10a472d534383d607a44365341a63249a40da933f919e4cf68c68dd6a67735a46bc859f267318ec22753378e6239d299ac7311c354bf616a92fca66710a47075331a5f212bc25681bb1d194cbe0dd81b91c8d4cb61d4886c888f0b541c3800b001a05bc223827aa6571cc471b47cd90b21f341da5329a3aa39c2993c539196d4bbe9778e69094e39d2992ce47038636ba991c75b01714c865658e40a63f4c0c1678e0ca63b4adc6e081e707c1293e38b84a9095a293a98dd31b05b60b746fa531b9c120b647255319836e48da94ad2951ce14c5e2308e6507ca10a472a531587ca4c4e2148dc6a6231cc4706530f9c1e10a4960472b885a38fa1c2c38507120f7e39583dea4bb18ec5e943e1a4ba08aa1efc3df07c221b2986c63b1c194c2e446886f90de1b12984c6a906694c1e1c383b4a60b38848e48deea6070b541658e22a603034c068871709561a3474652ff8c7639c297ec2dd1c414be606980d125414936258924ca5ef21643e6525f801e02e492f873ca5b320943d0526f8d3e1a126eec7170e323774705808524dd4b0e172868ca55b4ab46eb51c983de472295fc05f0386151c0a352ad870e38823e7c1ab00f61f3a954c1ef05851f963e887e4a50b1a7c19a42b381021c5c38c82b3051d1f3e1da81690f9e20943bc52838eba02e293cce0b070e388a934c0851035472638b8719010a0ac41484d8f89f616f42d24d7d85c60f126bdccc70886315a6aac07d04e923be16f829290371c5c38c881a8f8722343e144f390b21e7a036c06d11de370c96184f31afa01b411b92d491df13cc6be806d046e23bc02e804101e201c2477cd1d119f01ac03648cd8f4220943ac48cb810203ac15c82fc90fb49446e147498e92200a40dc1f505ce0a4a3a7cb77023a2742279c11909e601b411b8717122a055468e80ef00e913ce36486dd06a90c2e350868884e31d3c406421b89e6179a0bdc1b924a21b2436e92d904e24a1c1aa8027002a49d410d414d913602be446881a80db0c2c09d86dd0da20dac38c80af036a01b4185813b0dba1b44934406d80da02be1858717015e23340a7814b11dd01b643e830b0e2e02bc54788cd11a21c640da817f02f6005408481d1039a2a6403685bf1196179c0a8814d1a29232e2df8829105e2234418881b1142169435e873690fb0c2c09d86dd0da20eb41b5438f90fe21f2185c717015e2a3c46686c90dba1b44521835506a601341c7830b25d6)))) (q (q (ReplayFast.packedGroup 6 0x3884042881b075a4c6c0d5807b07123a2c7348751098236ec961c5e1020214cc65b4e8b871210bc2168e891cfe395625b85ef0bb937b63af88770f1e3884042881b1c120eb498d8055260a08f40f182288e871c5c26287431ad30bbc3464743871213142f087431ae235a46f687510a8a4c8471ece1902a236aa6f6cda71cba384424f93411cbd369e25384a11c2a4d047354d71859e0b646f94d698712131438b8d691ae24c647084d71898a178429981ab00f61d4499083311b5535a61c484c50bba1c5c217842d0d1a0bac686ce170bde38623a1c4c507bf1c5c9614331820232da054c3df015202b638b91d51cca10a42168e55230639e2054c74307be3a3403d8e711a1a036407080db01c638dc6b88e7924a2391c1598e1b0c760e1c0548e8b05c21c5c38c82570d5229341988249057237b2054c7170e32038471b80db1ae20acc70d80e31cf202b47468e0503ce09ec3ce88770f1e02a43388be10d523a2a054c0ad00aa01a40544bdb8c462f6a159c2df056534363a183df1d1a39c42558d0d1c8e35a470d863b1b4e4c5c7024da78e860f7c7468d691c3601ec0af87170e32494471b800304824acc6d38a4c9ad30e2402a87170e32021440d82e90ede381414983c5052a0b6c0f081ef078e37b411e82290f1622143d5830126c534363a183df1d1a12ac03d805503560b7405c875d110e1dd43cd8d6924d2386c31d83871a1a09ec00481689ad31d0c1ef8e8d095601ec0d5805505ba02e43ae88870f3638146b48e1b0c760e1c0f3827a9ad30f7c70287431d1a12ac03d81ab00aa0b7405c8d691c6e090471e868f0d2239e496480c101aa13bc23184ab01721d7444387ed0cde19c4225800d07c14b2671b8241010a0e2402a87170e320a4c9aa81e1096a0f843118e649c7b021416e80b90ebe21dc3c787170e3218846bac295052207841144d69810a1d74443873d0eb622143a983df00f6015438b871905be0acc14782931ae20a540f0802f088348ec0468441141f058c00743df8e8635a41ef8a0f1c7a4b2406d80e3262e35d2964c3df0e8635a45078e3d1c960b5c043924d035a01ec02a871701721d6c442875325920004711934b085a390c9728d749c9f0a6c72752c98e860f7c6b48a0f1c7a0e241708a11268e480e9288e429c7b06b403d8e3d05c24d1471e82e1259138f69018e3d25931cc492682d500aa02e43ad88850ea61c5c8ea8e691c7610b40438717259239fc972c29b0966393e9a4923a9c7b1cc471e4a0f9ad21d0c72792e5141e038406d80e31aea0b8c9a14a0f8e8635a41ef8e4f25ca392c043871701aa11841f282c923aa49340d6807b141e0b8c9a693771bef188c2148df6941f283c9a552e5810e1c5c06a846107ca4754998520381b6038c39892c89c9f35a4727920301c2036c0718d7524a24d0a901c3df0e86393c72582d70e2e35a48ea8087249a06b403d838900aa02e43af88770f1e4c3c9a6842d25ca12cc230801f24054d367258df926da38a2987c743249a01ec0d683df1c9e392c16b805501721d7c43b878f0e2e35a48ea838914224c3c9a3c71723aa10b4999d2511c7d4c3e9728e5e9423021c38b8a10a5cb0b5c02a8e831bfd393e3a18d6907be06b403d83870e62393a733c4b326b539661f280eb0935393e72780db01c64b22727ce0903ce0b5438b91d5010e493402a80b90eba221c3cd82751c7a38ec936829b07ca35e4240845e9c7b1c5c8ea8e69010e0e242168e7f142312cc07c936908c10f7e3a18e5907be49a498b8e0c87bf39646b480870e2e393c1ef80d505d211849a6934a941f10a471e43df9c9e1d0c72c8e4b1ad20f7c507931b05a20b6c9288df2941f1c5c0438719052600ac22f846308c212cc147829523aa49340d6807b00aa1c7c05c875b110a1d4c400923b1cce0acc04e86af0b7e283c50884db1bfe188c72f4a0f8e2e19bc33892f502ca283a725c0b11c95393e38b8d6923aa1d0c92681ad00f601547108df105b64c3c1ef92e51c9d4c3e6b480870e2e035423083e5261d393e3c782db0486393a72cce5901aa4cca9a2c0e101c64d0e6b08acb1c5d4cce3a187171ad24754043846107ca4cc6398926da68a39a272ccd6907be39649349331268e460c99943df810e0e2438b871901b2038406d80e307be0a4c00e80d7096638bc1598d6a9cb31d0c1d6931b1ad249340d6807b00aa02e43ad88850ea61cc472c523b805e0242733cd6b085a359a72cc08700f61c5c38c8e21051e0a4c14a802b03de117c6f7846324da00cc0488d789ad3167c3a1924d035a01ec73a8d691cce385491d8e4105da0b8c72c9378a477167c3a193369ccf35a43a1859f26d5396607093569ad31d0c2cf8e751ad2385416b924d035a01ec02a8e59017203847169251268539663a1859f1cea35a470a82d70ebe21dc3c793371c82399c98b8dfc9ad31d0c2cf8e75249a06b403d8d691cb248ea6b4c0e101b638b41598d68a6f337f4716936d84824aca9b5ce7505d24d0e3988e40a62f4944000523b80aa1c5c38c808510360a4c6fe801d005607840f782db1bce08f41f0841d04e5399e02a824324c1396606487430b3e39d492681ad00f6015438b871910360a4c6fe81e103de0b6c6f380b9047a48ea3a1c7171cb21d0c04391d5097e4c5a3a1ce590e8612e438b86830d3a3a2a3a1ce591ce2) (q (ReplayFast.packedGroup 6 0x39469af8e4582ce02a41c48aa70bc200d471f87510a8a36bc0a88e4482cf02a455380351ca210b40b38df10002394a0b3c42d1ca22a9c01a80a900f601547368e4b095e346403487e110ee1d7c05c8167230e1c7c6ff86af0c462932736c42d01520e2455385dd006a1c5c217935d1c8617bc7224e53a30e390a728c035015210b470cd187240534661c485dd1a320f5c1ee8cfd1bb31c5c6b4c08708c1346625783890bc214cc2ee8055082e10bc3118dd897bb1a3c3388a4c954f00d4054871f0e2e12dc26084c51c962f7471f82f31a3238a4357800100061a446fc824115472a8c33b8aa69a3300d405484c126662f7601a80a9098a392c25b871f0e2e10b47218bdd1c5e1abc00080031bfe188c1208aa10cde2a8a5eec035015212dc2169202949b1c6497a8bdc80d30b4416d8df2806b02a41c4803501b2038406d80e3141e2934040806905e62f6c8c383ad0b761b743688441a3420dc2179c4b70982397a034c0a9006a036c0718a4d010203845078441070e03641c4871700d217745ed82f308ba120468c4bdb80c20b8406b4069815212f40344a4da30e35aa179c3df230e39ac73f863b05e5283e8c38e2e8883461c6b582b31c2d01a601a80e301b6038405484b70eaa39ac7178d6b0566385c1c3863b05e603840718e2f0e2e1c640348a4d04ae39f20f5c7750f361fb40f542f38e2e1c645ed8dfe806b0bcc01a844090031c5c2528d69249511060438717015212f423083e523aa39342198a0e806b00d405482f30942058e0438717097a11841f283891002177201ac0a907120bcc25e85dd010e1c5c23083e508ba118c8ea844105aa06ac03d805501721d6c44287531a32393401a81631c0637dc714843310460a6c0484df7810e1c5c23083e5003e117438f82e11422035c07581de82c70bcc0438717015212f423083e523aa0e242ee83d70bc214cc22082d500f606ac02a80b90eb6221468c8e4d006a1d74443873d0ea6079c198800f1b62058c2a39177086e398268cc42d100310bc2148e530bde3942179c0a907120bcc24e85e11002346472e87510a8a37dc6d94d1981520bcc400849f071212742f085bb0712283c2a291871aea054473b4801894e128468c42f388820b540d580a900f60e2402a80b90eba221c3ba879b0fda0bcc40081eb1cba1d442608db30bc215146fbc1511cd92006179844105aa02a41c4872d0bc214cc6808df110020cc472e87511b6537c638b8d689a030e2439685e11cd234042a281511d11200605483890e5a17742f185e10a66110416a807b0356015405c875d110e1e6c3ad888510020e1c2dd87171c06079c13d844306623404341868f2356461c6bad1a11b69340673487511b750cc60d5807b06611cb626084c51cd10bce22082d500f606ac02a80b90eba221c3f6879b0eea02a41c482f303d61cb42ee8cfd885e10b473685ef1cd51cb622082d500f606ac02a80b90eba221c3ba879b0fda0bcc0f580a9096e4c020f5c38705aa06ac03d87170e321684223863b089609ec498827908c600240f281eb03d20a54396816903020ea4045886d19fa340402480a685e70bcc05483891bee035417785dd085e10b46ba42f39be2110413683ad01520e2438b842d0eaa37942ee82f3085e1a0c70c85ef0d3a3a1a70cc5f11ced37de054842d1bc937c60548389085a1d546f285dd05ca39fc2f7842f1d1137961c487170eaa1774217868d1aeb39fc2f78e888eab12dc2628e7e888306ac054807b0e2e1c64220843f010e475425e845d08c2118c01583e51aea343440d935305260a4416f82951be2492c6fc8e291c9a1294120803510461d546f24df18e2e4754257926c9aeb0e2425e85e10a66021c38b846107ca0f5c01591d5075a015438c8d0d10364d4c149931b05be02e43af88770fc249b46f88d751bf137c602a8df7082d343625e843f1a1a4b02220c0a91d16110425284ab1a33461c735444181520e2422092690f0a38443a884c11b5617842a281511c311e1693487851a1b0e242ee842f085a34323c2c4b71a31110674582dd035602a46f884410f0a02a40d5807b25ca380e1c48df90ea213046d485e10a8a054470152e585ba015405c83ad07121b743688d7525931d441b852599c6605446d64d75810a1d7c43b878f0eb622143d582dd00aa1c5c38c8e29048235d46f2c2dd060a1a44507d1871cbd1e1616e807b0356015405c875f10ee1e3c20987851bfa09cc716824104591e1603d805501720e245078df30f0a03542ee842f085a376670185ef1bfd1e16042875b110a1e1438b8719051e0a4c14a81e103de376401982470411283e1ee808500aa02e43af88770fc20e2438b87190c4610b420b85330bc2035425b82931c5e07849b94441810a01ec02a80b901520e2438b871905be4724159828f05260a5400e81e1141e359c2208e5c9acf13046aec0f501ad11063ae88870e7a1d6c442875300f601546f28d6700661102507c07b00aa02e43ae88870e7a1d6c442875324b200cc9618dfd1aba0f7450752c380aa188c11e83e0a4b31d74443873d0eb622143a9807b00aa379c6ad83dd005e283e507808c9be30b7403d81ab00aa02e43af88770fc20e2470a8df124b238443a884c1258636aa92cc38900aa0f743118417085a14cc70b84b70bc13a2e05487431cea3a2c24f92589d17) (ReplayFast.packedGroup 6 0x1cbc26080d501921c5c38c886f052607840b3807b00aa4a22437c07b00aa02e43ae88870fda1e6c3ba84c901521c7c08186af085a00d40af87190e7f0f7c3988447a4963884956844717aa1344224472f952239a2082c0a9020610b47118e291c76041431ed32b0c2f0e242f085530a8a4962082c0a909824caa081c42d020604146f8836124d90416054810526be01ec02a84c5098637e47328241059a06b494680b90e7e3842082ce2909864d7a081c42d015200d403d80550e2e1c64437861724d237c498f84c5097e130c8d08d091cba399471f8e1101720e1c3ae8bd3110e18f439787750f3605bc004810502064dc413a4617885a21bc1c48ded0c2e06ac0d491a11c7e2f3e94b8dae8c2f10b44378ded006a01ec02a87170c2e38fc6fa91d5264209041668e411c1a02e43ae88870d1a1a0c3ba87ed018e03043478621052a0a6c14b8d651bbe0124051809f08c60604226826f02d9185e216886f0cd600d403d80550e2e1c6416780b90eba221c3ba879b1bee0e1c5e9816f0866002413a829717a2182437e8625107e22644198617179d37de216886f1bda4c847088063086610741f18e0e9bdb01ec02a87170e32032406a84c5098646846fc8e3f05b2090405c875f10ee1e3c342868f0c420a5414792611c2121be33580a9006a01ec02a87170e32388c7148d050356475426193211c5a37c470592791ae22f4c05c863d17a21d7437e88870c4a1dd4420816f111a0414081886e95231a445484de59c464cac71d4d0f9c8218ec66a4d018cde2f5267ece370a7236b2548c71719aa19dc668496f8d22092c54847859c461cc471d4069a63601a4939438581aa032438b871905260a3c0f08295250102a601a83890e2e45dc030926905c202a424e838519fa4ca4950924d1a02392c255878501f2035c33c896e9a03493401a83890e320f7c1c38e4d124e359a67ec385093a0b8420984a7095a1e14508830b25dd1e1673c8e6b1bee17721c2c49d0942129424f8df1249502a605483850356494470c91a0870b49441c280a922ee0b849348061006a0e2417992a11a1e340467e87849a1f390c72580f9142238f406b4cfd8e3239f23c2d3111c410bce179872b0f0a33f439883de99fb390c25a8e3e8f0b1cac73f84b51cd11cae25c84c31cbd0e1692880a922ee0b84934803500f60e2402a83851bda4c9405c875d110e1fb4687872b015a17746fb878519fa283c6f2472b80f601548bb926905c202a41c28ded264a02e4030803507121c643958e7d870e249c39880d701f239fa6f6c7170d120c2c34f8e7c870b02a48bb926900f601541c28d0b264a02e43ae88870fda02a4685917724d200d403d92b3015a12dc25e8755141e39aa685c4c5097239e21c2c0a922ee0b84934803500f60e2402a8385264a02e43ae88870fda342c687ce0d1c86392c5088a0f1c81342e03d805501721d74443879b0eea02a401a87170e321cac1c38bd3085205bc0b687310e5e396c00481050206343c73f918304ea4cdc1d4863d10d91cae3988dec870b01ec38b8719097e12e47358e431a16480c70b40a9871202a41c281ab035249448d08daf0bc2154c3954385a4a202a48bb82e100c200d41c48717085a0e146f88d011c96391c71f91d51ace38f67308e409a030b849348061006a0e2438b871907be17842ee8d011bee341c1c38bd3124e18ec6b38e5c9a0f38442a985451c790f7e38b87191cca386c74691d5070e4974738438580f60154054917705c210b49a780b90eba221c3f69269006a1c5c38c83df25ca341c7068e4b1c7e47541c28e4087bf02a41ef40ad806a01ec7468e1b015a283c73852e5815245dc170926900c200d40af83890e3203d406b89270e624ab2054d251015149b6261814f1b61283e1ee9338815310b405481ab2342130471f40a9885a45dc934926d264a00d403d80550e2e1c6405c875d110e1fb40548d071c1a38fc72591d50982390472383858c76283c1c28bd2815345dc934926d264a01ec02a80b9085a00d438b871901521cc49728387265e2f4a972ce1b09823842959d2690f0a386a936d17724d200d403d80550e2e1c6426284bf098646842168e3f1a1238447328e5d24070e1c16a8bd3017218f4397875d110e1dd43cd816d02de00240828103265a09d28d0c1ab035a391a8bbd2510e213a2e16992609cc31c5c042930d12dd0c2e38b82e50615393624e83890bba4bbc72f91830bde393421a8e609d0f03e47224e779cf21cc473f4e6d83ce2f4c0b6816f04ea18f4397810502064cb23efc7df1ca3221c3f64e45810a0b7c06b4e09810e11726bac7170946127c94a43238646035a553c0f503ad283e99c84491c1a119c1598d6481531d74443879b0eea06ac03d924b1bda111c05441679c0a1cc470440a98eba221c3f687750356127406180c9006a01ec9258ded08920e1c231846508ce05b472d8d790302012c0504035815200d40b380e101c6394c9288a0e82cf1c5c55381671cee3914176868d0001059e7368167015216ec7288e451cee461c03d83890e2e37fc7178e5f1aea09048ea81a91cd612ac959928d1c2d394655380351ca2392a736caa71cda37c473b80011c8939de9288e449cdb059c0548389006a39b47258e4524a2000c5518751246d2a8e264871f0d5e1c5c6fc8e2904821a445514e6d954e))) (q (ReplayFast.packedGroup 6 0x130c06480a907121c64179842d1b9e23b40bf8db502120c2e0a48d9885e7002c1c4871902db3724476817f1b6204240b5c1491b21058e0a48d94820723b46d5871901060e240bf8109016705246c340a989720c2a034c00b07121c5c38c8dc91c224b2c0bf4035835e06cc6db88ed1ba5002e03380350152002c03480b301620004001810319ca09040b540b380d2002c24e935e815b01547394069801600d438b8719015a058c926816d00d20e1c5e98679016501a60058163249a01a438b92f31c96391c8ea84af1c99058e0b1871105de4d9a13ac18103a9058e005849d00d20e2436e86d10e2e37c40b18e5f23aa39ac254844082c7002c03484a7095a39ac0b18e78815b002c056924d02da02cc25784ab230e1c5c94a416d8016493403487171cfe39e425784ab1c9a47547354103a54638ea056c00b015a383408192c1087e12a43a18e1a820712b46d38d0d1c3502b624e9320801702a401a8103001602b40588003049605ae38b8a8f0cee2a320b3c05504820e12056c00b020601a438b82f1015a0b2c0b3922f00f637fc1b08df11b6a1cac685810103524c9a0b3c103015a0b2c1c4800b0e320bc41e283c700d201ec02a8717048249843c9878b104a22143b187ab01720c240d6868f1a161a22056c10300d2002c178936707121c641e283c700aa1c5c70b808510361dbc1498dff052a078412082cd2501002e0818069015200d403d838900aa1c5c0b3871124d24c7c05c875d110e1dd43cd87ed088e185c056816d1c86392c71f91d51c82398431d9339089a002c006846302d609dc0c082950536359407680a482db0bcc98f816700f61c5c38c838717a6249c0b7816d0e5e002407e8101030209d414a829b052e208c20d93510e6218ec1ef87511cb902b630b844700d2059c03d8055020602a43889269263e02e43ae88870fda1d6c4428753006a1c5c0568e431c96283c7208087159612cc7278d64815b185c223806902ce01ec02a810301521c44934931f01721d7c43b87e10eba221c3f6879b0eea00d41c487170e320e1c5e9892702de05b4005800901fa060413a829505360a5c397873f08361cc433b80ad082e14cc2f0441b9b4635e46f7804d08351cfe38c8035070e249c03d80c3096e12cc056933b0e62027c6d1804d1bdd1cbe38c871717a61c7c3578d011cfd185e223806902ce01ec02a810301521c44934931f01721d6c44287ab006a185c710463d80c2108230bce0d263e1c5c1ea83cd04962c1c60b444780d2059c03d8055020602a43889269263e02e43ae88870f361dd438b82ef088e185c9178e428c2f0bbc034803500f61c5c38c8387124e05bc0b6800901fa060413a829505360a5c9178d991ad637a46f8804d0186027a223c2ef24d21c5c9178e16883703b404f433185220a5431042dd80aa4dba0b3c1ab1ca64682082c24124c1040e03480a9006a0e2438b8e2f020a059c71d8001000637cc16e8e29020612d41988e0b0c76090c547433185d24d5216ec0011be6000c71d871f0e2e1c643118ccf17a22a3411e82dd04da18ec1378e2d16262b2c16142dd9c160ba46ee4167820a01a405493611c5d041603480a91c5e04140b38e29096a388c31e8e3a82cf02a471181ab00f601540828e3b05ba02e43af88770fc21d7444387ed00d238bc1c4816724d21e1421780ad1caa38ca0b3ce3b1c5e379425b8d18820b02a40348e2f097237c403480a91c5e12e471181ab1a0a00d403d80550e2e1c646b88df301721d7444387750f36041471481032642185c70592791cda38da082c0a91c4606ac0348e2f006a01ec9a0927902de05b4217842901f603f40c08e331c4e362c0278525026101a61c486dd0da201a424e84a1094a127c6ba924b10024d7c96484a1093e127438b8e5d010e11841f2937482071c5c94c4069899202a401a871f02061abc082800124e6000c4b7842d0152040c082800124e6000c551806909921c7c357807b02be0e2402a8df302ce02e40d692af0ea238da0b3c0550e2e1c643ae875f110e21dc3f6878f02ce382c04282e9052637740f0823d0451059e38b91d51c5a00d403d863b089a134466a4105899202a438f81030d5e10b401a83890e3204140b3833124d221bc20d86910e622f541ef83871a0e178220dc103066249a4992807b00aa00d421684c901521c7c357810510de06ac05c875d110e1fb43cd877502be1c64223433182ce041426480a90e3e040c357842d006a0e243978331035606a45e791a08663040c08284c901521c7c357803506622a44725433182064c6c03d805501721d6c44287ab020a1324054871f0d5e10b401a871906621a443988bd5075e0c241208e031c090cc6081931b006a10b426480a90e3e1abc082872f00c6059c21b84331d12396c1f1841b0a66152c1988dba82cf041426480a90e3e040c357842d006a059c934932510de06ac39f486f8e2e392c71f8e0d0d224754687473f80f6015405c875d110e1fb43cd877524d21324054871f02061abc216803502be1c6443784c10e7d21be38c8e691c221a441c38bd482cf041426480a90e3e040c357842d006a1cbc26091a10e2e00d42168103099202a438f86af020a1cbc8ea931b01aa032403d80550e32059c7258df51c821a441208cd50c4218ec14a828f1c19059e01a842d02061324054871f0d5e) (q (ReplayFast.packedGroup 6 0xc4005836124d200d495e80b30565002e0b580a9010e041401a80ab016a00c400583890e2e1c646df8dc30206370417483c505260f1c015816708c1040e082800b1b8636fc1208717015247546e4843f0062233c08180b1000618745258a2924ea2b2c1794103806a02ac05a803107121c5c38c82f1097e0f1434483c70d1e02b2054c16b020a00d405580b50062002c1c480550e2e1c646df8dc3048202a4042876f05d20a4c14a83c503c24a42054c00b006a02ac05a803107121c5c38c82b31b820bc41e283c7015a1a3c0548688806b00c40b18103006a0414034c0690001040e018816d24a2040a01ac16b02c6041438b91d50062002c02a8dbf1b92370c12082cd006a02c400184af0c464c74464928c82c7058c0a7803106c2002c0aa88b682c71b74368816302fe05b60708031001621f20b1c6dd0da2058c0b6817f91da0db20b6c031001636fc166887c82c7058c0b5c8ed246d058e082800b1b8637346df81630952127c6e991871b9d058e120800b1b9a01fc018805501724a343af861f1b8104169288031801600c41c240b3898a37c2034c4bf1be100c638b803123aa021c00583890e3205b401880350e2e021c1c4871900d205fc0148461085a12cc25e8e7680d3002c03493151bb101a600584b305e500d638b91d500160e2425f8dd900520f9491f8dc708523722018c031006a49a4159871901060e240bf810911da058c018803524d20acc38c8083071205fc08488ed0016233c93480b2806b00c498d8069020a00d447686dd0da20dc201ac00b0712375c1598dc31b9a37246df807f095605ac0d780350ea236920b5c24101c2021400588cf00aa1c5c38c80b90ebe21dc3c78b05045219b40f08330820b00c4082926907be0aca059c16b016618ec220416b8c2e36ea082c413006201a4005931b047a23b4082803502d61cba082c06900624c6c11e871901060e240bf8109004e1b4447684130db60b7422e8031263601a411e808311da1c641c4817f021204140188069263608f447682730e32020c1c4817f01f6040c20992ef08360eca139c6db0da2104c2af807f1cea36cc73882730a72257220dc24100aa106c3118b04876738b46d68cfd00fe32da16ec7170e320354395423d88264bbc005871f1bae37346df8623047a00d48c386af0766293211ec62300fe002c6e1824101c20154582416b885a1cb2018c23d1be208f41c4806900620b7404188ed0e3205fc00d8109005210740b542dd9ae2002c1c48dcd1b9236fc16e85e10aa615146d281511ba10b7600593211b8201fc6e180e1006a374c52782dc806308f46f8823d0826111c476872f00d2040c38c8083071205fc08492a105d600c40b1472f80160e2436886db006a11762f0875b0bb9040e1c492871ac100c61ee84a700fe35c438c8083071205fc08488ed00aa02e43ae875f110e21dc39e878f020600c4082cda90292360a018c71901060e240bf810901f601540f3800f006204146c54447847a002c38b8dd50d061a74179c42d1b9d08f61c487190192130c11e88ed02fe0424179816a86174c0c98f8e0a85e71c640648389047a05fc08488ed097210b41858db4847b002c054c4b90986373c2168dc880d3002c1c4871900d23714497808325cd01a605483890e421c7c38b8069047a49a417082f30e5e0acc264808708ba118472c8bda847b01a400583890e2e1c6411e8447010e47542308dc9005205fa223c23d015201a41c4873f05e60b7c1efc71901060e240bf810911da111c0b1871901060e240bf810911da002c467863b07bd111e38c8083071205fc08488ed088d1cfe00583891b92375c1598063010a0b7c6b3873e847b01a400583890e2e1d5403483890e86178429985dd082602a498d86d10db608f4476875b8be2157211ec41325de002c02a8dd71b7e3734159862307ba472420b8dbd0fc6078c11e88250f2608aa3a1c06900160e2438b87430eab021c230802907ca48fc98947438152104c98d80690016233c1c492ef0e860bcc16f933500fa4bfc20dc71901060e240bf80fb11da002c01a8dbb25f232dc06d841a8e87002c6eb873f8e62374a179c71905e50ace005933e80d301a415980d5015249a4975872f8016233c1c48dcf1bae28448c642b3801601a439680d5019202a41c487170e320acc39f88ed02fe009c08482930e5e47545088e5e8e7f373c25a8dc88e5b0354064800b119e0e2438b8719096e1d5425e8dcf1cd605fc31d80270526385a159c0a900d203541c482b3142239da159c00b006a02a498d80d501920e2438b8719056623b40bf802702121cae149872e8567127406a80c90016233c38b87191bae36fc6e6918d00fe472415982931b7a35640f080db258501a6054800b085a01a401a872d24d24bf4975872a8e5b002c2168069006a02a498d873e80d3035406780c90016233c1c4872d1ace12f4034863b1cb91cfe06a80c907121c5c38c872b11da05fc013810905261cbc8ea816b82d636c2397c00b119e0f7c223863b02c51cae071849d01aa032400588cf00aa1c5c38c8dc91bae47548c68dcd23920acc147807f1b7a356414a80b90066119c97d80908c2f18ec6d544479b7611060a48da282c7058c6d9441ba50e35e21efc0b31b550e164978dc50e32020c97442f3810605fc00d8d5c81531c5c172868d0016) (ReplayFast.packedGroup 6 0x502224c07f0891113603f844c811f01e4047485989aa11b2288c6ed0a21145637685148a271bb4289450f8dda143a13dc07d04f5113e03f844e8a1b1bb4286427980fa09e2426c9ef1375211e1d2915e8c371bac30d46138dd6184a30ac6eb0c29210e43f8870906f21fc421481390fe204a418c87f106d1fde44687f68f4b22343d2477d911a1df23a0c8770e811eee43b87ba8f1321dc3c4476790ee1d9a3edc88526451f663ed87d88f8b1f6c3e247a98fb61ea23cbc7db0f2d1e0e3ed8782905f20c441748219062208240bc831102d2036418880c8ffb20c43fe47eb90621faa3c0c8310f012116433884c907f219c42247fb90ce1fea3f4c8670fd120e64338838904b22644234823913220fa3e8c7d110b9200e3e88802875720941d5481b904a216a19ec85906791ef642c87bc8f0f221c3c3471d912a1c723e3c8930e391ed6448871c8d8b21d4362474590e61b121d5c7c707550cf63da833c801f1d1400747418e82003a1dac38703560b541da480180b23a2a3f9c0e7007e49f231ec4b50c791fc62da920e8fdb1c0c91647e1810a47c23e5c08523d51f0604291ec8f4f01348eb47a180c646023cdc0f7233511660438458814f020405340a38102028a1abc6f306ad116e043845a88bf021c22f46558e2e1952149c08505250a2e042828a851b0214146428f810a0a3a3ccc08522e90a46042829087331c641cc452b8de214aa32cc7170cb101d602e807481430204050409f8102027a052c0810149051e02f81468a631bc4298452d8de214b2294c6f10a5114be378852e8caf1c5c32b465b8e2e196a329c7170ca50d56379835486b31bcc1ac470f8dde1c3a389c6ef0e250e6e38c839a872f1c641cb4179810605e20bbc08302ed05f6041817c883f018c20f442180c610820b6c43f02d902a604280a88f271bcc8e0478f87d646da3c5c0f323291e1602291a48eef00046a64775800235123b1c0011a811d860008d3c8ebf000469c475d800234d23aac0011a611d460008d288e870004692473f8002348a39ec0011a3d1cbe0008d148e5b0004688472b80023472388c0011a911b260ce84448c3f1234394461d85e2387230bc79904ed171e0aa8fea88c3434c03d838705b2079c23045a18c1600b2279c65f0e51134e43387a688c309ec3ce88770f1e01640f5926088bb06cc83a85530a8e41b42179072888f06dc1e381dd02ae43042a585fb217210b485f444581d20204050809f22da075a220c667058109d613b879b0f42221c41287ad0eb20c0404683c704e9108e14d82971f350ace03e81ab070e0acc0b4441d8086469220dc66709210f7e00d802908390b7603d82dc85fb01f4040827b04f2079414a82fd20fd0e2608081ab01c20e1c03e82cf071205bc0b481810766430c0748151066243021d9c5c90b9632da1c4c07d0eee21643cf827902920a5490f8fe286a717ec2784331837617c40eb430b80c6108a179c1bb0bc10b760b782b384f613cc3bb423585b201640d59307046a49820f5c23f03d509ce0a7903684ab0f3486942358f1e21dc3e541eb84863c420b6d25100d102e62e18b0281671f443f94069a5d601a2054c7170e3223ba037c043232d01a600086c90dba1c7c388926900d2371468e8dc100de370c054825107aa36f41608353079a0a5c55740a9800202cc68e406f80d21c44934806f05ba3752034c71100d209cc03487110152000469680b380c21b7436883d502d902a600082351a5901a638886c90dba01a405c8387016602a412c825107aa0d4c71c8719079a2cc2059c71100c21b7436880a9016605b61b591b325e24902059c06907a902a605c838700d21c4493480010e3234a405483d501660f345dd40b3800202cc45a40a9800234a469c871f1a9a02a48c386af02d902e6388926900d20c2c0d592b700021c7c6928e0b1c2a02e411b825107aa0b041e692ed1abe171c06e87c115b6237c2229254817301a4388926907aa000469286dd0da202e497891b306d502e600092691a4a03bc95c40698e220bcc934932504aa08d41c382e1035649a495b806100021c7c38b87191a72353425580a90c7606ec8c38bd3126207ac6b388871a6a1d743e483dd01720acc12b86ab00d10ace0008d3d1a9a18ec25580f505c20acc196829504f21e8441287f109a6112a159c3c70769095607a871124d201840008d2504aa2b3438892691abe00046928e150e421b2436e871f06620d4c159804125e201146c38e0f0932060c23489c285e71c44179823584aa0b8403082b3002e08d21c2c1b701ad0cc612a806123110bce0008d4905bb0b8438b926e8567095407a92b884e7000469682591c9108f60f6821e80e30184038823481731c5c38c92ef0172016c496863b1cd108be962827a82ff01148c2417b8b4221b20b6c0010e2e1c646928d3d070e18ec44440a9800202a20b5c2a501ba49520b3c059045d058e042871f0e2e1c64938828e820b00fc8c241038ec202e2038c01700e102d627d917a815703e425b80d681531cc46a2406fa67a01b2034cbdd17c100d613080318d5218c2005c0d7002601ba000c03124a20004005806900610006018800b071249a40548105250e49d4000876b246205ec2e34001801600c40828001071202a404182ed00c223a438c83c5039a035c2628361006a36b40d88e368153))))) (q (q (q (ReplayFast.packedGroup 6 0x384c70a906500f608fc44a8f0301c2056c0a7815521d640a47f581b9020e0d941ae8147257e152c87690e3035a12b467a926b0452078c214908721ba01342928a1187ce103a44ad2ed1f4a03bc11f8a11112a40a2508c14b112f4a947f5438b912e0e2a507c3e3061527be17891b084170fe4105488d8cba196213ac091059a079c446815704ea3e446e58dcd037203a43648fd302aa4b1c76849bb89820c2a3dec7bd0f2100e614f803892df16cc2954091a0c6024485148ed8aa60c2a474c4b509d92266351872890cf00ac2064759a372087a30fc6ef0e51108e178868a857b0484107802c84eb024411f8423057a024413a80f701c2079c165861f1376226414d82770ba24b643ac84d110cd226602c807d02b6053c7dc8f81020e4afc4008fbb0ea7381c44c461f83ce0b2c30f829b0ea6340c13b47538ea6038414d802f10ce02342e8818309a2401a13ac423057a02440ab88ed037203840f38059059601f413a815b029e3ee47c08107028e4afc400854b1f7649ac4748fb0924f149420748ed8122079c15e8157037209d4211861e84eb0384165807d053600bc13a461f82aa3db230bc1dd124e0752246c1ad24d62332211c2bd01c202440f3807d02ae06e407488ed02aa108a222d1b90445108e07481b90002364c0ad861f20123f6c02484450342108c0ee85fb200e1ca446784331ff1108e0dc80011b26012422281a101d203840f3807d078e185c3948295119e028c7fc848d0866401a15ec091057a079c165842312de3a7a211c0ef1126108a4ddc1e705963edc4b7c29b12dd108e0f382cb084625ba30fc1e705960a5c4b7436f8b8e1e7215ec157037203a430f80e525da1d7c69b8f3d0d923ac41b78ee1009211140d082bd0e51187e07481570372020404892ed0ebe34dc3648eb106de3b840248445034226ec14a80a302963b1430f805f08c606e402c82cb00fa3cf4400879524d649fc40187ab141e3d1434884a5061227bc26d4a0f85e2035c24e84c519ea06b47a049ef8bc60f1c0ee49bb83ce0b2c4b7c2770f3a381c11442bd857a123405149318fb21c72497c1b9125b0774493c5b1034923b690f819d052a185c1e381d48ba30b2c2e8827691d306b4466c4ad19e922d617880d68d8b205c36247cd8cc20b0a01cc03903ca0234466827689970a540c092e082c301f414b81e50c2d024616581570f9a3e7c14d80dd012223a411b80ef25aa3f8c0c18037011a1d4c681827703ca41fc021927c81233e7c476907f01223f8c20e88b481233e7c9528ef311da41fc02681b901220f1c0b080f7217e053c80f8107028e056c21690c10a9642e213cc3e9005905860ee815b029e430480f85fb020e051c85f854b085a42e2048c02f00aa037414d82cb00fa0c0444487ad0f56060439d8853012209e40ad814f02c2430480f87db020e467c0a384cb0b1642fc477c0f703ad23b614d82cb00720782474c24b1de5237e2d781da87cf0fa41f386e4919f012415e848f0145232615e8728916b05547794899835a128c97147cda5da3bcc0ab81b91bfa37ec0aa86c91fc50dbe1658297007a07860f2827704121e243ce415782ae0dbc0f0906721a61f347d347cfa4ae1cca3e6d0f503ce11847f882d5070e09ec3ce8e07045208dc96a81ea88c3060c1b34255905e17920f0c157047e055c230906506de3e9417e80dd21ae06ac03d82cd00b22264781802f04aa07843c6926b24fe22d439d8cf50f56421c24e83090f9a056c266808f21d643a423187cf116f03dc27641e1a1ae3e9417e8f0304aa00bc0db80dd059a08a40f081e3210e1f34444829502aa3fac083804d028e1c1c1b4835104451f360db818103063fac08387cc916b00bc3c6878703c60a94104489981de225644890871127010c8d1489181ba0b3401c81e3054a08a43c6927f0e761eac046830103020f1c8d9446182ae0b341b781e708c23e44446c29b111a09da230c1e7059a1184446c79d1c0e08fc11445c79c0e2002230c27b04ee0e1c14d8faa86df055c976836f21ea1184833436fa5da0dbc78182fd036e384c03486c90b8d1f3e2f885fb21da128c87446c9808e1b221b7c15725da0dba3e4c27b10a61f223e6c7a70f3f051c383836886df079c166836f1e420904400878d10a609dc14a921f071305547fa436f83d6079c16688010f1a214c13d8277070e0a54768921f02aa3f4a1b3c0fd05650bf61b386d706dd055e83190af2146429c1c382d502ae3e7c14d82790f3e4bdc1e683b482af42bc85190a725da3bcc8318389203e06dc0d5838705fa055c0ce8fe282af418c1c381ab0712407c0db815705fb03a416a81d505fa0f1c223c7cd0f3d055e83180fd01d20e2480f81b701c201540d582d5070e01ec0c081690f9e49ec1e38447250607740a3849d0052055c18590c1217217842fd84ad085a43221d9c1b30765185e1658616911301e496e416b80f205aa1f0c05907c1221e02c8b04910b01048d140ad859a02b2159c2d5056521fe03f933890fb016c741487789524aaa43ac5b723b521ce2da91d890e301348e7486f8e32477a433c07924752156169885490bb000445a485b886e471230cc6eb0c3105a603d816884530164114409180f2024213bc07d04ed05be03d816e811b01e4046444b80fe112a20bc05b082d08ae02c822a845b0164116414180ae) (q (ReplayFast.packedGroup 6 0x98419387070e1e069427585b30b3900f6037908703c6016483290e90476225c037908700f603f401e878521ba05fc7d2818308d6023c3ab87670f121d04105811e807300e4033810502ae4a94768415784ea041616a82d3012204147688fd300de2252082c03901b20b54048810505ba09cc159815685bb17ec0ab83d3037207720abc2d3088e01bc8c2803f00ea08dc6814105812204140ab82b3836e0f4c49641578072024416a815701be0b4c223806f05663e6c11d8d028567024416a8447020a0b740c082b285bb2c4c8d94105820a09d616a8091071209d2082c03905aa02440ab80df0712111c03782dd206e406411d810485bb0b740a58f6c85bb0b4c3f9823702960dba13ad2a5088d09ce139900902964132139c15902a63f1a0d3c60d0b4100e601c82d5012203d40d381551fa609cc838827505ba07742fd815b20e50b7607a80d101a606e40db81bb20d2404c83a815105ba41cc350835284eb0b4c02c807d07a641a4121815b029e41cc8098801020e06dc93592bf028e41d422e854b19ea12b4836427382aa3f4c13a836704e641a21b3c27501ea0b4c02c807d06ce0774121815b100241cc93585f120ea128c0d98cf486cf03d406881bb20ea128c16e81b720250b7616981e700b201f40d78cf524d64b64230880084eb0b4c02c807d07a641a4121815b029e41cc8098801020e06dc93592bf028e41d422e84a319e9069e048803905aa09d41da81a704e70b8c1b341a781220b5401c8275076a069c24681b705ba09ca246c0f503ba17ec16e815b22390ed616981e700b201f41e983b50486056c0a7911d206e041c0db8147257e152c88f8801091a445a0d3c09105aa00e413a8389034d07ae30786e4834f03d43a9867b01a2069c0db81bb03d609ca33dc2d300b201f40ee82dd2236090c0ad911d0be21a9a16ec243020907ae16981e700b20e1c117827b0f3a4b4470381eb0202050416e880102ce172411b867b22964a148a4475385a6079c02c807d076a446c121815b029e447481b8107257e1a9e88f875310010ece2d9922884eb09d41c4c2e307a60d9e0dc8acc84eb0b4c684838883d7412c251904e83c316d4394410585a6340201cc2d505a6079c04880f503c20414952875f1da234dc3e481eb03aa07740c0819d1d3e463c01c86a71dc20aec22382e3066507ae16981e700fa069c0dc81b703763c847628f41070e04041d982dc820b03d40f381051da23ac40f5818106ce0f4c0dc81dd0bf6056479f41eb81ea2c14223410585a601bc0f58fd320c209d40c08039020a3e4213ac14b02b2404c83985fb234d07ae03780f513de07ac1e981b903ba17e496381a483d7041413a41e181220b5416981e700b207ac9528ed11e7a07843e48447125b0b8c566444785a6079c7908ce5070e06ac1b984468f930f4c79083b5870e1f241da41eb812203d416a81e700b2055c4978ed11d6207840a581591d8a3cfc02f8bcf03020d9c1e981eb12592f3e0f080f5066207547a083d3035a128c1178f20925f024416a82d300de24bc7e98895a0c208ec44a8f910fe6098483b492f812201bc16a80f513de2f3c13a83d3125d2f3e0bf8090856702443f98261046e0b5416981e706de03f4159912093df01bc07a817f160a09d61698d0319fa27bc7d58275212527be0f3823b13dd118611b8bce83c3069c0dc81bb1e4211847a0415781ea0b4c79e9071200e01bc84d803d0476078444a82951f6e1e14970803f02ae0684051911b09220b8c1e98663066534361f783ed0dc90b5604880f505aa3bcc6fe8dfb02aa3f8c0ad814f2182407c08381b7028e152c85c842d085242fc85990c50bf61aa40eb84eb033e342e244872888c3128c11742d5812203c44428460845f01f416a8387045d185e2d7849088c30244037907f1fc6418c0f280f102fe3e7c23090af07a606e430b4d09848634021b7c1e706de3fd2683c4b52385341627e85289a0734047fa8fab112a424a680c1e706dd0d9e79083671d6133f611d8fda96272c4c9704ce583ce3c841b7c38706de09ea65bc4c323852f8619f91d297bb03e49844bd580be070406b49ef9f3611847ed498983421ca242ac65f0cb11a8625884a320f21a8483841eb87a634dc3af82e305a602040f580d71dc2127411d8bd1035a3d044f784c11e8a3ccc311885513120a543ca83330fa22f4e347867c979f2f3c1964bd185a6079c03e928a979f0a5413b4bbb85ca0cb21c2c05f07092c4e18c87f2888f111c13d4b078d4e1ca21dac3c707690ae62d9872883d70f4c17180eb1196012415c81ea960b0f4c0dc81d4959b0f14565c34707392a8e33282c495230eec06b4a8d838a27ba527c1310272042c8e948cd81e2468a44ac0371129132e33f80d686cb14cc0a341eb81460ccc0d086630e5105fe07892c682af079416a80fd007a0acc26581e08123055c04890a720ce434c7168e2b00b20b4c03d817f1e2207ac0ad814f02aa44148178ff103721b240838fa7257e051c06d8801220e152c93581ad119a43f20bfd0a7149e429c1b280d921a60b4c976817e86cb434c9768fa7214e0b4c1b291a48c3b070402f861c949f08dc11d8a23211529360a38a4b80520c2a0bfcfa701be440c0bf90f90076468c021908b112b0a7c0f043658082010c7f8908b04eb060c01c409182ae024402c82cd04ea) (ReplayFast.packedGroup 6 0x16b439441898b5a14a209cc10902ed04ce09c8015026501de03c807b00ee22c424788510f0616a41d1891112560d041aa811903111d0633787348b53123c3a0884e891f123c2d487418f0201e403b88b100f606322e8c3ad19fd16a624785a90f8d123e24785d08b531bac4c1448f80ee22c41d383a90746250c475891112561d041a0828506aa0eec1ce83b5821205e203bc07712d201ec03f8561076a123c4bc43b592d21fd42b083b5132e01ec03f85a912f2163c2c8895d12aa1bfc27b85c905ba20744108813114214f439b813b075a0ebc4958705068e0daa2d4c56100f601fc247c5bf19fa120605788290bcd111e32e872886cf0fac8e1407780f601fc03c836712f201dc3ce89550b662534240896880ef01dc1da8997091e111a1b3c36711d616a41d483a511621fd60e8894286cf260c68183b5132e1bbc03f807919ca1ca433386650cc225344c8898d07fa0d9a2d4cd0300ee0ed44cb89830dd616a44aa83ff179d16a629486e30b52207c26987f51221339603b86db19ca14a41ff89549a0716b43ce8954888f25540c7c5290daa481a03bc18f091e25544c184470a4e01dc475866707ee0ed44cb86ef0e52339638b898d0c061684452c6130f1320c4425448f92d201ec03f878905b901de223818f00ee25543ce83b5132e1bbc03f8079114a0e8449587190e5215fc2474bcf9a923512452c3f7076a265c45285651a81229622381190fff1bb4208cd490a2901de02788a500ee149c2028d4d13062444092802d06861fd43d18411104a1c5c5e747f580f201f4156846f8402474a208c3b5132e1bbc3d1882519c90d9e268846e831f111c4a684110a4e0fdc1da89970dde01fc03c84730fea1ffc4128783130616844c6871706ce046403d80791a9a063c6814d4d8752340a208d1e1088d102620480190821342e17d8d0189ae1d5e3da874d0d3111be2378d0b0b41123e23f848f1f71111e223895500f601fc68087569a9320343e34d01888e25543c4c789103a20241da8d45132d1e761da89971a0225e43ce85af103a253440483fb1a89340603d807f1a021d5a6a2d1e51a83257469cc703240d34064b4881d101215dc27c850d0f130ffc4c1444780f601fc03c8969088e16cc2d6894d12f212062678cfd103e1fec23844478a561b541da9207132d0ed6223878912aa0ed42b084810a5613f42b8895c8903111c3c48955076a15844b4807b00fe16cc2d6894d12f215b467e895d103e13f43fd848090b316fc2f347898afa0ed61da85ab90f614b637b870a890301fc03c852d07ee11ca1dac98310922f3c4248481076a1c5c057807b00fe16ac4bc879d0e521bc43c4467b86820e722d5c0af00f601fc6804481815e01ec03f84810f3a34044bc44819306264442480af0fee20d422386f70e1201fc03c85ab12f234e44aa85a90a5e14ac1fb856110b2184c385894d0bfe220433d874d0c5a135c349866b0ca6120423b8fbc9a7b0cec41a86130d7e14322d5c983015e20d4223807b00fe34e44aa85a90a5e14ac1fb858b0c26257435f89690b9216aa69cc0af00f601fc3ab4d378e2e1ca269ac34106ad0c8e04e83229a630d041aa4643a43a20943214d2d8e0e157a694c70706d5349627e852c9a471ed468cc8450c89344627e852a99cb19ec3944bcf8b422632223c96919ca25e408c8d191a222f3c45883a3122224ac37987190e5216bc2d6879d129a255440e84f91012111c2894d1192d20464374807b00fe01e46884d1992d233944bc81190dd201ec03f80791a46264468c88eb1a4a344690e87c723fe1e0416e818f1a2134961d488b1179f2f3c4884d198e4e1bdc03d807f00fa19844c6866f1a1e212c4278849071e208443085a70b7634625e7c969023204ac4aa8581179d348e4b486e900f601fc1da8665109e211447588210f6a0ea416e8d109a3f1bcc3944d1d850a0e7268cc6930e16132468ac5610bf93446458891102562552687c66f0c85342e41287f49a1320a42f24ce58b061bdc385887b19ca25543be811900f601e40c48d03916204ac4884d0192d233f62df85a68b5301ec03f85a899cb04642bc8969179f01ec03f82dd09f22074589c8090a1d2c1617483c493df1e0c38e492f84262f82324c6490e5124b6094852e924f15e428683f70647126c26485ea86230c4419145a989ea16a244bc1cf0392035a44ac12b06ad1f262ba870a8f3b01ec03f85ad0f1325a416e89548ecf0a1432a475785ba25a23a9c285072d1d061d488eb12220a14353c341072d1a8619086ae8b5316a44b4467b8cbe17464c689830b4301fc03e8388891b04ac1ac4461871e212a22ec31907a9111e2008982876b01fc03e865d130626341c4c6030c890dbe095852a86cf23ac330872885bb13e42d4400580b21f8c96f926b25c6001411542d580fe12ac3ed42b381024d6213ace091ad20f940ef40db81c6036c0708fa884e706ec902420b807e02820bfc1bd021e05da0abc6670931047e19683330d3e099a048c21d043e0d0c1aa403d852e07942e84039812200e4851803d1e06056c0a7815521d640a47f581b7020e051c2a590e301ea3854709842d085243a487790dd0d5217ec27581d70b6e342a082c04f124d00f608290e9007a037c0bf8fa4820b4a940788feb02b2052c87590290bf646140bf81b7234e005403a81dd028e))) (q (ReplayFast.packedGroup 6 0x385c34a420b83c60b6411440e781ce082a874c1ef043d438e37b92330e6543761ed84650891435e44b85d3028d1f2e0fa87caa1a70b6444350c981de01d2861c65f0c16115432950c1934a26bc10289cca17f03d40ea81dd065a0cd4342c5b1206d1a0e34180d50d0942e614282c0a1671b4c36586d90dbe095c91582e125993f2e025809e9d6b3ad40a78fcaa15f15a42b790ad8aea320a758c045234503c60788eb08457188c11550a38b6614ba84dc4251e91424e27c850ca11720a42f55087a42e17aa83fc5f50e5141e68958433227d237e06580bd0b6e237a83bc70706e141d62da8d10a09b007c00885ad209941ce2ce859b20e316cc27e852ea0db109476350698d4618da3a4c74909b5419e338862484e309c43855065885240fa831d12b086a450a830c429085e44da829c42f085a453a827c1e707c13f8e06780bd09123f8c277504d8b5e102a3c3c7870f5940e679d84271e5d40de33287288ebf4d943a1416d82da1d7a814cf3d08d23a8280fd13f086e450a80cc6df0da61572809c01b002204d409890098de645f27fbc6a50c6d3fd62d98d109fe31bdc3994feb8cce027424d4fe3803e0044331840c9fb720d44084f4587fe13dc7a2853a9fa718043094fbb885a10cc7db90b09f233e44031805f00ba006c0088fa91f7604d47db8fbd02aa3f4c212814b1d853f4e02f805d02963b027dec0631f7a3f1e21684331fed3ef6031805d1d5f3abc2128eac9f77486c7c880cf019616342ef8fb100be017421684251d963cb40a585251d6d3ee621690389f6f007c008840e9f63018c02f805d1e72053c8244fab89ee14327d4c7051e053e9e381806300be13f42ae4f9b80c6017c02e8f4f1d9614dc79c4f91a4363e4406780cb0bb93e467cd805d0eea1bbc06780bd1f2213b415c8f9f819e02f4278866309d93e4602f805d1f213e6e02e87750dde017c2ca87030e1e3e4405e80cf09e213b4354887511313e46829814f1e913e0e39b825511413dfe382870e9217004400e86670445236648588d89e8b47e42864f418642087a790c5b702613c0e030805f067e0db2770c0611dc2092c124907c9dc3018402e8eed048a3b5a768ce411a111b1638086c50a753b1640788269d63098403a4e8d879a08fc1844e8b85260d1c1cc4e898a96051a741c1e304570b6c1154e7fa37e470a73ec0d30186077273cc3e508b139de04f917d014505062cf816e820306a408081409ceb015c0d88cf49ce703a40ca809e9ce3140c1f986e49cdb0dcc5234e6b8de64672734c4bf0c960fcc22d4e658f6a211431f4e61908a207a72fc14706e139764e6811d16e52406454811d1201242e48582051171396e02f81470042035a72cc061259a008c06b477b8b4a1dec0c64e2381160ea47114e558e321ca2729c4fd1c9f1c1c3724e4d87fe392630186129c8f0ff43094e438372276a495c5bf12561afc35e863f24c61cca495c5bf125638b2720c5771c7f0ffc69e45098d7e142430c4e3d8c0238ee309846d1c6f1ff441d4e338e0e1562717c66f114b180c452863e9c5b16fc2d14e2b8c0620cc412863e9c53056c2f54e278cce02741614e2383221dfc2894e2185ea1a5270dc6770c4d3866318870e9c2f20c44314e1584260afa709c63b21593846102861a9c1f15ec706c6ed2431382e26886929c0b38147c184651efd381623384692079380e2db80c90176021c04080250026103c24984990d4613c26ffc4cf07f644c26fec14f1e5137ee2c78d389bab16bc6ea4df9a2ce1cd26f4c08701020094009865f1bd137de20086129beb20342864df38b6e125a6f8c0c50176075a6f7c6590cb619743454ded8cd61cd26eac6631ba937a620784989bcb020404283211b85377e2d6858b1a21377645d8205121d3756043808109c6125a6e9c6030c2937462bd8dcf89f2143a6e5c8ab023a240a6e3c4f70ad2143a6e2c7b50e9a1a4a6e1c6650585219643287b49b771ed441c86129b6f08144754db5908a19026d9d2570e690e2e1d0838a9b6313c424b4daf8b7e16926d6c2710a1d36ae06480bb09e12c4e589888e9a9335242864da985ce07d49664da7849e08f26d2c2e103da093c9664da38096028a533ca7907fa299a6ccc6770e96226c6c1438b84de0e2a0fdc1fb03fa1b926cac6e503fa0e726c9c1ed04a64b323efc4a707ba105c3ef844e9b2317c42ef4d8b89560f7431184169b0f01fc25487da9b071bf439a4d7981ea4a4a23fc5af08fe1ca26bac0f51ae306ec06b4d6b898610826b3c2df056235960f7828a9ac3358478c82432155358611f824b1df11ec63d8887886df16c42c584fd06dd357e30186189abb276c06b80830739356623384651ed1353634a874d110105467b881511eb505360a685a49a8b196c32f84589a8303dc0748f6e9a07167c2244ce5886e10cc81f4bcf809a04d24edc08505d2035a4cbc0510059264618f8667131b025416142778596079414b827693074b6c182497981aa030c03849698d220c224aec54512ab1304210436789760d9a4a6c64112870eb4136839692572084450881f108a19bc31f83378d761cca197c33701820cba33cc3b7068e0e5a2e5c5cb0cf21cca488c9db074e2eda475c6010c2922c627b85630a1d214630086710c2a189c409c82310651fd627b85630b864854287479d8bce16a641788a0891f) (q (ReplayFast.packedGroup 6 0x9b496285af0e321ca437386cf0d8e172a453c4bf0d111b06939852c8b974b148b7829523f2190c3608b6f138a23fc5bc8b7b16e60e9c687866f0dee180c4258845109220c444f88610c2a3fc42e587350d261a542e693028d8345bc14a92fd25f6272445389d5139a1b0427c86030cde1bdc425884f108a21244188821113e218430a82dd0b46172c39a86930d2a0f240d6930381ca09141679254a5f745bc97d93031a1e19bc37b884f108a208444f82dd25e61cd2981cb8d20f215842b3855916f94bee5ca84f91a1e212c427880910420b742d181850b92143c97d8b88a5fb2e4c4e98ba509f2180c322884b109e202441082dd0b4606142e4850f170e4bee2b08558a3f32ec45c889d116ee1bdc27c92fb23f21c2c43d833b015e4bfa97dc5610ace15645c252f98b02477a962d2f9258a4bec5cb8b9f0b0241e297dd2fb25fa15e483c892b17194c06322884b071e14b297fc2dd030a143a97ec92b17294bee5c98ba51a33346494b52f997622e445cd929516ed4bde8f6918d17494bd67388d68a5e70eb4977c15f07314bae3008dbaa5d3135c84352e78ac234e2972d179252d4ace95980d301864b02970c84325bb0ce41cc52db884e189296cce61252d4b4642492cb90c21a4a964c4d70d2545162e49144a58f1bf43388732a58b2dbc5bc892b16e14b0e2b0921aa5831c6437787290b5e075a95fc5bf24314aae9558c90a57b19c45d452b9874e2d3295bcc330ce230ba959cd69255f0fcc1f892ad868e1bbc38c87050dc9451620a9144a55719c464552a38e1e1c543818594a5430edc1ea52998cde19dc64652918dde1c6438183471ce1465e3379196a46748ec91992870b5e4a4294bc4f91c594a5627c8e2d0af247f4296529181a6030c0ed528d8a0a1b92943c4bf09be4a1c357520189f2480416e528b97222e6c5d884f90af24a267169201a4021432943c31d250d489630192250c254a1e38c861f250b18cc3554ca38b92328a940c10706d949e628281431a5949ce1ff8d3d10f549be028840ea46749849379232a4db49b4673526f850209f49375271850209f4745526f9ad2007c0438d791d1548ce91d9233056a492c0ec526d8b7e335a919cd6924c2007c163809509061c643948e43246549866b48029246149763018645109649664188e4ca49b0dd451e51c1a38a4702925c4e304e949065a68b5105ba34663018d19103d48ee13e8087064248bc6b4801f00520f94918923b247e11e498c86aea47f1c64394849b0d9e139c5488398a4770c849178719010e025424180d70e520eec919c6cf073148c60da8178a45f137c916c4bf0d5d48a617488969c8b39141ea493192620f42912c7890c89485e20a8624a42b19bc8714da1875e2f62321d18d1b42190a907c3ff23c9481640688830a59480e2b09206a3f31d2c8ec51f18cde48d28f6c9d3074e2d5a6d0c66f17493676422889f0e6936366ce8d8d0e6236828f5c6e90dda2dea8f0c6711b05477e3a585aa8f8b274c1d18b4287231c743da87c5108a0e42230c461244d476e3c48614a3b321ec38551d78676212428686bf0c89473e8bd8b31074627028e4cb51074e27328e2c9c5074e2d228e0cb7316ee46de375918ca36327441d38b54915323dc1d388a8a34f0c841ea41f583ea0b9c149519b96762e5c4e5919b173546865b989c5166a2ddc8cdc6eb0c060e8c69151978cee2eaa8c6c6031a451b0668789d287231914360860307222cf28c4cb3d074627328c0c5790ac62e228bdc3a7073e26fa8bbcb410746274286ec9d507462d1285ccb5916aa2d4483cc52d0c0611843224e778e3239da15ec217057908be0d5822e912308e4448488981ba2222833c6fd20cd404e3b490129d1b0b3c74650638e3e1b2271ec3fd1c7925a607289689497130c52540ad81c202b2830c4c920f13fae1d192249cdb198485c4e53a0c2418a495c66f125505060d681409bd30ddc7364dd78de2394a6bcc2e31af136460dd8d9090ff12ac43f487d85ae21f243bc05b10ed373624f90dc9b9316dc7f54dc18b5e37a26dfc1b7028d01de03d871700fe37348ea8dc900fa37049348dbf26a601dc6eb50e58e3205f4014871711ca034c6b481bf00d13e9e2c68fa68fc319343f0479985ce1e6286fd0e521be10a478251758092088a8b6c28d004e05e28afc3e50a5d452e304864491b7182469140778c4601da2d0c34706d1063e393818e88e3452c8af88db08e223f432f890d122e1bac2d08603109620948ba47f98b22481a238d15f11b645b448d914b121a0ff403f807909a211c43fc88310ffa1bac30d82a30f8d457e03f80790cc2199c8af517590621854151921ca2db01fc03c916ca29701fc03c914b123645b632e866322bf245c47e890d0b42213c3fe83fd08e5452e8af89172296457c48b884910c219bc34a515f8cbe23f448683fd00f2197c47e890d00fe11cc3fc88310c26180403b514b8b4224328a4c027002a08826a2cd450ca9447e371836ca23b0d041cc511b83c608ec1145117898a27960e285dc922324441cf83a313c9279e1cf83a313cd441e2008d5ea20b0ea456151038b5a14aa753c1591d4d43f6383841ea1f3207441088311142185435d8736a0f310b483c5053873a0ac4437485ba03e3d2c42d8f50a03f414c80f50f587fa317a877cc8f08023182876c61b21d7) (ReplayFast.packedGroup 6 0x27348c689c3139a100430184830c260a8471b518d88021bb43e3888f231a1ff44188473053e441a960c7b5108a49c283cc0c320f14a1e315870ea4e3182433b863ea4c3180c6dd522d87520e9c55752259062441a46dd18d11b548261a383b707313e5e55f83a91f2d47f608c8f8ca0f3035425984bf1ade48243554f978dda2afc5d18b670802022c3e387fd08e53e5602480a08f0719dc5a9418d8f061f641d3839d072e057c1d6818d07a2022417a82c29f27184c8b9852c9f1b203428a4e379c6e11ca7c5c59d0ab13e2669e85aa9ccb19dc1914e3d87e6183a6bbc59d1c6535be259922c9ac7133c71e4d57875a0f5246dcba311b62e82565c4f7162526364e189c70dcf10047d544839386273420092248503170c90c41db82ea076c24182c3058a0c748a482810702034c0df8d6903e24c3a1c0c17915950a061cb839b069a4c6411041db82ea11ec8d08719010e10fc30f81db09c617f472a89210ac21b9c367839d072e057c1d68281097e1abc17a898d238a0e024c6c38122de4acc2968931a3fa0b721c0c931070124861a3891b87860e5a0edc17503b60e743678e5490af1bdc37e8cee83b705d423d81da8c8716fc953447b8e320c8416082c3245e120c4648d690d9e00a41ce8391872e06fc0bc43838c062c9a140c31105020bc43574381a3be2d62191c6031cc90a06188898d01ad05d60ba92e1064605d60ba8381072105d61c1826d010e10fc38c827d02ea16bc30f91a1050212cc23d84e309ca035c45388570c86245a42bc71900f245ac1dd8d6f1ac61cc46bb428182ea0e0c21f85af0e32187c13685fd0ac2245c4909079121905d638c838300f601e40ba847908f60a046ab8728850305d4259926082eb215c14086ef02ea47541c18f891ca9215e0ba91d507063e24943891b1ad2025442b4f8980f601e4241847d1f1e3e4c2128f8c923705d48d0827d010e4a1c06b81b924e10a06136843f258905d60ed827d0e320e0c03d807904da10fc91d88a7258a187c24181751f263e5c140831f1f121a4448d4281870601e403d923b04fa229c38c861f09063e5c7ca91a105024b0401480191f154b066b480d325813e2e03d8079010e00b422880d707761cc47c5417582ea02fc98e4175887e09b491d92c5246205d496053258d5e0c743195323810e4594294852b07ca048c016514599ae33ec65c914519ed4c8637f85c9254d4c7e6b484b30935457e043802d025e457a0edc1b503b64c760bc80c3005235a298dc5c3192d4c6600a801902f2034c6b4492d8b66101c4965317909620c47244e2f8dd21bac5d34bcf89ae17aa1c1c3830b6e02747178bcea5c302742db8bcfa5c24c5c91e81a5179e04d4163801705be0a4a98bc02700520a4c06a8d68a5c3034406992e09a1302bc68451458ce2451298acb3b073e2d3a989c677198d4c464938b4ea61f0064110530986ee2ec28d0c01f23414c0e18c82c6a5ef140c0164e2f86460e0a344c4f90d111c6e98183210e3648bc00f8d689a1f057c16e46898b7e38b405788290af6179a191c26d087e1a2419193091a1e212497b886116e638bc5bc4d0f8c8a180c6878ba4a6132e345c98d0f1c5e4c06412885ea5ef13e404e85b7087e212c427880910420b740af81a50232144c1fb8dc909664bda717c66f1c5e1a4c1fb84c91b910c8e38c85b7087e187c5d8832323af07443a24689850209f438c85b704da10fc30f86892606475c5b98b6f16f6180c322884b109e21144188821113e4c045b884e31b920fdc72453018b7e33f4911815f075a3a2a8ebc5b70e32187c21f930109c637242fe83f70ac2475c43d852d24ba2e9a980c5b70e32187c04e843f2602346449389070e364c1e1bb8b4e9a332e9c68c8b9ea60316dc38c861f087e2e345ca8b8b0c0615e498053038e3216dc04384bf1ad2007c1f28dc909ce035c39481710d9e392e0dc83988d131c645d1891516ee1a2472552f79ad20694945c029003204d291fc6bb0e1546860678d6886472e441918b76a3370ddc5a8492789f216dc94b881d015e202441489269c971c642db861f17621c6c3a2c37716a90c8e5d885b717364a2c2bc929707ee02bc41483228e3702742db808706421a84917847709ce48fc0b880d68d1302742db843f097e1a2430f924b0b970ffc94543838b964bdc1c0d3090f8a4c1c8bb871b25f609b421f91a1231213e43018645109e211441082dd260626fc1c083830e8a19bc49586f71c96466c86e930d8b5e187a981c43f260e09b48bb91890c061914427882105ba212c40484f9030a4c0a984d30722f645dc97d826d087e46848c486030c8a213c41082dd261a059498489c0a61b2cc4984d2970d42138c8cd530796720e8c4e453058b1e1c0c2ac530387fe144a97fc23b0c4d4bf6406883aa5f712fc17592e0a5ef172c1c8c26d087e4684376921d23fe4bdc8c68391167a2e340b289cca5ef2d045c889d102ca0b72970c293005635a295cc9cf074e2d4a959d2b9139149ce36f86d30ab149063389234a4670dac8fcc1bd021e05e28f3cb9b0b7e479a8e0c0f709e123fe27c884b109e202441092fe8b974acc91991d5087e172a321c8ff23d647043218d0f0cde212c4228849113e21848b786f70e6a0eb48fc83cb0d2947e65a88b4d2482180c27c815f25c145be4ea83a716b123fe8f592f68b97)))) (q (q (ReplayFast.packedGroup 6 0x46345b240fd8906172c37780fd026e39542d889d0890703f42e586ef026e120c4e885cd1c1212cc8ea843f1c12117c06190791ade00641f28327124d120e07e85cb0dde475421f8e550906382422f80c3096635bc00c83e5063a249e93e8927131a0ffc4ff85c90b7e4a4465249ffa26244a42168f2c931b337462c85bf1bfd24c65d18b9b16ce358c5d44927999233046268d63199d172e09b80fd0b962ec43bcd1d713a1172e07e843f0b962e8a344c3ff1a9106162008d4882d315dc1ff850c81fb03f409b91d50e3210fc0b48689261a06140e88e0908be03540698d6f005600a41f88327051a05e498290c1073a1b5c90385610ef2180c30a883b101a26323bcc9ff0b46282a344c6ef0712173421f89cb13924b6499845cd8e3245f22d1c4f90dda182433b86fd24e2452c425889b1086249c39a416981fa1bbc09b843f1caa120c704845f01a600a41c485b102d1120e2db81da871310fc70484b3097e0e2424188331c99120e8ff882526950e265cb8b63171a2e842df84cf0cee45420c2c1d103090b761ff8de0854312cc9a340fd81fa1a2409b843f054216bc27185fd0ac20e2425f86ed05ba27545618ba703a22d641d2932706450b7616e8482871346840438d6904ea00640748e771ce6027c367839d24520e6216ec6f70dda1c6435791df0a5a21ec39480af1092452c36782dd02be0e741cc826d07a642e41c483a51639120e4e481d107570ddc5a642a181fa1a2409b843f1c12117c06184b30052006405183ab054227545618ba716d646340e88b5885430a842d885fd026a15840d2852d02be24c2150c2a1135d0eae4e481d1159905d61f2926e81fb1a2409b8175087e382422f80d3096600a40b485b10bfa158407e8ba7172a2dac27c8e3681fb0a5437691b701fa477a0b4c38104da120a07ec4f906fa14b443d833b015e143c2d182dd01fa17340b4877906ee0eaa8dbcb8d1392180c2d88d1526a505d6271817503b6372404e83e524de0b128a5c60909f21bb4057884926160b748db914aa52b228446d5181969a2adc5c783a52581236e33b86fd0e6521b627c8d488d1304dc34488db10d945fe2008d3c9a33057c90448db887e45fc5ca88db1a3145fe8ea843f269e46049629295252e272c55c917f0b6e395436392590ac2159c2ac8b7ea52f13e430186f70dda4a5c2df881d103e2084421884511420ce41c4894324454a565c58ab70af24966301852d10f620d44248615053a0e228c0c43f171a4a545cb4e378802343e71b880b0a1921b6344843f24b221b45ac9295169d21b6376886d15862e7c1d292e490db13e437686f723022e5c55c8603074a348c90e886d04da47fc19c8d0ea4b31bb45c58b95169a2adc2bc924d874a477a925c3a50f8d460637692970b7e208445092590f8d2b365c68b4d16be463455b471b959a47da344c689064235bc8c08e0884fb389c13e871aa303076c0ba8e26924f0eb419c83968d1310fc8c08927172a1a245cf4927887e076c0ba809d1c4e0c749258927249a4c42925cb4d06ea28ea8c0d1d5087e117c1f89345174e2dac5ca8b9f09f2492c2b08e3323014d169a28b9716c22e2c27c858124954d162bc93450c064d449a984f9252e16fc925882126922d1a9a9cb5f08023e4a9a8c5790dda477a9a2cb51171a4d1494b85bf10424d2645092598792488a925c4010a1a202c41c87fb108a441c23983890402022413682c4826f492c09b934924b14d3e704845f01aa00ac9a6c28d0cf14d260c086ed087e2e4455f8f970752061490e8b9b23fe4a5a9a3c4e31c11496609b924b0e324962986d079261a382292cc18123621bb421f8b911f2e48748ff929717364c3497c8bb0a49706040ed8e09096612fc3508137236210fc3768b9116ce2e8c27c8401111e48743da880923fe1fec28982dd030611ca8dbc26d24b145b6045819091ff057c1cd4185810e16bc0c28e5501aa034c91786cf07a647dc8b6839691b709b433c484f81d2027a0c3c7030dc906166b480192496074c04f4137830210fc09b81db030e4b141d4884f24e22af209bc1811c12117c0698029003205e409b920903023824061845f003202841f2802901a61bb421f81852392117c0148e0901a610fc1c0826d11b5213e1d48ab7109e23fc4108561236e4ca62d793289a1f343c1ce525982be0ce41ce41878302061c92c81db268e0ea455d5347830e4964376843f269149660c08e0908be035406984b3097e35bc01580290d420a340bc83d30735061e0c086ed268e061c0ed922d24b146de55b92971571061e0c0843f1c12117c06180d3005200641f280a1026e06160c2826d070106160c08389236e213c95983a710420b745a38185030e10047b45349911e487440491ff26914d2e9388b8f252e2e629a4c181171a13e494b8b970b5e138c2fe85611cba143a9a3c181239210fc9a2c6ed243a20949388ba0a68714e47b9534184da0e227c6cf8d10754cfe1a38679076e1c143e58368a31b0e948c6533d8b861cca99dc70506d1485e3048677242d4ce62649086a66f160c63e5335876e4cce19383d4a66349c44e74d498dda3522997c679076e4b82996c3270d5d4cae3829286a5f31bb497c532989c617f2993c67717594c7627186aaa6330ca418a80d6a5c31f2c2d052c58dda496692c888e9c6f20e472442a19386) (q (ReplayFast.packedGroup 6 0xe949be534184021e4a900c4430802424c900880b02be21149a0839ca7a32fec1b98a78a79f0f9c20653cda79a4db49e753cd89f24f329e7cbed06e629ba9e6c5770b954d1e5c68b7d16be4d1c857c401215d4f2e200886ca78f2b6c1028a588a0f1c6483c839d004e141a9dec4f90dda0d0438c81190242143c9de815f278d4f26686830aa78f41e41ce85078056141c0fd53c58dd60e0a9e1c40121264f0697e861aa77f0dcc60a53bd900a20348ff8d8f17d2492c57553bb8ab6157426085dca71b005c013938ca7734db45a353b7986613545f747d78e9a1f5a9dac0d309d94ece1d6826d0d4d4e76406939c94d729ac1b98beaa7230cec9c853b190124e469c88dd0a75f0e942bd9218a75b0dcc5f353ab8a061b929d4c4b31c114e9e2df84f9068215e49d1881d113a36bc91193a582be0eb488e53a390124e729d0c43f07ee12429cbc15f272d4e7e1d29218a73b4e44287486585f621929cdc11911154e661a0939790de1e4a8bcd17926d54e562e49393a3fe16929c8c11906a94e3e376937ca71b04d49b4538b87f6133c9c4c577241a424a9c3c81d1012424a9c2c5c3258d4e0e4178868a7034da49bfc04b03494df62679270a52b208494a537b85f61a52239c29f08e54de63388694a6ef0bec17c8a5a929b218442f884922ce1ccc39c86bb12994dd61d28b58a6e7220441f8626a6e34a249a4534d96b62acc9a68b48a6df366433b860912994db627c84430aee0fec267850d08da1fec405536b89f216929b4c1a501d2028a6d7c4f91b5d4d9e5ac83a515854d968ea8558a6c7160c5fc535f998a13e464153578b0615f45b84db18102021c05d80c91b6142be27b8d48a15b42b42bb8587215e31c2856d0ad0afa4d5a856d0ad18d14d6e2738496a6b3020c0119078a6af15946545355a4120edc0b89353828e0bf29a8c05d00c209a29a7c5bf17214d361d2839aa6972e542b68b7ca6932ac41d28b46a68f2adc1d28b4ca68b2ad41d28b4aa6630ddc5a5531f86824c6e0958354a623170c2df8b7ca61b2afc1d28b548737110c1cd530594660e9450b52f38b0e15d45bf52e595820e945ab4e4b9c964aca8b4c0af0e964b941d28b55168e45a45a652e5957e2ac48b48ab6a5c302ec06281dc869f05cc83c434d869a0d3c01652d9810602040d252c189ae458a959c1a501d20772957d31f09314a5e1fa802ca5230f9422d4ff18cde3fc2944c443125534262de8d0922c149c62c29086a4c7182433b894d1b0549662e186ff0f9d48ee35e83ad0c82169447fc26d11fd48b62e18c048b430edc2d0522989fa163429451eb8ce21a4a8dbc4c3061533f61d69150873748748ff87b5108a16fc67e8e2d02be1afc35e8645254e09b41cd4de1868e37828d0c66f0dfe1cd28c6c66f0c7e1aec39a5181876e19e438392e0a2bf13e49445151868e1c146f0514b8b86179a7cbc41520cd14d630088eb106620e48b3882311024b1c8338535244d358e1f2845e9263011c04f471b810e03f437891a1126216b468a8e771c12117c06a80d3005600a400c83f107ca457c1468f970a5e064c38d493184fa358c21f89308ba3459c2e851498cc6187a73bc6651ca937d638c8df484fb03f413e8d15077539ce2df931a84fb03f43788719010e468413e85ad1a2a382422f80d501a600ac014801907e20f947cb8e7322bd09f613e843f172a2e7c2df8927175937869708396959b17242df8ca884fb358c22f802b1c1212fc25980d5159a358c22f83e507e200ac70480d301aa03f43788719010e39dc6b1845f003200ac8d080fd087e466c13e85b526461584230913084fb180c22f80291c12034c374843f1bc24acc95c827d124e16fc5a7513186ee2d4a894c15f23ed43065a983a5157942e655c83a5169d41e61ce839905d20a327cbc5ad03a2457a73bc5ad109639ce29781930e521994146871a9ccb133c2f24dffa2e61c2a6fac3471bad37861c0826d1a450e6e1d6839a9097034c4254d6381fa345637886630b663952667c5c9194133068a48380994b0fdc2974b1d803e00648af484b8186075223cc34707820e5a13ec3c908f5076e979922281fb03f45bb80fd04fa11e433186ef0b9a27140ed8ab307522dcc5ba86eb087e399223dc67724e2498c6c1447984fa0eee957845e84fb212c58e866304fa12fc6b480290d1a03441dc82eb072e0e6c36785cd02f109f6331827d2342021c23d84b309ce11e46b48e5500561b3c1dd83b9062e0f521ddc0d7051a0eec1cb447b8cc609f43578317068e19e490483b7051a1f2c013802b1ad2034c0bc85cd0d8e0da213ec66304fa48ec23d427d8642198c13e4c59a4b2477a58ec84b1c12117c06a84b3097e00ac566d34d0d4319943504a0b8cee323a4c6c31d058d212e07e884b16e511862309270909703f44c682a116f647ac21f884b16e927fe1fe8f92909719dc9388323109647141c785b11a2a489a4c6c0fd16e22dbc2df843f16ea249e938926311b5172e1ff8d0e8b4737d441d448389f20e2627b8c9e826f48b44d783a5138103f68ea80fd0cc6117c1f883e50712120c982813717222e8c5d48b8507fe172420a9128890703f433183890cca10fc09b8bb11f2e1de209bc43f01fa19943318e0908be0354015828d0cf204da1c4c0fd0cc610fc49880fd0cc60e2209bc6ed2302168c5a98abd1742) (ReplayFast.packedGroup 6 0x29ae627928714d521ae1a0870522a20f0c8e98355009a04840a3836d047a205e129870e869b0cdc151834d102e1fc42df886b17de4e2c5ff486b8b7e0d044358443124e17445fe486b8e062fc45f392872799205e1a68341066e16fc4358c33181a1bfc27d856f102e14f409d870526560db48e9835511ff013411e48178dfe16fc4088817015e22846c793a50e6d21ae1a682a30b7e0d0419b886b0886249c2e8835502562ff2435c3410dde2fa45f8856f0e0a4cac1aa8a5302564ef49d6434d85460cdc5f58c19182e180c99593c6866f0a8c19b886b11fe0d3455f86eb162130ae35e85a4962316fc1d2874b11364b1c5d44af1a80a311247fc2a3066e21ac55b86eb05f60e9447f8c4d09aa1d5a47fc6eb074a1d2c430866f259121ae5a6834d16a91f662da9228869b4dc491d43378dd60a8c19b834d0fe2476c2df8caf26821f6457884d5080215ec43591a8869b0a8c47f85bf162230ac5788b0b09aa0d32615c5bf0cde24ac2218aeb0ade1bfc9d94b1186824e5ca0648ff993a0e94a04874b0e3a1f543d493b0866f0cdc3f893fb0b7e1a3ca0a87d917de4edc200938890d7482c84947d98b7e0d04a0945d18af6480219bd22d28060cdc3478c0d276e0d36a03856f0bca057c41385d122390cde1a0892b08862fa49cb940685471c642db91490fb20a8c19b8c2b19962c842df83a5174a1fc47078c86866f21ac1518ba3054621ac3ec92e116a22aec2db8b8d0cde16fc7c883a5066e2dcc2c692291a2204a4202834d129a4b02435c2a30b6e1f643f88c8d162223fc4354c0f8b7e4eba47fc3410b7e392a19bc5bf0dda1d2c47f889b066d21ae57c8c8505f619bc43584d70d2d2c465888c73074a1bb46074c8d868230545fd85bf0af6135c2f2939110510a8e64685b70e3245241518baf0b6e1c648a482a31a1632345ab87190b6e45246488ac09da3161490c4c918b7e1bac38c85b722920e943a5889b11b62eaa646c5b70e3245243ec82a31a1616fc1a087f1191a392c57f4c8d8e3216dc8a487d90fe20a8c68585bf0dd6323461993af1921323638c85b722921f643f883410546342c2df86eb1da20e94925874b1042226c46d8c8d26d74e5c6d74ed18e3216dc8a487d90fe20a8c68585bf180215ec1a083ff272e4daa685c6eb19aa2e4c668cc19162e0e941a0921d104a4dbc66842a3a8160a8c55f82a31da216fc7c8940b0fb219bc46e93eb1a150f2e430889b0d2a0f2c39c523b8dd61d2c90e889b23fe209491d4d0b8cde16dca008ab28547342c15152b39b5e057c95981191ba148ee2df86030cde1ce491d87329da3502c55b82a328161f647688b91282f0e949624ed1972216dc5b7922907ee3b44960540b854616dc3ec83410fe2476c2df8caf2682392e2bd85e710520cec0578dd11b5e04640af8e4aa6830d04a098afca3b732bc57b9341162921ae1d28861281621aa151c2a316aa16dc3ec82a325c2476c2df8f912682505a47fc5bf0e96487444d91ff104a1ce46d78641075a23faa0bd41716a950661fb91bca82f16dc3378b49280316349148d11025210141a69400a3b7305c33791db27d62fda8edd22907ee4b24768ce171c910a8e3ec87f127f616fca0a857b1da10a66301869505320a8c8ed93f8a82b0d045ff94138cde50064a692c8a7f7305c5fb93418cde4faa685c6eb074a342a67ec829179d32be37583a5181f1d2c38e87d50f524d023ecd3fb02be1c642db9149181e39cc3ec8ccb195e1bfc67e8d8e8fb3303c9fd815f1ce6504c3ec9401281a1ad435c85a519fb20844508cfd0e6d1f667398b111992325c1d2866f0dfe1ccc44d88a30f4a1f649a08b8ca8273024a038c14a7db02241fb843f27d9303e9fd815f0e3216dc8a48c0f017250045868b171b1e15bc240540181723274a038b0b0cde5004450882f09ae46a2a00ccfd0e71327605c8b0328022c52607c6eb27f6057c38c85b72292327460754118ba24542a05c7a50fb24d0264ec3a5243a47fca06940f281632742b79218a81f16fc2e18c9ca81b0e9490e91ff0e961f543da84d327625024a05c5a50d7a33f49535409874a1d2c3ea87b509a648649a0856f16f94ec61d293412621303e38c85b72292303c91686eb27621d2c90e889b23fe502ca0385a5181a1af4a04540b980a305c37f94098cde1cca9d8c7190b6e452460794032762501c9a24c0f981e501c60c53b1868248b4a01940727620d540958bf4a80f363c41088a1280b33f467f5403a45a301460b94018dfe15bc33793b38f3a1cca9a0c2fb07a24ecc9a08846a7ff1bac93053fd8cde4fe205cc5bf017148b62df922ca7f70d1c9fd52b3a56603440dc91f6a7f741e41ce81fd27f64ab26cecd9d27f14fee1cc9079004e1b541ce87cb07864fda9fcc6030c814fde0a3836c9b2b1c646ca9078a7eb16142f253f385461a529f8c3ff212549c626b9270a7df0ffc4364ed189ae3b429f6c4c909254fae26b8e4125954fa61ff84f91a1d36d63da86031b694f9e2bd936aa7cb30541d28b10a76313e42d293b110394e1e28992fd1c914dae9c3936aa7c74c349be8b66a7c313dc68753b9a7722d529efcbed26da30a2912d225111d1a262bd8688a7bb1f9c21e53db905e17aa9e3c4cf07fa4f1c52c85850c3201ac9ecc83b0fd610f29ebca6b0802392441d882f0aee4f5626785eaa7a7))) (q (ReplayFast.packedGroup 6 0x17445cb817b0ba231f465e84f904fa338458d86e92746223c1d28be9183917461a385d1076e207c61985d1868e17440bd8c4b263617440bd8c1518972d442c186e915762e342df939e982b0ddc5fd93a7182917460bd827d174e0d042e8417b868e05ea47bc37711ed169e31f8e610b4d2c7e2e48b1e986719e43e5834f26a930861a7839707321f2c0b88e5e963f13ec3e3932110420eb497785a482f72c7c610817b169e0ddc6194c21a63605ec6258b9b17d205ec6258c3306ee3082625cb1f189605ec85c8b7125f230ca625cc4b186605ec8e982011ba620cc8b3882524c6160463f4c4b98661bdc8e9820115d5076e2e481da988f4e749254c43880a14ba619c17b04fa17445cf4c2980a21034607c02b043d201e403853c8ba34c6c2e842558d8616920bdc17b0b0e0952604c66f05312fc627c81db90f621e4057916703b6169212ac255043605ea1d5c26d10924fe210dc5bf043614b212ac3ab230209525f6c2cf01ca49525afc52d10f60a8e41a8e4c84ab05ec151827d04aa2fb23cec601244e45cc30a4255a6964c445c88603156e1bac3ce8ff1172634545af8c590a5a3e4c441846504a91e76988879c97db05ec1518bed26222e445c7867721c52fb62b6857918cd0eae0bd82a3075505ee0bd918117da09f415186eb0b7e2b0c9ba8ed082f72fb413e82a302f648240af85bf17622e245d692951b1d05ee5f6827d05461bac5d88ac316b22e243019375249620840bd4bed84fa0a8c5ca4b1198360e9458c4927841e085c016481f8e0e37822e8c34704fa174440f8c2d17d22e9a40fcc890dda33c459183a50e96487444d882524c633ba2e8c27d103e17445cf481f97da2c442e8827d176209f4301920902be19e41368b951b5e207c422892697db174413e8ac3068e09f42e88bb104fa2c442e893750dd648748ff8bed02be36bc5ca4bed84fa174430186eb26ea4874412839d04da249e99386408ba32c4413e85d126be09f44938ce697d7198c24d45d197d21742389c4011f1a441a2e8cb1106824d6413e8713165a15ec58c85bf0ba2179c57988290b6e0cec05792b28e2709f43758713186a303c66b4713868209f43758713074a492c3a5921d1042226c412926326d6334a389c27d183616fc9cc815f07fe1c4a588c27d16f62c445f4c341163f0d3c33c83b70f9637843839354962309f46418b0118060e943758c7b0b7e3b42584c3a527dd0e0e2008aef1622145214cc6eb05321d2c90e838310c2209434a829d852e4fe214cc29910c220d44248dd3053a4fe2578d31727f12bbe375922495d71c2c8b98dd294d7198c2e64713a7ce306a13ed33f04fa1c4c1a38aeb14d631f2575c71304fa0d1c58d8c1d074a3374376921d104a4dbc66d4ae99bf2217a535d31b172d1c4e13e8713066e2e6a4a1c3ad0f491c4e99f83370e2609f43f690b90dd61ed441c8e4d16e1249e1ff857f1a1d21ae17f90eb1ba51c4e99f87128f4b1bfc27d85c9029a1cda389c27d0e2642e48a883ad0dd62e2c9908b7e869f009c1a742af8c06226c44f88350f4a21243a68d5f055e18fc9f686968e270d0498d83410dde1c148a883c30a0e474c1aa8173009a051c1b6823d04a61654389427da67e09f20bdc4fb02f638b2421c06b27b238423f8c7eb10751ae63ce87368777064c0f8439ba39a374a1a6c5b722910cde1a082a3a732064c1aa427d85460cdc13e834d07360eec5b18ba30b7e110c4938ba087770d341cd87f107764df437686b9190a110c71680af099e20a48d443bb987216142df8e0c8737312c5c687f1271e31ca1a6d3e5069a0e9455d8aef163e1fc49b68af8869b2d443f893df17f509f615183370bae0d3442183bb1ce62d8c1cd8ba308864a24737827d17490e6e3a5839b1136501465643bb85460cdc1a685d710860d04739886b12861bb41dd931b19090eee22183bb1cdd250e19b834d15d6210a435c341188615bc90c86ed263630e2421cc971ce62e341a0856f24321bb498d8c728d132d441d28aba869b0cdc9f282a3069a0e945778b09163d0d366148c0917da110c2b784cf1a110cde15186eb066e0d34421894314d61a241cd93e28d132d9c43586eb269a13e43444a6b95d24d224a1c2a3066e0d3442186eb0b7e250c3a5882914d6133c9fa4a6b97de21ac9dc8be692870a8c19b834d168e16fc5aa8443124e4302421c6eb108629ac574839b170a1bac3a5894295d316fc1d2930d0886249c55e4a6b8b7e1bac9a4874b11362bc446d8b6482f748748ff874b11361bfc67f8d8f14d605ea421cb470dd6210c1cd874b181a250e44d940490871bac98693450c06110c37f84fb22c2207440f88211086211445083390c8a250c67f4a6b875a057c96e434d866e2adc1518337169a0d345af486b8dd616d491483f724c10d3637593d2866f0cdc151834d10d629ac3f885bf15d216fc1a086eb26fa0e945f4938b15f92fa62df8443124e174457d4ae98dd6161490c85e7074a20a4574833b27e129ae3758a6b0b7e2bac1d28b0917d22c2a584c5bf0886249c584856f09024582575c5bf25864862535c5bf14d62bac5f4c56f0bce50444134a6b874a0dcc90c856f188e4cac534486b869a0cdc4358cd506e64cac547486b85461bac19b886b0e0629ac1a693d310d60a8c37583370fe2334457b932b27ad2c4608c820106ad) (q (ReplayFast.packedGroup 6 0x840a648e78afa15c457a48a78ae22fd23fdc57318e10e0e5808569161d003e0bd81d1001d02d681e8fb91d81003e1a3800f0de205ec1c18a6b016a1fec37588a70a5a21ec43c916711ce057c0c9910309ea45a2473c17b039216c41cc9079075a0f0400e88e70bfa16ec91148a78dd605ec2c5829d0a5a21e48b3887b109220d43018e4724c62d9223fc6031c8d0e0e23f80b50ff6003c3a2860302f616c41c184fd0a520fdc7c9447f801e05ec2c580b50ff61d141c1c377169a0e0c2e48b4a853b4c3457240b5868e003c378817b114e29ac14e85b10e3202d46ef84fd025214a438393ce816b003c37888a714d61fec375847f26ce02d2572cb91163e2e1256dc4e10bc1229e00786f102f60d1c4538a939bbe13f438381931b29229e453800f0cd21bc438c817b133716c439448a782f616c4007847f068e0d3c9ac829d039e07240a38a93220614c436a84ff080e308445391a3078209f420f899a952705ec0e481cf068e4d640948193073241e41ce83c1003a00ac3e5827d06da468c87e899b8c5a216a23fd21b053b1fec00786f10dd605ec2c5859126ce0a745358347016b02d423f494d8dfe1bf465a40b597122e542e48b89172a02d45b5433d9bd22d6214ec34702f60a74007858b069e0cf214ec347053911fe66b8b1f19710abe5d98c0915850a769ac800f02f616442c587fb0de216c438c87290cd20a741e183c1055e0e74453827d032614bc202847f0d06107c2f884c7112d229e4cf899b181223ca157c3ad02f61644378826d072a365437a8bb11b3a19bc33b8cf8853b1c640bd85b1001e1bc4394866902f6003c2c585910daa25340b883c10a320eb42d8896d0be2065424991d5114e45140bd800f0b2214642d88493087e162c14e82ae929b0d3c0bd839d0f9607249fb494387c6107a473c4e109d23572471c6030c7d207e134889304c91fee98f800e853b11ec5948cb5053a33e2007c17b03a2003a230c4f715050e0e90a8b56801f0e0c007846108e6207c3fd8b54903f1bcc535837717de100460b9205212511860078b5f0706003c2308377001d11865a483770de629ac5f38bf7088611845fe481d8dee48823fdcabf0dd649321c1c00f0d820e0a34bc92723a50e0e1c1847386ee2ffa1d5c66f1a9a14b21c1c6eb030a2bfc56c91df079247c20c2c37718123002007c347001d0536009813525b1003e0bd800f029a0eac2398383165a335c27c81d103090e0e239814d001e0eac0bd81d1070648045798b0917e50e0e3758b1118a2223c4048383172911ce007814d075605ec5808c411926074463d84430c061bac60183a507fa1ed469188390ff611cc6af41e9840a46f20a6c00f075607a40a64507906a4b2a0a6c3f9029a2cb461a8b0919ad05361fc814d0cc61c648048506829b0fe40a68507a6ce4fbc5ca440387fe43b20a6c14d27d22c620a6c14d0992100c1d293ef19b20bec3378e4d1c2e1a5a0a6c6eb0806053427c8c46829b1c1c379834f26b205ec2d8871912e23364337814d15260d548e9886f124e066473883e70925100e9f48c1a87f3324c580871918123254331900916f50eae6fd817a829b0814435400f801e05340f483f90806174437583ab2402061459643ab95e631241d58bf288072c445f443f98dd631c45808c03074a2c7c63d414d82f607440a643cb87fa2d6a0a6c6eb029a057c1fc83cb1722100c2838c0d161631141d293ca8a0f13e437585c90b4a207440490930802141a1fcc3cb103e0fe45b6920126924fba1fcc14d02be0fe2283d349163d0fe64a19150879705340b8834f028e1c148a883c10e1e474c6c9836c829b05ec2d8886f20f2474c9c6400f82f6003c0e8814c85334e4c90e414d8dd605345968cb9186a0e9458f8cd6829b053438c866320122e249b38b950dd62c7a0a6c6eb055e053461b8b2f075632ea0a6c66f05321bfc0a6429985322c3a157ccd9172a327c37f8b191622306c1a7817b0b620abc1d6833d87320e5c0b887cb26a50abe33782fb0e6a11bc157429d8cde1bfc2e48733129a226c1cd869510920a72007c1e9001e0cf4375871902f616c48a4840307f21bd42838b2b15c62c2c59283ff0b922c7c3388d3d0795141e27c88e307fe057c436850d07320e9440283ad256e37e21fcc6eb080613e4377850702be238c1fc8b0a91c713e41ff886d0a1a0e9440293951819100e5ff8afd075631b21fcc5c918290cf619e800e87570e9458f433da7d21c640bd85b122921bac19e8ae5163e31ba19ec33d0dea19bc0a68af509ca31aa0a6c5c9029a1ccc0af889b07560e7219ec6ef0a0e057c337814d05322bd20a6c6ff0b9213ec0a68732801f003c0f4c1d102f503fe06185e0801f1c640bd85b122920df457b9151075a2b6c0078c9b162a13dc58d400f8dd6180ca0b88e311ce2c0c58b866f0dfe13dc39a889b06762124985850d0a1e4fe420183f901fe07a419e800e9833495c8f04adb9832305c6048ada95ef05ec2d88719229231e463b8af709ca31d260ac5a5103a20249f84185992630d463183a503092fa664f90af18a12c6e1ff83a51a91207e9a38b6e8ba313e427d8c7089cb19b414c427d89ca137406b417b903e05ec2e8827d19c22c6c5cb85b50ac204ac688857519412c6e40f817b0ba209f4670857d18f9207e1a3817b0ba22e5c98d834702f6) (ReplayFast.packedGroup 6 0x28260288222940f13dc2b392050a1d281637592210d762c9a501c12b1115239e1008be08707239c1c14a018e2e197c30f49a989a20ff4456c6931c2e184a3dec20b0f7a0dea29ac9a90a6a22b491449fb8b121c2a4f9c86111361a543b3874093d30ef41ea48ad93d2080450088ad1412280c4f98a071efe473412e8d5693e70c9c999865d0c5606e48e381d726ba03dc35848ad8b121bdc50082010a5a2bac43d8a05106a197c30d83fd13e514d64f489a92452272c92a92610a6a281c99986af037223ba29ac9a90402280493088ad1412280c42891cd0a6a089c1d689fb0e0e0cfc1b4529587fe15f4946cdff0c354986500820105ea0c9c5038a030ce243ac47552558cd628041008a0324c2281c1939333115a0eb492a8a08a4c31bf430088eb1066208c312883510c220e444086930d2a10ac17a9227115a282292ac6010dee1cd491a889b113a20d441b92db0c3149363359234a49735bc33f8652a48719fc32a4bed894606cc5f6523b875a089c1b4522d907e227a3b3c3ad0ecd48a65f089caa44b0c6473652158cd61a82456c8ad120e280c1ea83ad03724734503862b0d661ab41788e1ca39b47848e688eaa40703942519254a23b180c41c8845223a1852900d2d10c7d46d68da9364a3bf01446684db58dd636d22acc273096a15628edc1b924851ece40187b2a303021417380d683fb0a3c14581fd0ca545a607985ef18194166030805d00220074193822304c53e6e18e822292b30cec3f342b98cc60ae2482c959120a3e442cd4905920a256406780cb0bbe241c02f8f9b0ade053c82c4bf1920e25247c887030b8624e22b6c9070e0e24142e18bf10ada018402f91618f620eb417e4fb1885244ca4acc9070b8616fc4ac4e2187a609a25f8c707019e032c2ef89070e0a258c5f8841513292fc62e18fb092eb16fc5f8495b8e0e3c0a483c97512b61c1c781890692ef1d34710446f8bfe1b84237861492eb25d44bb515180c2017c4bec6e10da60db24bac90722a225f45f0820112ea180430a8839110215c491351519f52241a6d6cdad0e15451641a884911d644769fc820104da0b0288bc66506421ab23b3c2f507a90a86330876684eb382433182a104e9441e445822090a31bf442850638e46418a4b4c2d112d12a4604e8a90a1ff193c97d50fd820e36fa24ac6eb2431047e172811e892712543938492a1f7188c6c592d7045943b6375874a861f0c7c18780d6a1af013c8f181308f931bec3e450af8426474a83bc1650b49387607b8e1ca07b15c491043d1874a0bec1e84fb987461d2a768c2130f251dfe27c811d0a1e1dfc7f54ec185ca35d23d8c7b10a593ad61bc8a369cdf020404384989cc3394c7a84e5f82861574642855a9c9f050c1b64c51982a3142725c6e10da60daa0ffc23103fd253637b894c998b07141e24bef836a48f2566cacd17de3312707c0bd019e13b26f4c50307e932e638393aa991b2dc48498b8a867b0cf46f48c8c87170e2c65c4e0d8d0234dc35742a984de0aa26fcc39f155937ce2c18a3c9bb301ac21d476b888611ea396c7510ed61cb26cac7191335363e04180850739357660b86b099a3021c6684d4d896e177a685c0d51a1534de16f82e50ca9348e16f828a9a2b02fc9da4d0f837a051a196cc6705c60cb25ddcc171775342e061832c8ed71dbc3b5829b0e8534260f7829099bb3ad40aa814b1d9133562ee8e3299a30f940164cbb81aa0a2a657c321058d32b617482928ebf1c5c112875e994337640344c9f87e2116264ec52f19371b8c1aa4c9786da0da40e0814681ff02fc07f4c9185da4b32646c3791465321626091c298f30cfc727479f8f3e0bf263bcf1321f610a487f45d19a0e32dc35843898ba20e2463d4c759ade3822320c8250c8131ce60183af179531c61b68c6d82261b92633c0c1017e0f1262ccb4504de2ec2628c7072519312e32c86810515311e090802c98670d0c1a2802c982b0d2460a43b980c203341dc4c218a9a306e2a186e4982f0304061868c8f0716243c14c15869600b2606c4b709d9302634686b097eb0bbc9664bef8b86327a3c1c57f0b0a320a14ec78316a90a1e143829c97d31c1c282834b0dc92f9e27d85c90a752d7e2da9165005a048c2954b5ba22e17742eb81c320ed2cb639c8d8319a616fc6714b2b813a37ca592ce330e0e2c7e3718368963715f49b14b198b7e28ea58bc5c30b7e2a0a58ac1451a592c2e60d85bf18492c263828a9295ef16c430f410b821604343724a9386960da2548c5b702ad08be0f3822e914f0ebc8f043b980be032c1e282fc869f198469b42af87722a4214ecaf718050a1e2c088a6830b05ec0e8800f0ac205ec2d8834726b20d3c0c2866309c629ac2fe86c703922b940ca839d20f21f2c143801d21ae0db20c2c00f0b12003c2b082af030a0a7490d83f98ae632e2157c00f0b120aba14ec6f1068e2a4c0bd4185801e162414e8707030a0cdc5d89203001d061600783f9030a16041bb8ad8830b16040c243f987f2003c19b829d0e0e480c9b392c487f3003c14e87070ac2481c1fc429d868e1bac19b829d001e0cdc1578b091566159c55a4b099612159c6048b86961330245bc4b03a39a1cca157cb03066e0aba581d2c3001d1fee2bf87fa88a311448d74afd992a15a465d4af78ad23042572c49708a309d422891b4829b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f413b829710a61eb494183b1060d37be1ed8def1ed1413e03e904ea10708e41208f751ebe3a4c841878b1edd420e7ba842d23ba3a4a80bc4772521401e23b8f689fd318ec8ea8f6c9f37053c7ad4f8b884a1e147b44f7d80de08ec7af4f798e623d9a1ecc62307b212bc20b4f478aa63bee3988f728eb71d6c2af4ef99df23cac216912e9df310942148f469dd7474c4458ed9809a04c2596cb4706ee2daa39ac7350dee2cb274cc3a1074a2cc26d0cfd71fd20a5c7f745499b4230b22a0c5490a821b9214fce99053e0a5c7be4e999ef20a6c80b4e978aae1b92742cc151a51156e0a287070ab539ee4d7811d1565395e6ac8ffa9c6338c480384691edd38c623584651ed938068778cee9bff1b1c367836c9bdf011493e4deb87ca103a0bbd08304923be208ac11502ed370e21684251e5d23d60958dc291bb23d41d088dc9b8716d496c4d6d954635b469f4db9810e02144464d8f89aa17aa6b9c4f70ace143a551c081010a2a8a6b6c01300463e6c11048f986ee23e24f7c9ef1fd5352e04080850f99351e14f829b1fa90c8e37583229a87199c8be47a3875e36ca320c2a904de19043d14d3f810202146e1402f805e222269dd07f0d6534860408013010a008c11082be932734844c98e95052e3a624c9c29b053e3b6a4c7c0c9018a14fc2ef494f932625ec4c7896b2512253a699c3471b1d34be06480c7010e02146f74d2b9dd618ec77d4d2789fa162c2ae467b810a020c33d4d219d2e3b641528efc97ab199430f48b58df61b366ff8e4885470274333832122fa49d41ea4289850a39b416280eb0141073e3c98d31009a0a220bfcda92166195208fc3a90e9503f65ea811f1a422f540bf80fd02b21bc437786f316f61c8c357936302aa04744ea86cd16b20cf49ac88b503720a8c07781cf0b3a34fa45ac6c70d9e0da412c8d27079a34aa151c6f10dde1bcc5bd8ba7123e19ac1d688b51b062ec4151889a8d9b1bcc377891f0d8e1bc436683d503a207340e382f1151a035c2618f8a9a4305fc37786f31711346e9c48b7a97ab05fc37786f10de62f5268bce4121151c968b9861882ff05fc0ac83770de21bcc5a487251a2e0ffc4334d178de21bcc5a483ff0d76184c448c83b101a424c5a647258de6466a0bfc0fd02b21bbc3788d3302fe07442ce8e311d0a4e2c36386cf00ea4bb444982591ada37ac1b688911c0105fe0ac80fd07aa34bc69983bd076e4d540dc83ad078e1c9436586ef0de21c8c379890103ae035c2e9849d0bfa052c0aa837902fe1e1403a92ed2346224c24d801700324c0c3e092350cd61abc32a845f098e152c3168db882ff0eb468b8d3b1a4e350c1b0817f1a42346c02c807b035a494c91a4d338dde1bc40e980ef0b3a4e2a697c0fd07aa0eb40ac87231a5e047c92686ae9a5f2f6c0ac8e8497b71bbc378859881fb03f473d87250e461bcc0aa8d470f0a4bb472b8d7309364dac23583ff16c52f565bd8ba702aa351c3c283ff1cad2a4e0aa80751a8d03f607e8bd507a62a4c0a5815517b6098468b4bd58dde1bcc9988b8895272f5406981470d8e2a4c12b8bdb8dde1bcc5c4837914712f569aa80f50d8e2f5402f81b71af2051c5ed8a9297ab4d5407a86c70d9e2f545ed836c97ab1b1c36781b906d503f66a582570d8e1b3c0ac826104ba4e2c07e8368823f1bbc31640fda6aa03d436386cf0dde1bc439186f303720f4c17181dd03aa0db42f8854b17aa055469d8d33084a34bc204811f08a60f1407e862c823f131c595811ea717055469f538988022daa6a5c6ef0de60cf43778d4b0d3e18da6a5c3d30d9e34a40aa81591a9603d403a4d4b9a7e352c69585470e62350a9bec2cd06114dd651e8b97040a2ae29b8c7f300de0b0a9b7c2850cf14dae37886f307962dca99bc57d266d4d962c38c7ea6ab046439286f10de64d529b1c6ef0de6248a9afc6c70d9a017c031855c8413082435553598dde1bcc5d65355a5b2372a929c0e524a5169e22185a687370e6c3a04289850a0a2410f534d8b6628029a5c1b5154d4d2618d82c6a23b024c1634f8985ea44720f0c6f103c13b061028dd298a315143c743f187e235a20e0c6f106d20db40e08c711bae051a154c3a10551219e69e91d88f0f005c43340a7808e029a123cc51005908262628ec083cb0fec7c4405b95c230bc1378bbe80af015402b805b1d8500ce07082cb03ca00cc14b824706021e1c10448078dfe201c39b53478e4e0b0a650cca107ca01a29a0cddf0b5a162c98dc04f0a514c5e2da852ea3d319c437e91e88c2f138c30b530b810a0bac70e5257996a15a46474b1f8daa2c7a8c6c7c11a62088a422c2eb05251ade98588450c7e463435b9256a617227c3da86b50e6942ae25a8420a123424411d824521554246848823f210530ae2df916723fe30ac39952fb8c561c52977c0f70bf94b76376874a8387070c2f052db8de2123a96bc02508194b46085812ea59707ec14552c985360b2c18052c583f61f02395d0e50e554b0e05f80d309dd4a4625992909f8b10b47e25261802a498295bc72f0e513e1e03e807b1f0d494e168925312d14ace7b28f5f02c23d8a930c029081903ce079807495ef198457b4d0f821e343a92ac21d047a0f8619f804d06a9001e003800d07c148a697682629c8b199416046a7855e391435348b58cfe22d2902c5bd0bcd) (q (ReplayFast.packedGroup 6 0x3d84070806f1ec612740618059021e3d7403d82cf098212ec2618f731eda3ddc0d6859f0eca02cc43f8def04863a4a006c3311ec203840378f63093a01640878f5d00f60b3c0068f6b098212ec2618f731eda3ddc0d6859f0c761d940598166801b00347b7801502050036070806f1ec61274061800d1ece0cc47b0810f1eba0b3c01084b50c3a12dc7b58f771ee6188c0d6904e81c300347b385c101c63dbc0058e9301c23d941e9896d18a23dc2117d0831eca090c7be8e9280df043c7ae806f035a3dcc26084b7035736447b5406f802a01bc25d84b31ed63dbc081c0c3045d01be0878f5d00f60b3c24e83311ec20164081929f0eca02cc03780c301f600540138f6d03560a4c1be81411ee6130425b8f6b1ede08be216912e83573db47bb849d00f60b3c02c8765016633d440d863902ce167c7b984c1096e3dac7b7862307ba19f4268844a82cf12740148015089e11341ed8463081a3da2037c49d01f6009c26184c5097e3dac7b98f6d0b3e05041ee82d8801b0cc47b08059021e3d7403d8111059e03ec01383ad035600340b383b1253e08bc24e84c3098a12fc3b28f6b1ee63db4059859f02820f741c3806f089d08be014800d0aae059c0878f5d06623d8408881130042006c2e080d7132e1a3402c85c11aa6354431c85550dca193411745558aaa17822abc00d02ce043c7ae807b059e06ac1988f6100b200a408881130042006c2e080d7132e1d9405983b1253e0eb407d80271aa635447b989bb1eda167c0a083871ec6192c32686390dca113c1ee8f6b0aae46da4ddcf5d1ad2016431c864f045f08bc7b149979aa635444cb8f73095a12a47b58f6d03f346dc0fc8e96932f17046a98d510a9e3dac2508f6f132e129c7b649978d16139c2748e690dca15542ef454f8aa646da1d8c00d02ce043c7ae81ab06623d8402c807b059e00a408183b11ee6153c250849f1ed63db42a9878e8a9f00340878f5d035601ec16783311ec201640b381030042006c2e0849d132d0ec62568cb71ed5059e00d80210b82036407180d709723dba006c01b004217047bb800d01b2038c1d880d680df18e43258f62801b3ddc0878f5d03560cc47b0805900f60b3c2a78cf525c649ac96f806f0a663d1c7b58623082e00340b3406f9df60cc47b08059021e3d7403d82cf0356153c67a926b005226ec7b5862321a6446c84182431ebe3d940378e928a9f04440878029096212942578f731ede3dac2a787a08c970e6414943318c963dac6c883611ece192c7b58027259a0cc47bb801b0042170470e4331803600842e083310762265e6a080d687633dbc25b8efa86630cc41d8464b86c23d9c0a18029236e0c2c7bb84c11df50b66227837d20e50b3e16c82c9004e4b344cb8f65059e192a4cbc2571ee9192e7b3836103c50b667b082d91ece0b347b280210c96006c6bc464b9ec20b6c7bb84c31ed6006c6c882db1eee170425c899683f312fc3258d6883ef353c6a98d5103ee07e42a08f710056005c8e180c3086e3a4c12c927c9a9f00ac20f4c51801629360ad8e9281c7038c3f143eb896212a47bb8f6d07d632da507c1fb0525170600585c092f3034c05f84f092d303843f1c00b1d251e467b4918b1ed517062e08e9283c73d6c00581e28edb16b429745c1836e3e6a1bfc4af096212ac7b58f7318a23db213bca0f1ed108e693e8e9281eb03d41c2420b885a3daa0dac4331ed1040624f83db089501c68e5880080173dd40808f6b001601c47b3410181de04047b082591d62006493e410181de04047bb8cb70032468a080c2771ece04047ad81b502a63dc2080c0ef232a3d7c864823704ee3d9c1058e070f5e09847b283cd12d23dbc25a81b71e8e2932038c0711ec20404864400b84723ddc1bf8f61001612e43f18f6e86ff03bc1bf833124f90dfe181833184b23dd2181c017192109de2e0800a836b06d40f1c14f1d2506d6077833123463dcc00c8731196e3dda080c0ef232a3d7c11b820b1c0e1ebc3c8876d0f1a214c1308f65079a0b640f182391eee09dc7b1808505d60c0c06981b5036e3e2c0808f5c86070bac04280ef00ba4c2c7b787e301ad09de11c80ef232a3d7c6a782971aaa0c0c180837f01ca3712005c0ef00ba06e413b8f6b04723ddc178800a84ef01740778e431ec646547af90c904c23d9416981e3046e06e4114878d10a609dc31c91691fd23dda2e0c5c11ec209644bc45c1897612d4260849d00ba03bc0dc91691eee17040788f648b830b6c07791951ebe078c02c8f6d00fe3dcc7b7823f01ca1a443c28f691ab208a43c687951c0e394440192e31b9a17048d5516985e232dc261802501ad44be8d18e92a17f3d6c1b08f6698db0444636410182023d6a839c63905253ac64bc91c29d0f10b42178f6f0bde3dc24cbc2cd05a63d947438f6292bb0f9c4cb43318f0a3da42f8895d1ed6354c07783311d6210947b74eb1a2d246641a690728fc7030c2128eb11ed101c611c8f7701de0bbc12c8070847303c411c8f648a6f06e485f4239a25e03bc7588f690a6e010c7af82391ec2096403a423984720f6431187e324d63a0a29bc5330a6e45cc7ad45378a7214dc7b984b71b2145ce0db8147002a44be8c28d918f5a3dba29bc5330a6e14e47b88d911ee53e2e077805d070a035c7ad81bb26851eb67c583b1885a3a4a183c63b0596) (ReplayFast.packedGroup 6 0x79a018c0351ede00147b5800b1d26152c0f34009806a3dbc0058e93036a02ac0028f6b006200f47b082cd00163a4c4b4805507c6002497180051ed601fc7b684bb0bb500260028f6b2386381c0058e9300aa00c44b480ab007a3d8416680051ed612ec7b6807f250649ec12084c11ee6361c3d580351ede130c7bb869106120f1c0598f630b8202dc7b38b0506fa0e541148f5d001201ec0b740b7806200f47b082cd12d2002c7498055000a3dac25d8f6d09823dcc6c387ab006a3dbc2618f770d223a32059c0ab006200f47b0800b1d2609044b48bd0806b00d40028f6b096a018c0058e93006200f47b082410b8202cc07089db1ec602dc2e387ee816f00147b584b523860f5c05b8f6d1eee170403180b301c2276c7b1863b1eea02ac6a98d510896118c27788e90d46463a059c0b71eda01fc0718031007a3d841668969016e3db403f800b1d260154055876501663ddc16a87ab000a3dac25a82410b82470c07c83d703563dc2071c0ab006200f47b082cd00163a4c1208969110d03867b384b50b8206bc0d98f5b1ee6154c2f985de816f00141b38f6a8157002c74980ab02a200147b580b707d63dca05bc37f1eee00147b585451ad502ae0028f6b001a17040a385531ee6128c25880e11edd001600685c1015602dc00240ab82221eb47b7800b1d2600c401e8f61059a090405580351eee10a47b4822d0f2a1f4407190fb1eda12cc80b81030c722f4a071c00d0b8214cc09f80e2822300342e0800583c60d9400240ab8c460382002c005094e12b47b680ab1ee500163d68f6f006200f47b082cd12d20014070c0351eed02ae3d68f6f096e002c74984291d0e401c276403d80163a4c0558f6f041602ac7b7803d01aa002c74985db036902ae7ba800b1d26354c6a880ab1ed618f468383ef19720d7c7cd40ab81c202ac8c18f6c815700f41768f6705ce3d8c1778f77006225a417a863b015608dc12983cd256502ae01e82e71ec60bbc7bb80e1095e0bb47b380d5006225a40058e9300aa04447af83070d1e02aa088c1ed00a2441a070c00b02ce3a4a01ec0610062002c74985c101c23dbc9698f6d02223dac125803c822303847b780610b8212d406b80251a0d00f60708f6f00c200c42e0843f02223dcc25b918101ae3d8c01a8f770c7600f425b800b1d263a1c278403d806a3dd47b189690d1e1a8c01e86571ebe094c468411181c23dbc018800b1d2610bc01a8f711eee07e416883dd094e01fc4b4800b1d26015497192df038621dc0888f5a83870b444b4807f00163a4c02a876501660b543d585c103570b442fd896d078e0c24347866d09d6118c22540e181c207da018c1ab1ede3d94070803083573d940188f7500163a4c35484b5038500c67ba8f6b006206ac35480aa847313bc0a0919c82cf10a47b4410388ee13ba055c00b1d2610bc0b384f080633dac0188f7500163a4c06a810301562f7413d40ab81aa033c06485c107a63d9c11c8f770f5a3dbc0558efa8207035406780c91eea002c74985c1046e097412b8f5f1ec208e47bb8e830f2a1f942168f6f015612cc7b98f6d10ee362c0818f5a8473002c14b8e928063002c74980311ec208e47b586231eee0a5e01a827b885a3dba11ccf7501c23dbc35484b5215613c46fd862c81c3002c74984371ee23e6c00685c11d1100c67ba825701c200c47b740e19eea095c2e082e11cb203840fbc7ad1ed5038617081f701c108be91592cc845700342e0814683f306c40d990be83ef3dd412b81f72599079e21b8f7081f310bc21a8790806b00d47ba84c91a823d9434e84b901f23dc4345896905920bc417582ef1ece3d8c7b083cd047e200470387af06020a5c7af878b149903e634e84b906a500d67ba869d097203e401a8e93038713c40ad81678bf63dc20a0c4ef0b5e13c2089c5910c5904461b08f78820700342e0836481f70b8c1e991fa81c7051c7ad40078c9e2112002c62321060014003841681c312d47b7400d8fc600347cd407b898212ec7b9859f1ed9003616780fb0052354c6a8810f0222044c7ae807b001a040c0718f7705ca0bc417582ef1eca3d9c7b18f6112d20e1c02c80e11ed6153c7b981f91eda0504254926481c300340718f7705ca3d941778f61047e0bac7b18801001a038c7bb82ef1ec201640878f5d05e23d9c1758f63070e079c1728f6512d2040c06a807b059e00a43c68e0710a64b8c13d84a70c720382071c1c30f1a00340718f6505c23d8416f8f6302ce21f47b541c3821e3d7400680e31eca0b8c7b382df1ec60e1c1708f6103ce0354167802910a609ec31c863b01c1038e07181671ed5038e0878f5d001a038c7b082ed1ece040c03d800b1d260154257824b079a494c3988f6f230e3dca071c00d018200540718237048208e2071c96901c63dcc2588103021e3d7403d82cf02ce3dac311888682cf003406a83de81c700a40b384a5095e3dbc0718f6a82cf01644b48103001a043c7ae807b059e00a467a926b02ce3d9c081810f1eba01ec00680d5005223b47b5862321a5059e06a82e91ec6079c11588ed1ed5040e00680d5021e3d7401481ad1ee6002c74988ed1ed610bc7b885470385038e2a987a0801b003407183df1ed5038e010801b0b82003403780d681c335a47b6406f8f5a3502006c3311ec20034037822f1ed501be00682370662))) (q (ReplayFast.packedGroup 6 0x7444e8836517621bbc38c871b0e52123c5bb8133023a15fc2fb8b6716ee0fec3e8463d96821e845aa81d106ca2ec45a0863d0faf164490d463d93a20d945d8871b16ce2ddc099811d07f615fc28a880523fe18f45c2858f0fa310247fe463d93a213dc31e8b908f871c6c5b383fb00da27441b28bb10dde40dc7118abe8f5b1dec5d447a18e362d9c1cf879597522e8c3bdc6eb0c0246ec723471b8ef61c6c5d8477b8b5e198c3bd8b5503a21e2e036861e8ef74cac1b98a428e371d141b2c58903a21ba4296838f111e27441d4917706ca2afa2f7d2fd0c25178637b89fa8a770ea444743658e3219941b284bda5b62dda1b2c0ab0e361994296887b06760d945b385af09c612441fb831486cb0fec18ad093172101b64e8871921ca01b45a08165172108262e48b9081570c542718b6701562ddc1b2820907e32ec40f28ba281571bc418a84e301560fc40e293a900d2123a1f8c3f115b60c521f8c6f106ca0c542f784e9015613f49a091a30ec6123a1b2c2090b122ec218ac3650ac208245d885710afa2e1418a8b7686cb02ac29d86af04122ec448a89190a5a21ec41a85e1063a2e8c5d486011c8e2d9c30985af07ee0ffc30b849b16ee12f41f886f10a5e0d9498c924f0da2266a2f0ca4304120de45d8453b84122ec42dd866b0a761584871453b8cd608245d885bb0a762e1418a8b770afa438a29dc66b04122ec42dd853b21c50c5648c8915015616b437882090ba613f429483150d5e4d746508728862b06ec6ba91f5062914ee104857117610d96055891512320d941794315862a1e2a1b2c5ad09fa377c2c5934115ca1a040ce8405243e47441b28cb70ab908266fd8b85041216445bb84f70ac216ec5d4853b10220cec9078ba284132e8c5d48b850156245448c841512aa17845b384e3041218ac521857300d6432479b45e19752105430083fd1c8e20ec3f587150c56290c2b98dd8821f15f40f240ab8cca1c9c2dd8915123206ec2f085d3172202ac8fa8d57021d09e6102806b1d29043e55f81d113a20ea408740ab96aa4c34055810fa51e37ec5d840ab8e0e245448c83ad075e2d041a3839707321f2c0af83710156043c13c8b768bc32e140dd8ba30dd619942dd89191722178427d80d50ef62d5498693210f8e0eb41d78821168244a42d2477b8376178406a8b85172213ec3318b670cca2afc2dd891903a227441d4808b0ef6057c0b28b41076e47da0d9c1b322791e4655f83a107522d040bd89d08f1b4bbc27785fc8f172ec4521837516a91d963b28cf90cee33ea3b2c66f0ce233da304c6091c350d4e17c83528e731804963922d20cd141e33785071c911cce32c865305d61a2a398cae90d25054633881508413082435946c78b0a15fc2b98c688d0316cc294454f8a4a153a2a2c5fb116d0a7e2a2829f1ef509e637887190e0e13f42c58df5268214a40fd82788cfb013c29291e30269193e38c81af868e0edc0d792088c970dac1b682ed045d19062c887148b3f19c42cf463d8b9241da310c65f0b9918762ff86bb1bda19522edc3af19fd171e10e82210cca4aa22e0c3ff07fa30fa2cfd2450e71155e0948525252d0e36116860f23e6005c0974255a446226c3e180af04aa0e322aac55513660e7c4d84555874a0e844eb455387520e8c56a44679e52119c79344cb9c0a40ea25dc4bb099629ba2a7c04f2516103a2a2c089053e4054152902489ab005c013813089970fec53344c1809e284214dc2a50536421225dc3ff14cd12d64e7811d16e912be07480a4895b012c50844a981de390a253c4b308b1128e2548d02890310049c34477821a4bda227c6610c3d11361d189ee888f0424918441781d2011c05043eb9a1a107a1f0c3fd0c0638ea1efc5bf27650f762df84810b490ec61d884d7099e313a1d8ccc309ae13445b0417782ee090c11d8ee886ff1b1c368919c86fb00ac145829105d6430a1b2c5b309c6162c2fe86af03760c421afc027002a087a1a9c67121d636da198c661050a0b12183c4d50d250c061f9845e85e316cc8a442ef8cc645aa173d31319910b96332821513190b865c68a3b156e36dc5c742df8e2e111a16cc66506421aca16ac68109950b3e20390a285930f845f04297867e474c6948219028600b213dc667058d09de19f8be111160f541b4804d1b4d090617d83d10fae1a52116c029003204ba115cb79023a274a114c11d1391082e2c0936483f3021c25e8d7083ef07dc7e481551d8d07de0a5814f1d65079e64c85c3197d078ea078cc283b7471c2ef41c38daa1b8c1b541b581a24b320d9cef908663cda0d7c6ef0e0a3dfc90d933b06d60f548598c1b1a1d06ae12b83d482df4d2c1ea416780f20b2c14d862082a3180445641118e324a6c1e2410389f6076a07cc3a1167503b61d290ec81c71984142865881c308640968356816f197c333817a816703b404f40ab8dda45e203dc667165501be5668732807b1b843698368806b19b43048640806333740a9815b1d4d003617892928017150c2a6922a80131a0c34584bf0cb100160f1822b000a3dac2a58f7100163a4c21b8f6f045600147b5854b1ee2002c07c8e92800b01bc00685c1000a3dac004803509823dcc0d88f5b0062051a01ac031006a3dbc0028f6b00163a4c21982768063002401a8f6f000a3dac0058e9300623d6c0d88f730a8a) (q (ReplayFast.packedGroup 6 0x15948f28959087116f63008e4683ff0a0c30681fe8ad715ac27d85bd0d891cde37e85bf0e6d25a62bd877e92ab16142bf8b709233482c42c486790ce21ea48bd1b90441245600992d68bab470c58a455b8baa156a489c081057d23e637086df11db050c08b48d186ee2d12456cc85203109560b28254910f031c43ecc1510f91d1e3a38e7488930f6c224487f841a0854016487d8e0e499c742487789fa0622434d2ef03a9219e19d8dce90a7275408e8b7a908b459c6c1481b99d215ec64a481193aa0ddc4e047d38fa62d423fdcb5706e629123f8cbfd0cee2ffa3f2c4e30d651f8e1bb8c268fab095c0fa82be8fa70dcc51f47d1a3362e9a367c6d70d9e1b743718a0e8f870e8c59b47ad93960e8c59d42b98de20ae2055c0f70155182637e86088f431bfc99e479581ba4b223c8c65d2495040623281008a771b2c29d437f8b5e0dfa227c717089d12a602e84a88f1716cc621472da4ea1cb230bc6630c2d1e1638b8af68ef30c84722475f85c6476a3a2c665195d105e0ce8416888f064c223473980f23e1a38dc4fd268106f60de925a8d330d2c63846758cba312a339c4c516b518f616d90fa8c0f16d499146058de631e22f7c65d1c19173e38c875e8b9b23e449145c78b121fea2c7c663245d0fb61f183ed0a5d159e02692128a7b0974318408d81ba260c046442f8daa447a0d9c1b31df210bc21584271e5106ce0d9853d086a10c479a453da24a10dc79241b38366449a29dc6d30dc21b641f543d18c02159c1e84511880215e443344dd8dd2223c91088310d76391a052c5831cca20a44158835071e48fc723406d814a2ec403687448407132434c411b8fe2456a052cba904062ebc0528b9b09ae046c3388693014a2e6c9ed8868897b104c1138b24862b170c7c142098cca0782101c70500da2d541b9870f0c56290a0f4c6670b99046e2b992e7170901b60528b9b00da2e142b5811a80db12f40f48bb100da2ebc5c886f7014a479a0f4c7ed16ee02945cd806d175e135c84580a5173639045d1411b80da2ebc95e811b0dfa2ea208dc0a517360f7c5c8406d974612f4101806d176243b40f4406d80da290c943870304122e12036c06d04122e141db811a84131bac10180a505022e6a036cba9040601b43bd8b6680db2d04036831516ed01b6104806d05e10c5610489d10efe2e42151c4cf0999082610480a5269e2e6a104c20304122e1425e82a3157e0c545d88703250e290c5d18205237a0fdc1ff87d916ed0c5625e820310390a8e101831517621bbc151879516cd0c563748203014a48645cd42098ae6080c05282091735080e05287910cca0c845cd831516ee080c5c88c7516ce133c26e81e100d249d42df809325da1d84606877489bb02943c89177076e469a26cc6650642171c6574315897a2e8c1ff8ba90c02184c41d880d0629080e05287910de216cc1518202899b391c1fe93d8897b02942c28b9a87e319c439843d18bde3eaa104c495174507a643d85e083b706ec0ed411b814a486c2c691a716ee2afc3c883ff03d1029605282091762046c2dd8dfb240e2e142b0859116ee2e8c7a28ba8814b08245d88703014a2e121b2c2270c51029608d85bb014a2ebc5d484150e722e8a157c6ed16250a662f7920e8413162408d85bb014a2ebc95e90e2840f059414c413d8cce078208dc36517621bdc1038561023602945d78913122e14b443d888110f220d43f4874d101e1a4c339867517460abc5b3917f16ee162c5c283fd1c8e10f435f86050c0e0194033813d041214f2157c3d116aa074410382af0de216bc2b08365176214b41c786e90406223a157c3d116aa16bc0e980a5175e046c103856106ca2ec429688810e9a1a4c335887b122a24645bb83f113a204cc96e811d040645dc6cb8d8d09ba0aba1f8c3d103a22d521e8d30906cb081c08d859116ee02945d78ba307fe05445d442798b921dd2103c20704f22d540e885891722274437b836517460f4437892210a5a45dc10183f10a52440c0278411845a10321f8c6e309fa040c5c243d18dee27445bb81330b020474910852d1b3636b4101887b0d7e2d9c41a8df686cb16b45bb8b910b0213e408e8dac84f30ddc103d21b1761046e264811b16ee16b42fe85911762475c10342418cce3952103c11b16ee1bc42d680a5175e13242fe84d116ce080c2b085911762162c5c2813f8dfe488209ec13f027a497a101c06d13a20ea43948667157d046e26480a5175e046c2fe85af09a22d9a08dc56106ca2d9c08d8b850b1e2ec437b870b10f60cec3bc811d1b9e2e4208dc5af0ac21bb427b811b13a2047428788090a762afc333878b04f22ec208dc4f70dfe13242b080a5175e244c48b81d116aa0ddc5d886ef099a13641f88abf17460ffc0c28b41075e0f4412087d50fa619d441a833b22ce186c30985110e6e081c10186050236173c92f43f18cce37248be878504121dd21b2c0a509a22eba13cc11d140d02ae25c800c814b18f438c80a5015612f438d8b670afe0fc42bf871b16ce0fec376863d014a02ac3778d9513a246c408e8410815719945d1930d0e361eb45b340a58e362d9c0558365176207444e887a10e4e19945d18abf01161f0c2c892fb25de290c10e80a500ea09e23e1c71b16ce2e8c1fe89d106ca2ec45bb8133081204742bf8ffd0f86163c27b8b848f43) (ReplayFast.packedGroup 6 0x1740308263130a1bac1008995237623aa2afc58902320ccc00e800f00c201742af820103a21e9c13483d5001e16b4378806100be0edc1b686f50c5a1c2c16f887b13161df449489671fd622ba2afc06100ba098a00ec33302ee018402e855f0ada13f444588b904c61da406580bd003e004400e81d7262e282409e840c8adb157c02f805d0b3600c22afc55f0ada166c49b456d92b6247a2afc9070666018c030805f11be13f42c185930ada157c2dd91608b27032c05e859291bf0ccc06580bd120a164e09581d68667164c007801b00220ccc0e8813091b3047c43d43b98b760ee22c9c59300be01742ce80308b27018c02e85931f6e06ca2c9c00f03a2164c4808fb705b9164e031805f06aa1b8c36b875b0b310cce031805d1f6e16740d942dd80c601747de90031ff610a47594177817a0de416e890702ee164c46c8333099e21d44a848d986f205dc16e89070992383c2d9857792e2255c27c85770bd620a419d81691309164e11b88d90b261aa44a2459382ee0b74483837900c6018446f84cf12a216cc2c982431f75164e16e890706f205dc46f84cf12a216cc4ab857700c201742c9859d1ded164e16e890706f205dc46f84cf12a216cc4ab857700ba08ec4708ee51676164a470c00f11b20c8411b8011003a087a46fc00f11b20c8411b806100ba004400e88df1dea08ec10f8ee291bf08dc0308011003a0924121821f2101236616e890706f208dc06780bd00c213c44cf84d711b2090c31b90ca91b30de44cf82dd120e135c11b80bd019e13c402e86371e950cce470806100ba42a41218f1282ef08dc030805d02ee35841998b2b0c6d05de11b876900c20174008801d11b2347c7fb8acb02ed236611b876900c201744a481771fee251a16ec00f06f208dc030805f00ba0b7417e891f07a6237c6b042dd80c6017416e904d0bee17e40d942dd801e0de411b8769003e00444c28b2b128a0ccc7fb832125b6347c3948957081e236416e4b4183a2003a59dc0cf019617741dc489582562254371852a96571da4008801d12922c4c10f4acb8576087a103c3a3040d25b616f817a92c7198c68f4947928e1ca246cc23711b12526008801d0441251e030805f1bfd0cce19982431dc12386030805d049623824a2c00f00c20174008801d1ac23d040bb48f7801e018402e831911ed0a661ff8601053124f6095931684f7027413d48f78426098a1dcc06300c2017c2178d2c819b04ac64d9316801f003c47b80cd0ed2032c05e806100be10bc8a88605077234c42cc812b03a924e63768aca801f23dc066800f0ed2018402f842f22a218141bb893780c6017c02e8963132a15cc20a8f37126b053c82348f7819a23dc48f49258b223e9c482400f801e033447b8948819b0334065806100be0bf42179151117b4ab41e2400f9272003c46f88bc91c308fc77a48df9f5218d2199c05d1dc208ec082c23f1db5003e06580bd00be017449e888b001e075409589371f6e15fc1ff903f029e3caa007c01f0666222c0828561126a24f410988e1019602f44b681d5243e237c0958493093624dc21f865f128a003c492925c866724e406680bd00c20174131833313a224e405e80cd066624d43338b2a926b24f449c8947019e02f4031805f00ba007c008893509de10341fe84d11bfa02d2595c7690766404a45ec939019a02f4030805d117a0cd46b04b138cca347a492c26f124925062d685fc927718047c68618927324e44a08f0311ed24e649d8707127124ee4a0806100be15c417e83ad0f62172449d494192921c144a48b131bf624e4031805d003e0044903870f0b2218ac49b840f127a250445e806b07fe10547924b139292018c030805f17e23e442dd8fa9085e157c4824af78cda1a4a574c04f26fd2b9637592ea95b72aec1d489cc93171c2c43d883515d623ac4c54abf87420e8c4de4a0f941e3d2c7d8913e94cf42941218f08949b194c32c82eb2595290e1fe928c941f41846e18f3a8c7f18fc34949b3a246448431d90d8857b00a400d888b057a2f82490d31113662e2a252c4a524a50aa63d482a88957129425884ab228d0b5e89b9143084a453a128c25114450b2e165910105ae4342165c2cb05a2439a35bc0c50cf60f1217fc66f0d6d0bde383855d20321b6c371824680ff0bdc17f8b2e80fb1bac3768c8880f301f403c807f1f4922ae8b2852e848f32e412344cba04a40d431d902e894338142658f8108d6412a24fc4a1094a127c89d48a9955628bc17d8a64902306ec2fe4381826e27048bd82850cc222ac454834712420e5c1e088111cda0cc407580d7097e182c50791ed05aa0e0432b44bf81c612fc1504811941e47b44e0917b026e0a144908811265633021c0c2850cc239b41888453051200541c04a0f8d1e283c4e78671138245ec09b82850dc20e5c1d689cd139e290c34a82f51cda08048e64a43875a211442f4a0f938245ec09b80e3054212fc33589cf23da27341e7869510c220d44758201232639b24fdcb47074e270a1c0c38101a611624f7c37716ad13a627486ae93b73c643488f4a93af0a143e649d184260d621c9c799044a0da208ac1bf072604524ddcc3b07fe315a4d9c5c916fd18fe232863e936344e4870863b225922b645691ac932f2c8c59791cd165126366a38004930710047c68df692b3125c7e584908d8b)))) (q (q (ReplayFast.packedGroup 6 0x27ca5eec6e30a0213fc23349b3875e26ca5a1c3a116852f4655983a116692ef655983a516912ebe1d28286959f132403d4ac1833a0afa4efc17b158126d64da89df07522b3a4dac3a1074626d2560cb4307422b025b3cb57073e2d0a570cbd116a12ab6768817a937f05ec4f549af955a26bc1d089be95bf39cc5b342e5812e0b92568c1f504d12a3e3328c1b0ef127b65d783a5073e2b424f5cc691779079e0f385bf1945023633b8a8e807700ec04649b797ba2b7c4f549a798da269c1d289a29197232c4db83a513d9232e1d383a915c105e64d283a9142d04e63c9834102f1012602488ca822b04540df813906a933766688217041e3322668d1d306b2049c4614ccf967a0e8455d4cc9918602f41aa4cc39d3237e45574cc1a3a60d5465fc35f1db12ab61d483a3155932be60d82c09943377c11684fa9937199c1d94c998b664d6a63cc8c313020d5256fc3a915bd31c656083a913a531b61d483a7143531a61cf83a5159d315e1d4828098a30b1c627d2ed04d5042e085813098971b843254c478a0a309a59fcabd07420ea459f817b139d310e2be8587190130fe5b4806d08862e4a61dc3791469156e27e858b0ab530ce1bb8b4897eb36a45fa86549197027c4658d5c984f1c1c72f4c1b9f2a0b0a16cc379134d02ae88b82d90156469a60acda507a92fc627384df01ad2fa68f9810a97bb0e941d389b497a716042ba8c6a8d2f1c6434b4bd1873e2cf25decadf07422ef25dfc3a5073e2b444978b3e975f2b841d08bbe975335ec6754ba3867e3bac5cdd1f317d1062e1d4818a958b0c747364a5d82f6182c123497186f225c22aac55514ba0e8c1d48ac4972300ac00c821e970b343c17e4b77838608ba5b3cccf197907f60fe865696bf0cfc5f0925506d12d6e92a8aca96ab28c41d08a1696830de451f4b3b874e2772595c16d0e592ba61cf8b3495970db4546c33f028e041c1aa4981825a26023b9c3470ee60e62256c491095a125a52ec3a70aa917d639385f50d55267e331931c932b02f444544fb8e3613ea4c5d31b0a5521de38d858b09f7103443b420789f617241034985868e0edc91992089303049401648078b9213ec1b4836d075a04ec403497186ee29724b6c699192d259e1d7895d8b861ae24adc8bf17c105d6271827b00f605d46e44109821204c24abc82b02ed18761d6861c860f19bc18347e58cc61f924a9c58b10ed25461d090ec929309bc6ce416b85a205aa4a3c26f27f9247e18c9229260514c6298809d123d164e3378592928b16bc73549378a460d520fdc1fb052120661a38209072e0e646d491f906e10cae195881890df082437885b512d905e60bc886e92530c9418980d6924f045c167802c86370c3418d80d6924b053c0a58eb8923f16d42958501034924164c9814f053d12860d3865a88cb12840a78011802240a4232846b1d3d06965f781a48a6316d429585310a0213fc5f7890492173d440a7905a920f0cd415f490595d21032466c5ff1b75099e13388cd04c922ae316826a82f305e41da835f1a69003e00788aa85ef003c17b4247801e091a2b3c00f0acd21fe007887e90fb003c43e4887801e221a055c00f0155155e007855683f3003c0fc4297801e0a5a23bc00f08ed0b5600782d49203003c8b448f7801e4b4a479c00f12b9238600791de801b003c00648df801e3a12187c00f061d23560078e1c8ab3003c2ac46a7801e1a9a469c00f19a1231e0078b5e9187003c619427d801e09f2460c00f182922fe00789268c0f003c30348b9801e390a188c00f06210ace00782b2912f003c44b4273801e09ca459c00f151922be00791f481af003c06b402d801e00b2415c00f22c91df612e86ae8ee7343c1b546bd848218840c245a38b2a486a288c4010a221aec35e85a30c251da68bf91d88d2f1bcc17745f98b6e2802154c2a91ba5164e3a68f890d290aa6154883c8aef110c452456d8de20b7a2afc65d1ca914de37281a7801e069a233c00f0d2d0ee69c18306872b17ac9c1916285bb198c0ef4177880a1a020b4c39511c9033e0f7918c81970f4c29b40bd801e049c6234063820e051a00dcc6d028d00462338e9a801f003c90d8fa90e0a249400d8b410021006e0078fa91f220ee44824011801e3edc9038011003604d4480806305b9018621490b480bf07442cd401d8ee60572007c01d001e018402f805d87a60bf200ec01d001e017405e81d10abe167205ec01d00ba018e06580bd0bf6075a02ec06302ee22e402e8063003a003c3b480cf017a074448284f11c1e4d7c6a1905880bb018c02f805d00360044097803080c700740b480630ed21bcc9a885f9113218b20b4c01d02d2157e3b48f9f0766383a0b4c907003a13242bb89070992160c2f5882b071e20a419d92270e1626044a986bd02d1018e00e84c902ee1da446a8063120e3e7c7078583076622fc46084f90bd620a419d81691185018e0bb801d11aa018c379876920d2463a031c6f30ed2018c02e918f0bf63f8c2c48e608667197c2d78d1e803f18047c9401d82ee0ccc00e855f00ba16b4378806100be15b44458263003e10bc297401f8ed2007c008840d12161ca22b6c88b1171157e199801d0b5a003c0bb801b0022157c46a81d1025e16241ea83ad17c2231c9208b2b11a5157e2af800f003a07444598011003604bc47b88f30752) (q (ReplayFast.packedGroup 6 0x195c04381a686ff0bb438a870f0dae0d540268595026217dc227835e85db0bb45f0430b944e28ac4d18d91143d0bb620e86a31d2a0dfc1859333064e09a417684870d6235ac42d4487837203dc0eb84e101ae0084569430b8d462b2c74a84871d3a1c9c6608343043e0064185885a9d3b121c3518acb1d2a0dfc3558cc10686087c00c91b710b5121e3518e950e2a171c1bf84870cc6102474e44878d463a5438a85c70ec61bcc68f88ef231e345424385c71d393a567bf859895971a8c055837e86170c2c90891c68d472b2c1bf8ea11d2a171c3b18e9f0de639ac1ea81b90d463a9c10b8eb90cc600c420481310052107c0d94eb986fe39ac9968d6b006204c40148eb1881e06ca753cacb1d4239ac660835100611a8e35188ee9d2b4bec74a4ea1842618cc1bf866504322b2c74f86f3240e0f5436886d703720d540988029083e103c0d988efa31e23ba565ce9f06fe16643158acb07a93a7e1bf832706421a947358e9f197e00c274ace95240d3a7e2cc85950bee330436e861e9d3b42ac73040ab9bca02aa672cce520a10b6e16d8ef69d3701343ac42dba16e10cc86342d385a60b6c7854e759cea3bda724cef7217a10b4863406180c2392274cc213041e35e42cc4e97a3a61b5c70c4e958dae3302749c355081204c40148e0e9d1b107c5074a7188ca29c2607cc0f081d3a2636b86e10082042a743d1371ea2398421990ab229d3a16014801902613a0e2e385991cd6242a73ad0b7085242f2739c0c101a2075a72fc66d0d2918ee7d18fad0c763eba527c7090c590dfe1bf8e5f1ce60d6452785990b8e39ac020890a9ce710741bf8e6b0b8e166472f890a9cd70cfc6c54e5f86fe18b2442d2a506b1102e68691bf27910dfe4428da71cbe1c5438786d723a60d5402692a3026200a420f85fb06fe102c5074a679bb2090c53390cf0c76431272fc8850c6139661258249048641f2729cedf1dc6109476e4e499c923bd2726cf4d029e415a715ce2b1ba5392677784251de1391678d863b1df9390e2ca81d30bee027c39687289c77090c030c061086610b4858406180c242ea711cfa108663e7270ece9b1d42109474e4e13a142384c8534e1b9e0e3d4c31d8f3e9c2b10840d94d2b9e1a109478748939a563bca442c5a303a6221438a870f0dae474c1aa8217112604c4014840f1c1f107c706c5fb141d2216442921a8947053c832904687b73ccc79c8ecf07b6128a4e8ceff1e6218ec79348858b46074c44588850b46222c38681d305922742702c14f016a37fe2198429208927464e886f3013e04c45278345021a47cc12e86e51bfb1cb41ea404f809e01441ac4df982aa053c7e281f69bef437c63b87951d4137be6f6842b1d3a3c3c3ca8f009bdb3d3479e863b1e0937667a18f090c763d626e6ce532071370e2b98a8892cb15cc4b249db93b63d623aac7610eaa10943ae4dbb996217246664dad9126468c09683589b5719bc3984c3d8a4a101461e49e18b0a15cc654468189d636ac2d98bdd0d0214ac202812513c2119a6d3d2d514460d626cdd159221e1a448a74d97a38e10820f1d40f03c52d6e5f0833f077e2d6a565cbe1067e1c141de83bf259e2b2a6cacbe1041e35e26c8c11d1b1b0ffc7c68e4c994f09bc5804c65899e31920f1cca70b92078a6c5d1d306aa01348cf4d8787fe4f049074d7ba38e47026bccf7f0e0a0cfc1648be104ee087c1df82531595354637687b510720ffc30986bf1a91274618c89d11da2084c6a88a4e8d8b1344362437f8c621c3c36b837f198135d61298c909ae318044c146c587f610543624d5d909635a2471c835109239249d088e288a3138c22893289ab31be437d8c0a9aaf080430c43cd879a1a526aac8eb185d353e04080bb018e0cd41614aa389fa1a02188caa30622447406b4d038cde382a64cc39d12360ed261ec9e106a9306e1d389ca94330e7c1d28a1891a73724469807a97f728cc1028aae97db19bc1d591f11fe22fb43494be9991616f461e4bb597d204c257bc4d715ed2b1e1cf83a5158d2b5e56b83a117692f4e26b8c5297831bcc4cd4bb98c023e5a2acc0d50ab127863718c1a90df198c64c432b8cc60caa2bcc71910dd14462bc85108d7b16dc35e4333864227820dfc717066505a60df816885bb138c16e48958b6a225203ec6e900f91e2e27f878a967700fc97842c5833e148c09940a98e3e0b1c05482c4807f005487287210e3200fc02081a48aaf146c2ab416781ba059a569c33f1dd5156606485588d4f19ec35349e184ba4952144c661051122d62b888b482ff095c0bf49b997a6495a3b7c76f25891ef611d87bc8d9f1b3c1d483a113c11b3e56983a3137111064e8812d1da20c6422086cf1a9e07d468149e793ce2cec5dc4bb7825641d2564cac915b20e845db4ac9874a0e7c5644af995f20e945fd4bb993ce2ee2571cd5515c60e845e04d55874a0e7c56949dd93ba35542ba89e69aab15d45dc49dd874e0e7c2ba89dc9aa7199c04a93489aa3011c02087d504c5353e18c89d10426123409686cf0faa351e07480a09a830b1c162830d05251106109844103ea1b3e857821304c64bb48d18e1501821b3a69ad2ed058d341e25c885a9a07084c6278e1499eb1bcc07093ce8d6f031c35b4ca38b124882636c589103931a647a8cdd080a033260dc34313020b3c46149f38cde) (ReplayFast.packedGroup 6 0x45631980db819e036c0484113a4861162072c70f0e2a1b5c292835481bb0244067888b0592036c31b80dd0a4a03941648c29043e43a432f860d128619648c1885a81cb033c29287170de61984108848f09660dfc275840d1ea20f8c80f40dd819e024406d863701ba2e4420f86411c1a0d4206ec0910e2e033c3798661091e1bd449b40db91161c5c379921b0e0a148c28d91b9089e35e2048c09117c102d605a8dff031d0246089868f019e024415b83c70de6222c164833f024a487c06e851f0a4a486c07287871852103448a84b111c208dc999832703a60fa41f1867902fa072c87e83bd0e5a1b9406b92db06c6127427082690d36036c08a858907f1045602b8e49022a037e7698f071d463c5406f8ec881b7036c2c48e491c3604560a782ea81b7036c1bd87bb0f5e056c6f740db9c92386c06d837b0f6e1eec93f87af10024df486a40e58cc6114206ec091056e222c0678125067e0b2437980dd0312486c36a86db0dbe09dc4b68b5b03da094c5ee840b0a710376089809105e60c9c2fd80dd0d6235ac50740dd8122033c08982f326660adc445921f064e1cb496d85f1076e04541d681251b7e17ec10784b1046e164410083c70d36094c06e40df8352059a06ec73905ba1a3c2f180e50f1e09d402b8061093a381470e89a305a6037406f81b10fb61d243d5846b06123c320d8c1ad03623af2072c0e5093a12ac210849f1c99039624480e50d9e119462289f5189a2f142e4825481cb132c6f6801111260b4c34080e506121ecc26d46819c8a3c42265c14f09961a04219901d015a409a340d021015a40aa244c48908ca318a244c37b0f6e1efc3dd927f10061ebc2448ded0022317426d8bc715e60394154448981b612244008465029e136c81544899c46384c3ca814f20350bce06780910b220adc5c886331c1d044e06781131116049415b809100a226c490d85ad0c5a1a0410787111a3e19a42448405128246fc1794681819e0adc04881131362486c31685ad18521c444a18d1f0912216a089c0cf0122044c1a8c1890daa481c36f86db0b5a32741a88125025a1bcc4b681ed1056102c31685399cc216244b244b1851a0a4406080d101aa1a9a089c113019e02442d68c9d056e487c25885388c6b491c60a45398b5a283c3c784930cd21c4468f44b18bf60242089c0cf0226024206ece1d1e9a3c4c6fb8ec7096203743a3409181222f820c7d06d1d85024606786350122166c1bf87630572063c10b820f2666471c0dc88b703ae02ec63c868107c6216c0c782530c6a033c1078217266606e40eb80bb18f21a041f183e50052051c048859b06fe1d8c15c91c7116e39cc11b868d0a711a0606786350122166c1bf87630572471c45b8e14831f18d406780910b360dfc3b182b9056e30a40c780910c83166c49b418f8c66024631a932b0c6a0adc0678091240e1b4436b8b9105e20d5420f812d081a063c0d986f31a2a23ba048c635056e033c048870f0da21b5c17883550a4a2e4474691c7116d024615b8b91083e18d415b835f0c82033c220870d0de61d546bc80172372146c0484641819e1aa41ea91c71b7e22dc923923705e118d606786410ff20dfc31a86810c5a1e6c7a88943203d18d632087f9056e18d449b89430c6a0dfc1af885b12f2051c48547f9a43619063fc864091933d5c0a7905e8ff3166c15b8d948c83033c2cd82b7238e470431884410e1e1b5c1aa812d043e00ac74645399c92175c29c8935029e4142251c061047e38ec7878c77084a3c32220c0510a4a024215bcbe1019e110447b82b70cca4b6c05586d10ff218ca15bc0cf11ee16b422086f30c621904388848f128a232415b82bb07aa491c0dc8d6113c2128c546890a8947033c2fd89b10c62128c3c78a0e93c316246e149b18a4a222a251c0cf0b5a327487e84a3085e0622251d0fd0c6235842fd8a71141e35ac25148f791ee0c8433291a70372075c07b8c170d5d23de10c8211019e110431889b1126e250c42d84eb0cce23da4d8cf7f0b3524de38a879a8deb166c92486f491ef16cc2028db118f11e6e1bf8e868deb166c387861f0c7b1b5c49b44b38a4e10146d88980894737644d88433029e41521bfc58913c10bb62d98498819f1bcc1768717019e0dfc8e98e8906b10dfe20e80ce85d740c4056902c819f1bcc1bf80cf11ee0bb432e8be104264ccc10b8e43041e0bac38b81b911de1abc6b581b2819f2f841bf82ed042e083c10980cf05d7102420783e50cbe430c014860b0cb20bac31e40cf85da0dfc47b82170426033c25184b30365033e3c7841f1ad614ec014865b0262033c1ea44b39d320dfa251d0ab1af617ec25185c70c5a3982251c37f1af60bb447b81bf03a613bc25984b907aa0eb42fd879b2156132473592070dea128c2b9857f18de0fc46354a4b8cc24c0a31ec28b026234c2251c2371cc2094c73a84a30a733cdc7648f3f1ea63d3c29c863c91ef2f841bf825d1d060dfc12e821705da1c3c38a92a30dae06fc74944a189de12e447b80c9094128ae6b5865a926b10b449a437f9b4e2f84445837f05da197438b86f3009a04c4010802914560f540dc88ef0d5e292c16a81d30b2a3ac2515c321197d0dfe515837f1d0528ae31b837f86fe3a5a513c0090ca9268e796909b1e710dfe318837f1d051a8e24391930012182c8df44878caa))) (q (ReplayFast.packedGroup 6 0xefc16486f324aa094c1f98ad30982008401485051736309c06b875b037e17ec2619191019e102c0a789da8817033c232814f18b6170479743f38de6254c0928d2707ce39fa1a8c3d5076e013c0e98be104021c1c19f82c91bf61bcc0a18d8b06c213f44a991b907ee23cc10f881f149e0fca0a0c04f0e0e0cfc00e83d3028209dc4a9894519e90506383833f17c2362c6d2836c803b013c00e86d10dba0d548e983510fda1c3c26a8d8b028234a21a8c01d009e10d40b68321234e49d407483bf03ad05b636e8355243e37f41a88437077e0c5c36e91d306aa487c39086d10e3e1c5c36d8b91081605b4733845f236a110424d44378da22d7a21ac01d0216007436e835523a624bc90f8dfd07c7097438843518dba0d548e98213243e0c9c3969332821718dc388401d809e1bcc00e87030fda1c3c5f0888b05920cfc26a810b1b16392c0a0cd7506d9037653b85bf14e9007606e892f02ce2f8406e8211003a199c497804f0e0e0cfc164888b0de60d44508814108ee362c3254141810205046d8435197c203744978211003a199c0278707067e222c37984fd0b6604942598e6f1af60d4206ec04f0e0e0cfc164888b17c2007437980dd07c60c9c99982b90b3a467c1de8a1105ee0db401282530ba20baa1f1c04f003a1bcc1f18ba3009e1c1c19f86f3059228445f0820f1116197c394921f028210341234141810e02ec06481410925103630586df034e167461343e397c2083c027833f0592222c00e85b31bae04942068e3d0c1e10146bd83e2881b197c6d881a688170cfc66043f3930e0fcc8de43f989ce03a424943f3957e154c4f143e38922124c333921e86a346e474d88f30dca159c33383f3092100760278be1067e1c1c00e87ed1efe362c1b682530c6900760278707067e0b244458be10de600746868351190a16740858d8b23590d4619f87070de6343427e8125237239fa00ec01d0c5a0074275830111150d0e71083688603283c179885a803b013c379801d0e061fb4943833f03732b4c6c585050c950076027801d064e0c845f0888b01bb0cfc66087070de613f474d401d87aa06e4347804f078e1bcc73991c703ae0acc45b80bb068615842ce84fd17c2222c164833f0e0e0edc6eb91b9023214940928523034e0c0430783ef1626037411285dd1722094c696813b003a01841a8842d0866436c05690f686a3437c0568c76803b00441a8846f003a20ea1a8c9b5103a31721a1c3d50372075c05d91c71ce6013c3798be111160b2419f870705ee467c0a1836109fa07042b383ef19a90bde383836d03da0bdc6c98d0d0ba10c968e181b286132edc3c1876280bf0c242ce805e862712dc277430989fa24f2179c52521ad0bae6e68e6085bb28346668bd90efe3222048c2dd012210a4219911885bb445478e842d2225033e0678ecc85b73f1c7fd8429200509d6219842d21ed09567578eb281cb38c472b8ff880bf017c072843508623d2a072cf2f086e44ca06fc49106ce283a06ec2df1811016620e8884809f0164027841d06b10166952804f809e016406f80dd11ea30f406640df809e074402780590b2a16d409580cd091a4c7c1aa92610dba347c0e688cf0349016690d804f03a20dfc02c888b01b743f4485405fa26e453c2198f5080b318b402c804f01b6017c06e80df11ea04ac072848d187a0d543158c290dba2f5206dc059009e036c90386d10dae0d341aa812b0811036e02c804f04aa09d4095889501b614aa13ac0590b8e10243b1896284ab016402780df8b6a16dc204405980b2013c06680dd83a2165202fc05f009d016602c80ab17c2037485580df064e35ac35840df9722107a06ec059009e1c5406685c71cc1016690d888b04aa037402780cd03a21b1c3b18d1f0d4a071c37982df17c22c4c0bd8d091132064c83190fd0c661a3c11b825308420b6c24e805901be053c672425581ba013c06681d10d8e1d8c379815b913206ca06ec88b033e013a06dc6db09fe014415c840c819f4154219904281233c7c2128f22809f033c02780ef1b59013e06786f301221c5c06e804f0cba0b7c15c832726664b6c4398be10372471c45b80bb042e083c359932d18f218ac6b580290b36051c01885270365013e5f0825501ba0244067820f009e245444581bf0cbe12ca027c0dd01b6033c12a820f05a609d4134804f01220b7463c41539216056c0a98ecc85bb00a438b86f3067e0b7447942d3809e021c1f28c78856f4b0c250427581ba0c4c127820f04aa013c06d8091019e222c13a81250a4a250c6b386a30cbe24540d3865b1a0e1a2a12acbe101b603740488717019e1bcc10b82b704d2222c19f8255024a021c175425584d20bcc01280810176032420f825505a50bce4458125067e1c5c37982eb97ba069c37282dd86c60f5215bc0dd041e085c06d8091019e0c9415b80870f1e31e422b845505a713bc50742b781ba093c10782170122033c44582751ace43f419f836d085e1b4c69781b107ea31e213ad209076e2e1212ac65f05d9036e31680db17c106c63c78a2a831f02d46fc814b1d5e07da06ec0dd17c104563c78d6b084232ec32d40dd81221c5c06786f301ba197416f81150a3a149c2908d3106aa1b5c37083450686481c4708a4d02cf18cc055411581ba033c04887170cba4b6c37982df022a1904387863d0e29) (q (ReplayFast.packedGroup 6 0x99e1ac812d06fa2604118862d04cd147e30a8839110218f438540ed867e474c100888b0232007437b870b10f60cec076851f103903b641a861511d61afc19d850f01d9190619f91d3041e222c0938121096e197c6e0823906fa265231dc33f23a6080400e863b13d6488437c87e28c7718ec35d86f913da102a31dc70b244221ec41a863a8c7b0ddc6ac463b93d623ac4f645338f26080429986f91196207231cc6010c4d14ce385887b106a48844db88eb1195149626488e287eb149429983f4896f007497084b687e7197c1f9463799e23174677876b199913a660b84e88c572b3489a45e398060e94580446f89fa05dc4c08ff4884f498c61843b588de109c573428da0f20a341da442788de109a2e8c4cb10da3332146c0d1051a246a2aec9f115ce309462b8c108aa730d42728ae681db2bec0768bfc8aa330c45f9840125d515361d288648a772f2c1cf8c02853f0bec57e41b18a7606c20a4c29f0292264a1f2c3e512b203a48d74527a0823b2c21490488a1330d41d38a12868b078c8aa404b868a012c0d2442b8a4e14220efc4e303be37ac4ac43678d1a1aba06ac36701aa00ac215453d8a9a4bd2235c5611a0a0dfa105c07d041611aa0eac81103a914e630682388a67212c21043e587ca357221bcbd904de2c8a1f7c0d507de182c08a4239834e08e4042848687df0d9c06a83ef086d0d466498ac91b32323a1a2c345034a0d449b480a3017e48f2293c3a1074a2f0a0c3c503030d147e57c8dcf27c9147600e92e08a132b541cf8ae689f7282c64944f38c021894409861489df324c6538bca89db4a6495544e7975233ac676892b19b5136e91691e089971ed43ff8d491072142225bccdd0c160df61be81b881872fbc9b440c18182030c34542398d06069c3268647018e08e2218c74b237a226c258442b8c160f8a16bc9bf15922b8c3898ac715ad06ce0d9825f05ad109e1d389bc85af0b5c2139133085644aa213c431084e44fa24fc84d237a33ca244c489093e3222259c201095512c65ec8cf3185a229c67744ab8dd6223c9e291bd10620ffc5f444a191d6357c67b449f87f60ffc62e448987fa0ffc620438b979a0e2c58744838efa1aaa237c3a9074a27c2105c20b266e4734621446b8282306440d44638dbe34bc415444786820e642238d3088a31c5c279444b8c02102a220c01d03b110de20c8732886b16542ce8703250d0d461a088c306fa0d42205c6eb164d03568e18cb706ce03540fe43f38e2e0eca1f8c6eb0c850f8e32e86750ca50f6e6e988eb19ed0f6624182ae87af3c6c0a7903486a31b840dc88c2868733ec9e28cf280df253403743339ace1a8a192c28b144d0bde64a8a1519b21dfc5f242cb87aa093c17e408f9372023a164c6fd07e109de697824684b71c5c341800304ba096c38842398c16121c8df868a8373115442a416d8dd61bb4643415b811e23ac6668ce11ba232220a0cc8f0af6338a080cc871b9e332a047ccd31b9e323a032c7ff1901017e27b8e36809f433411f910e803b016400e40399a1a157200ec01d03a2013c383801d14060cfc164888b17c200e40a08d391efe05b412e805f06420ccc3548c0f06da152c3aa405f97c2013c00e8a03007205047bf888b0a7a05b201cc01d111600e4032812117c2013c3838a03067e0b243798a1100be008c01280bb0192087c943859d033e39fc4b184ed036501960cf8b1280bf00e4445804f0e0e0cfc1648be10de6017c69c9287047a3a6c2a1836c80bf013c383803904ee0b2419f801d14061bcc508888b17c21e0c2ce805f00ca08f48668f51226e067c1218963097501961de804f0e0e0cfc1648be10de60c9c1a1836105ed017e319801d14061674164833f009e1c1c3798a110072222c66e8d0d033e056a01cc04f0e0e0074501833f05921bcc01c892f1422019405d80c90472017c03cc6311efd0196164833f009e1c1c00e8a030de600e4508892f021634343188f7f037100e6445804f0e0e0074501833f05922f841e386f3142201940418023010a009404080870176032410f84f1046e124c03c87091efe094c8e1819f0e5219a431c803900c20dec3dc87b71ca249fc40090df02023bfc21690da80f31c1c50880bb019213c4012859d06490196164833f009e1c1c00e8a030de628444458be100ca3a6c11e86df06da30842a8921b0371019e32f8a2680cb0b2419f804f0e0e007450186f31422222c5f081810a6633741eb8cb91a1a39c43058aad1a1206e43848d391efe09dc12e8253077e0ef41b686c9039a067c0c98729070a151c334849d08c61a0c11b83c706f61ee43db87bb1ca21cec3ee927f06a20f8c032889313a20f641ed406580f201540328067011e18ec21482cb1f663e3c0d692e287c70f8c44988011e150f8e0328067011e3ed42148fae86a3112c01c41b98b3a18b4175416d833a37f20a0c59d0611042e66882110432332202fc63700bd033e63e83fb18a50076027801d1bf6033c0a0892f0215050606786dd23a60d5400e804f1bf605b490f81411bf9042e0b3810a82830f8c08540cf803a013c5f081410372033c37982ef0e0e0cfc0df8ad31b163304014850506da1d6c12985d0837f162c4a983e709f506e6383833f0de6251449781b919ea254a067cbe1009e1c1c19f801d02820d441b681ed1116487c1ea81d3077a) (ReplayFast.packedGroup 6 0x223c90e883122ce0f6c2584131811e24bc19f80a70e0e0e4c07687650d0600742aa862d1d2243cc6eb84370bfe1ab2083c2010815029e5f0820101da023c3b28683003a24bc2aa862d1d1e1d942a9888f1062084c4a687a2811f0cfc497804b003a197c04787071116029c2a482330c321b7c5f0821709aa1c1c32f8131020e0dac1e281c507de2c52053c717067e375c092812d0a71023e00e892f01da222c133807d02321554053888f243a20248b3808f258e19c494e854d0de9099e025865f125e0074092812d0c7a14e41be820f04cd084e5ef88eb17b104ae5e58bcd11622f5a053cafd05ed012e37980a700961c6433d83410f2634c466e90af041e085c090812b019a37ec52e41b38c1605ea095c0a700961e4c10b820f068242bc33d8cdd0e321bcc09582470c160cda095c04b068242bc0538337014e012c98f879301da0d048578d310232080438c801d025619745e08597215a175c5668489081244d2095c07d062604ac1c18afd13720e9417d91710f6a09b441c839d072e23ac0af83ad199a1e94658412b82260e9436a411380fa06ca025c0a7067e222c5f081210226033469c801d067e029c5f0888b02261c144978a03024203346fd932b0096080408c856105ae04ac7bf416d84a21b1c8d1412b8402094c2558369075a04ac10986ed0d6a05b463e8c39099e13b439842138e961f1c44d880d23c20402095c4e7198d044e025892f014e2f841008a0301da0074089411598e60d42089c48908561282025c0a7003a1bcc38b804b02260cfc4458be1024e0484107827725c2069a089c04b014e03b400e86f306de16c46fd82df125e222c5f0842b02320804089404b814e03b400e804b025624bc4458be10232049c0908201041e18f40d38115265610ac03e90ad03671ed41ec8839191e23ac6444115881213ac2ca8115036504ae02580a701da007437985b105be24bc19f888b17c204640908201019a10ac08940cd8e0a1c3c1298c968097029c246812b019a23d42da821306aa498402543f589a22f4a053c01d07ea029c6fd81d8814f029c1a083f50f26083c8578d31051a085c33d86f30e3209dc0d381430c1631e464c87e10cea094c1368119040203b400e840d0c1622b424f85f505bd0fd6053879307ea34c41078217068242bc14682eb0cf6049441581a725590fd60538793068242bc6988119040203b400e844707ea00742d681d8893f01f424483b50aa2144c3da849f1646134c423444780fa12241da85c70ba2144c64443f581da029c3c983f5068242bc1078d31051a1bcc16f86e687eb03b437980a706821e4c10b867b041e20ac8578d31051a04940d38c791932080400e844705be1c641d684f307ee14a432483f489e7265c1da91bd093e30b46778dbb05f6167a086c6ff0dfa32aa07fc41509e5029e086892f1116029c32c80ff0e0e0cfc379854917c22b4c6c58251049e2e6c3968d288a930cfc6c5836c821b043407f870717c2205c33a410d81da1964244810d003a24bc4738548821b1964445811901fe0074497855509aa1ccc5f082170cea04c4127825302191cce076801d11ce044a355c6ed09de387a231c1a708c5196632c80ff003a0cfc37986ab03b1196607f8707003a0cfc3798717037e076207fc0ff0cb21c361758be08cb303fc382888b08630cfc0928c97102e2f8207fc01d01da03fc5f0892f0402155425084310dd61d2c4a6884107fa31846319217189115262aa84a188621bac25044318a9218da089c07d0e961ed444d88390962144c4758e0081ff03fc5f0811305d71c1419f8d8b102e0db2089c88b17c2080407f892f003a155407684310cba0354497820f08120cfc7428d8b0b32044c128825305d5044e32e836d05fa1b4c3e0811307c510c603e874b0f6a10c444d88391c0223ac25840ff8e2e007407f865d0cb1118e38b81c10dca08c423143018b921f3a07fc88b025a0074092863d034e24bc38b833f01da1bcc5f0820f022a118c37287050c5a03fc56685d70b360dfc8aa40ff8e0a18b4096801d0b5a0c0407f4619846208cc19245138f8e1ed440688390c321afc3008513191d10de21b8cf08ac732d4647856319c50c062fd91a506011b9e31686e68aa301f42a846f59822371c60144a1a3761282373c5990812171c24491368aa730dc616855318611b5e1d3839f13c51b565798b29160235c45914551985a15446014313985a0a1c6188bf31ae2300a076c92f01d903fe36a80ff0626075236ac78d01a621a2367c70b10f620d430d8aeb11d643d2024c88b024a04b42d98a030e0e0cfc00e895b080a2fac5f0809f0092094c363cc6706d11ab6473840a895b39c425644e984a62f82194c12d12ae26020efc0eb03be0ca427440eb813e03ac27446ab8e0e254c2ad8d63037e1a9e08880688d371c2c43d833b106a2bac4758cb318be1b9c64544b78cea094c12787e5096e085c107888b021a04c21bec63d06f91a065c283988ceb085c1078717067e0074379870704ee0db41b4860b02861adc45f4659a5b60762086c88b0de60cfc38b82770c161974010810d1a761032326c5c70b32036a325c2d50ca9191e12782530d590df60d3837d005918f606286b71a5e051c725463b8aea2582076c58901d914ce8e6923b10a10d666628d28821b043461340ed81da280c00e85330c75))))) (q (q (q (ReplayFast.packedGroup 6 0xedc455831901ce468c52582bf002e32b2208d335135d0a462c58ca0837331c491287c483072ad41d489c682ef00a458e40cb8a56262c2088528815300a46234045a4a2032a021c60b0371010627f8176807f49f459d87f30086005c05486dd00820d5c39086db008a14bc6bf8e7b0e2e1c641488ddb1bc6006438f92af08be379c6ad8469007e36f40c189f504de27621d8c01d0761111e38c8818888b1e2c49344418246155a21cc131088910de4ef8c7085c70c8454740cb85c6032a218c2530fa90c5637f831483d707ac29a43ef87de2da2206c9c31f722cca1c8c3f7001d0a261428289002a006420686e107223472206c0e3097e1162074d1a7238e03a445c43e38de20f8a200cda90c5e42421fdc661050a289a1f8c83508fe01b21f7cb9d0a222de21f2c66f0c7d0f8e38b8661091d0f6e7368b3c872f16f41cb43d996ca10045ba43b98ce2382a1cbc5831cca133c1fe847f0b7e170c23687df087108a628a909304510e4e37d86f917050e2e5a18b0c87071b7c36c8c4a86fb250c6b184c686e316d400a812903490dbe38c8347076e37841b386d31bad0d9e1a383b70cf21f2c3404351836e0bf21a1c37916a90cde1a492cc8627177c6a684c50d5d0bb627e8d1113160bb2184ce73238e22dc1b342fb9ce60a3a17bcddf0e3613f42c582ed845a309c09742eb876e32b216bc1f5195a0da215ecb7916da4e145b842ad8b023ad2155c31900050a7e55883a116650a365b88b6107f6323207cc0f9157106ce0d982ac8517134423a4287956e0ea44e442778f86271a13ac9c51f722cd2133c581042f2acc1d489c4839f073c4e142138dee27ca107c5830417272c0f5c3a91571077e2c18b8a839f0ea455841c5897213142fe41b3848a0aaa0c3c56f22950616014802707c6195425385ef051505b638b853680ff01fc4544169810a020405d80c7120d056e01180250c1d04c601a86f30eb104b61b8811782d2045a089c0eb151215bc54d407f80fe30dc03f8112825700d40e74115a37207aa059cc8319c2339c65480b327c1044e17c8ae6822313e423040ed81c2474c1088c7881d7161c2ba8a84819b0ee46c740b39906100462a40a79b6a324a047cc03074e27e203ec6d713e20e8c5e14035803a1bcc01a807d1bf6023c9708cdd014e1c641a08187215e06ca053c0351efe00d403e8703003a37ec19f8be104a6027e1b68369028a319c0ee408f97c2023c1758034811f00d43f6807d806a01f419f888b17c20484066407d9116027c047807c813f00d43828430811f00d490d85910e1901f601a87050b2a15242748714809716bc228404998ee09d469540358de600d438c867b068224bc5f0820f042e0124123804b057a069c19b404b806a2f841078341111624bc14680350cf62f8410b820f0de60d0438c8049048e222c1008119125e012c076801d0cbe0fcc0d3860b0cea04240a1887d049e094c1ce839904da19443f083ad078601f45f886b080fb01f41da89970f8e1c743da880d0f5220e41568089011e082c0ad408f84fa46ba024c03500961bcc0248a6b0092012c01a86970881012601a888b023224bc02580ed003a1bcc0248a030c4206146168b23196232241d285691271012601a8be1041e222c4978341051a00d4076892f17c2085c100888b0682012c00e83f300fa0ed408c8109073a0e6413683ad132e044c8b8829f050d00e61428c98806b012c00e86f3009216dc047809f067e222c5f08707024e083c01a8663014e4b844ca84770b3a05b418482471a1a12b401c927309be05142ee40a78096198c5f0833f003a2f0427180a7090648e41b44035803a03b404780b317c20804497807d0856154c447834310620f6c01a40b3809224bc04f808f009603ac320409f811e012c02480ed003a24bc4458be10232049c090807d0402083c1be809f016642b421583d9022902ce331888b02422f8419f8bc1014e1b4464b409f8eca027c61b8be5165e33cc67d894d075e252204fc09f15ce30b46188bc3186a23ac137878927f9027e3b28035013e02cc0888cf7129a0ebc6ce411191d620cc8b388a681671d9401a809f075e265c8e6826f19ed027e56a82131c2e4dea01acbd919de2c8c67882fb0069023e0258c690093023c02480b3013e2f8419f8355042e1c1c0258663003a1bcc5da8d8b0a9234a491c864681d712dc5f040b38092023c00e892f01da012c04f888b02322f8410b80eb215a02ca075c6630b5e077a059c55500fa223c404812b022a15741d782af12721b0c1c5409f811e012c00e86f30e2e0bbc0ec4049811e0cfc49780ed003a03ac383888b025a04c41c98be1013e08cc1298049010e032435b89331296267434689b280932f84096809f049e08cc10787070096198c19f892f0de601242378981187a2fc426f80b305da05143468e71000634a204fcbe1041e1c1c0258663067e24bc00e86f306d20db463386b7028a027c024846f187a044426f853d05d904c6445812d024a012c0758707011e00744978555067e03b437984631baa2664499894b130e25cc4bf86fd075e0fc2075cbe1042e04c4497808f009616cc331801d0882138c07583e5093504c6497804b067e00744458125025a18f41be802b08cd029e12782530fc9023e00e892f0aaa0cfc076808f0d061d940538707072604c43558be10402) (q (ReplayFast.packedGroup 6 0x160c1fe801e814b38a421e403185c602940e880a500620b8c09e8467027a00d42c480a500620b8c4f7819d05ea14b41d5888100da1d3410181c8833b00d4619827b04021bdc94a413d806a1624018866705c616dc378852d10f6293c18e82df226201b433b9144814b0b8c018809d0cce1c242cd80a506324c0c713820d042a0214020847f0c5a4cd465691a6814b1624171803107461c242cd8763006a04f461983ff149e0c741c9913104f61c2c30082010e4900c6171803103a200d43848b2d006a0ff42c4801f803e44c2018c2e3014a0c640e3819d149e199417281cd0626468c01844c58d961e42018c03508121c242cd8589006200a420f89211e9e450421491348063051c09a8030833b029418c87090b360b8c5279335234e14c4104819d24e902963848035165a4c1c49080a488cf0c740ba43a384c2097c13d42e387460b8c33387090c5a4cd46f291a7075a0ef41df8bf1265a19ac6b580770b8e48d203bc667265a379418c83c7046e0a5464d83f311ca49d403b8c1703ea4bb445992bb0e561d843ba87510e7e06b423340cb9056032a22ac16f040228143e291f122ed0b8e0b7825f041a0e8c384862d266a19946f291a7075a0ef41df8455098a074c17180d70526138418344c58e12171c25fd1c7116e1266926932c88ab469c332816f041a0c6401a845507c6074c65682e288ab1c242c4859b0626471c4908421116e45047a7842d229907d612981f50ef10e8e01a87090b1218b41c991310cca0c74300845503b20f84335852d246a438c43d8881075a16ec41a883f2652189c2cc822705fa2c7c8d990fd0eda0e8c1314455806a44c4300858902de080428f40438b66010c2028455056a126225cd3c500d912de2d6856c87df00d425b852d10f60fbc2588d3d09360f6225bc03526ad12c65bc849b16e90af637b8709215a1c2c441882f10f2459c43d833b09620af424d822b1b8e2e1a258cb9922962e0a256c8d11661129e0ce8193241210c218dc085122509fe01383490462325a0e4cdc100f6114c0e48897063609fc71344a195d22d22020c041118d127e33787411b56149444d449b8a5a22043a6883f10f620d437b86011fa647ac33884250c4912362e78750890723ac0f3447f839a071c333809d06324c0c713827f01ae114c548807b11aa430c937446d8cc647ba234c02b261d119e166920288c7164c0364443847e2142206c52d10f2459c37b87410ece0eaa1f8c67125710f9638b82b887c3138c992899e87b74cb494243a387ee355a1a0c66106821d4c142861c872f34c4095834119310e06475884510650c1e6f286a1234e19fc0e9800c85171624502428987fa1624946416f97c205ba0dfc717067e1c1c37981be82df05bc8cd816f05160a245f089fa85132f841458397074e0c1c14489c6860f05bc1458397074e0e048d8830708fe306c41d84cf0b064f6a1cbc16f072e2d2c144c16f0516473c09b83fd116a0a248d8439782de0a2c09b91cf060e2d3c14491b1099e0f842218b4c860f05bc14591cf0e0e0d1c38c810f238a1bc40df428b97c20a2a174c37706f2294a145c16f0e120a2c59642d990ce14b2145c58909b9083e1bb82d8837347ac212906682df06e40b78be1168105be0dc8be118760de40b74183938a0e8c59a416f82de083c0dc818317c205e451e89a5148a0e8c5188679051209b403693fd26020c1a0b7cbe1041e060c1f289af076e05bc904420f8372060c5f081df0b0620720f5c601106220dc97f88ea83bf0de451e41cf8cba0344174864a8373073c0c180350372160c5cb41cf837200d46368adb06320a5411b83c70a5a220443c874d22ce073c4868ba5139a24245f683a307b601b20e7c1b9006a31b42318ada837307ac0e781b90b0e00d40c18b61173a077c3d6828900da180c33789a883bf00d45b086e90f8e1d2c3fe886103be340c0448a4b00d907ae0e78183037200d41078587006a060c37487c70ffa08dc1e38b610a6a2ae45ce808b03bf2d841fe828a839f060c1f281b9006a060c10780350306077c0e78b6083bf06e40c186f7006a1ba499983ad0c86077a0e7c183006a1dec5cc41b98a5a21e48b388810e9a21ec40e8035046e0f1c37484670372073c47d88fd16d2103414a8bed051201b20dcc4670a5a220c417887b103a00d40c183c703d60c641f881b91cda363c3d641eb8a5a220c41788810fd221ec3fb8835006a08dc1cb81ea88cf060c1f2881d006a1042231c7450ef2060c07443e58ef203a43a241b9806a06e213ac6e90e1621ec13a917f0819060e5f0818308c6119c5a084690dee0de423a81e5148a28d429683e310f6220403688490e9a180c1f286cc88d32f840c18b4105220792233cb4103ca0a44374837908ea285c4d288d90a59079675a83790b02079451a418388c61c24230846717c211a44d78183068e1f24081828688d32f8423386e90f8e20743c0857502b22d744e3916d1569119e5f0829108ce2b6c97c8b7288cf2f841488c6d042e099c0f281ce88c711a45f0846d1682119c23186f10b5a31b44d782df06cd11d61bc85751471118e37b84631d69119e148846688db11a45f0841118d911a66f287790e8a469c0e581d3076e0ef406b80a109c2005c35082d51959119e75a86f71682118e23182670ed230ea231d2f91d69118618c845d03a6) (ReplayFast.packedGroup 6 0x10600f81b90156010417a831901d20c1437c80bf055a1c2c440874d26f102fe0dc804106320c14300801f015603a417a80bf0e1216d4338869510c2218c41a838f0c2614b41fb846a808302fc02081b9003e02ac13d80db01d20c1437c81e50ce216d408a866107aa01b41d691f11b3a1584979826d1582344208ac041003e06e405580db060a03a438482c1080237cc24d40db8372010400f826504d634d433083d505d64bb415f40bf808206e400f80ab02de02fc17a831901d20c1430086710d2a21844318835071e184c29683f70ac24bcc55182ac817f06e400f80ab017e03a418280db055a126a06dc01f037202ac05f80e9008205bc18285b301b60a4c24d40dba5e6126a05fc04102de199c163801f189d01060dc801f015602fc06d83190081036e10080e908d201c4182879d0ac24bcc156870709fa16d44c58312808302fc0dc801f041a036c3338e27068a010423f82eb08b9010633383451c4e085410687090082166c37885b70cce085410680ab022a1074186813d04d221fa09ec6670f16010c0c98e8a81b7036c33082010dee0dd206dc0bf0372007c05583ef0b6a1bc4055811508b902fe0dc83110632007c0dc8311017e036c099811702790af628288ec822f02ac73991c70d16045c22e42698286237a08bc667068a08341db83bf03ae26440778cad04d2430c1b0835b10fe141408b413d803e06e405582bc81b706e405f8667068a007c055831101b616cc3788667042a045409e870706d6237c3d3878a868b021404082c281b702fc00f81b906221c2410a820d105616cc3788667015639cc8e381db022a0d1407785890b36036c4b74345870a0bf449082511eaa053c82e411584b61ca205fc01f037202ac1888215041a02fc1f7871f0e461c9c33083d5077e075c05d80ef105609a41b1835b0dca04541c683e9001d0c461008871060a1e742b092f30e0e0ab43788d111a4a13f43908051122d0c161bc8a40817f06e4182801f015602fc1f74305810a02ec65740bf803e06e405f83448527158417641638de208541008615060a17fc96840bf842a351c7398215041a0b0c0b192a110560e4405f8e730526107413483d50e0e20ac378872906c20d6c1888dd702da239416288f88723471c73986f103ae21cc45c85ed070a2c5469488df0f4e0fb21a2c01f037202ac1a243758b121b3a1a2ce73238e1a2c0ed870909d616242cd8d9b06890d6622b84191bd10d061ff8a7e86231c1c05493bb0a0600b20dcc1b906210c4e460853286234c1c2c19131244e21ec1888e4118650c463849131260e160c913887b106a16f45968667067a007c18889ef063a31443849131260e160c913887b106a16f4596831113de1be41008aeb07ca01b2187c887061d0c462c19227110620bc5e742658462083413241b9a26218042c481b90e120cf400f831d0fca27fc59641b98b1244c430089ef244e21ec4408835107e1d340dc8fd2861b08cc1868268861f0f1466280d30ba90c2604b8370860b080410682150722186a171c5d70906427a14bc6f70c760e6c2ba895e84eb19945f0821111161bcc2ad858b12a616b496d846f082e0b4c73b80691afa49d2138c0d7061e27a212fc6f704e9043e5758271021e2ffc1ba8a7c84432bac3b4847284071c1c19f91d30422222c7428d8b052e491c1b641d58242234a0e4c709215a14b443c916710f620d437b82e90ed21a6c28f88eb068231ac63f8bfd0bb62f22075c37901d5043e6e78d7315060dd4602401f8e12007c31940e986f22912038c02300260882018c911140e279a00fc0350062007c52786651ada01c40e99335234e072c1d683bd01ae13842e9932d060e19ac48081f524f2247c43f85031c66158491a40ad8e5e0bbc6c48d131b0202b46c24071863a199401a87092262180437c80e90b5e138c1f0866b00e2354c163827b03aa4bb42b082630e16089c9b94071806a44c437c8601040201c4619857d07fe1c9438540e9806a1c2418e8665165a03a416082c725da098c087926925b630ca074c03522621be4332820100e230cc2be8a4280e30854106803505ee156c2c581e10c0e1a9a00fc01f0632293c03881c90ef21d1413d80e8839319948d383bd077e37945f8932d0cd60eb418c870904be07243c1923483930ae41f98dfd033b305c04e81d680e3007c52791a7077e0ef43329335063201c40b787790e8a247c1889269131213140fa4071949e00c400f870900e2167405491a7077e0ef46f286650e0e094c43f8503033a073406b93bb083215641ae8d770ce64cb20cec7090f06469c1d68665097d01c600f8a4f0cca01c40b78779123e49a41044071803e293c01884fd0de2469c1df8de50cca4cd434783190e0e08dc14a820d042a094c12f819d02860d740b68309195a08243a8873f05561d0c9b092b511e201c4182419d89fa1bc41d693bb246e15840f088ef093104f60a1887f025e1e2a00fc035003e4d5c9838c331c8216aa00fc01f0cce00c401a87090b9a4c1c2c1813d063a44c429686010df2220441f819d058e026c9768263044e08cc11886090c52189c03684130cd62b14861802d1182050c1ac9278833b00d438485cd0cce00c43838201041a08541298aeb00da010c01688c11c9d04f601a801f0cce4c1c2c189ef0a5a0fcc2318880803f00d43849307165a))) (q (ReplayFast.packedGroup 6 0x4de08f85c10dd6306208fc3fd137504563318bf1022a305c1ed41158cc62fc406b858f12b1043e34184eb0c5a1d948a98103a2ba319467440fd841a07fa075d3ff00d903a637587b5107223ac5d6404181b6010437587b51072036c47586111c8e2daa071cb890f4a2e5205fc06d175a316405f40db8dd64bac5d640afa1724b9486084d702a101061fe8c60803f007c0208013004602bc10f8be10082007c05780830e120cf406d92091bba237414540af8082020c38480350b9a482400f88dd18d90106020801d01d2007c07180af0082074413386eb02b2160455989c516de1f1c2268781166a34640c540e9815e010400f80e903a20de408740e981c6010400f80e9103a085c2088c71050e126c25a82d881d301040e880ae81c7010405785ad01d215840e880e305da11d2071c0af008203a40e8801f0dd60bdc07181590aea271c5be844d166d03a60578041003e0de407481d1021d03a60578041003e074417b80e3135e2072071c5ad0de20d1c1db836f0d020f54228824f02dd02be020801d0b12010400f80af03be207407c933501d502be071801f0a5a2074441882f01d20e8406f8347015e040c4ba8eb4815f0104071801f0a5a21ec441882f103a03a41d080df2412057c0579335096236bc5c7849b1725038e2c480e3003e0de4087811501fa086c55b411584162072087c179103903f6071801f0082207420883a913a6126c4e740e38b12010400f80e301fa0d0c40e410386f228ea07ec347076e19e4904817102e636a43cf40eb9732126c5ce40e3803e038c2968883105e2ae4074c859156d038e2da80410de2007c0718347076e48240bd817102e614b43cf887b106a2074074870709fa37d40b685ff0252329430940e9808224842eb8d0f07aa0b2c12b819505c60a9c7e040e3803e14b440e888301f20e8441780df90b22ce206dc379142d02fe33b8af08083007c020803501b60ddc1bc89a7017e4be452a40bf803e010401a80db06f2269c1bb80bf067e1bcc06f870709fa1c6c6ef8953024a0fdc0b693ff14c1037e00f8377008200d41bc80db134e1bdc81e8a5681b7010401a8a03111604641bb837914aa29642c082d8817f010401a801f017e083c1bb80db10f614b41bc858714b5036e3758379023e286a05fc041006a280c445811906ee2c6c296887b06760de452a8dcf14b1010600f80df008202fc17b8c33026e4be205fc04106ee162400f8137027e2d2a020c04118661604020801f01b501062c480df01c61bdc4a983f71bbe048c38d84fd0de21c1c00f852d008221ec0b68347017d038e1bb801f155e1c245a587c910f62544256834702062d3206fd3070b060ddc5a6821b260d036e40e86c11779032e71f8ad8817f330c87640418d9a01b2018d19700d9007e020801d003e02140188041006a036c3338dd51a9d007e05f804117c20844100888b009a0cfc379801f00b21c4406582470bfe185441c88810bc1032e384864c817f00c40208be10422222c02686f3003e16b463c80590e2202fc3338329080a41fc06f40bf80822f84018801d0dee280c01a820f04020ba40658589017d032e5f08211111601344158125140608040d381bf148600742b0818907ee0b4c8de80e313b900c6020801d00822f8410080350dee00c433380ca806301045f0888b009a00d43798031010a008404080870d6e0d146a7806901b603a42d98f2081d32c1c24b40db80822f8401a86f70402032e14482e88063010437b8be104220804445833f006a1bcc00f803103b2280c06585b701b61c1c80482410e220b5c9b840db8e120464856810e8197010437b8be1040200d41748589044102fe37b852d15d6281443d83a7106a3552018c04117c20844445804d0e2e00c45018121199240240208717067e1bcc5f0888b009a069c65c8201006a0722021c211008631e2018c041006a1bdc5f0888b009a046419f80bf021234741018709215a00c491040bf808200d4107871717c20844100888b009a31e4415860b0c0a03ac28f8a050a5a18041d388831816307c417818680eb36e46d2803c808306e402081d10372032c03a80e90cce02fc1ea83b701b503a606580751d6a007c0dc80ab01d203f40368581081903f606581b901fa0c7c03a8133003e01049b780db0b5e0d3c5498d9e81fb032c03a8eb5003e06e405580e900820f5469081cb03a60eb41db83bd01ae1bdc06d85af04fa03f424f806c81fb04cc229834f0836367c25a83f707a203f206dceb50b02097a03ac01f037202ac06580e900820f8c03680750cce05bc1008dd3106a084a03ac6f1091e1c440e98074819706e4020801f01560f1c11b831903a6099422e81d1075a036c333866102de3e541758201019604cc08a822b0dee0e6c3a741159fe63fb400287950f5e381c4008fe504a20d844928fcc819701040dc81d101b6199c0b782010cc211741db83ad003e02ac1488455052e06e4020845d075a0edc06d8661003e02ac333831903a211542b0816f042a1c9c13280ca81b701040dc831903a2007c06d813308ba0eb413281d3015604541758683058232bc00182010b5e1ca409e8d9e822b06e418c801f18a201040dc81d1003e036c099845d075a02ac1008115027b08ac8e684b4822b367c1a785f70b12404206dc45d0de2123c38892ed24ed02fe33382bb02dd) (q (ReplayFast.packedGroup 6 0x471c739868b2186470c0178287007705140dd81c31a5900de57284b4805f003c0c4801f0076175c2d190ad0b2e2b3474081810e2e0f1c11b81c7039a010419393350cba0b7c99982d5131244340cf83bd22ae3efc168802f051200dc14a88888083168c8568acd0dd608c201dc5a30b2e42b401a813310a6175c017cacd201d003e0c4804126560174275817d0fda175c0948683077a0efc0b181cd01ae0df42da81810e0a09fc12f8f7f0de20f1c01a823707a6000c0bc81e10cd20a5418491a3001e105c253892109d600bc7968f171d4a3d247ab869105a200ea017c14f20463e1481982cd005d058e0c4817d077e01043f6812926560174341870504fe0bac1de921b0de200d437583d3238e075c1598003084203bc0bc80eb268e0afc8dd816281d71a0c1e9800309d61bc433487290a42148c0c7405d8b66062402087050fda09fc094817d077e0ef412f921b265603ac0e6809901ae073449691a3093a175c341827f05d60efc1d6825f0de20f1c11b83d30006389c0bc843900ba0d6c37283eb23e6183c71e8bef04ca0fa426386c90992094402bc0570d06232429381ab0352053c7738f1702d63a920d5d06f20d610a476a40eb82520624020932b02fa1fb412f83bf0e0a09fc90d88e5006a03ac34183bf077a1bc41e991c723820acc0018d69092605e420385190a9e2304222417d808205dc0c441799b7e47cc00d41778fda011c7bf91c704ce06dc12741298082062438b81af00824d3409441579fbe055477341298252010438281890fda09fc90d8f7f2656055c1d683bd077e0f4c8e381d7056603bc0bb8a4b040205e420586bb0dd64a9a0bcc1e7239a078a0bbc421077a1a2c1df84eb0ac200d43e0828b0e4e05dc031822d05e611646a2897d04a602e423286eb24322d820b0d109213a058487840b99c0a11944c980b915d905de0bc81770a5d05e636f84ff1a8905de37583f71cf2233432d41579efe06ac3f6932b02ee09a2094c71700821c140c487ed04fe486c7bf932b006a16d42fc81cd038e113c27580470f8206c4091c1bd00de048c0ca851b04b2063a091c7ed008e16d438286f1262e04a4091822106b605b2037d2611b4619f40d24047838e3dfc0d582688083062400f826f008219e499a826d0eca36d46738cfb02f233da020c26f0312007c023806f0082198c2d9832726660ef41df8bf1022a1abc359935d098601da075c22d0f1501be19380350b6a07340e39333077a035c020866317e2163c0758490808f09bc0c4801f046a01bc01a810f0b660bb42b0862d0e0e1bc41e386eb0eca1a0c3e38e91105e2e6c0be907b05224ffc19183f7087e41c4097804702ae07ea148cce724da179a0fdc6eb0e96226c44788370c5a13f437881fa80df007c375874b113601ba11ac01f04de1bc40c486eb111e1d2c41b889b05221d94341806f0e0e13f4496862d1d222e6c11a81c7247908d631686830eca0f1c0e6907b234607ec18c8ad11c4d07ee3b286831d2200d411b81fb0e6a43cc1c38235175a18245f1406f8eca01ba148c26f003e043a0f7c2c3058e07bc175426f87e609ba118c74b2432226c67492c719c505de1df845d01a6034434583bf006a0a2c39381b703860bf472582310f3235140bb865a85171a2c0fe84590056182c19242898cba035c16a8d6f03f90a1e1ea91c7125109be00f8041806a010207ec34901f906f62da81bd028e018c2809381262d09a6584935284cf24a41ea420d806a0832132c78b059e46fa12fc3b708ba0d9a04cc5010a32146c04c425183ce0b240f1424f83560bf204cc00f01320692123c62d202108860e381cd23461fb4382827f105600d422782230bf2486c2d082630442348c49493170362048c0d3802d08ae1102110c54f24c2030a02ec05d04c5086e6df836a842f175c5669154841b074417b416f90c2226c0b741958e0a1bbc36f86e312d906260ca932b031237ec01a87ed041a15fc6a842138afe135c052420d8dd62de49388b70831306543828189240e15846a84189832a1c149958035041a481c2c88b7516922de40c48b6c841b065401a932b041a1bac10b86fd0426304c6118c070ce20c0210bc035265608340bc858517262e1c9028ec517cd084e5bf8189173908365cc81e70b0a12520cac01f006a06541068035003e1bc410987071bbe254c10d8bb1172a085c110820f0e320d1c6fa83e7071a1af443b4221806a007c5d6867712a60fdc17b857715e22294596826f087e138c03d8ac2843708342d686f105be085e106821312a60fdc01a858b003e2ecc5d686010dfa19c47e9883322ce208c8f092c720ce18e41d685bb0979084e106801f006a2e245d687010dd6085c5d886770425085e01a8b89175a1c042d686f1172a172416f86eb176619c43e742138f9e17245ca420d803e083401a8195975a00d40ca8b7a841b007c01a8bad173e083400f80350ef62eb2075c3f701d5083e4688bc2841b2cb42d98b950dd61d2c975882907ee11ac42c411b87fa046c2de420b906620d48b3886102dd07fe27b85650b95079656183a11689077e1ff80da82f3135c0bc41c989ae17949c1869283730ffc075419587fe2b920c9c3ff1779062e1ff8b7a83132ee441f8837113e218c0b741798dd619c46e2416f8ce20f348f0413fa12a425c2168e52827b1bac9758d5116e9) (ReplayFast.packedGroup 6 0x164412f81d122ee060c0ff827680cf00d4033807726de074486e4077a20a07444ea40678e2e00d490d81d1035e26bc017c5f7089d00661e38035046e007c00c802f00662e7c5d9837b00da1ee4728804b8c0619bc2c284d71352072428392010b8a16fc22440418b0a135c2c9882d0bd500ce18c83c7006a486c22e86830ac20eb408f84eb00da180c01b8b9d16d22eac01886fd099e13341c0910b0066367201bc03717322d8426882c8806f135c2f5882d0e9a00c4349402f806e0eb401a802f003e2ecc5cf84d705922eb201bc45d003100be00c86610e2e003c01a86ef24361c14227845d0ac20b1401785f903c206845258201007a00dc41d403d91d60f6430d4037901a20bc14693d50bd6135c5b4402f877e0ef4330936f0e2e00d43e287ad11de471c0eb84d7056603bc2f581f7149620a41ae8361040220d471f8615030617fc0e04019801e00d401b921b0ac200f438b81af01f226bc2fc84eb053e006426783fd075a0c5401787ed17a238fc3f38829014900f600780370e0a00d49978b3f086e03e437e867109ae4fac3988bd1075a05da01bc035003e44140f28347076e48240af8b9f176627545618bad02e605c4338879f172a089c615885110be4fca017c38b02a22e0a00cc035135e486c7bf83c7003e011c1ea87ed04ae09741308bd108120bf41ff854b027e01843de8090801f00d400f8189001e00649958327266a07440e5802f10a61bc42d68037234e02ac33283e30e52074c0f781f500064d8448f890100ee3e5201bc189001e00640e8932b006a007c0178853096e00dc0c49333003100be0c4800f00320c9c0e581d1266a1a3c1e38035005e469c055866503a609c42708d6f0d5e0c1c45981f503de247c9768f95056a185c994854f015900be0c4800f00324cac01a801f005e01b4999803716f615fc6c64037839607442d683bd006a4cac5619335064e04545b583fd017d00be99a8327039600bc1de81d3051100be99a865d01aa0c9c0e581d305aa0a24357823309c617ec2f982fd007a2c940c281468033062400781d1003206240078035003e1bac017845d075a0edc01b8853176608341f1874b113601045a280e302ca2e52020ca13234227f201bc01f03120064017845d076e00d437589d5168a11345ca402f8032062401a801f0dd600bc09b932f0e0e0d9a017c035005e006400f81df16f500be1378019801e06240e88705001e37ec13f8189243616442b086ef006a1bac017831908ba074c0e583ad077a17dc2f885fb01ae0d3c34182eb023e0aac3a584ab1136080415f808901ce0284131801906b6183c20f86e5098e13d421f80370456478425a40378dd61f1c3c0803703220abc2e082ff13ed00be0078189243616441e38035003e1bac017822b096a43b433886fd111e21046d98831025900be90d85910ac200d408b921b0ac2354490d8591006a1bac01782f50e9621845bc937916e900be90d85910e2e06bc01a81330e0a37ec13f86eb03960104083888f106e012c01787c10f3209a2025caff15f62ee457a40418dde012a017c40904020f2c6d0400f8312007c007802f0082019c9958327266a4ccc05380ab0cca07d40f7891f013a12ca053c035037213ec27780a680cf007c0c4804100ce04ec18c800f006a036c074820104f6346a09dc041005e00d400f86eb02f6019c09bd21d104a01b45d98b45128e2b0a096c8eb0f7a18e2033d21b0ac200bc0078066822f35440368b7916ea13945594067806a045a020c00f003e019c020412990ea1ca2020c02f001e007c02080352436158408b411f8632117415586670c3e07bc04a8874822f3544375874b10c201b45b88b7915ee2dd201bc6eb0ffe4ffc9758c8a805f003c0c4801f005e00dc99583270cba167403381cd038e4ccc16a83bd0d5e2fc406b88e904e649cc3c84067a65600d4429932b00cd00de0c48037001e00bc08b801f006a1bac3e3882f023e04a463d8c8302b22162094c6eb0f8e20bc06d850b173e21645ca411f8312003c0178037022e007c033c03500ce2dea08bcf7f243617e40324107a37a102c300811e80cb158401a8065075a43b444d813d0b82478408f4065803e15842758409078e00d41ea82f504ae097413082fd0276152c03281550122394c3de806080cb1bac8768771020e1d5c84385c100c9041e0ae84330279040e1a58e4e80ab0b6c12a4037801e00d4099802f0312007c01b885300aa1e0c2ce810309d6402a020c03510a604cc02040678dd62e7c3e3880d1ba22e5202ad1c71ce6197c01a8707130a04cc34590c300aa0c6404d811704d60b04254806681371c1c22e83bf03ae26446a9821504a621fc4608505028604b2033cd5314960e1404d88de80ab1bac3e38821172a2dec5cf81fd09f210fc71640418f061674123403783123dfc377800f006a04cc01783c7046e39cc8e3868b238201042dc8409089e041c2388067075a0edc1df83d313ca075c47280ef026e00dc7fd8fef1fa240047ff8ead035a015425241079caa0a2a033c28707aa051412b82fc8083062473991c70d161bbc0178717001e197c86191c300820edc1df83d30e5227940eb82b324f203bc033887f1495019e32f8e73238e1a2c01a813303fa11f403385ff0c1a08e4083805280cf197c03386191aca098a02ed00d200a10b475b40418312)))) (q (q (ReplayFast.packedGroup 6 0x4cc002800100aa029c00c873d002e00ac005840f11be470c1df81d701ee011c0a48e7a8003003c73991c7006e486c00680110b2a00143468000800b213c1598017259a00ea000c00f24361584006803700220c2c99f8e73051e471c864821d0dde264c00080050082198c02e86ae8083102425d908905363e62002c133008200144c682a51fcd004699f8e73051e471c90d800f219226bc10e85610e0a1bbc3f6806508420efc9ae81db03ae0acc6fe80f7065605e4704801100aa029400c87870172006c84e84331dcd004610e86eb00960284a0c80b900224274219909881533f541258ea8814f04cc1028245049239ec75540a58dd64dd4102828115690036007821d1efe1bbc38b81af006e197400685f9038e078416f8409014a0c5c34f80f102fe22bc029c1fd08ae014a04bc23b00c1014e90d86ef13120b1407d8053012d02960e383d5039a0ef4144409791824cea01dc3bf028a0bf200dd08904963b72006c01b006e197438b81af01aa003c0068aa701f600ea006c00f2192087404b8055006e1974377921b0e2e471c006805d8a8a03dc094400d801e006c3f680370e2e06bc8e3921b219239cc32e80d50ac21bbc357866b014a0f541d683bf0e52279400682b30b72029c1fb83f921fe0172053c133043a055c06e93c1045102964d780a18dd64dd495f8a3a812f486c7bf800f2192006c3f68133006e197438b81af01aa087438286ef044e36a400c8091002e009c015800b0a7e213c207848711be19ac34e83ad00ba025c02384b511d61bf44098638812f04cc0208093848a0924755405d8266087402e8047070212d202ec133043a4dd40208a3b0b7e017200dc0370cba1c5c90d8595035e26bc007821d0ac21c1437786eb1ce643248e38065077e0f4c39482b3076623bc16285170a421abc3b7809100aa19ac02580931cd2006c4828a2524b22882049c0e502aa0042048d22b003101963828065259a019e1a8826880cb009c1a4821a80ab015472c81051dad0156122823b04923bb2025ca6d050229a2023cfd91fba10947eb40419cf605544c940379efe003c31840339d52053c7e140199ce64b32007c01f006a003c491800f004a00840098023006a4cac38280191a6600cc6fd92071cfe15842c88037012207448bb8dcb1b1a060a019c00f003200d469988dd26564b8418c8d4b006500de0098025081e008409a80bb018e03140648dfb1cb6468c0428dc1056e00dc0a580b480330624995800f0192031c06280bb004a008400980352436470c8d18561003207446fd8591025e396c2078dcb006e031c064868700da01046c684ec80833f3c0a78eba806f02ec00991a3018e00840428dc1056e015200cc00f2656032406380190d0e00dc18c811f0636253c100844a806f003c063932b01920064343815b24363dfc0628035006e01b402083d304ae09a43f68e0300c901060078013006a008c11180bb2346486c382932b0dde02041ea8dfd04c60eb4113836106b61b944c7891d0cde2324020897b0b7e25aa020c4db0c1100de6f8800e8033003c040808500320c643e64019801e004c01a802304464cac06480bb09e2468c01291c3018e031404380810042021434586570e4e197c2ee89151be205343ec80471b7e0f4c05c80b5029e268a007c035003e003c00c932b006e45bc9b3804b0cca0c7410787190082266c96d81750316102471283cf16b1010600f8035001e006401b932b22de4d9c025820f00822ec41a3831d173e2eb403386030cee236c44d884927f209b41ce8e2702be2cb42d38b9480cf16fc5ca4041868e0c7433289d70ea6347414280930786025c3254037a65600d499a933303ca43740e681c7075a0ef4055866503a2035c01b81f5123e08040368dd31066459c03693270e6900de19382e526561c5c16a879104121a84236860b034e10d43c1840f181a1224054862a8033003c01a801f003200dc8b793670096083c0338bb117662eb4336804116b1019e1a387531a3a0f0404b83fa80970e7c5ac40378032003c3778705006e37ec903870f0ac2164402580910e320d1c3b983c302f20db412b8259006a1a0c0188067079e0f5a033c0671691024601a8b67094238fc4308067079e2efc72f806c80cf01b40ff8b4a809700d438292070b2237ec377804b0f0a0d3c8f692b907e216bc30089a913f5012e8608bbd05324d1201bc00f0032019c0488035006e2e745ab83c900da47b45d580311b0611ec450843f105e2e4c61f8acf235100de007801900ce024401a8031006e2e645a7804187920f3c0524037806a028411b801f006201b402583c9079e029495c8585008202dc01b40a5a48a360a025c04b16a5028601a8b6700da4c540508237003e012e02584d70fde0b243dd83c906f502460338019001e00d43308091068e1d4c68e8285075a0f04513809723da4ae41f880a523c2080444f89771cd902961428661006a289c04b91cd2571025e3058173034e21fc04b8330812300d40078019262a003c00c8091014300d45df8b52812300d4007801916ce135c33891e905924fac2e183c909421fb45a540678032003c01a92e500ce0eb486080352172135c1644067806a330c1a3870507320dac68780af0fda064a00cc00f006a007c00c806700ee11740e883b721b9019e00f800f0032019c01a921b1bf6) (q (ReplayFast.packedGroup 6 0x1c1490385911bf601040e880a1040a018c6c380a48083003c10e8705240e1644099805101421fec1978041040a0be47ea811d00c5014638292070b2215846fd864f135e1bac6a88b6f138a2cd41038b6c800f28ec1b98b4c8003016c00780070002222c5f08211003a014405580ad0432080408c833f0e0a1bbc013847704060484903816d0ac2029a056c37317f102ae028800f0002016c003888b17c2084400e82190402046419f87050dde168c23b920704061584090816d011a029e1b98d8d07fe24ec617408d86e62ff45ff8bf70fe21bf46e985bf160501ae1e4838080a3003c000805b000e01ac5f08211043208044458119067e1c143778a7707fe15fc28a880b1072357c54c805108ee05b4090820280d7003c003800111162f84108801d0432080408c833f00b61c14377806b08ee481c2b08203024205b405380ab011a3634550408d8c0223ac20588330792459c1c08737011902ae6c68a60814f29ec53a8a7d0dfa19dc1ef406b97c20844445833f00a31c1401340478dfa19c40f588630d2a09142214007800e00dc382800100b6481c007804700a2017430080630ac20ffc1b9806b05462d1c055806d0e2e029c1a68b4d166208a41a38753100a0eb48b3873681570dcc2e584f91699029e38b834d169a25a44e040518e0a481c2b086ef001e290451b80ab146a0ffc0538050815745fc41493d4814f28dc0f48229123228ea028c6fd146628c41d780a6800f000402d8705006e481c2b0800f0642469c32790c90156001c20480ad00a22dc2056c409234e0eb419080ad00a30ffc0358f0d048a08fc00d86351ddd001e1df83bd064219945f886a1000e06740f7400797e21a8433f82d50566264426c87450506001c02883f8815b2dd437e86b90b7e2dba055ca3d234e0eb4903856114821bf4053cb190d71018e1b98b4880b70004007805b067e222c076802b067e1c143f6802680bb0dcc5a9405b800200dc02d800f00ba011c38292070ac21fb403180a586e62d2a031c6eb0dfe0dcc5a98b4d0c0210545f3856b102a0ce441f8365100d016e007805d008e1c1490385610fda00f40318447075a016a031c00f0fda1c1402e803d008e481c2b08a331472259c518405d8e0a481c2b0800f21921fb42eb91a7075a199402e806317322dfc490806b082a1dd479c81e11b2d018e3f691a7075a4c4435c86fd0dfe2e0a02ec03d147a016e58b86b8807b1bf437f8a868067082c475400d867e0034019835706be005e64b9247259e0dac0688146801b0cfc5f0888b024e048411e8c968003000401e800d00c6005c007805d06e61c149038595067e330419f87050dde2f844458b911446049c05e90e9047a07cc1b4836d0a96308438c871724721d0c39f875d0162188c02d40178e0a481c2b0800f002e2a5c30088eb106620ec411880d014a29dc1ff939b0a29029654b833f0e0a1fb45428701082a18a41138c97024a0d7c1ab40178e0a481c2b0800f002e029405386ef134e28641d2888b14d6287c51481191ae22872053d0ed1052179c8de83ff01b9029652a8a5f07fe029c4754063801a00f4000800f00ba018c052837315ba308c5fc937700d615fc1ff861b107620f43f58797087609342018623183d02961b980a5180216141ff861b014f20ec8fe888a814b161426b806b014a210c1ff835317f9029656c80cb07fe4f72031c05d007a0004007806314ee289452d857f0149018e03186eb0b0a029c516834114fe0e9426540a78b0a135c1ca84d71a2e287a052c3a51aa1018e52a8a6307fe39043f3882904250176000800d002f280c0ec400d807a0004382800f00ba481c2b0800d002e0dcc5a48b5307fe22444754017a60a005a006c6ef0fda018c00640a186e62aba031c00f008e0dcc5a58b530dfe046c07f8b47053a16cc16f400d801e4c140238705240e1584007800c802f1bac00b8a3680bb000401e805d06e6017400787fb008e087426b87fb065e01ac55782f9211a03cc76d405d801e011c9828585001e1fec02390ed19f9011e51e8373169d01061b989c0807b08045f08001001e2fec1b98705260a4dd49038561001b1bac140800d0fda28e2019c4d5004f009c6489281192d009e1b58369036a018a00bc3ff099500366a88a36800300747bf80370002003499f800f043a486c2b086ef219200cc3f68041008e1cf45cd834d007a005c07d83170021005e00783d500aa0ef49668017004e04d4054403d8ac2011c0e3800f043a151c2a5804b05ea1a7c35488af098e10fc036803d1c5620ec958880d105e0aa406f828c80970f541b08054808f081411d8abd00da2acc3048e3f1081010601987ed2436003c864933f043a15845aa80a10e7a0d342554033a4363dfc00790c9038e4cfc10e87050dde16542da803300821cf41a681e102f21a941c183d500aa0ef49668019002e48ac28d80c280834dd41028abd00da2ad437e867703d622743d040338b2a432410e86ef008e1cf40f081790d4a0f5411280270082487c0194041920a0104512404796aa158405040419bfa24141a68a211452046c50e402782aa052c75f40198e0a1bbc01392cd0d310006007800b0001004638286ef16ee0bf2005c7051ce6471c07d80f506d60cdc17e4005a11e092c7734001801a4cfc007821d24361bbc73990c9238e0a3c01b80110b2a) (ReplayFast.packedGroup 6 0x7c040862f006600e46c582fd075a0dcc8e68c30807308443308bf5043204940398d61056234dc351402f80c6014400d8007067e0004379800f003e2f8466082010b5a0b7c040802f006729940198aa4805f1bcc2d682df065e18bc026823d004b01646b0401b800e01745f082110432222c00d84770e0e080408c8051067e0004379800f003e0094101812102da00bc0368dd31066459c4128039278a14ec1b98c250af63632017ca65154a2aa4300867700d6102a012c00700ba2f8410882191116006c23b870704020004028833f0de6003c00f8a03024a18cc0b680730e221b942ff8025005e01b46e9883322ce209401cc373084d00be03d93c51551009603e840a8037001c02e8be104220864100888b02320094028833f0002003c00f80270da21b4c00d8597215a021c01c803d010600bc10b8041016602349e1871319ad01061508d1d02561a7c0cc87cc805f00bc29d837313061804618403d8de616dc0ea8899042d00e600f800f0002001c4458119010e42b42cb8be1067e08641008109007234741ce90531b5218cc0274039803e000403e80408037003c003805d17c20cfc445820100a2000400f8a03007a006c03d80390a12374c41d882f06e630940c38c1080f729941d389ac803700f4100807b153629944d68a89278a006c554403d80fa01ec01e408386e62fca03dc6eb00f5017e02f8a2e80bb00040038051067e003c00f80830e0e01745018be111162e4408c8127017a08f41b483ad0402022c02f802f0856178c58883a503e213e4585815f21f21692045ca65145e0e94044405d80a2020c02e8007067e003c66082010002007c1da8007067e4f1420585ff0c02375c38b8cf68113112c552402f88161afc300802e81070004003800f003e020c5018be1111608040268119043e0eec2158040810f2a6c54087f51511020e000800f003e1bac1da807b076a1bac54d811305022a2203dc373184a30442b7828080bf0dcc573403d9536299401e81131512259c528402580a2001c19f80010de6003c00f802500be280c5f0888b009a0204041807a810b16fc3ba4083867e1bcc445812117c20134383810b0a0605b41008a030c5e1a0c3b28e911a860f9c89c853321dd01ee100823d043e07cc383836d065e01fc03d4081986e0dcc555407b8e0e18bc71c8c21221e206c299814080bf00940008007001e007c02f8be10422222c02684770e0e0cfc379862f040604940b68073021e1c4464d4025800e0004007801f004a01440ec405b8d06016a038c047186101b61b98c3480c7222c003405f80ba0804028801f00020ed437587b508161d343008c3119c633e49608b2880bb2f84003405b8eca4442028c01d000d0106375840b111e1afc3008809191e158c287403781461cb2017c141055e323a012ca03215a165c3178216804319845fa401b8cc20a143a9818d075a228c67f4007801e000419e800702ce006c0108001001e0cf40e88001003e003c5238ac3040a087409988530c663f82010c001001e006c003833d004a074401040258b5a1bc42af836e8043000400f89d5003616b4561800f067a01dc5238007004201b462c86031d8220cc41e88250f5219140d9843f0112022c5b5866309c621bc4ac4021803616b437882df000d006e000800f067a001c0b38001003e2e7c007833d00362dec2bd8d5103ca48240af8b9509f20f7200dc01f0002003c5238ac3040a001c378801b0b6a15e40f282df0971006e000801f13aa44140078a47158608140744007803e00045d9800f000e291a008cdc900f60fdc21f915e800f011c5d640018002031c06280210e0a001c19f867b003a14746fd8147078a0daa003c001001e004c062802500421c14377805b000e37ec0a392070ac21644207890300220ffc00d8dd5070636e4028401b80e202ec009927d018e05a419a80a11bba006a008c00100b6001c38292070b22240c0088de500c500460038705240e00040e8805b0b22240c6fd8041005d001e00080bb018a07740008013000e016c0078071017649f406480c7010e009404280231efe193c20780371bca237496691c300aa1a9434f86a90cae025c0438013004a103c04084930955001e3f6800f0002017400380bb002649f406480c7018a021c01180830e0a1bbc72d85d910ba4b341c18011085e22f202ec05b001e000403880bb002649f406380c500461fb401b8de5259a09a407d805480b7000400788ba80a30dcc052806d00be2d1a000c7050002481c2c88dfb0dde003c01b800d00a2016c03180410ac20ffc2e5850d100a203c0538007014a2f9c02e40a78cca074486485f70e520b7c099874f0e5d018e6fd800f0e0a481c2c8800d0ac2010403183ff0a1a202c41c82e080c70ffc286880b100a20e44078e11157a2f9c55a405b801e1c140008dfb240e164401b800d00a21584377806316de193c02d8665064207440e581d3219217c42fb872911ca09c46b7885c80b72acc5b68b751b6e3f6c5f3400d867e0034445802704222f82028c0011bf6003c38280510222481c2b0805b000e29041ff850d100a28e44078be680b71c14903856103a20ffc114880b10723f4c52040518e0a481c2c8800f146d010627c84f716f900be0208705240e15846a8864f0e0a481c2b085cb005e45da020c705240e003c2c88dfb001a))) (q (ReplayFast.packedGroup 6 0x317400083b919dd004e00d87d71c5e004a00dc5ad0de2395432f8366802700043eb8a0d19622f641038ccc800b004c0028583000214b4441882f10b22e32002c005003300045d340158dfa1ae2009c001172d003e2f285a9258d001e00087d2800b000400280070fa5002e00a80290286141418788de800f000400280130d12001c00487c7105e2e945cb8955179d001e3f6870504fe00040028013174a0014009800f00022e5c005817b000d002e00080050d121c14377871700160fac21081b1068e32ea005c001172e175c56f80190016398a00cc4d70bd1004e000932b0fa5003e00281d880172e8420a8b80800f2d445d28ba1167a135c1d782c8800b0014003932b0439001e002821d0002193c66780051efe097490d856107aa0eb400380250e0a163413f822322ea0dc2003cf7f04ba0f541d6864f0002486c2b08007199e0092003cf7f04ba0f541de83bf238e193c6b2825b04a6486c8ee87050b1a09fc0ca84210446282400a804d028e428c297897d01d61c9c5134005802600043278ccf26562e5c00287052436158437790c9000e00242ca800f008a009c1a68409147e0154025835b0706150499c800a801f004c90d8005000e16547bf932b219200043278b97038e0f5418b86a9115e0064204801b147e003c17e854b005e0182007d21b1efe42cc966802b0692117c034800e80373dfc34f86a5062e4cac86486ef0e2e0b7c0bf805280333dfc34f8317039a4cac8648001069a17e4034877703f202141734007839a486c99590c90c9e1bbc2c685b505be006c1de8045004e0ae43778045004e1c142c68007070600642da800100de2fbc51f802100aa146c117401ba6560f5418b806480170124122824b1ca500160098001000a39740998b972656193c000800b2192006c4d58a4914f225a454540058002004c99580372436163400f83bf077a193c38286ef001643248e381db056600cc2a2842100720bec51f800700aa001464880910f0e327c05c403985be145c0488055147d00de995801f05e200ce00590c9004d00be11d82431ca5009e246873c804316d498b936906060652002c0050492091478b4013802601e200fc00b07a9004e90d80010c9e333c009858d004e0bd400f83ad001248748b380211a022e9200fcf7f04ae00ec494921b0b1a193c2b0800116124cec17e8aa70dba151c2a58009199e1bbc00f85f90b6e1ca45cb86830b6e223c40490870992131c24281a502324ba4080401f803e31f465e80cf10d9009e90d80130b1a00043278ccf0ac20f541d68025801248748b380210047421c26b8ba48043337c8f08cda803f486484385bf0761004e3278f7f0026095c3af806680270f541df83bd0e0a0f1c90d85610c9e168c00981cd01ae12742da827f046e1bbc00085d7003e1a0c00181e1000e19a404c892d234a098c1ad83eb0dca183c8f9878b080a48f490f8adf00ad007e2d18705078e486c2b0864f07aa0ef41df80130b6a073413f87c11efe1c5c50081b109d6048a009c27f0f8208dc00081db238e075c21191c105660364077826306c2004c6678adf119219bc0b086911c6a48645cb401b812602a2009c9051641003e38286ef18420daa004c6ed16e5001e0db81788003003c00480230002007c4cc800700262f8410f82010cf624cc46b80471342379469f894b0d6e0e7c03a93c51339002600d800700021bcc007801f001200740108a0317c2222c09382010232009c012863300821a1438880ef007d00963838007067e0004379800f003e1bac02f8039047a0da41d6802f00da009401987192472319c196848b24fa00da019c43905de13d42408082805f29945528aa9074a3662013c00700422f84100888b024e048400d85b1001e002400e8707067e0004379801f05be05b4040862f0a0611dc019810b03da0cbc96a8d608043003c0038009067e00841018cc08043008400780070036002400e8001003e009c13a8be104020102013c01b004200242ad858b0e3613f46ef800f000e0074383833f17c204e45c88131047a46d41b492d518ce24c4595402180121c1c00d8007067e003c0108cc10de6377c09284fd0e3605b2010c33f0cc2080c5f080e1008606fa004c01b0002001c379800f003e01440138a0317c2222c006820102321b4400480410d0a0bbc02f802100da020c0128aef175e1c4a012c373180500865328aa9150229cc1d28aee8013003c0038027140600343698be10402222c0938121003616c402880010de6007c16f80810c5e00cc01286610422008401782a1025611e4004402f8cc200bc5118d60805f34dc19940258b621bcc16f862f024e08f41978024804f014400d8063005e000400f800702320cfc379800f0dd600f45f082010422009c36880410cca0bbc96d8389009e01b40418dd3090220e404787b4809f01ec044404181021d94019806d10d601c201ec001003e001c19f86f3001e0ed401c8be1040201341af8b9125aa08f48748c970da20bbc044806d0c6635846858bbb08b6299a01cc62f00fe0cbc02d402f8e2e018c028801b000e0cfc00086f3001e007c017866117c2080410c8211004e1b4c5fa803905de4b6c6c58e85072e0bf41d68c67039e49f41e280d308b222343298d670cd600f43198d60807b0e045524039800e2f84108800f0cc22fd4100833f0002) (q (ReplayFast.packedGroup 5 0x9c42c480268007001c9958009000600043e8932b00024cd41068c890afe0b72004c007265600043e88009000a001c00091a7075a2e5c2c480110f61002600f8007800e00240e880031bf6004a004c003000e37ec00980090002001437b831907aa0edc8c48ca28013000c0038dfb0031001e0038001174a00045cb86f70b12135c38593db1105001e0038009001e004e00087d0801f000c0008ba5172e0fd43f68b730af62e8400780118b7e2e32004c00700021f4400280030fda00045cb8b730af6002473e91c100222e32004cb9716e615ec00491c90045001e0008007174e00140018001243611742b0858d077e102401081cd04e2004c5cb8ba516c600c40664013a43603f422781a1032e0b145258013042a00b40d383588043000490d858d08ba0eb42b0864f2312009200dc7070205001e000800500062e9c333831908ba006c04e800680370c6422e83bf243616347bf86670266075c04a80c103de430c04d4003803600048cd80050006008400d8001234e072c5c081d3075a0ef406b8571004f48d427092148043006c000919b0036000c99580050002469c37b83ad172e0dfc4ae8b808037007c00140078bf207ba001c0070002000c5d28b810fa21f5c5b98ba100361b145b1401b800e000400187d10e0a1c3c13f86ef000a16bc333824100361e1404e8d431a8210c412d80668037000c0008005000e1f4437785af04822b845c087d716e61c1490385610035000e00380050006117418c81d303a20084230841d00020edc1d6862d103e0d840a98857231215842cc83e3244218da001c001000a001c0108ba503a611741de81cb01ae09f433385af063218b400181c50556366c64d85c680070c642cc8bdb07c6123c341800280430744000845d076e46241d687d7243600242fb844f021a2e943a58db313e619c4675400780022e5c5c0856f00022e045cb85c3174a179c4139167270a2e82002c0070002466c003800503a2000456d8c6c80270d2c15e4007800a00040108013000e004c013800100522e9c002821d00021bbc3828f7f0c9e2aec015871f0cba1a940e881cb07aa05e486484af044a2412015c00503a200143eb80011cba04cc90d86ef219217dc95b40298026009c0008ba7000a074400287d70002397409986ef0cc616bc86492b6804f00043188f7f174d004e0008013004e2e9c0008009265600045d286890e962d440b78ba0804f000400287d7174d004e0008005002600866fd8ba68027004c00fd32b0031004e00280010026074456d4013800a004c0008b8116e607442b9801b9cba24e2009c00500021f5c03b8e2f19e61ed43a681d10026) (ReplayFast.packedGroup 4 0x30002001c002893e800f0dcc48780351189001600e8001121e000e003870700060cfc01a800100121c641aa8be1009a00140068dfb1c321fb40058ad3013e1c7c38b8da9248e369411e80691c4e31d2004c013000e1c1c001833f006a1bcc000800f023200740068dfb0fda481c96a84c127a2158400a801b06da0da40a28c210a9600443328b130406350c5f081a30336049c0d3801720a600649df84a309920dcc0048c1c80332a745458a6f26da2a5200bcb051afa0b0a008c0070e0e000c19f836d0a86006c01a86f300222e442b340158006001c0098001006a003c00e800d0fda36a400a86651626080c5f081a31b4a0b0a00ac003006a23fc0084013800a001c3838003006a000470c800c800f000c002800680232f84001400f9116000a003c0350002001c006c971153e0dcc6164007867e00d4382800d1116049400b8be0800b0074001c00f0006001400080071efe486c3778dfb0c622e0433285f70be2432439482791719003e00180010fa6000c0028001000e00045cb8f7f2436158431891a7075a2e342df8015174100262df920d1b9d001e5a08ba680070004003932b0012000c0e887d08007001c99580010fa2000c0038009000a469c0e581d3075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42654 : (runProg 6 (evenMask 217) (s42654,get4 s42654 0) p42654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42654 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7151,(R u1 Z6 1)⟩,⟨Z864,(R Z5036 u114 114),Z864,Z864⟩,⟨Z1729,Z5614,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6434,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,Z7496,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5155,Z1054,Z1054⟩,⟨Z1957,Z5771,Z1957,Z1957⟩,⟨Z2855,Z6690,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u26 26),Z7717,(R u1 Z398 1)⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z5898,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,(R (R Z4674 u114 114) u115 115),Z652,Z652⟩,⟨Z1450,(R (R Z5384 u26 26) u114 114),Z1450,Z1450⟩,⟨(R u12 Z2258 12),Z6118,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z6911,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7222,(R u65 Z28 65)⟩,⟨(R Z914 u114 114),Z5064,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5634,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2631,Z6492,Z2631,Z2631⟩⟩,⟨⟨Z295,Z3885,Z7567,Z295⟩,⟨Z1084,(R Z5183 u115 115),Z1084,Z1084⟩,⟨(R u7 Z1984 7),(R Z5796 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z6726,Z2914,Z2914⟩⟩,⟨⟨Z472,(R Z4307 u26 26),(R Z7785 u52 52),Z472⟩,⟨Z1223,(R Z5300 u114 114),Z1223,Z1223⟩,⟨Z2173,Z5978,Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z6850,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z693 80),Z4724,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u62 Z1509 62),(R (R (R Z5403 u26 26) u114 114) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,Z6166,Z2313,Z2313⟩,⟨Z3524,Z6966,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,Z7269,(R u65 Z63 65)⟩,⟨Z976,(R (R Z5083 u26 26) u115 115),Z976,Z976⟩,⟨Z1876,Z5715,Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6580,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4158 u109 109),Z7619,(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R Z5205 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5819 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6756,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4450 u115 115),Z7827,(R Z519 u27 27)⟩,⟨(R u121 Z1268 121),(R Z5336 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6016,Z2217,Z2217⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z748 71),(R Z4939 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1590 91),Z5517,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2405,Z6248,Z2405,Z2405⟩,⟨Z3589,(R Z7034 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,Z7314,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1015,Z5123,Z1015,Z1015⟩,⟨(R Z1923 u109 109),(R Z5745 u115 115),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 Z2807 126),Z6640,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4202,(R Z7665 u52 52),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5242 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R Z5841 u114 114),Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z602,Z4612,Z602,Z602⟩,⟨(R u91 Z1384 91),(R Z5366 u26 26),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩,⟨⟨Z811,Z4975,Z811,Z811⟩,⟨(R u1 Z1678 1),Z5581,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6370,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3645,(R Z7093 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7159,(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z5040,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5619 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z3873,Z7514,Z247⟩,⟨Z1067,Z5163,Z1067,Z1067⟩,⟨Z1962,(R Z5777 u114 114),Z1962,Z1962⟩,⟨(R Z2875 u127 127),Z6700,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4289 u26 26) u114 114),Z7724,(R u65 Z418 65)⟩,⟨Z1207,(R Z5280 u115 115),Z1207,Z1207⟩,⟨Z2145,Z5926,Z2145,Z2145⟩,⟨Z3071,(R Z6827 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4693 u115 115),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1464,(R Z5388 u26 26),Z1464,Z1464⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6126,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3491,Z6921,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7232,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R Z5068 u115 115),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u36 Z1822 36),(R Z5639 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2637 u52 52),Z6508,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4058 u26 26),Z7583,(R u7 Z302 7)⟩,⟨(R Z1098 u54 54),Z5188,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2923,Z6734,Z2923,Z2923⟩⟩,⟨⟨Z484,(R Z4398 u114 114),Z7800,Z484⟩,⟨Z1227,(R Z5305 u115 115),Z1227,Z1227⟩,⟨Z2183,Z5988,Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6858,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4914,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),(R (R Z5408 u26 26) u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6184,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z6987,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,Z7275,(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R Z5109 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨Z2755,(R Z6596 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z326 71),(R Z4171 u115 115),Z7624,(R u71 Z326 71)⟩,⟨Z1129,Z5225,Z1129,Z1129⟩,⟨Z2030,(R (R Z5824 u109 109) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z6760,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4462,(R Z7840 u52 52),(R u12 Z548 12)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5342 u26 26),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,(R Z6024 u52 52),Z2223,Z2223⟩,⟨Z3328,Z6875,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4944 u26 26) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u28 Z1607 28),(R Z5546 u115 115),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u63 Z2413 63),Z6268,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3608,Z7048,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3831,Z7364,(R u36 Z160 36)⟩,⟨(R Z1021 u92 92),Z5139,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,⟨(R Z2821 u114 114),Z6652,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4224 u109 109),Z7673,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z5850,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6804 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z620,(R (R Z4631 u109 109) u115 115),Z620,Z620⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5370 u26 26),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u12 Z2246 12),Z6080,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),Z4984,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z5599,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6384,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3656,Z7110,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z7168 u52 52),(R u65 Z19 65)⟩,⟨Z895,(R Z5048 u115 115),Z895,Z895⟩,⟨(R (R Z1764 u100 100) u114 114),Z5623,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2570,Z6468,Z2570,Z2570⟩⟩,⟨⟨Z270,Z3877,(R Z7520 u52 52),Z270⟩,⟨Z1074,(R Z5169 u109 109),Z1074,Z1074⟩,⟨Z1971,Z5783,Z1971,Z1971⟩,⟨Z2888,(R Z6712 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4295 u26 26) u115 115),(R Z7732 u52 52),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5286 u109 109) u114 114),Z1212,Z1212⟩,⟨Z2160,Z5956,Z2160,Z2160⟩,⟨(R (R Z3120 u92 92) u128 128),Z6833,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4699 u115 115),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1472 u61 61),(R (R Z5393 u26 26) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6144,Z2280,Z2280⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7244,(R u1 Z37 1)⟩,⟨(R u91 Z945 91),(R Z5074 u26 26),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u36 Z1829 36),(R Z5645 u115 115),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6518,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4103 u115 115),Z7605,(R u7 Z308 7)⟩,⟨Z1103,(R Z5197 u26 26),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5805 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u128 128),Z6742,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4408,Z7809,(R Z488 u76 76)⟩,⟨Z1231,(R Z5327 u26 26),Z1231,Z1231⟩,⟨Z2188,Z6000,Z2188,Z2188⟩,⟨(R u63 Z3231 63),Z6862,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z723 7),Z4923,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),(R Z5413 u26 26),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2390 126),Z6208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7016,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,Z7283,(R u65 Z71 65)⟩,⟨Z999,Z5113,Z999,Z999⟩,⟨Z1898,(R Z5730 u109 109),Z1898,Z1898⟩,⟨Z2764,Z6612,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z4176,Z7636,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5230 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2042 36),(R (R Z5829 u109 109) u115 115),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2954 121),Z6773,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4546,Z7847,(R u12 Z555 12)⟩,⟨Z1322,(R (R Z5346 u26 26) u114 114),Z1322,Z1322⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3341,(R Z6879 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z800 80),(R Z4948 u26 26),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5561 u109 109) u115 115),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2423,Z6280,Z2423,Z2423⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3837,Z7383,(R Z190 u100 100)⟩,⟨Z1038,Z5144,Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),Z5759,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2830 63),Z6664,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4244,Z7679,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5264,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),(R Z5858 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6811,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,(R Z4642 u109 109),Z628,Z628⟩,⟨(R u91 Z1393 91),(R Z5375 u26 26),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u36 Z2250 36),Z6092,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3433,Z6897,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),Z4989,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5605,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2487 80),Z6404,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3668,Z7122,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7209,(R u65 Z23 65)⟩,⟨Z907,Z5059,Z907,Z907⟩,⟨Z1802,(R Z5629 u109 109),Z1802,Z1802⟩,⟨(R Z2585 u54 54),Z6480,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z291,Z3881,Z7543,Z291⟩,⟨Z1078,Z5174,Z1078,Z1078⟩,⟨Z1975,(R (R Z5791 u109 109) u115 115),Z1975,Z1975⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6720,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4300 u26 26),Z7777,Z440⟩,⟨Z1219,(R Z5290 u109 109),Z1219,Z1219⟩,⟨Z2164,Z5964,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6837 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z683,(R Z4704 u115 115),Z683,Z683⟩,⟨(R Z1496 u94 94),(R (R Z5398 u26 26) u115 115),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6152,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3517,Z6951,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7265,(R u1 Z41 1)⟩,⟨Z971,(R Z5079 u26 26),Z971,Z971⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5711 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2719,(R Z6528 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R Z4126 u26 26),Z7612,(R u7 Z317 7)⟩,⟨Z1114,(R Z5201 u26 26),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),(R Z6746 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4434,(R Z7817 u52 52),(R Z492 u76 76)⟩,⟨Z1235,(R (R Z5332 u26 26) u109 109),Z1235,Z1235⟩,⟨Z2207,Z6008,Z2207,Z2207⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6866,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4933,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1581,Z5512,Z1581,Z1581⟩,⟨(R Z2396 u109 109),(R Z6226 u52 52),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3582,Z7023,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7287,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R Z5119 u109 109),Z1006,Z1006⟩,⟨(R Z1919 u109 109),(R Z5739 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2770,(R Z6624 u52 52),Z2770,Z2770⟩⟩,⟨⟨Z334,(R Z4190 u26 26),(R Z7658 u52 52),Z334⟩,⟨(R u7 Z1146 7),Z5237,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2049 36),(R Z5835 u109 109),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2958 121),Z6794,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4590 u109 109),(R Z7851 u52 52),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5350 u26 26),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨Z3378,(R Z6883 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4968,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5575 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u109 109),Z6352,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3619,Z7088,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,Z7387,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z5151 u114 114),Z1047,Z1047⟩,⟨Z1952,(R Z5765 u109 109),Z1952,Z1952⟩,⟨(R u63 Z2839 63),Z6680,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4264 u26 26),Z7706,(R u71 Z370 71)⟩,⟨Z1195,(R Z5271 u114 114),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z5866 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6816 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4655 u115 115),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5379 u26 26),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨Z3447,Z6903,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5610,Z1720,Z1720⟩,⟨(R u80 Z2495 80),Z6424,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3674,Z7146,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,Z7153,(R u1 Z10 1)⟩,⟨Z871,(R Z5037 u115 115),Z871,Z871⟩,⟨Z1732,Z5615,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6436,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R Z7499 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5157 u109 109),Z1056,Z1056⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R (R Z2872 u115 115) u127 127),Z6692,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4276 u26 26),Z7718,(R u1 Z404 1)⟩,⟨Z1204,(R Z5277 u109 109),Z1204,Z1204⟩,⟨(R u121 Z2123 121),Z5902,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z6823,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,(R (R Z4675 u114 114) u115 115),Z657,Z657⟩,⟨Z1453,(R (R Z5385 u26 26) u115 115),Z1453,Z1453⟩,⟨(R u36 Z2259 36),Z6120,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3458,Z6912,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,Z7224,(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R Z5065 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u115 115),Z5635,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2632,Z6500,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3886,Z7572,Z296⟩,⟨Z1087,(R Z5184 u115 115),Z1087,Z1087⟩,⟨(R u7 Z1986 7),(R Z5797 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2916,Z6727,Z2916,Z2916⟩⟩,⟨⟨Z473,(R Z4308 u26 26),(R Z7796 u52 52),Z473⟩,⟨Z1224,(R Z5301 u114 114),Z1224,Z1224⟩,⟨Z2175,Z5980,Z2175,Z2175⟩,⟨(R u126 Z3204 126),Z6851,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z696,Z4904,Z696,Z696⟩,⟨(R u62 Z1510 62),(R (R Z5404 u26 26) u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6168,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3527,Z6974,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R Z7270 u52 52),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),(R Z5084 u26 26),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1879,(R Z5719 u114 114),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6584,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4166 u114 114),Z7620,(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z5206 u26 26),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5820 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6757,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4451 u115 115),(R Z7828 u52 52),(R u91 Z535 91)⟩,⟨(R u121 Z1270 121),(R Z5337 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨Z3322,(R Z6872 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z749 71),(R Z4941 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1591 91),Z5519,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u63 Z2407 63),Z6252,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3591,Z7039,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,Z7326,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),Z5124,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6641,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4221 u109 109),Z7667,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5243,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,(R Z5845 u115 115),Z2070,Z2070⟩,⟨(R u121 Z2963 121),Z6801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z606,Z4614,Z606,Z606⟩,⟨(R u91 Z1385 91),(R (R Z5367 u26 26) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,Z6066,Z2243,Z2243⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6372,Z2454,Z2454⟩,⟨Z3649,Z7101,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7163,(R u1 Z16 1)⟩,⟨(R Z888 u26 26),(R (R Z5042 u114 114) u115 115),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1760 u100 100),(R Z5620 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z6452,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z267,Z3874,Z7516,Z267⟩,⟨Z1070,(R (R Z5166 u109 109) u114 114),Z1070,Z1070⟩,⟨Z1963,(R Z5779 u115 115),Z1963,Z1963⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6704 u52 52),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4290 u26 26) u114 114),Z7726,(R u65 Z421 65)⟩,⟨Z1208,Z5281,Z1208,Z1208⟩,⟨Z2151,Z5934,Z2151,Z2151⟩,⟨(R (R Z3092 u52 52) u64 64),Z6828,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4694 u115 115),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1469 u61 61),(R (R Z5390 u26 26) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2269,Z6128,Z2269,Z2269⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7233,(R u65 Z33 65)⟩,⟨Z940,Z5069,Z940,Z940⟩,⟨(R u36 Z1823 36),(R Z5640 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2710,Z6510,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z304 7),(R Z4060 u26 26),(R Z7586 u52 52),(R u7 Z304 7)⟩,⟨(R Z1100 u54 54),Z5190,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2925 u128 128),Z6737,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z485,(R Z4403 u115 115),(R Z7801 u52 52),Z485⟩,⟨Z1228,Z5307,Z1228,Z1228⟩,⟨Z2185,Z5994,Z2185,Z2185⟩,⟨(R u63 Z3228 63),Z6859,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1521 u26 26),(R (R Z5409 u26 26) u115 115),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2321 u61 61),Z6188,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,Z7003,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,Z7278,(R u65 Z68 65)⟩,⟨(R u28 Z987 28),(R Z5110 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1894,(R (R Z5726 u109 109) u114 114),Z1894,Z1894⟩,⟨Z2757,Z6600,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z4173,(R Z7625 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5226,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2031 36),(R (R Z5825 u109 109) u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2951 121),Z6761,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4464,Z7841,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5343 u26 26),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,Z6026,Z2224,Z2224⟩,⟨Z3331,(R Z6876 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z794 80),(R Z4945 u26 26),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1608,Z5549,Z1608,Z1608⟩,⟨(R u63 Z2415 63),Z6270,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3609,Z7049,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3832,Z7374,(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1022 u92 92),(R Z5140 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1937,(R Z5756 u115 115),Z1937,Z1937⟩,⟨Z2825,Z6656,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4235 u115 115),Z7674,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5259,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),(R (R Z5853 u114 114) u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6806,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,(R (R Z4632 u109 109) u115 115),Z621,Z621⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5371 u26 26),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u36 Z2247 36),Z6084,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z830 1),(R Z4985 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),(R Z5600 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6386,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3658,Z7112,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7182,(R u65 Z20 65)⟩,⟨Z901,Z5052,Z901,Z901⟩,⟨Z1765,(R Z5625 u109 109),Z1765,Z1765⟩,⟨(R (R Z2581 u52 52) u54 54),Z6470,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z287,Z3878,Z7533,Z287⟩,⟨Z1075,(R Z5170 u109 109),Z1075,Z1075⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6713,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4297 u26 26),Z7769,(R u65 Z428 65)⟩,⟨Z1213,(R (R Z5287 u109 109) u115 115),Z1213,Z1213⟩,⟨(R Z2161 u46 46),Z5958,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3121 u92 92),Z6834,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4700 u115 115),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1485,(R (R Z5394 u26 26) u109 109),Z1485,Z1485⟩,⟨(R Z2289 u100 100),Z6146,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3505,Z6927,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z7245,(R u1 Z38 1)⟩,⟨(R u91 Z948 91),(R Z5075 u26 26),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u36 Z1831 36),Z5647,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6520,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z311 7),Z4114,Z7606,(R u7 Z311 7)⟩,⟨Z1105,(R Z5198 u26 26),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5807 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u128 128),Z6743,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z489 u76 76),Z4416,(R Z7810 u52 52),(R Z489 u76 76)⟩,⟨Z1232,(R Z5329 u26 26),Z1232,Z1232⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6863,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4924,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1569 63),(R Z5415 u26 26),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),Z6212,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3551,Z7019,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z87,Z3818,Z7284,Z87⟩,⟨Z1000,Z5116,Z1000,Z1000⟩,⟨Z1900,(R Z5732 u114 114),Z1900,Z1900⟩,⟨Z2766,Z6616,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z331 71),Z4178,Z7637,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5231,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2043 36),(R (R Z5830 u109 109) u115 115),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2955 121),Z6775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4570 u115 115),(R Z7848 u52 52),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5347 u26 26) u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2233,Z6032,Z2233,Z2233⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z804 80),(R Z4949 u26 26),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1640 80),(R Z5562 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,⟨Z3614,Z7062,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3839,Z7384,(R (R Z191 u76 76) u100 100)⟩,⟨Z1041,Z5146,Z1041,Z1041⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5762 u109 109) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2833 63),(R Z6668 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4246,(R Z7687 u52 52),(R u71 Z367 71)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨(R Z2082 u100 100),(R Z5860 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6812,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,(R Z4644 u109 109),Z631,Z631⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5376 u26 26) u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z6094 u52 52),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2489 80),Z6408,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3670,(R Z7126 u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7215,(R u65 Z25 65)⟩,⟨Z911,Z5060,Z911,Z911⟩,⟨(R Z1813 u100 100),(R Z5630 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6484,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z292,Z3882,Z7552,Z292⟩,⟨Z1079,Z5176,Z1079,Z1079⟩,⟨Z1976,(R Z5792 u109 109),Z1976,Z1976⟩,⟨Z2905,Z6723,Z2905,Z2905⟩⟩,⟨⟨(R u12 Z444 12),(R Z4303 u26 26),Z7782,(R u12 Z444 12)⟩,⟨Z1220,(R Z5292 u114 114),Z1220,Z1220⟩,⟨Z2166,Z5966,Z2166,Z2166⟩,⟨(R u62 Z3190 62),Z6838,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z685,Z4714,Z685,Z685⟩,⟨(R Z1497 u94 94),(R Z5399 u26 26),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6154,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3519,Z6953,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z7266,(R u1 Z42 1)⟩,⟨(R u28 Z972 28),(R (R Z5080 u26 26) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5712 u115 115),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z4128 u26 26),Z7613,(R u71 Z318 71)⟩,⟨Z1115,(R (R Z5202 u26 26) u114 114),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z5814,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4438 u109 109),Z7822,Z493⟩,⟨(R u57 Z1253 57),(R Z5333 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z6010,Z2210,Z2210⟩,⟨Z3318,(R Z6867 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4934,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1582,(R Z5513 u109 109),Z1582,Z1582⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3583,Z7024,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R Z7288 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,Z5120,Z1008,Z1008⟩,⟨Z1920,(R Z5740 u114 114),Z1920,Z1920⟩,⟨Z2771,Z6628,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u26 26),Z7660,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5239 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R (R Z5838 u114 114) u115 115),Z2054,Z2054⟩,⟨(R u121 Z2959 121),Z6795,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4594,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u91 Z1378 91),(R Z5363 u26 26),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2238,Z6048,Z2238,Z2238⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z808 80),Z4969,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u1 Z1666 1),(R Z5577 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6356,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R Z7397 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5152 u115 115),Z1049,Z1049⟩,⟨Z1954,(R Z5766 u109 109),Z1954,Z1954⟩,⟨(R u63 Z2842 63),(R Z6682 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z387,(R Z4269 u26 26),Z7707,Z387⟩,⟨Z1197,(R Z5272 u115 115),Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z6817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4656 u115 115),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 (R (R Z1416 u26 26) u27 27) 28),(R Z5380 u26 26),(R u28 (R (R Z1416 u26 26) u27 27) 28),(R u28 (R (R Z1416 u26 26) u27 27) 28)⟩,⟨(R u12 Z2255 12),Z6104,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),(R Z5611 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u80 Z2498 80),Z6426,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3675,Z7147,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7155,(R u1 Z13 1)⟩,⟨Z877,Z5038,Z877,Z877⟩,⟨Z1743,(R Z5617 u109 109),Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z6440,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z7504,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z5158,Z1058,Z1058⟩,⟨Z1960,(R Z5775 u114 114),Z1960,Z1960⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z6694 u52 52),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4278 u26 26),Z7719,(R u1 Z405 1)⟩,⟨Z1205,Z5278,Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z5910,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6824,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z658,(R Z4686 u114 114),Z658,Z658⟩,⟨Z1455,(R Z5386 u26 26),Z1455,Z1455⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6122,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3488,Z6914,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7227,(R u65 Z30 65)⟩,⟨(R Z916 u114 114),Z5066,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1819 36),Z5636,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2634 u52 52),Z6502,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,(R Z3955 u115 115),(R Z7576 u52 52),Z297⟩,⟨Z1088,(R Z5185 u115 115),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2917,Z6728,Z2917,Z2917⟩⟩,⟨⟨Z476,Z4370,Z7798,Z476⟩,⟨Z1225,(R Z5303 u115 115),Z1225,Z1225⟩,⟨Z2177,Z5984,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z6856,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4905 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1515 62),(R (R Z5405 u26 26) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6172,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3528,Z6976,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,Z7273,(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R Z5085 u26 26),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,Z5721,Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6588,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u114 114),(R Z7621 u52 52),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5821 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6758,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u91 Z538 91),Z4454,Z7831,(R u91 Z538 91)⟩,⟨(R u121 Z1271 121),(R Z5338 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6020,Z2220,Z2220⟩,⟨Z3323,Z6873,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),(R Z4942 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),Z5538,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2409 63),Z6260,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3596,Z7046,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3829,Z7337,(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z1018 u92 92),Z5125,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6644,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4222 u109 109),Z7668,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5244,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5847,Z2071,Z2071⟩,⟨(R u121 Z2964 121),Z6802,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z609,Z4616,Z609,Z609⟩,⟨(R u91 Z1386 91),(R (R Z5368 u26 26) u115 115),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u36 Z2244 36),Z6068,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3390,Z6890,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),Z4981,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5584,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6376,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,(R Z7105 u52 52),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7164,(R u1 Z17 1)⟩,⟨Z891,(R Z5045 u114 114),Z891,Z891⟩,⟨(R (R Z1761 u100 100) u114 114),Z5621,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2551 121),Z6460,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z268,Z3875,Z7517,Z268⟩,⟨Z1072,(R (R Z5167 u109 109) u115 115),Z1072,Z1072⟩,⟨Z1966,(R Z5780 u115 115),Z1966,Z1966⟩,⟨(R (R Z2877 u115 115) u127 127),Z6708,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4291 u26 26) u114 114),Z7727,(R u65 Z422 65)⟩,⟨Z1209,Z5282,Z1209,Z1209⟩,⟨(R Z2157 u46 46),Z5942,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3105,Z6831,Z3105,Z3105⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4695 u115 115),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R Z1470 u61 61),(R (R (R Z5391 u26 26) u109 109) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z6134,Z2271,Z2271⟩,⟨Z3500,Z6924,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7234,(R u65 Z34 65)⟩,⟨(R Z942 u27 27),Z5070,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z1825 36),(R Z5641 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6512,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z305 7),Z4096,Z7587,(R u7 Z305 7)⟩,⟨(R Z1101 u54 54),(R Z5194 u26 26),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1995 7),(R Z5803 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2926 u128 128),Z6740,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z486,Z4405,(R Z7806 u52 52),Z486⟩,⟨Z1229,Z5308,Z1229,Z1229⟩,⟨Z2186,Z5996,Z2186,Z2186⟩,⟨(R u63 Z3229 63),Z6860,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4919,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5410 u26 26) u115 115),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6192,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7010,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,Z7279,(R u65 Z69 65)⟩,⟨(R Z993 u52 52),Z5111,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1895,(R Z5728 u109 109),Z1895,Z1895⟩,⟨Z2758,Z6604,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),Z4174,(R Z7628 u52 52),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5227 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2036 36),(R (R Z5826 u109 109) u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2952 121),(R Z6762 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4535 u115 115),Z7843,(R u12 Z550 12)⟩,⟨(R u121 Z1279 121),(R (R Z5344 u26 26) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6028,Z2225,Z2225⟩,⟨Z3335,Z6877,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4946 u26 26) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u28 Z1611 28),Z5557,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2417 63),Z6272,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3610,(R Z7051 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3833,Z7377,(R Z188 u76 76)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),Z5757,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,Z6660,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),(R Z4236 u115 115),Z7675,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),(R (R Z5854 u114 114) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6807,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z623,(R Z4633 u109 109),Z623,Z623⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5373 u26 26),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2248,Z6086,Z2248,Z2248⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4986 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5602 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2484 80),Z6392,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3663,(R Z7116 u52 52),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,Z7203,(R u65 Z21 65)⟩,⟨Z902,Z5054,Z902,Z902⟩,⟨(R u36 Z1773 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6472,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z289,Z3879,Z7539,Z289⟩,⟨Z1076,(R Z5172 u114 114),Z1076,Z1076⟩,⟨Z1973,Z5786,Z1973,Z1973⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6717,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4298 u26 26),Z7771,(R u65 Z430 65)⟩,⟨Z1215,(R Z5288 u109 109),Z1215,Z1215⟩,⟨(R Z2162 u46 46),Z5960,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6835,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4702 u115 115),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1487,(R (R Z5395 u26 26) u109 109),Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u100 100),Z6148,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3506,Z6929,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7247,(R u1 Z39 1)⟩,⟨(R Z966 u115 115),(R Z5077 u26 26),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1833 36),Z5648,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6521,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨(R u7 Z314 7),Z4121,Z7607,(R u7 Z314 7)⟩,⟨Z1108,(R Z5199 u26 26),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z5809 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),Z6744,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4426,Z7812,(R Z490 u76 76)⟩,⟨Z1233,(R Z5330 u26 26),Z1233,Z1233⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6864,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4931 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1574 u27 27),Z5510,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2393 126),Z6216,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3559,Z7021,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R Z7285 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z5117,Z1002,Z1002⟩,⟨Z1903,Z5736,Z1903,Z1903⟩,⟨Z2767,Z6620,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z332 71),Z4182,Z7639,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5233,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z5832 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6776,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4571 u115 115),(R Z7849 u52 52),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5348 u26 26),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2234,Z6036,Z2234,Z2234⟩,⟨Z3373,(R Z6881 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4950 u26 26),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5563 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2434,(R Z6288 u52 52),Z2434,Z2434⟩,⟨Z3615,Z7084,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3840,Z7385,(R (R Z192 u76 76) u100 100)⟩,⟨Z1044,(R Z5149 u109 109),Z1044,Z1044⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5763 u109 109) u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 Z2834 63),Z6672,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4260 u26 26),Z7699,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨Z2083,(R Z5863 u115 115),Z2083,Z2083⟩,⟨Z3018,Z6813,Z3018,Z3018⟩⟩,⟨⟨Z637,(R Z4650 u114 114),Z637,Z637⟩,⟨(R u28 Z1412 28),(R (R Z5377 u26 26) u115 115),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u12 Z2252 12),(R Z6096 u52 52),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3443,(R Z6899 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),Z5008,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5608,Z1706,Z1706⟩,⟨Z2491,Z6416,Z2491,Z2491⟩,⟨Z3671,Z7139,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7219,(R u65 Z26 65)⟩,⟨(R Z912 u114 114),Z5062,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5632 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2626,(R Z6488 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z293,Z3883,Z7558,Z293⟩,⟨Z1081,(R Z5179 u114 114),Z1081,Z1081⟩,⟨Z1977,(R Z5793 u109 109),Z1977,Z1977⟩,⟨Z2910,Z6724,Z2910,Z2910⟩⟩,⟨⟨(R u12 Z453 12),(R Z4304 u26 26),Z7783,(R u12 Z453 12)⟩,⟨Z1221,(R (R Z5298 u114 114) u115 115),Z1221,Z1221⟩,⟨Z2167,Z5968,Z2167,Z2167⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6848,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4716,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1498 u94 94),(R Z5400 u26 26),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6158,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3521,Z6963,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z7267,(R u1 Z43 1)⟩,⟨Z973,(R Z5081 u26 26),Z973,Z973⟩,⟨(R (R u36 Z1844 36) u52 52),Z5713,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2738,Z6572,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z4138,Z7614,(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5203 u26 26) u115 115),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5817 u109 109) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4446 u114 114),Z7823,(R u12 Z497 12)⟩,⟨(R (R Z1256 u26 26) u27 27),(R (R Z5334 u26 26) u114 114),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2212,Z6012,Z2212,Z2212⟩,⟨Z3319,Z6869,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1584 91),(R Z5515 u114 114),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3585,(R Z7029 u52 52),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z7290 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,(R Z5121 u114 114),Z1009,Z1009⟩,⟨(R Z1921 u109 109),(R Z5741 u114 114),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z2800 126),Z6632,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4192 u26 26),Z7661,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5240,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z5839 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2960 121),Z6798,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u12 Z568 12) u16 16),(R Z4603 u115 115),(R (R u12 Z568 12) u16 16),(R (R u12 Z568 12) u16 16)⟩,⟨(R u91 Z1379 91),(R Z5364 u26 26),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2239,Z6052,Z2239,Z2239⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4970,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5578 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6360,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3642,Z7090,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,Z7490,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5153,Z1051,Z1051⟩,⟨Z1955,(R Z5768 u114 114),Z1955,Z1955⟩,⟨Z2848,(R Z6684 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u26 26),Z7712,(R u1 Z392 1)⟩,⟨Z1198,Z5273,Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z5878,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6818,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z650 u109 109),Z4666,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1447,(R (R Z5382 u26 26) u109 109),Z1447,Z1447⟩,⟨(R u36 Z2256 36),Z6108,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3452,Z6906,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),(R Z5612 u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2501 u128 128),Z6428,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3677,Z7148,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7158,(R u1 Z14 1)⟩,⟨Z883,Z5039,Z883,Z883⟩,⟨Z1756,Z5618,Z1756,Z1756⟩,⟨(R u57 Z2516 57),(R Z6444 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5160 u115 115),Z1060,Z1060⟩,⟨Z1961,(R Z5776 u114 114),Z1961,Z1961⟩,⟨(R Z2874 u115 115),(R Z6696 u52 52),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u26 26),Z7720,(R u65 Z415 65)⟩,⟨Z1206,(R Z5279 u114 114),Z1206,Z1206⟩,⟨(R Z2131 u109 109),Z5918,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6825,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z660,(R Z4688 u114 114),Z660,Z660⟩,⟨Z1461,(R Z5387 u26 26),Z1461,Z1461⟩,⟨(R u12 Z2261 12),Z6124,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7230,(R u65 Z31 65)⟩,⟨Z917,(R Z5067 u114 114),Z917,Z917⟩,⟨(R u36 Z1820 36),(R (R Z5638 u114 114) u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2635 u52 52),Z6504,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z298,(R Z4057 u26 26),Z7582,Z298⟩,⟨Z1093,Z5187,Z1093,Z1093⟩,⟨(R u7 Z1990 7),Z5799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2920,Z6731,Z2920,Z2920⟩⟩,⟨⟨Z483,(R Z4392 u109 109),Z7799,Z483⟩,⟨Z1226,(R Z5304 u115 115),Z1226,Z1226⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6857,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4908,Z705,Z705⟩,⟨(R u62 Z1516 62),(R (R Z5406 u26 26) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6180,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3531,Z6986,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,Z7274,(R u65 Z66 65)⟩,⟨Z982,(R Z5086 u26 26),Z982,Z982⟩,⟨Z1888,Z5722,Z1888,Z1888⟩,⟨Z2746,Z6592,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u115 115),Z7623,(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5224,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6759,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4458,Z7834,(R Z541 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5341 u26 26),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2222,(R Z6022 u52 52),Z2222,Z2222⟩,⟨Z3326,Z6874,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z787 80),(R Z4943 u26 26),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1606,Z5540,Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z6264,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3603,Z7047,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3830,Z7347,(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1020 u92 92),Z5138,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1928,(R Z5753 u109 109),Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z6648 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4223 u109 109),Z7672,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z5848,Z2072,Z2072⟩,⟨Z2965,Z6803,Z2965,Z2965⟩⟩,⟨⟨Z615,(R (R Z4626 u109 109) u114 114),Z615,Z615⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5369 u26 26),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2245,Z6076,Z2245,Z2245⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z4982,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5598,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6380,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3653,Z7107,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7167,(R u1 Z18 1)⟩,⟨Z892,(R Z5047 u115 115),Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),Z5622,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6464,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z269,Z3876,Z7519,Z269⟩,⟨Z1073,(R Z5168 u109 109),Z1073,Z1073⟩,⟨Z1969,(R Z5781 u115 115),Z1969,Z1969⟩,⟨Z2878,(R Z6709 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4292 u26 26) u114 114),(R Z7728 u52 52),(R u65 Z424 65)⟩,⟨Z1210,Z5283,Z1210,Z1210⟩,⟨(R Z2159 u46 46),Z5950,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6832,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4696 u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1471 u61 61),(R (R (R Z5392 u26 26) u109 109) u115 115),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6136,Z2274,Z2274⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7242,(R u1 Z36 1)⟩,⟨(R Z943 u27 27),Z5071,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z1827 36),(R Z5643 u115 115),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6516,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4098 u114 114),Z7599,(R u7 Z306 7)⟩,⟨(R Z1102 u54 54),(R Z5195 u26 26),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1996 7),(R Z5804 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2928 u128 128),Z6741,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4407,Z7808,(R Z487 u76 76)⟩,⟨Z1230,Z5310,Z1230,Z1230⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨(R u63 Z3230 63),(R Z6861 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4921 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),(R Z5412 u26 26),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2388 126),Z6200,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7015,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,Z7280,(R u65 Z70 65)⟩,⟨Z997,Z5112,Z997,Z997⟩,⟨Z1897,(R Z5729 u109 109),Z1897,Z1897⟩,⟨Z2761,Z6608,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z4175,(R Z7632 u52 52),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5229 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2041 36),(R (R Z5828 u109 109) u115 115),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2953 121),Z6772,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4536 u115 115),(R Z7844 u52 52),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1280 121),(R Z5345 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6029,Z2226,Z2226⟩,⟨Z3337,Z6878,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4947 u26 26) u115 115),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u28 Z1617 28),(R (R Z5560 u109 109) u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u63 Z2420 63),Z6276,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3611,Z7052,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3835,Z7380,(R (R Z189 u76 76) u100 100)⟩,⟨Z1032,(R Z5142 u114 114),Z1032,Z1032⟩,⟨(R Z1946 u46 46),Z5758,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 Z2827 63),Z6661,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4240,(R Z7676 u52 52),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5262 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),(R (R Z5855 u114 114) u115 115),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,(R Z4636 u109 109),Z625,Z625⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5374 u26 26) u109 109),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u12 Z2249 12),Z6090,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4988,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5604,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6400,Z2485,Z2485⟩,⟨Z3665,Z7120,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7204,(R u65 Z22 65)⟩,⟨Z904,(R Z5057 u26 26),Z904,Z904⟩,⟨Z1791,(R Z5628 u109 109),Z1791,Z1791⟩,⟨(R (R Z2583 u52 52) u54 54),Z6476,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩⟩,⟨⟨Z290,Z3880,Z7541,Z290⟩,⟨Z1077,(R Z5173 u115 115),Z1077,Z1077⟩,⟨Z1974,(R (R Z5790 u109 109) u114 114),Z1974,Z1974⟩,⟨(R (R Z2902 u54 54) u64 64),Z6719,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4299 u26 26),Z7776,Z436⟩,⟨Z1217,(R Z5289 u109 109),Z1217,Z1217⟩,⟨Z2163,Z5962,Z2163,Z2163⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6836,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4703 u115 115),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1495 u94 94),(R (R Z5397 u26 26) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2291 u76 76),Z6150,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3515,Z6931,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7259,(R u1 Z40 1)⟩,⟨Z970,(R Z5078 u26 26),Z970,Z970⟩,⟨(R u36 Z1836 36),Z5650,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6524,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z315 7),Z4124,Z7608,(R u7 Z315 7)⟩,⟨Z1109,(R (R Z5200 u26 26) u109 109),Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z5811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z6745,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z491,Z4430,(R Z7813 u52 52),Z491⟩,⟨Z1234,(R Z5331 u26 26),Z1234,Z1234⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6865,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4932 u115 115),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u91 Z1580 91),Z5511,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2394 126),Z6224,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z7022,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,Z7286,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z5118,Z1003,Z1003⟩,⟨Z1909,(R (R Z5738 u114 114) u115 115),Z1909,Z1909⟩,⟨Z2769,(R Z6622 u52 52),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z333 71),Z4184,Z7654,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5236,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),(R Z5833 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4582,Z7850,(R u12 Z561 12)⟩,⟨(R Z1339 u94 94),(R Z5349 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨Z3375,Z6882,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4966,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R (R Z2448 u109 109) u127 127),Z6292,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3617,Z7087,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7386 u52 52),Z194⟩,⟨Z1046,Z5150,Z1046,Z1046⟩,⟨Z1951,(R Z5764 u109 109),Z1951,Z1951⟩,⟨(R u63 Z2836 63),Z6676,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4262 u26 26),Z7705,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1193,(R Z5269 u109 109),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R Z5864 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6814,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z646,(R Z4654 u115 115),Z646,Z646⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5378 u26 26),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u36 Z2253 36),Z6098,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3446,Z6900,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z5017,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5609 u109 109),Z1712,Z1712⟩,⟨(R u80 Z2493 80),Z6420,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3672,Z7145,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7221,(R u65 Z27 65)⟩,⟨(R Z913 u114 114),Z5063,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5633 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2630,Z6489,Z2630,Z2630⟩⟩,⟨⟨Z294,Z3884,(R Z7564 u52 52),Z294⟩,⟨Z1082,(R Z5181 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5794 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z6725,Z2911,Z2911⟩⟩,⟨⟨(R Z465 u26 26),(R Z4306 u26 26),Z7784,(R Z465 u26 26)⟩,⟨Z1222,(R Z5299 u114 114),Z1222,Z1222⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6849,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z691 80),Z4722,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u62 Z1504 62),(R Z5401 u26 26),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,(R Z6162 u52 52),Z2310,Z2310⟩,⟨Z3522,Z6965,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7268,(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R (R Z5082 u26 26) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6576,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4150,Z7618,(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5204 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5818 u109 109) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4448 u114 114),(R Z7825 u52 52),(R u12 Z500 12)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5335 u26 26) u115 115),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2216,Z6014,Z2216,Z2216⟩,⟨Z3320,Z6870,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),(R Z4938 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 Z1585 91),(R Z5516 u115 115),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u63 Z2404 63),Z6244,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3587,Z7031,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,Z7291,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,(R Z5122 u115 115),Z1012,Z1012⟩,⟨(R Z1922 u109 109),(R Z5743 u115 115),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z2806 126),Z6636,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4201,Z7662,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5241 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,(R Z5840 u114 114),Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,Z4608,Z599,Z599⟩,⟨(R u91 Z1381 91),(R (R Z5365 u26 26) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2241,Z6056,Z2241,Z2241⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4973 u114 114),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u1 Z1677 1),(R Z5579 u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2452 u127 127),Z6368,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3644,Z7092,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7495,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5154,Z1053,Z1053⟩,⟨Z1956,(R Z5769 u115 115),Z1956,Z1956⟩,⟨Z2854,Z6688,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z395 1),(R Z4273 u26 26),Z7713,(R u1 Z395 1)⟩,⟨Z1200,Z5274,Z1200,Z1200⟩,⟨(R u121 Z2117 121),Z5890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6821,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z651 u109 109),Z4668,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1449,(R Z5383 u26 26),Z1449,Z1449⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6116,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3454,Z6909,Z3454,Z3454⟩⟩,⟨⟨Z859,(R (R Z5030 u109 109) u114 114),Z859,Z859⟩,⟨(R u36 Z1726 36),Z5613,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2507,Z6432,Z2507,Z2507⟩,⟨Z3679,Z7149,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42654 ok42654)
