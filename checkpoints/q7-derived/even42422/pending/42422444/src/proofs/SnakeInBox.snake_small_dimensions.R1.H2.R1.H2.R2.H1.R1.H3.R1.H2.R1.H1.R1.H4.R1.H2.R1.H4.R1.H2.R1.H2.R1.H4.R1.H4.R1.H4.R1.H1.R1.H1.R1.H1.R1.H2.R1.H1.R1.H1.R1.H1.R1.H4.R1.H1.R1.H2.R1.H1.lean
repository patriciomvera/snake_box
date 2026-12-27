import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 855785094336987158) (lf 90117)) (node (lf 15100780689) (lf 112160387203096) (lf 15100780689) (lf 15100780689)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1103478676869480486) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 702645113813434392) (lf 101166210400294) (lf 684626317392527492)) (node (lf 129205167022243) (lf 918820091930968092) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697860) (lf 13422510152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 442375) (lf 1044942872669519940) (lf 11879456905)) (node (lf 105564995961004) (lf 128649974726696) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 9150639026026098540640) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393365) (lf 15033491552) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672799) (lf 11543756844) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321425) (lf 134701181468692) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 7674755338759085572108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3457381) (lf 792718202718519322) (lf 1597573)) (node (lf 10699552943005631823907) (lf 136349643374616) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 57730333810761) (lf 1035930175722438714) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207851638955) (lf 1130525563401519142) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 85771235541020) (lf 936849889374634032) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1008892086894460956) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 954875279644983372) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 138004682096710) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 102263910252602) (lf 12013723795) (lf 12013723795)) (node (lf 2523156) (lf 954857684640120876) (lf 2523156) (lf 2523156)) (node (lf 66526426865737) (lf 1103464381204840456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 909801897425715208) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 1032199) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 1035933474257109046) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726435) (lf 1130494776001740822) (lf 7315726435) (lf 7315726435)) (node (lf 3473717) (lf 6125012668180596998164) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1044926384021766182) (lf 1409392645)) (node (lf 11544076420) (lf 7822194192156302082076) (lf 11544076420) (lf 11544076420)) (node (lf 58829979639883) (lf 900825487046672448) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307833036972) (lf 138001058758704) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 253963) (lf 126450682626059) (lf 936856486981271620) (lf 253963)) (node (lf 3288719403) (lf 102258474139688) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 1117004866230616140) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812360888) (lf 6124985639985762959368) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108257235077) (lf 954873077803057163) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 7822320301741961707564) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 134699301781512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 666609716570521612) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 774702704831594520) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 116554273030198) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 138001058578458) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440961) (lf 7231871355800711905300) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3375485) (lf 122058140057694) (lf 319495)) (node (lf 57727112241161) (lf 7527109337371195686940) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140427) (lf 126456722931776) (lf 51132727140427) (lf 51132727140427)) (node (lf 1076488969238724782) (lf 134703329247300) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 102263909990454) (lf 127555697705048) (lf 1433759)) (node (lf 16040452267) (lf 1035933474257109032) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1117009264277127252) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 693629115311538184) (lf 2056381) (lf 2056381))) (node (node (lf 711652314142883974) (lf 14227767303) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559227) (lf 954857687458938924) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 137999716286476) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 101166076755980) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 8486340027006813945880) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 15435874358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846502) (lf 12349374587) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 7674728321559367811092) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 855766398478565398) (lf 155655)) (node (lf 15101075609) (lf 116558433779736) (lf 15101075609) (lf 15101075609)) (node (lf 48933703852103) (lf 109963645616186) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 138001058676774) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 900803498022609030) (lf 918817895927611416) (lf 999900283486847014) (lf 900803498022609030)) (node (lf 8633913990596238000266) (lf 918820094346887196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027648652) (lf 126457259802696) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 1130517868833275972) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 136348502523958) (lf 122052099637318) (lf 14027202705)) (node (lf 1466419) (lf 1035951066443415592) (lf 1466419) (lf 1466419)) (node (lf 134154714382484) (lf 1117015861346893920) (lf 134154714382484) (lf 134154714382484)) (node (lf 3187075) (lf 101164197281800) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 918836583665713206) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 8781587004781436207116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3408231) (lf 101165405241370) (lf 1597575)) (node (lf 15235063971) (lf 85765531172892) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 102263037837370) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224435015574619766954) (lf 134702523826218) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 8560145030894435418160) (lf 95118293082253)) (node (lf 97318390243469) (lf 1053928083168247836) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1117004865827717196) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1130534361910591562) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 12483387450) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1053936877918666796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 134701181370376) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 136348502573176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248559295) (lf 105561572507702) (lf 17248559295) (lf 17248559295)) (node (lf 195720318353506) (lf 1130507970141470742) (lf 195720318353506) (lf 195720318353506)) (node (lf 3408183) (lf 693635712381304852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 909820594223661098) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 864776894657511452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 112163071557696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 138000521019440) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 837764092583575563) (lf 12348751942) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 116553870131240) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1117009263874228308) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 7231790284410349322248) (lf 2056315) (lf 2056315))) (node (node (lf 954848893111279762) (lf 109960223506504) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11585104749883086422042) (lf 7822338316140471222316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1103496267042521096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 675616914617319436) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 9150359763266782461976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1117009263874179126) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 1130514567479771162) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178821) (lf 8560036929110215540756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3473789) (lf 11006574662) (lf 1368199)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 134704134553680) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 112159246352438) (lf 104459510792254) (lf 1187857)) (node (lf 8781505959783715651750) (lf 13422362664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 1053968763756265562) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 90169081004040) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346057) (lf 116557561708628) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559197) (lf 94566456442924) (lf 12953559197) (lf 12953559197)) (node (lf 12913288357932669026334) (lf 1103478675124649996) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3490077) (lf 828755799320117260) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 8486367048604578218008) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 1117021358502264886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274537) (lf 16443015238) (lf 7047274537) (lf 7047274537)) (node (lf 3293521) (lf 999880487445512212) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 999881586957287446) (lf 286739)) (node (lf 1008911880251736216) (lf 83571340165144) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 48933166964745) (lf 8633995063081749282874) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 134701315047462) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 1035911486239457304) (lf 936839987327451174) (lf 352267)) (node (lf 59926672416811) (lf 116558702215196) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 136352864600136) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1103509465208782916) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 864793392096739386) (lf 1071967769371279434) (lf 1812127763)) (node (lf 417811) (lf 126452293746728) (lf 417811) (lf 417811)) (node (lf 14899888278) (lf 136355146301546) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 8781505937789120135176) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 15704342539) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1053944574500094006) (lf 105565935485086) (lf 105565935485086)) (node (lf 811043) (lf 138001058529300) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3391851) (lf 84668301492250) (lf 1335443)) (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 127557309112516) (lf 1035930177333149754) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742797) (lf 138000118366250) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 10470088732) (lf 1044931877553242160) (lf 112711552835717)) (node (lf 130303739076749) (lf 94561624227880) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 138004682096728) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 105559156588555) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184537) (lf 837764094731173932) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691792317210304249880) (lf 1130496974085505032) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069837) (lf 85772107743256) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 109959619084342) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 137998776336406) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 101166076821524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 936845490522816560) (lf 11074117765)) (node (lf 127005338427555) (lf 1008892084880850972) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053955576194228418) (lf 116561118134336) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13503584176538181550126) (lf 1130517867491098672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 936859785516154954) (lf 1433745)) (node (lf 7449468967) (lf 442408) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 9150593983432754987092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 8191020976244990836744) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1053954472319729740) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 112161729380396) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 1130525561388253192) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1053925882802389016) (lf 6375596059) (lf 6375596059)) (node (lf 5704851525) (lf 128649974726710) (lf 5704851525) (lf 5704851525)) (node (lf 135805324288167) (lf 1130534358689366042) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 882806691967041556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 122056797306968) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 864776896402423836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 8265060189303468556360) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 138003608961118) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 116557561364534) (lf 1044939574134636606) (lf 3288473609)) (node (lf 35737416605713) (lf 1117004865827602472) (lf 35737416605713) (lf 35737416605713)) (node (lf 51133264076821) (lf 1117021358502264922) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826975227967) (lf 747672309632122888) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1261056275853246472) (lf 128652189450330) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356244535) (lf 1008900882987483180) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 137998105100300) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 936849886958714892) (lf 3211559) (lf 3211559))) (node (node (lf 15100797085) (lf 7822320290746845429784) (lf 15100797085) (lf 15100797085)) (node (lf 954875284611965060) (lf 136347898544182) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121032745) (lf 134704134389840) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 999880487445659668) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 828753601236353050) (lf 1106053)) (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 954865381624414266) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900137643) (lf 1103496269055787046) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1400971) (lf 10200743947) (lf 855785095679164458) (lf 1400971)) (node (lf 1351139264859291660) (lf 10469720092) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7449731147) (lf 8486457149184428113996) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 16845045830) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 918836587893719098) (lf 1071984262045827160) (lf 10403094675)) (node (lf 102266595197074) (lf 16643981352) (lf 102266595197074) (lf 102266595197074)) (node (lf 135254830104726) (lf 1103458883646619656) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 128651921178730) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 900825483422728246) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 1130517865612050452) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 6493929535256949604372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3539307) (lf 792724804888559654) (lf 1089541)) (node (lf 11544076450) (lf 774704901438930972) (lf 11544076450) (lf 11544076450)) (node (lf 127557309112456) (lf 136351925076026) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315497005) (lf 1130525563669954602) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 85770362912779) (lf 104465953390654) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1053936877918584872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 128656551526476) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307046488) (lf 630578720528236552) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83418980732527781374738436) (lf 12885426187) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513944) (lf 7527136367765052981292) (lf 16644513944) (lf 16644513944)) (node (lf 103972048137830297449857048) (lf 138001058430984) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654419468) (lf 10200875032) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4765294659) (lf 1035940071326974006) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 1130494776270176282) (lf 65427989127239) (lf 65427989127239)) (node (lf 3162431) (lf 90169886310420) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 107764488896580) (lf 13221798021)) (node (lf 126455515504774) (lf 1116978477548355612) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053954476615417994) (lf 12885639232) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 1103509463866605616) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695883) (lf 11543863340) (lf 999913478834339920) (lf 1695883)) (node (lf 12819243183) (lf 1035930175722176552) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 128657088397396) (lf 5704933443) (lf 5704933443)) (node (lf 893021) (lf 675614715594063880) (lf 893021) (lf 893021))) (node (node (lf 10256632915856673923078) (lf 1008922874092453972) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9224227824150620029082) (lf 8486457131592242069548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1103463281961631756) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 7453178237092054122508) (lf 3522841) (lf 3522841))) (node (node (lf 1302683) (lf 7084387477402337886232) (lf 1302683) (lf 1302683)) (node (lf 112713432342723) (lf 1053965465221333046) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 134701986906160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7453340371076686266388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 7010555472807673069606) (lf 79791760605869319544422404)) (node (lf 102815948431523) (lf 9150449837458353291292) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 116561655005256) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 138004682702958) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 128649974431751) (lf 1044942872669372484) (lf 1187981)) (node (lf 11215908654132681310224) (lf 14227767336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 136347898544218) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902529086) (lf 7674638242969750470664) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893321) (lf 8456454151) (lf 10268893321) (lf 10268893321)) (node (lf 69823350956063) (lf 128654404042796) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1130525561656688652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 909804095509413900) (lf 3326247) (lf 3326247))) (node (node (lf 10537345169) (lf 9150485864056349065240) (lf 10537345169) (lf 10537345169)) (node (lf 12027736542807803314182) (lf 864793389076840506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 134705745002600) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178841) (lf 90170020380694) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 936849887629803542) (lf 155653)) (node (lf 15101075613) (lf 918817895323631640) (lf 15101075613) (lf 15101075613)) (node (lf 48933166964805) (lf 864793391492759610) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084363) (lf 1130500274633703462) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7379382255801213173892) (lf 702645114081869848) (lf 909828290939273254) (lf 7379382255801213173892)) (node (lf 6862972516324592599178) (lf 8265060165114212745244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 8634085142770878251080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056439) (lf 1130531062570352702) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 1105974) (lf 114355115524166) (lf 14026940553)) (node (lf 97318457409680) (lf 737320) (lf 97318457409680) (lf 97318457409680)) (node (lf 134154714497220) (lf 1053965466563592288) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248821441) (lf 882806691161735176) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094446217) (lf 15033171979) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251527134608856825886) (lf 1116987274044571692) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17248821471) (lf 137999716352020) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 909804096448970764) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3506533) (lf 855785094605422618) (lf 1138823)) (node (lf 11208532131) (lf 10201579544) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1053944574500356154) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498250) (lf 1103509463195516966) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81000833945388945089052676) (lf 837755301926486044) (lf 101166881636400) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 126454307012636) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 1035940071327088716) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 1130517869235929162) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1008908580441292858) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 94564040228908) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972287513) (lf 1130485978969063432) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 936823495189987336) (lf 3211529) (lf 3211529))) (node (node (lf 711654513434574986) (lf 1106046) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 1053947873035026486) (lf 12953575609) (lf 12953575609)) (node (lf 7315677253) (lf 1130496975025029142) (lf 7315677253) (lf 7315677253)) (node (lf 3506485) (lf 6493947549655459119124) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 101166479605802) (lf 4630618117)) (node (lf 1368103) (lf 774704903854850076) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 7822338327135587500096) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 1105960) (lf 107764488273988) (lf 385055)) (node (lf 3288719399) (lf 105557411676200) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 1008922871206723668) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284664) (lf 6493920521460625080328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670533) (lf 1053952273296474184) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 900814489514475564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 137997836664840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 8264916047727113371672) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 1008922871206674486) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1130507970409906202) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 747678906701889556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3391869) (lf 127555698196584) (lf 581639)) (node (lf 57727649128457) (lf 7822257242551085383708) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 1035933475868033088) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 16443179078) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 105562444922934) (lf 130854232637528) (lf 1695903)) (node (lf 12819226791) (lf 12885426216) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1053965465221333082) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 747687707224096776) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 1008900880974168108) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 1103473177566429196) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 855774098549620748) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 1117019159478976566) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 16845832356) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 882786896731209748) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 936831191234428950) (lf 155659)) (node (lf 15101075601) (lf 9150539907251877609496) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874311) (lf 900822188511789114) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801099) (lf 1130507971215212582) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 954846692946640920) (lf 1044936279760633894) (lf 1138699)) (node (lf 8633913991695749628042) (lf 954848888949997596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 128656283091016) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 134703328460868) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 136348770959414) (lf 127550328864838) (lf 1204243)) (node (lf 450611) (lf 1053965465221333032) (lf 450611) (lf 450611)) (node (lf 14967005335) (lf 128658296356966) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 15435874315) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935583406) (lf 954865381221548086) (lf 105565935583406) (lf 105565935583406)) (node (lf 843875) (lf 1103478675661520916) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 999876089399148556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7453340374375221149722) (lf 1204363)) (node (lf 11476983971) (lf 864776894657396764) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 123157785346106) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444022773874507946) (lf 138001058709546) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112711552868493) (lf 85771235835932) (lf 909823887658270768) (lf 112711552868493)) (node (lf 130304007577765) (lf 136349911810076) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 112158642487372) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 102263037575175) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 11543167020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 137999716253704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 136348771008632) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 109957203165238) (lf 12953559225) (lf 12953559225)) (node (lf 195720049868868) (lf 137998776188950) (lf 195720049868868) (lf 195720049868868)) (node (lf 3424567) (lf 747687708029403156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 101166882258992) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 900805692213346332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 918839885556187200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 1103492971191943216) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 837764098019508268) (lf 122058139484230) (lf 1187979)) (node (lf 4228243499) (lf 6040240168) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 116556688998484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040507) (lf 666607516339306504) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 954875276826345483) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 918828888023990316) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321755) (lf 1130517864806744072) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 675616915825278988) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 837753097467379736) (lf 1302559) (lf 1302559)) (node (lf 5704818755) (lf 116556688949302) (lf 5704818755) (lf 5704818755)) (node (lf 128108608643239) (lf 1130517866014703642) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 792714904183635988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3506557) (lf 111061680980042) (lf 1122313)) (node (lf 58827831877675) (lf 837755301054070812) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140365) (lf 12885934144) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007715) (lf 138002669437008) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 112155286749195) (lf 909831584239665214) (lf 1140957193)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 15435874394) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007229) (lf 1044925282631090184) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 123154631229530) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 8634085127377715462188) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357932668928030) (lf 1130500272888872972) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 7453250294686092181516) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 105563317338136) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 128651317035062) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500754985) (lf 16845668422) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 7674755343157132083220) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 765702106941571098) (lf 548883)) (node (lf 1008911880251736208) (lf 8634085116382599184408) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259986953) (lf 112162668904506) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 137999849930790) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 1053925884748972056) (lf 91265371258918) (lf 614411)) (node (lf 59926403964941) (lf 9150539909450900865052) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747535) (lf 13422805064) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 864793392365174842) (lf 999913472794493008) (lf 3422773267)) (node (lf 3959873587) (lf 15704342568) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 15704506474) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 882780298453483528) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 15704612970) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 12482723894) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181492323) (lf 1130507970007253012) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 738672812193136660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3441003) (lf 909811793030365210) (lf 1597587)) (node (lf 15235113123) (lf 10469310492) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 128655343566906) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 10469212171) (lf 104465953243198) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 918828887084204072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1008918475173527628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264484952) (lf 1130534363252768862) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704458261) (lf 105562445135936) (lf 5704458261) (lf 5704458261)) (node (lf 12886417560) (lf 8633913990591875072044) (lf 12886417560) (lf 12886417560)) (node (lf 12691900407449987481624) (lf 1103478674856214536) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873654468628) (lf 9150287705672744402968) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17248559281) (lf 954875276826345526) (lf 17248559281) (lf 17248559281)) (node (lf 57731273482311) (lf 1130525562327777302) (lf 57731273482311) (lf 57731273482311)) (node (lf 3440955) (lf 882795696850763796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 96768029818928) (lf 13221601413)) (node (lf 95668720124038) (lf 1035913683047727132) (lf 95668720124038) (lf 95668720124038)) (node (lf 927853687049044106) (lf 9150539929242110165056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407411994831) (lf 134701986283568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 1053936877918584839) (lf 111063023157322) (lf 1695889)) (node (lf 7449600047) (lf 8456159272) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 1008922873220038740) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056427) (lf 8559955857719852957704) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 13690830859) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 918828890439909420) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1103509461182251016) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 10200989720) (lf 4228112407) (lf 4228112407)) (node (lf 5704884293) (lf 737334) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526567) (lf 134701315817510) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 101165002440724) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 127554355527768) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 112163608428616) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 134705745166440) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 9328869430) (lf 936856480001867844) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 112158642372648) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 128651317035098) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975096895) (lf 747672310840082440) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268893333) (lf 737291) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956091) (lf 8634112148975479734316) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269275294) (lf 1130514566540247052) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 101164465717260) (lf 3227943) (lf 3227943))) (node (node (lf 12953313433) (lf 8265042148516679974936) (lf 12953313433) (lf 12953313433)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047028777) (lf 138002669273168) (lf 7047028777) (lf 7047028777)) (node (lf 3473749) (lf 828747003898052630) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 828755800259641370) (lf 1138821)) (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 116560715481146) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962059) (lf 1130517866820010022) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 10201686040) (lf 936849888971980842) (lf 1663115)) (node (lf 1351139265060642828) (lf 1116978477548650524) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 6375989319) (lf 8634031101774372962380) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 134705073340486) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 12013707411) (lf 12013707411)) (node (lf 2523186) (lf 1032232) (lf 2523186) (lf 2523186)) (node (lf 53332287332425) (lf 1130480481410842632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 936823494653034504) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 16644104312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 918839882200645686) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 1130525562193559572) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 828744804740546580) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3162479) (lf 101166211170342) (lf 872488965)) (node (lf 94569074278532) (lf 6862963500321660567580) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 12483280954) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 1130531061228175402) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 102263909990440) (lf 1044939579503476798) (lf 253969)) (node (lf 8707709974640019669132) (lf 11543085096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 9150639015030982262860) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905775456441) (lf 5534689829625983565832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108257235091) (lf 12886040640) (lf 117108257235091) (lf 117108257235091)) (node (lf 136352328261784) (lf 8486367059599694495788) (lf 136352328261784) (lf 136352328261784)) (node (lf 52233044189267) (lf 1130507969201946632) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260687) (lf 666609715362562060) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 7084324427007554584600) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 1053954470104891446) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1130496975293464602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 1071946881200668692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539321) (lf 12349374534) (lf 1105927)) (node (lf 1035923583015338118) (lf 85770363125788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 1116998268757950528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1076488969238724782) (lf 1130534360165761072) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1044949475108126800) (lf 1302663)) (node (lf 16040468655) (lf 1053944574500093992) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 1053958869493825620) (lf 5704933395) (lf 5704933395)) (node (lf 208915397443676) (lf 7674521149379438624776) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150619963546) (lf 8634031084182186917932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 1130484879725854732) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 693631314334793740) (lf 3162395) (lf 3162395))) (node (node (lf 1302679) (lf 7379535382582227583000) (lf 1302679) (lf 1302679)) (node (lf 117111478853827) (lf 15033172022) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071984270166999206) (lf 96768030105648) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162443) (lf 7674701299961603538964) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605869320014209030) (lf 9060024331) (lf 792724799788285990) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 864776898818342940) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323589) (lf 9150539933640156676168) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 138001460543550) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 128651921014838) (lf 936856480538820676) (lf 11879456909)) (node (lf 106114751783085) (lf 116556688949288) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544182333624451366932) (lf 126458870415456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902398014) (lf 792708307113869320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 8456454155) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 9150638997438796218412) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 1130534357749841932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408169) (lf 936825693676290060) (lf 3408169) (lf 3408169))) (node (node (lf 12953297049) (lf 900803496814116888) (lf 12953297049) (lf 12953297049)) (node (lf 12027736546106405347334) (lf 8486367067296275890234) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907238) (lf 127554355683432) (lf 16644907238) (lf 16644907238)) (node (lf 3227993) (lf 90170020528150) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 101165136805910) (lf 286725)) (node (lf 12953264273) (lf 954846689926742040) (lf 12953264273) (lf 12953264273)) (node (lf 57729259987013) (lf 900822186095870010) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 134702523793446) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 900799099506311300) (lf 837753102903230488) (lf 936849888703545382) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 8486421093999130017820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 123158724870216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 1130534361105285182) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 442379) (lf 999913472794427462) (lf 1450129)) (node (lf 105564995960976) (lf 136347495645224) (lf 105564995960976) (lf 105564995960976)) (node (lf 134154714497172) (lf 136354475212896) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303889002688) (lf 101164197134344) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416393353) (lf 15033524320) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405487) (lf 864793387331960886) (lf 106115691405487) (lf 106115691405487)) (node (lf 17248821457) (lf 1103473178103300116) (lf 17248821457) (lf 17248821457)) (node (lf 3244331) (lf 8781559983183671934988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3539301) (lf 882806692369694746) (lf 1204359)) (node (lf 11476967587) (lf 1116976278928293912) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 12482986042) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234498218) (lf 1130534359494672422) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 81000834017446539126980612) (lf 864776899690758172) (lf 1044936280431722544) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 128653330300956) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1053954470105006156) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 138002265997386) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1008900880973873196) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103466580228128776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 8560226073697495678984) (lf 3227913) (lf 3227913))) (node (node (lf 837756402579759242) (lf 1032203) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953575601) (lf 12885426230) (lf 12953575601) (lf 12953575601)) (node (lf 7315726405) (lf 1130500273559961622) (lf 7315726405) (lf 7315726405)) (node (lf 3522869) (lf 828747003763834900) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 855777398695116842) (lf 4630683653)) (node (lf 56627600613411) (lf 94568469331996) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 918839883140268096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1103489672657010736) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 1138728) (lf 999906881764573252) (lf 647199)) (node (lf 4228259887) (lf 109955995058216) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 1053958868151517268) (lf 114912724066449) (lf 114912724066449)) (node (lf 1121531563521933496) (lf 828743704423596040) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 702645114753925252) (lf 13422878792) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957909018) (lf 109962706092076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 1103492968507588616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 8559955859918876213260) (lf 3227925) (lf 3227925))) (node (node (lf 12684861589) (lf 8633850929201975492632) (lf 12684861589) (lf 12684861589)) (node (lf 15235326147) (lf 1053958868151468086) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 1130511268944838682) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7674593213570546450452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3416479) (lf 104464611065918) (lf 1122439)) (node (lf 1333122667527872550) (lf 837755298638151708) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 44535388921869) (lf 128655746220096) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 16845832262) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 109960223064118) (lf 1044957171689521246) (lf 1695919)) (node (lf 16040452263) (lf 105561572507688) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 15033172058) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 792723703497883656) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 14227767307) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1035922479141044268) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451359) (lf 1130494775330652172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 828753600296828940) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 837753102030815256) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 126452293746742) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032807) (lf 138001461313598) (lf 8121032807) (lf 8121032807)) (node (lf 3211601) (lf 936830091722801172) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 82469278236694) (lf 286731)) (node (lf 864778000343957648) (lf 954846692342661144) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 44535120453641) (lf 918836584605384762) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1103489671985922086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 954846693215076376) (lf 1071957877524906022) (lf 106507)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 9150639012831959007304) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 138001863344196) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 9060728886) (lf 936859779073704010) (lf 1543675923)) (node (lf 483379) (lf 15033172008) (lf 483379) (lf 483379)) (node (lf 16577716375) (lf 136354877866086) (lf 16577716375) (lf 16577716375)) (node (lf 3227907) (lf 855758701897170952) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 15436177510) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935583390) (lf 102260621656118) (lf 105565935583390) (lf 105565935583390)) (node (lf 876643) (lf 1130500273425743892) (lf 876643) (lf 876643)) (node (lf 3440941) (lf 1044912086343942156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7674701303260138422298) (lf 1335435)) (node (lf 12013854883) (lf 918820090991149084) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 8634112156672061128762) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130507971483648042) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 936845485422542896) (lf 95118293049477)) (node (lf 130304007577741) (lf 10470015004) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065200842) (lf 8634085144969901506636) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2040055) (lf 1103509466014089296) (lf 2040055) (lf 2040055))) (node (node (lf 5704425491) (lf 102263642112058) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 94566456148012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426767385) (lf 1103473177297993736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 738671712144621580) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 6862891440528599253016) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559217) (lf 1008916274136809526) (lf 12953559217) (lf 12953559217)) (node (lf 195720318304324) (lf 1130514567211335702) (lf 195720318304324) (lf 195720318304324)) (node (lf 3522871) (lf 765702106538917908) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 855780697230000176) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 918820090991263772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 954868680159297600) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503516619794991923246) (lf 1130514568956166192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 954857684640038923) (lf 127555697705030) (lf 1187975)) (node (lf 7449468971) (lf 123151745204264) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 8486511196778003169364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007723) (lf 7674512142180183867400) (lf 1007723) (lf 1007723))) (node (node (lf 954848892909928580) (lf 112156226453515) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869909) (lf 134699301928968) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 738675010679554060) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 864774695634255896) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 123151745499190) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 137999044771866) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 8560081965106489327636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 114360215863376) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 1116998269160849472) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007699) (lf 16443179096) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 112159514787894) (lf 936853182003937342) (lf 3288473613)) (node (lf 26941189365801) (lf 1008918473160097832) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 126452293746778) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 828753600028393480) (lf 1941693) (lf 1941693))) (node (node (lf 1261021641035644936) (lf 128651921014874) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 864795044787617948) (lf 123156845821996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913288357382577569822) (lf 134702523580428) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359011) (lf 792710506137124876) (lf 3359011) (lf 3359011))) (node (node (lf 10671595673) (lf 9150449835259330035736) (lf 10671595673) (lf 10671595673)) (node (lf 954873085387358340) (lf 16643981366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273269289) (lf 134703731736650) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375445) (lf 909808494495481876) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 792723704705843226) (lf 548899)) (node (lf 1008911880251703440) (lf 123155503644696) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 48933703852101) (lf 9150503897146556252218) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 1103492970520854566) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155211) (lf 1053925885017407512) (lf 1044926379995103270) (lf 1155211)) (node (lf 1351106279510458380) (lf 954848891365916700) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 954875277229064268) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 138002265882694) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 900822184887795723) (lf 1044949469739286608) (lf 5570256915)) (node (lf 12550824099) (lf 1117021358502264872) (lf 12550824099) (lf 12550824099)) (node (lf 16510501014) (lf 1117021358905032810) (lf 16510501014) (lf 16510501014)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1117021359509012586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1116994970222805046) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 137998641971220) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3457387) (lf 936833390794637338) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1116978477548240924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 9150639005135377612858) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893005) (lf 1130517867088445482) (lf 893005) (lf 893005))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 909831590682116158) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1008900880973791272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 126457528238156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 1130534363923857512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329093) (lf 12885426183) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 102266124582956) (lf 16644571321) (lf 16644571321)) (node (lf 12691900403601361141784) (lf 1130500272620437512) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 1279072873654468620) (lf 702645113209454616) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9445602264933595545776) (lf 112156226453558) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 1130534358420930582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 90169886162964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 1044931881579905072) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1053928081825644572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 954868682575216704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 138000521166896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1053936877918584843) (lf 1071967774337515594) (lf 1302667)) (node (lf 11879702699) (lf 864793387331960872) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 6124994647185017716744) (lf 2056379) (lf 2056379))) (node (node (lf 84022336846697872777953286) (lf 116554273030155) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 954857685043019820) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 7010456379322219577356) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 1116976278525100056) (lf 6375596055) (lf 6375596055)) (node (lf 5704818693) (lf 136347495645238) (lf 5704818693) (lf 5704818693)) (node (lf 135805726941351) (lf 137999850700838) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 936849887495585812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 828755801064947750) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 8633941003393546321948) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 9150503904843137646664) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 127555697860712) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 123154631229494) (lf 107758045675588) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 116554273030184) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 16643981402) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438225983) (lf 828759097586614280) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 1138778) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 126455380754476) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130517865075179532) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7453340366678639755276) (lf 3260711) (lf 3260711))) (node (node (lf 15100797081) (lf 8633977029991542095896) (lf 15100797081) (lf 15100797081)) (node (lf 12027628456416746422278) (lf 7527136375461634375738) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500509225) (lf 16443015256) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490133) (lf 693636811892932630) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7010528444612839030810) (lf 1204357)) (node (lf 3422904355) (lf 9150638986443679940632) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 954865384040333370) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 134701315194918) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 101166478983210) (lf 1155085)) (node (lf 97318390292645) (lf 85770363420700) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 138003608223814) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 102263641817146) (lf 14161191059) (lf 14161191059)) (node (lf 20669939732) (lf 837764092583657516) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769429) (lf 1103463281693196296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 74772696842248) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 16643981323) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 954868679756480566) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 1130534358286712852) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 7010438369321756573716) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 91270471532582) (lf 1409359877)) (node (lf 11074289796) (lf 7084324429206577840156) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 1116994970625966138) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1130534359763107882) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 109960223064104) (lf 107764488126532) (lf 385041)) (node (lf 8707709976289488437388) (lf 1116987273641295912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 136353133035596) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185273) (lf 5682263782215928414216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 1116998270033264704) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261784) (lf 105564659515436) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 1103489669972656136) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 7379472332187444281368) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 13690830902) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1130500273828397082) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 6494001592850987663380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3187075) (lf 114361558663248) (lf 73735)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 105561572720704) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 134702926594110) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433735) (lf 102263641554998) (lf 1071971072872398928) (lf 1433735)) (node (lf 11745452199) (lf 12482723880) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 136353669906516) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 675614716802023432) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 1053958868151468043) (lf 10268893331) (lf 10268893331)) (node (lf 9224218816401005428890) (lf 116559775957036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 1130485979237498892) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 8191048000041778364428) (lf 3195163) (lf 3195163))) (node (node (lf 1564831) (lf 7527109335172172431384) (lf 1564831) (lf 1564831)) (node (lf 117111747289283) (lf 123153758814262) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 138000521789488) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195211) (lf 855765298966937620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187370117) (lf 9060139019) (lf 855785095410728998) (lf 110511187370117)) (node (lf 129205167038635) (lf 109961632350236) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 954873080621727816) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1130514569895690302) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 128649974431755) (lf 8560226106682844512324) (lf 14026940557)) (node (lf 106114751766673) (lf 123151745499176) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 1035951068054077536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544365527102) (lf 8560081958509419560968) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462601) (lf 9329164378) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705583) (lf 1053936879261270060) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457321) (lf 76971720097804) (lf 3457321) (lf 3457321))) (node (node (lf 15100780697) (lf 8486421091800106762264) (lf 15100780697) (lf 15100780697)) (node (lf 12027736546106338197510) (lf 8633941019886220738618) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249672) (lf 138004682539118) (lf 15638249672) (lf 15638249672)) (node (lf 3277145) (lf 828753600967917590) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 1044936278686892054) (lf 548869)) (node (lf 15100747921) (lf 8265096191712208519192) (lf 15100747921) (lf 15100747921)) (node (lf 40136939708425) (lf 8486403096093294919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173291) (lf 101166210834470) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 900803497552822404) (lf 900803497418096664) (lf 101166210547750) (lf 900803497552822404)) (node (lf 8633913991695816810634) (lf 9150503880653881835548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062962225558880396) (lf 9150593976835685220424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 138001863196740) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 1138742) (lf 1044949469739221062) (lf 1712273)) (node (lf 105564995944592) (lf 8456454184) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098995421161226388) (lf 15033417824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162371) (lf 936849886690279432) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 123153758814219) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691405471) (lf 900822184887795766) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1130494775867523092) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309867) (lf 936825694213242892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3359079) (lf 936849887898239002) (lf 1335431)) (node (lf 12013838499) (lf 774704900767809564) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 1116994970223067194) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1130500274902138922) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 954848891969896476) (lf 855780692129726512) (lf 112709673787525)) (node (lf 103915728511141) (lf 9150638988642703196188) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 13690945612) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 1130525565817438282) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 12482723851) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 1035922479140749356) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 1044909887320686600) (lf 3260681) (lf 3260681))) (node (node (lf 837755303000948874) (lf 1138814) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 141300197744817) (lf 1116998268757737526) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603340847951921220) (lf 138001058545686) (lf 1603340847951921220) (lf 1603340847951921220)) (node (lf 3359031) (lf 7010456383720266088468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 93469494788138) (lf 9463472261)) (node (lf 56628540153895) (lf 837755296490635292) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 134701986136112) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 94561624227851) (lf 114361557975110) (lf 647215)) (node (lf 7449485359) (lf 112155286749224) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 14227816532) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410180968632) (lf 7010429355525432049672) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7822122132367603810436) (lf 1117002667811340360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751532957843482) (lf 900814491930394668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1130514566271811592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326229) (lf 8781316788803793485836) (lf 3326229) (lf 3326229))) (node (node (lf 12684861581) (lf 94568200896536) (lf 12684861581) (lf 12684861581)) (node (lf 14161633475) (lf 14227767350) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 137999044624410) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 747678907909849108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3441021) (lf 114360215797830) (lf 1237127)) (node (lf 1333122667058085896) (lf 8264979100320919928860) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 42336231399437) (lf 1053947874377547840) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 138002266783818) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 109960491499574) (lf 1071984267011932264) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1053952271081603112) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 123153758814298) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 101166076723208) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 116556688949259) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 1053936877918961708) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 1130496974353940492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 747674509863337996) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 7822284261949826400280) (lf 12819095703) (lf 12819095703)) (node (lf 954875284611965122) (lf 15704342582) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047274569) (lf 134703329083460) (lf 7047274569) (lf 7047274569)) (node (lf 3244369) (lf 81369766608916) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 936831191771381782) (lf 548875)) (node (lf 1008893188419813520) (lf 10201284632) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 57730333745223) (lf 8486421110491804434490) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 1130511269750145062) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 83572212580376) (lf 8560145025396877279270) (lf 221195)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1053952272424058952) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 9329164342) (lf 1044946171204403274) (lf 1812111379)) (node (lf 417827) (lf 15435874344) (lf 417827) (lf 417827)) (node (lf 16510599378) (lf 15436071014) (lf 16510599378) (lf 16510599378)) (node (lf 3252619) (lf 8560145008904202862600) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 126452293746699) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299262110) (lf 1035930175722176566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 811075) (lf 134702523645972) (lf 811075) (lf 811075)) (node (lf 3457325) (lf 1071933684510818316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3359083) (lf 855768597501820954) (lf 1597579)) (node (lf 15235080355) (lf 954848888546983964) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 126456320278586) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 1130511270018580522) (lf 893035) (lf 893035))) (node (node (lf 112710479093893) (lf 1053928084040663068) (lf 8560226095687728234544) (lf 112710479093893)) (node (lf 103915460010125) (lf 1116978477951549468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 1130534362313244752) (lf 2023655) (lf 2023655))) (node (node (lf 1946361877) (lf 954868683447631936) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730988573316399126) (lf 7527109346167288709164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987481672) (lf 1130494775062216712) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069845) (lf 702645110793535512) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526449) (lf 13422362678) (lf 12953526449) (lf 12953526449)) (node (lf 195720318353476) (lf 1130517865746268182) (lf 195720318353476) (lf 195720318353476)) (node (lf 3359035) (lf 792723704303190036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 96768029671472) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954848888547098652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8486457142587358347328) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503584176538449985582) (lf 1103496269726875696) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302673) (lf 94567328858156) (lf 130854232637510) (lf 1302673)) (node (lf 4228243495) (lf 126450682740776) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 123159530176596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 666607517547266056) (lf 1007707) (lf 1007707))) (node (node (lf 954848893111279748) (lf 1008918476045942860) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 103916399648923) (lf 8633995055385167888428) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 137997836812296) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 83568923951128) (lf 4228112411) (lf 4228112411)) (node (lf 5167980613) (lf 126450683035702) (lf 5167980613) (lf 5167980613)) (node (lf 131407277777063) (lf 1130525562596212762) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 1044949473765949520) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 7822284264148849655836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007667) (lf 12349038680) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 116557292929078) (lf 999903577189843006) (lf 5435957261)) (node (lf 35737416605737) (lf 13690830888) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 15704342618) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058959936815292) (lf 7010510420318724866056) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1261056275853262868) (lf 128649974726667) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 1130507969470382092) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 855785093665898508) (lf 3162407) (lf 3162407))) (node (node (lf 12953313437) (lf 864774699795087384) (lf 12953313437) (lf 12953313437)) (node (lf 954875284410613892) (lf 1032246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032777) (lf 138002266619978) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 936830092259754004) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 90170288816154) (lf 77978150488493595035746308)) (node (lf 1008911880117485712) (lf 9150593950447406153752) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 57729796874309) (lf 918836587021303866) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407546245347) (lf 1130514568285077542) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1269899) (lf 10201653272) (lf 8781695105466144456742) (lf 1269899)) (node (lf 1351139265060642858) (lf 1008892084881145884) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 138002668585030) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 900822189384204346) (lf 1071971067906162768) (lf 10134659219)) (node (lf 12550824083) (lf 128651317035048) (lf 12550824083) (lf 12550824083)) (node (lf 16510599318) (lf 16644030584) (lf 16510599318) (lf 16510599318)) (node (lf 3416479) (lf 882780299661443080) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 1117021359777448042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 102263037575222) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 6272568606372032331796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 765703207124287526) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 85770363011100) (lf 94569074278532) (lf 94569074278532)) (node (lf 127556839309448) (lf 1053944575842664506) (lf 127556839309448) (lf 127556839309448)) (node (lf 892973) (lf 138000118513706) (lf 892973) (lf 892973))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 936853188446388286) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1035922479140667432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292496) (lf 1035940072937799756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161176) (lf 5460866824533992112136) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704491029) (lf 12886007872) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261784) (lf 837764097147093036) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449987383320) (lf 134702523547656) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 10478164980977407000588) (lf 774702701744554008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1008918473160097846) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 137999716401178) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 936838892379308052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 104465954013246) (lf 13221666949)) (node (lf 126455045701766) (lf 10469425180) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053955576194228362) (lf 1008911876090445888) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407344877774) (lf 1130525564072607792) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433739) (lf 11543085067) (lf 114361558040656) (lf 1433739)) (node (lf 11879702695) (lf 102260621656104) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1035944470984310868) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 828744803935240200) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 116557561413716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 1130534357481406472) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 693631313126834188) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 83571339870232) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 8456454198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996386) (lf 138000119136298) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293511) (lf 101165002588180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 828759099599880230) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 105563585773596) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 8265096218100487585864) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651140118577370775602) (lf 134706147819630) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940489) (lf 126452897726518) (lf 999906875724578884) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1008922871206674472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 1032282) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884496544902529118) (lf 7010555456314998652936) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462613) (lf 136348770959450) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956079) (lf 1035922480751755308) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018385) (lf 137998105247756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 855760900920426508) (lf 3309863) (lf 3309863))) (node (node (lf 15101075615) (lf 109961363914776) (lf 15101075615) (lf 15101075615)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 138003608797278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 765702106673135638) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 765696604954247194) (lf 1335429)) (node (lf 6644129827) (lf 1053925884144992280) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 1008908577555562554) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 137999850078246) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 83571944439832) (lf 855777393594843178) (lf 42334217805837)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 134705744511046) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 102260621656075) (lf 10403111059) (lf 10403111059)) (node (lf 20669939732) (lf 918828887084285996) (lf 20669939732) (lf 20669939732)) (node (lf 53332287332377) (lf 1130484879457419272) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 1044909887320539144) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 16644137080) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575613) (lf 105559156588598) (lf 12953575613) (lf 12953575613)) (node (lf 1053968771877191842) (lf 1130488178931875862) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424565) (lf 675621313871790100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 91270471680038) (lf 4630585349)) (node (lf 94569074278532) (lf 7527046286976412385308) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 109964048269376) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 134702523875376) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 116557292929064) (lf 909834889216999492) (lf 647185)) (node (lf 1433647) (lf 94566456066088) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 13691240524) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 738671711876186120) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108525703317) (lf 105562445430848) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674512144379207122956) (lf 3326223) (lf 3326223))) (node (node (lf 12684861595) (lf 7822194189957278826520) (lf 12684861595) (lf 12684861595)) (node (lf 5570617411) (lf 112158642372662) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 134702523695130) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 828753600833699860) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3219847) (lf 12349374552) (lf 188423)) (node (lf 57727649128487) (lf 7379535384781250838556) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 123158187999296) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 138001461477438) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 102258474139659) (lf 122058139484248) (lf 1695879)) (node (lf 12819226795) (lf 102263037575208) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 14228111444) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 7010456377123196321800) (lf 2056429) (lf 2056429))) (node (node (lf 10671562903) (lf 1053958870366240852) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 9150539918246993887276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 134701181403148) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 8781343810401557757964) (lf 3244315) (lf 3244315))) (node (node (lf 1826975) (lf 7822257240352062128152) (lf 1826975) (lf 1826975)) (node (lf 117111747322053) (lf 1053968763756265526) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996326) (lf 16443179172) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244363) (lf 7453367392674450538516) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110511187435657) (lf 105562444922887) (lf 882806693175001126) (lf 110511187435657)) (node (lf 129205167055019) (lf 7822338307344378200092) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323533) (lf 1035937872303833160) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 1130517868430622782) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 128652189450294) (lf 999906875724726340) (lf 1187977)) (node (lf 864788446912544912) (lf 126450683035688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200349672429617172) (lf 128657893703776) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17249018081) (lf 8781442887394336833544) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876937) (lf 1053965467436007520) (lf 10268876937) (lf 10268876937)) (node (lf 69823216705567) (lf 136350985551916) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490641) (lf 1130488178797658132) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522857) (lf 999876089399001100) (lf 3522857) (lf 3522857))) (node (node (lf 12953297041) (lf 8633995044390051610648) (lf 12953297041) (lf 12953297041)) (node (lf 1646665) (lf 105565599039546) (lf 1646665) (lf 1646665)) (node (lf 16644907208) (lf 1130496976098770982) (lf 16644907208) (lf 16644907208)) (node (lf 3342681) (lf 747680006213517334) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p36251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450442246fba41a1bea38fc71f10de1e7a91fc5a90cee48fc40d52cd81fa4b2e02880b4a593217c3c152c780c24aba8d9ce171a8e4abc07891b2a58b1cd442e872ca587025402380b4a5831b840238049039148f6250923ca57f126424e8e94a5131f6438ac0c90e2a1cfa389c76f0eee1c2438987210fae4a2295ec73901914aee94282c70daa4a1c6dd8e311a6212746758c2f03261c3e06487350e721c2438787210fa64a269448076a5730ee406483f70e724ade42687d2a56b1ddc40787d6a56701840318e12a563024416386d50da64ac42498d0b19d630bc13582f50f261c2439a876f01924abc0c98db8a563386c74b92af093a1ddc38987d707f54abe10d824aa55b16fc954523d812a1b4c91e52ab83860832954c3bd07f94a9e018828aa54b0b7c14552a1893a3922916c09724592dd63698b7525422de2951ca191446191450d52a18c8a2e0294fc073000605528bbc04b22ed4a7607a849305ed4a2e94584931a951e56397885f0f294a6e04d92998942039a94bd29301914a4694880c8a52b21343a652938e9a213439c52918e764a3e8d18154a51b032439c870f0e9a056a945c2c7250a0bde064873d05ee1e663898798a513001c1fb5287811e02446dd528581ea03c46a55283844647ca912c09503864892940c85d0e91494602f9250a4ff0324913d2270e4149f603482528ec320fc3b0527b8da62c4a56cc6d504d62b7c3228ad8a4f30b8c90f52778daa0e841c5527585be0e4a939c2c300c21b549158395071549c61718392a4df06f492a526d90ba1dba935c065010149a642f875ca4cf1b8436f86d50da60ae415e809905be498a932c2bd24c70894145526190ba1f3a92fc0c90e724976387925b8fa60fd292cc1dd0daa495e16c83a5071d495636a9253812e0692928c111249f0324926c7390e1e1d340ab524b8daa0e4a924c1e32411491e08b8160a48b1d3c41f8774a4870554039874910ba1c82920c85f0e8548fe4388844a46b1b543698099246948f623a8456a32b026c8ca523b8e261dda91cc865106148de3bb80c90e261cf2916c6d5245948d616f8286848348cc73c42398472007c12052338daa48c61d1838aa45f086c124522d823e06a2915c2f3245303243c9922790ba1cd2912c04f0169488e24d8ea0a4431b5406d80dd0725487e36a839303d6079c90ec68d22bd486e36a9219819e03441c9521780d20b8c90ac22304a5021e0328086a42744ac3595211809a454a907c6f9241b21bc38f886190c21b6a905c0ff0101482636a9207812e06a2896c69f22590e3634686830a290e2e1c680e107151eb634d83df0a051c7638e87aca3bf477c3d752058d361b0a901c22d045e1a5a900c69923ff17dc35f51fd89f21fd435b871b8e3621628fdc5570af547e60c881b2a3ef1a7c3cf51e590a21e76432879c8afb1b6c2be91e510c547d68cb8036a3e7014411d51f18d4e1bea8f7c71f23db1ef41cc51eb87320cac8f4c7bd0f4f21c43d351e78fde47964328812a3c71a6c26e813f0a091e7e36586fa8e331e7c1cc87190f81478643791df90e21e6a8eec31d23331b6c8cc879ea3b70c2c12383289093212433b51d98ece1fc642a87f09003200443887648eaf1c6c3ab47ed8fda475e4388800a3ab1c643d5832aa3a719dc4028855109147463b391cf90aa1e7a8e6c0310066167a8e5c68b0cfa45128e4c2df0505134e42988551029132e26580d309a5471e35383750651471600e803307d1470e1138225236147061ac91b10132089416f8284a37f046c0a251bd82e646ee08b8144a37332f42f28cb4a36f46dc791840b1e391b1e37f86c6a36f46a4792840f1e3546d60a28031047946ce17a876f10ba1e4a1aec6d506c60d728d8c6d506b946be06780d30ae546b635686c48f7321743dc51ab86ce1bba8d4c42108123c7a8d3c06501fe05fc04151a58faa468e41f874ea343077c2b9519f81b2037c01b519d8b5e466e36d881f233321544335197844e08a434b5195894e116a8c9c6ad0d7d464631f863b0b5a16345bc518f96fe46361b18c38a31703fc0ed81790419462625580e6a30f1a143488512a30b1c0436351838d561b128c0c48d096d45fe07f81db02f2083a8bec0ff00ca45ee0c28080a2f305cc08b8146842f033406d82128423085c0678210967f2cfc1b18c00a2ef01942178084a2eb16048b9c4a309a145c6182916f81c2084a8b6c6d30daa30da8b5c065020202128b4c065085a02128b3c105075e0c128b2c4b30f9e458e42e87e2a2c30b6c32f515f8d06144a28bc5170d0e14428aec5850ddd456e2bf86eea2b3351c29f8d50a2af077c106820f22ab1c0c377514d81360f048a6515380ca040c2158084a2a3077c2c084a30ae5453e03281030856020a8a6c4710942114a88ec6db072e218c43287be8e2f219c38c879f10c61c5c428911ca2971a8c29586b6a29318fc346867f228f0dac377514586d21bba8a1c5430db620048a0c87110c144fe1158282a27b1ad42d4913b90a22076432881ca2731b6c3c7884310d144de346867f226b18fc37751338d9e153c21f8548a263152c2a2512f89821324073512d8d6a1be4895c84f225321c44375127824e068a892c2e504a5448e2fa85270d71448635186b6a23f137c2708036a23b1adc334831aa2371b4418983710685096e11582dd04b5) (ReplayFast.packedGroup 6 0x4e4e13184130e1f01743875391a5120fea4ccc3b7078226641fa52bfa57e3a8424a8ea8a71f1cd4064538da6e20b14716538ba50e36ec10d9236a713126c73d5387a70e0b441698e0aa70f38941678e84a70b38b471986f50a7e33b29c1c1db03be487291bd23704954e06070865ca6ff1834716484790ca211c33b537d86e62b029bdc21b06820a34136536d8daa4db41b8837518514de636a8b9f18ba0dec5fc5377a5d61e5a9bac5b10cc14dce71e93491bf94dc616582c11c854c7e01d803d1aca4c7c6c3536f85a638f2921c05d253e203c3bb824900220014921529f80ba1ca43a8929ea447127c911536d8daa2f5c1b98b8ca6d7033c0708304a6d3390c1928da4a6cf1b5416c930a8ebf4a543af4bfd97462ff29b2c80f0f0d498e36986d51bba389c04c9262a6c34d846e85349844a4d229b1c0e509a14d861a08e3ca6bf089415c5303822e4c0a9aec7bb0fb14d6e1d08304a6b3025436986d5053e0a1a9abc2db0cb94b1696280c8a6ab01441509353844a08da9a8c73701914d3e06484b922c61cd29a6ce270682390a9a5c09914a94d2636986d501320a74144534780ba03ac0508075268b4bac3985343868209b290ac06924294d0616c838ea67f0244136533d82d605a46be533785de0e6a999c10526630ebc6c1532f86e60e5a965c6e10dbe1b4c36a82bd057649ee16a828a94ab1b4c36a8a548f6321943d85227820a0c12905c7eb1bc71eec3994d8385ae0c126bfc09501f60aa49654c67a4b236f2554c8530f811c5638a87ea94ab08ac16e828a9333101c6e248fd85ae094a47dc6b511f31b6c428886510c51df63d0837d90861df20d2c1a51332378c99988fb17464cc437086df06fa35fc91681d9241249bc6be80311ab60c946c88d87075e094c16e8d8d1b120ae41478c6686fb4ccc6f1837b133219ec369868d266e378c9998ba3266226641bd837d02664cfa1bec67b0da61a340fd8aa90a0a04dc66d41f38d061a3428741a593324ccc6f18ba326621b4c36a88f917d623f45e888ff06fa0dfc52a8d8302c607ec0f98209034a2f646bf8561007a373c2b991510916372c6e380f3081a457e064922700e9360e52a86d311fe2f445f589991bc64ccc47d8ba3266249ec36a8d831afe076490481a50062080c6c88bd9075e15846c68d9b04ba15cc6c380e504a5360e6f19333267e295447d8ba3266249ec0b2816b265e0ebc6e686d311fe2f445f586d5245a07649048da5034a00c412e82031b422f64129856101ca15cc6d94a5594aa378c99986d317d60dfc1be88ff17a223f45d193310daa349c91681d9241249bc69181a50216346c1018bd90ac234e46a883af0ae634d424580ed2519295636988ff13324ccc6f18ba3266219ec36a868d01fe360c0fd81f314aa06942828d7f026e2f126c1c8fb0cf61b4c346933f0102012c0268507178a04cc6c14999933248b48af49999bc62e8c998836f0dc21b74905899903020ed24cccde317464cc4905817f1a4e05cc6cf812b266623ec6e08331267923ee369899906f623ea99ed33324f61b4c9a08beb17d20c3418e87a50f8e216c99d826126794d066f18325267b36e490a8db6a4174ccc6f1933d1b3e4cfc9a08d2700ca0124905534182d2373299fc6d313a20dec50f533d80ce045c99cc1db02c147f626b85250a9a47f238dc71b0fe9485616b92149bc7378c6d481510719457e3468119241207948af4de3a4664ce46f1533b8d3e1ad299ccdc103ba4964924926f0062007493382369007219440153378a0a336a8f7c6830d1a157c28947afa3de1eba429c85510a54cd639e80c89b53370c9168da8a65f369c9168dc08fdf21943f7516d861a0c725d1c3950da61b545d1932f22d94cc636986d526614cce36986d518654cc65d18bfc98cf1b4c36a8b3316fa0dec5944ba38da62e8c1b8837b18cd2e8e3698beb06e62e8a997c37517214cb6957932b8b62195a994c30d06354c9e04b86d30daa0a24143803101c24822992c21905111c5e38b86daa6470764937522d83c248b298fc0970daa4c7a990c0970daa00ec01e8d6f1b264c7e08c81c1034d4c76189837b0689489607c9224a637129432e486f90e221bc8fb47438e86217c3915319861a0d143d78871109e1ad298bcdbb0c1a37225bad21f24f20904345868316e94c5607f8179010145668ac8d26a6271b4c255865ca6231294073530f895615ca986c49b1c254c2e0f18392a61303dc961530785ce4c16369865ca43f0b9c90f530380ce079c0b0530181c6197297fc48b0cb94bf60c2920aa5c30c34970528fa51e018439d87750192192c127478190ba1e026ebcdd71ac14bee07b808096eb17845ba470980c20b1c06487350e121e4c97d527381320b7c36a86d3050e0a3493952fb8daa0e2c1ca82f8a5f31b4c22b92db08ba00ec05152f7843616fc12752f5909a1dca979cda31b1234c4978c16502a94bbe07880ed1a354bb612e8d2a9baf0a3c6eb52eb909a1c9296ac06104ba4b52974c05f02ad4b9e3068e16a5cb1274709528d80be4a32971c0f501914b8618d91df06894b7e43887aea5bb038c1c952db8da6026c22b8d7108ea3a5a96cc31b25af479435a51a78092469a96ac03d00e54b4e70b85bf1d291e563ca80a4a5a3217c3975229a4520bd2967cdb90b7e371a906c0f522a2386a8a0c6770db6)) (q (ReplayFast.packedGroup 6 0x73c02e80c90e6a21743f18739109a1f4c7468e87007e1cdc42f870b0e5a15d410d8017031e4be474c842309653a3602e83f50c0b10442038e8c85d307cc17486051d2a0bd417483410da61b542208c32a803454474b4605892a123ca1142e985ea0b2c0e7808f00ba032439b885f0eba1e0c3ee82e90c0a087474a460585d207cc1df8ea10c0a4fde3699406a6af0b5c982460583e60efc17a82cb011e073c3698e1304363a843028eb18cae3a9602e85b1246e0974724460585b61812418c1cf011e4fda302c3bf260a3a821dfc4ab1d410ba617a82cb011e073c02e80c90e7221343e9873710be1f743c1875d068207cc2af86c905d208742a083bf07e915062088ea4877f1e0c3ae808f002600541df819504e615443029142843b0d0416581cf011e1b2436986d50a8214f49ca860d043917069698c2e85d307cc36982e90b823aa425594068b830bd4165808f039e01740648739109a1f4c39b885f0f061d749ca940105ca3ac2174d35705ea0b2c04781cf00ba032439c884d0ee61cdc42f8783068207cc2af86c90daa0ba470b8e4d04360974139826d255e18cc2c986110b8220c443288730dee2b7a174c2f50596023c0e7805d01921ce442687d30e6e217c3c1875d04d20dbc0f986d3272a1e547078e9305d24cac1fe540185ea0b2c04781cf00ba032439c884d0fa61cdc42f87830eba07cc9ca87951d254d5e0f986d328023aa42559356a8030bd4165808f039e01740648739109a1f4c39b885f0f061d740f993950f2a3a4c16d8eb1a81a0fd2749c05d0da6383c1fa83fd082216c43308eb09c1f128c2558eae8f2b0174a0e42f5839e07cc04786d30daa500404d84a708ae116c22e80350782383c9e98a55276e0a2c14482d5051a3a4c7508e131c923a1c249825d007e4b6c3ca82f49d2712742478e93274e4f7401f934501494f4e718848f22a238d2707c4a701361b4c22d83c1076e00d41b7805d0daa4f4c52a93b705164e1c16a80c90e6a1ce442e884d0e421f4c9ee8e0f2836384a707c05d07ea0ff420385bf1c1d4f4e253809b0da6116c1db805d1c62507c3e9884d0e72032415f93d326dd50060f99401282a124c24c9423a2a23a8aa0ad40105a6073c047805d01921ce442687d3282a4d2c7198e3128434d2c1de941f80ba0fd42088e36a83b10341fa5415a8020b4c0e792ad1ac250540e7808f1c260b4c02e80c92837026439a885d0f261b4c36a8e4904ba0bd41468289044a37aa17ac2d305e9506607c80e6a82f097417a541585a6023c0e7805d01921ce442687730fa6503c70b92d31c9a0974125801507f9503e047805d01921ce442687d3077a4fc4a0783f4a827026436986d5051608946ea540f8822387a9f8c3bd00ba032439c884d0fa64fc26b0c0990da61b5416a934926b20a1c145828d043235846f553ef820a039a6b0c08f00ba032439b885f0e161cd442e872d011e01746f78d61077a00ec9f780a0a55b0b4c04781cf00ba032439c884d0fa638cc6ff8e3100ba4ab2a00c1f328023aa4a07848d28234544757540f9c7a026452a836f270e073c047805d01921ce442687d31d42502e1de940b281b1044758540b80ba0fd2a00c6d309565004a03c2e50cb950069ff9405280e5002a04c3252485501ea038e951c6212349d98e96a80f12542478e3327663a8aa02c2c5059e380aa00d3ff0956073c047805d0da6032439c884d0fa61dcca008e3128060b849ba540380ba1b4c36a8e131c62392404c82e10516097410c824aa80312ac02e86d3275a0ef41fe83f50b62104433082e11c6d4ffe25593f98da64d5a9fbc11127530c949464df7a752023c0e783411bed4ea607580f3275137de75982cd27ee3a7424e805d01921ce442687d327f237dc747c6d30daa30ec3228c329bef01740648739109a1f4c39b885f0f060fdc00a83b91bee09b4747822300b24ff6146823aa7f7116422e84b4a7f33acc74e849d00ba38842df83faa7ef3a74203840d1d1e453475553f58bc24fce2df8c2ca6b30b549ac460b8c1645029f8c5bf07f94fbe0c78016a7d30a3c9f453eb813601749f553ed81921cd442e87e30e7221343e9809b27d71b4c20684b508ba0fd41db8458a7d34e749ed5233a46638229f3ce7b071e0e8473253e5a7061b549efce0b27be0e3a9dfc09b0da64efa9f1c3c127c303ec24453bf894204249df845aa7bf0e847044e8584823a129eec05d1c4a3a8472d8e9304ba00fc2038076a7b700ec05253d981a60c12384c25d0e114f5e1c98e7ca7ab4bac3c253d389524c129e8c0f1092a4e4a9e6c48d00ba0ef49e653cf80ba4f3620683f6a79716c432c53c981e203ac6b553aba75603229e3c7e309694f1602e840d07f54f0e00983f4a783129498253bf8052039a9dec2e707254eee254865ca7730b9c32e53b78daa026436982e1051600d4254845aa75b1b4c36a8e3301320b849d653b5857e19729d9c4a527631b4c9d7c2e10cb94eb614582251bdd4eae39c92eb00ed4ea66bc923d1d554e9e6bd923d1d5d4e966da8e8502224e8e1a0819a8de31cfc064421d986e09c413984470de208729d0c84d0e194e7e9b78e2d059a3a122b6c6f50ad94e7622e8456a73705940ab5399834a4c5c6e853978c1a112a9b7c2cb26dd087e97587e6843b087c10e863922814e561658341002600540cd844304e5) (q (ReplayFast.packedGroup 6 0x874047938300ba1b4c1fa83b7000e004c22c8075032e11740b181ab096615d410747d98952073c07280d9081a123c047805d0da61b5495880c905960b3c9d68dff077a4d6414383f51aca0a343ec84651bc64f6a958c05d0e6e1ce442f884d0eba1f4c1fa8451839e08740478013077a066c1a093ac843b07cc10e845101e203cc74792591d19118e9838e8488a3114493c92b088a3114410e84631d0a4ac492c87958d161a0c3698e130f2a3922958c451043a39ea231c21d08c611449838e7a88a307cc10e8451256249e4747541d81921cd439c885d109a1c843e9807527cb001c1fa52b188a24ac4231821d03e6023c02e93e51d0a127470f8c170fa6213439c80c903264544341868b0bc2386c2df8c2ea76b1b4c9da53e588a2118c10e81f3260a0b9c747d1511cfd11460f9938308c615cc2ba821d011e0174247840d08a24d2c9fb8e8524f238b416684b90fce1fac42687bb0fa61cfc1fd80c903263a3a228c40d091e4ac40f9938308c615cc2ba821d011e01749f38e85182e4f940c980c9257611429f2ce8f27c94f9e206848f00ba4c1415f82e705c238b47058e43043609749eb83f5076e0ef4a078e7ca7af1b4c3eb880f0eee4cac12552b183e60874a0893e705ae4e0c23193e1043a1b549eb805d08c607cc9c185730aea103424792b0a83703ec9fa53df8b624f7a9f3c21d03e64f9ca08d15124b239fa70fc49d00ba387c1db83bd281e4b4c2a083faa81f1b4ca03c09b08b5488691080e69c3f127402e83f507fa10442df8e1ea7cf087423193f91d0a4f9c2df92591c154f9e02e846303e64e0c2b98575043a4fe4742840d27cb12749efd25d07f5114624e86d30e6a1ce442e884d0fc61f4c25983f507f611741db845125a54ac61de83f524bb1f3c42e85bd8fc612e2231c21d03e61a2c34186d309563a142318e7b0b7a392493c8e130f2b178412e8b0f1626191458d45bda706039436a821d27ce118e10e81f309563a14251868b0d06118c73f85bd1ca249e470d85e10b7e097458745bda706039436a821d03e6128c2318e7f071e0e847354463843a07cc2558e85094e122c2af808f00ba1b2436986d5081a1e54166925d24f239f429e860d1866344c0c980c90e6a1ce442e884d0fc61f4c25a93cd08c616f437d525d83e612ac251925d043a3a143ca82cd081a129c245808f0312017434586830da61b542f092b10c1a4aec064819318654ac602e8e4d1c2e4b4c12e92b0a5771ce442687d324ef103402e92f8a4bb08740f984a724ba39f493b8e66a4bb4f7c95d821d03e612ac7428795059a103424580d301ca037c047805d077a18349f28255043209cc92e8784a7cb16c49e687d10606217c146878304e14f7e0f984a701ca08749c186d527ae122c047821d03e612ac7428795059a01740c993a781921ce442687d3081a4be61de83f4a57708740f98795094e03949c186d525764be473e838f0742399a97cc1f309561a0c34585e1043a3a1407293830da61b543068c2d0b7e4f7a95dc21d03e612ac7428795059a129c24580e5011e4e0c02e86d50326032439c884d0fa64f942df93cd27ad1e5610e8795269649e4716479583e612ac2518795081a087474284a70916039406c81890d161a0c36986d50bc23044143828d1ac2064c7478c2f8daa30ba6b0cc17011e0174a078e4d1c2e09749144c17858e0b447014c1180ba01ac7138dff04ba16fc95d4795843a1e549a58c168f2b08740f984ab1d0a129c251868b0d0617843ca85c1180e30449ac8c17a4b238b2608c21d24b235ba603c6df013a11942428c068b831b542e04c078da61b546088c170c8a303a3cac21d0916039404793830daa064c0c88c0705d21e549ac8e2d071e0e847154795843a07cc2558e85094e122c6b387951ac9301e10e81f309563a14253848b1c66385c3cac2d11ac10ba601d83bd08ca028c398884d0fa61e5210ec1f305d203cc10e940085eb128c74b421d83e60ba407580f325f202540788e8d15b60d04074938300d61a2c34186d30daa08749fa93f905ea4e9c2f0923d08ae386c23b85bf0c0a10cc60353f580d20b5c073421d83e6129c10e52f9a2a235d217ad3f922a23a8c757860d05e93a368a88e5095b7454425dcd7526b238d210ec2e901e603ac07880bf03e601742518e0f1d4639446ba83bd26b238d41a0860d043a217c3e883f50da61b540378ada843b1d743c187dd04390bd634586830da61b549fa8e1a85d307cc17484a71d1a0bd425d94011d131b4c24994071d4112ee04d86d303e6129c22d83c11d0e4e0c2b9857508ae11747098e8927f23924a00825d007e017420c80770e4a21343f384ba9d133a84249940085eb3a340f982e9094e0bd4369849d091e4be4a03870781361b4c253845b07820edc0198029270615cc22b83410daa4fe438384c30c0a3022383c08f2706017470d8e511d12086c12e803f080e01dc390885d0e0e005c08781111b3236bc0b081771cd54be6a0881f29d1b07cc9c182e9094e15cc2ba809b0da6116c1e083b708ae117417a82cb039e023c02e80c90e6a1ce442e884d0e5a1f8c3e98e8d1d0e00fc97c8e1327c23924a0a92db051e0292a0ac41909654f8604d86d308b60f0401484570dbe0b5c9df93e101cd4be6174809b0da607cc253845b07824e0c2b9845708ba0edc17a82cb011e) (ReplayFast.packedGroup 6 0x304471e524b81ca4e0c36a84ab24964dee1c993c2a497492c9bd53cf80ee4e8e390885d0f9e0fd2925d38301ca492a9bfc34115ad4dee25480e501b2103436986d526fe4dec14582251bca0ba6206818b011e0174a0282e8a6ff12a4072818b011e0174369937126fe03229bdc4a90893062c047805d1c4e38b416282e9a56203220c5d38308920b5c0c5848b05d24dec982922328023a729bdc2e909160b5c24a9357277e4fe495f5357a7c23a8a174c48b091e12349f08e948317062c17481cf24b250449e142e988920b5c9c186d507260ba40c5844905ae4d2c034821d27060bd498294271cfe3a1408493bf26f6039a17ac2f51c62150473d8e9d1d271b541a086f51851150675084ad894a3a5a174c44905ae4e0c36a83930316112416b934b043a023c9c1805d05d24c149cf80c90e6e1ce442f884d0fba1f4c2569357274637dc9f094210a820ef49cb8e92a6af023c02e844926960b5c0c582e9260a4e7c0648069043a4e0c36a93cf068230a449086f501ce042475742e9831611249a5808f00ba0ba49ab939f0192508c73f84a31d01508e39b885f0fba062c9ab84492696087404794231bee128c2538e0f272e3a8a9abc4ab094a3aaa256ce2d1cfe3a149df93971cf90ba62af81f28317112416b8069043a023c9c186d5095a4d5c0e79259020a039c04a809b124239ec6b78e7d03160ba29abd35708924e0c16b924aa6af12b4224935727ee509c73d537ba6f639f2a13d34b043a4e0c36986d51d424f847188341184650363068e94a6af12b4224934b043a023c9c1805d081a4d5c9cf80c90e6e217c3ee93a31c5a3a149cb93e11cf94e8e39c884d0fa61cdc42f875d08920874047938300ba4f841fa942100264e8a6fbc21d011e3acc71c8df7272e3a9a9abd357089112b622482d727061b541c984aca72f0ef49cb5391839e39ea256c4ad1cf611249a584ad043a1b54998ce3106823092256c4ad08920874047805d081a50340e793c31d0a129c73e83bd27224cc43ef540d88924d2c256939f2819508e9a58e39094e508639c884d0fa64d2ca108e32a81b1034224808f00ba032439c9331909a1f4c99853cf8e7620fc406821d0ada4dca998c2d700d209642d883fa895b11249a5821d011e017436486d30daa12ac25493c3266239ec7188e9d1d2a0d041658c2318520324304860f0de61cdc42f875d0f061f740cc819b272a12b422253c3839e07447405331811e01749e180c926624f3c1658e5ea79f11249a593311c554f0e99884a9081a4ac472f533181a64cc4224537fa796497639c884d0fa61cdc42f875d279a4f3c2288e7c88934e0c36a9257089148be164922e980b3a3c7404449980a087422493f924ba39ea9bdc6d301324dfc4b8525d9d0a382c345868324b911262248c051cfe382c10e868b0d06129473d85e11d0e3a12602c449043a4dec24593c327f2500424593830ae608740c486d30daa127495f8eaf0136115c9df914d09860b54302936118094f0e9e192231d661274a1153c389164fe29bdc1f308924dec0e7808f00ba4fe49c380c90e7221343e987d91c3e50023ecc05d1d4250343ec537b843a1a2c34184a30956383c17a8e1b24bb1784743c5bf19d512b62ae811502264502224ce870892382c256938326f615cc9fc85751cf6103492e8deaa6f7087404784ab094e39ec7428e7d0b7e0ef49e693910fa24b4e42f87dc88931124743c48b091e124c9fc8ea0889312b422493f9270e3a1a74cc09905aa039a743d38327f2023c0e7805d01921ce442687d31bd61cdc42f87dd0f061d7439a885d0fc615cc2ba86d31d423a6421184b308ba3a1c74a92778136115a743c21d011e4b4c23293971ae24d647184deb80ba10343ec4449839e12b4047805d0956129c9c380c90e7221343e984491c2649dc70b4449811e073c02e80c90e6e217c3ee87830e6a217439684a701ca036410e86d30daa37ac20683bf1d2a3a1c22484450c1a001c9bd4deb811e073c02e80c90e6e217c3ee87830eba12ac253821d1bd63a5474392d3088937ae04781cf00ba032439c884d0fa61cdc42f875d043a37ac1a092ada786066a6f5c08f039e01740648739109a1f4c9b992ad0b7e4d249e68dee895b12b46f58e7aa84b124474e4deb9bd612b410e93f928473a7475086f519ed507e02e80c90e6a21743908077000a48da6f5c4ad1bd639ea230c46122814e469cb84451c5a11949ac8d6e9bd712b402e821d2722087436a8e9d1d421bd461483411bd54e460e7848b01ca036404786d30daa12a474a8e13059e032439a873710ba217c396875d0f061f747438445000e4e549bdce3126b20a1c6b8828d01493a1e16780d301b2023c22e845f08ca3a1c6b8935900a638c49bd80b8a5a7073c04793951bd738c49a48dea895b023c02e848f081a12b49fc938727223a040e892d2a72312b49fc9387081a123c047805d039e4b4e0648739109a1f4c3ec4de39bfe4d646b247d987ea0fec1db83bd281e4b4c75444ad881a123c047805d095a3a0470581d10fb23a149c385bf27211f66072848f043a023c02e86d3095239f41de87d927964f323ecc7d10fa6217c42687dd0e7211140648465059235bc9ac8e2c895b123c257808f00ba073c3ec9387095a032439c884d0fa61cdc42f875d0e6a21743f18721039e034c06c840d091e)))) (q (q (ReplayFast.packedGroup 6 0x1b5448e8c292706017412e92af00e617040b18161274912b62248e7b0892384c224811308a2023c02e82e9270e032439a885d0f261e5410e825d095a11847508b070b831b4c36a864518460dcc17c44ad889238c2230c09901921cd442e87930da61b5491b821926da0a2414682f28893044c228808f00ba0ba49c380c90e7221343b9873710be1e0c3ae873510ba1c843ca821d0892118425683411c163a1412e85bf255d12b6341868b0bc2062c10e808f0da61b546118c291242066c0cc8c210022043c0d5864504da36749ee828d051e015c6bd80fd016911861749387022611443ca808f00ba1b4c36a84611c1638b4742825d013216fc379446182260ba4228808f00ba4e1c0648739109a1f4c2308e251bfe387c072941288c3044c1748451270e1184341868b0bc20874608808f00ba032439c884d0fa61f62230c21d02260ba422486830d161784228808f00ba4e1c064873710be1f743ca86d30daa036407284a3094212b42308286895b38f46fb85bf27091126341868b0bc2386c7438eae85d3044c228818b011e1b4c17484ad0b824dc472a8c170892382a60bc08f00ba032439b885f0f061d7408984ad0f2a062c10e86d5068224840cd8199002206ac136828d051e305c3698eb09cab044c228808f031617049b882e9095a1b4c2248e1a8b83044c22882e9095a4ec47184451839e3a3c9e142e988a20ba40c593710f2a0874047805d0daa032439b885f0eba1e0c2e08e0b068224840cd8199002206ac136828d051e305e6b292cd1ba9170639c884d0ee6129402e86d304ba4cb2174c7950226087436a8e1b05d239fa228c795043a023c02e86d3182e12949d993b51c5a073c06485c10e6e0ffc203885f1c5e1d743ee914d08a219749d680d1088a11742664c178f2a044c36986d51c3638d473f82cf01320b8414381cf08c30a3423047958226062c10e8e510f2a305c675cceb1c9137ae34f92d699d749e47018e5b0dc21a2c34186df0da61b542df85e119d2308467582690c1a09ac7268b65247a0ae2675ce2705be498a60bc79506de044c0c58e510c8612942314795831639240c58e43039e023c02e8c171cb60b4c0648739109a1f4c089821d19d64d2c3ca4ceb9cb6394467684a31c3d305e0c58e490316390c0e781131ca24ecc3cace2719d6104472a41138316044c245848f09263a8474493071c92124c247848d1d42509410e86d51c2639ec74a825d276e4dfc9e942e984ba4dfa08ac25d2465044e174818b0226045493c879504810456174821d0daa04549a593311cf5045608982e9043a0452379d229246e0a349924461811e017410e825d26da48aa08ac68b0d06305c7504113a7061b549de82e903160874047805d0d921b4c36a8deb255a4d2c9fb938d095612a49e18e951d3a39ec71880c906821cdc6118c2910be182430786f30eba1e0c3ee93950336111408a811308c14ab6174939105d237ac956818b011e1b4c9588e0b27620b0c2248e2ca5630ba46f582c524ba0ba46f592ad0da6195c2d8808f00ba032439c884d0ee6062ca0152ad8316023c02e86d301ca12ac9e18e131cf60b3c12e80c90e7221343b993cb1c26017495794029bd7062c724444984363ac2174c21d0d161a0c174844924f2090460bc5e1182111261748449081a08749c1805d182e073c9e18e850ae630442ba93de982f0ba460b934b273e0874224840d011e017436980c90e6a1cdc42e885f0fc61f746f58e851c5a4e5c4ba84b5273a39f26f5c2e9182e4d2c9cf808f00ba032439a885d0fc60874224840d270637ac92ec341256137ae71e8cf709721bd42ba85731c71305e1748449043a023c02e868b0d064e1c2f08deb182e03226f5c739109a1f4c6f54ced8d061a2c2f08e431c06396c72b86f50b7e33b2174c4490da64ee40c5844927ee0ba40e793e685d310340c5808f00ba0ba49b880c90e6a1ce442e884d0e421f4c67592b10682382c12e93e500ed33ae047805d03164dc40648739109a1f4c39b885f0eba09a410e934d25590ba60c582e919d650141618e0a99d70ba4224840d011e017436980c90b824edc170937524b9170604786d31bfe0974995941e85d3062c7218e27276e0ba2224c21d0da617049a5844924f233ac0e793c31d0a38b42538e7d0c1a33ba675c21d0b824d2c2249279273e1034047805d0da6032439c884d0fa633ac95883411d0a33dc677864507f54ac610e924b8daa3092675c6d31c5a38f467b8cef0dea191471c93cd094e38ca224c0e527061b54255937b01ca4e0c36a83930952062c047805d08924dc40648739109a1f4c206805d25624be473e4449895217049a5840d0891170610e868b0d06492c2f085c1182f073c7428c118da633dc677864519d5170607293830daa0e4c0c5924b182e3044134808f00ba0324341868b0bc2103410e93fb28164f847108e0b1c4a129c1a092bb0b81502e341868b0bc21b54701934d1cb616fc61053fb84d2062c60b821d1ac24f847058e931c494f86047805d01921cdc42f875d0e6a2174390821d03120974a0f80770b7e000c7429361033535867218e931cb5305e9c38c17048130460c586d301ca036436a8189095e10349258c11050e0a2c1468035011e017406487350e72217442687e30fa64f846b0940b1d514f8620686d327f53046341868b0bc2) (ReplayFast.packedGroup 6 0x24c19280c925264bca379c06f1b8d044e07280df01b2062c03781a527061b4c36a8a55245a06a4018811905164dbc37982550b6237dc2538d61081a03cc24580e501b2017408984ad1b5a365c048803d02ca457a6fbc18b19d62952379c6d501ca1b4c06c9383035200c41458119021648b403781a519d6129c3798d6183a636d46d68c238c1a368a379d36f01e6122c03781a500ba308c60b809101921ce4426874d0de601742df8db51b3a33b619292f098471a0c34585e101e6122c07280d900ba044c7548e17095a36b46cb821b0122308a675d22d243933a69378d7a98470c940b2928f17c9305e71e85bf1bfd2b6e71e8dff1b461bd41928be494ab03cc245806f034a01746e882d314aa4d2c9439317094e11249f64a5580de37440d28a55262e129c48e4a5580de263e9a48db6923b01bc6e88db90b7e1a0c34585e105a603cc245805d0892373c37a898f01921ce442687d32789062e03793830daa0b6c3838c050316370c73f8097035200949f7806f1b52370c36a8097270606a408c8d9302ca4c8402e848b095239f473d83bd1239062e36982db0cba1c1c03786830d1a12ac52a818b043b08746e54a5580de12ac224848b01be03643838c0505b64e0c02e86d50b82371c04882cb245a06a40648dab0216046439c8d95109a05943a6815515b60c94709418b80de12ac25486830d1a062c6e4821da45a14620c5c18b269601bc25584490916037c06c8707180a0b6c9c1805d0daa087491681a90062042c08c82550b624f3408987d5059620fc6d18d890e9e4e6a10ec18b269601bc255844909161c1c60282db1b760b2c10e418b80de12ac22484a9091603643838c0505b64e0c36a818b1c2e12b46e482cf012229520c5c06f0956112424580d905b64e0c36986d5031606a4018828b182e0b2c610c2cf1bfd305e1de8093081a1c1c602805d24bd062e03784ab0892122c3838c0505b61b4c6dc82cf0315304604b81a9004a4fba602c06f270603ac0798d7524de372a57fd39b1b312b6e03793830daa371c56bc1a9006223f252ad22d035236b408593a8923b10349d180748f2b49843904707894a4fe2228c06f27061b4c36a8dc31c5a025c22845c180de4e0c36986d51b8e114471844ad80de4e0c36986d51b9238cc228d2a7035111260e981d71b6648b46e7421d8da6062e9e5811380ba024c94493cc80df4e0c10e811301d203c4079806f03164f24728809519d60b9c252922083174964037c11301e603c410e818b08a201bc7468d611cad01be2289383043a044c07880eb01e6062c22486d3095a0b5c9df85c11d0a39f43068b01011e087408980bf08a2062c2e08e8501e64e0c25682d71cf603c40758449277e39f49cb87df109a1f4c1de805d00de0fd22e0c45106824e0c10e811301e203ac079818b089203a425686d512424fd425181f2895b11449c1821d022603c407580f3031611242568d6f1d0a48f473e860d0977382c742868b0d061b4c2f08e7b0b7e33a2256c6d5043a11441a0818b0d161a0c2f08c2115ae062c10e86d30daa308c61486451c4a091c5c64451843a044c07880f3031611449e48e8d1c4e025452a8ced1c91114608980eb01e62b6c0f944498d161a0c36986d51ca239fc75784bb06823a4c6118c291d5618343228ea31842129c9ab85e08317062c25293f9022603c40798e8d03e5062e08980f301d603c4074821d27061b547288e7f1aea12ec16d8341012a24740738115895607ca089c21d0316045408984ad048249e422892e504ba1122256c113022a122c98342e99c9a125c72b4113822a087436986d505d21c1c91185c102260d046118c290c921dca089c1150e0e488c0898e85095a3a02383c1150e0e0b9436992fe8e0f0454089870727123012383c70722a22bfc36a821d05d20d043ca8e2104ba2b5a57fc1150f2a4c3412e82e906821b5410e8ad68e0f0ba40898e7f1d2e045424593f70226125424d8ea30e0e3aaa3cac11509164fdc0c58e4305d21e5472447d9a6da4de23cac1150226062c24a849b1c9a1c1c72b42e9822a0ba491185c10ee612748a88e9c8ee7454475945c1822a488c0898eaf1d5612b624e940088a34a8472d42e9822a0664718849b27a638e20ccc48b2761045610e879503320ba41209279022a112634586830da62c1c58086450bc22bfa17ac0e507250ba690f8199843a0bd40cc84491cf5066617a819902261144047805d0f2a062c174934b271a032439b885f0fba1cd442e872d043a1b4c2568e7f1d0a4e5c73e809b247a12849f48d6e895b497417a44498682492a17ac2e9269638c4174934b022638d471681991c7a1144047805d0f2a062c9c680c90e7620fc406873710be1f7410e91510ada37da0ccc11308a2023c02e879503160ba49a5938d01921cdc42f87830eba1b4c17282f5033239fc25286610b62173c73d93931d0506661728113043a023c36a83411242066c0cc8011021e06ac136828d051e4f046cc8d751be64fdc02a80d301690bd6172934b0da638d425286610b62173c71893931c750ba608984510f2a023c02e82e9270e032439a87370e72217442f884d0e421e4c3ae87830ee611242568e7b043a044c13482f5270e114404786d30daa0d04611819b002209b414792db0b821bce9738e248b83044c228808f043a0d040cd80030216)) (q (ReplayFast.packedGroup 6 0x1bce037805d0de51d3e037805d245a1bce6de92871ba203c424e80c90e6a1ce442e884d0fc61f4c3798999281d1bce0378dd1093a36f407884a127d6372a2e0c4a927ed0a86060811300de017415080bb018a1124253940f071a0edc1e0922d1b8a36f46e38db90c0a00fc12e93ce8543044ca0280c1013601bc9c186d5054239246e38e1301e248b40d4825d023233a2150c11301821b4c04d93830d061b5434682a106ff48b4193c1a90066116c2538518854350140c5806f00ba37446de8db9259e1274078825d0542503c1e08dc5080e507c389800d04950a8603784a1094e24746e5418b8da601bc9c1805d09524edca078033078248246e28dbd1b8e36e46dd803f080e03c412e80770e4221743b7932c818301bc0d280c105424d2c10e922d1ac20304150934b043a1b5404b9383035204640858113131e48b49b7818b00ba0c9c6d68d971c660594048837f0192122c74492231d464544753437f80ba4932193c0c105424d2c10e86d5012e4e0c0d481190216044c4c7922d26de0174049832706fe0322193c06f034a4d2c1df805d0e7221343a683270c1a1702193c739109a1d3402e87768543062c379922d0542074c6d542a1822603040c593870de61b5404b9383035204644c7922d05422b5c72442a181824e1c089818b0de60c9c150837f892e126424687731d5d0a86993828d01261b5404b93830352046408592550356263c916805d01921cd439c885d109a1cb43a6837f0e9e4c7c0508d65054237523a7c09300ba032439a885d0f260a34a0b437f80ba36946c68ced1c050c9e1938ea083170304089806f034a062c9a5821d245a263c6b0936f043a1b5404b938303520464085922d257e01bc0d2805d06fe024c0648739109a1d341df874f0c1a1dde9cd8d9c8e9f01742e0d39b1b110efe6118db486ff01747198dad1b2e02440b2924e85d33934713860d1cb5062e08980c1270e2b6c341868b0bc24afc0378dd11b9236e42df818b185e0dfc687418b812601bc6de80f127e103060c593f70b82062c089806f27061b543798097245a49540d481ab02324c1417082e90182074c2248da51afa368c01e926f22a236c46ae8e97267a0a3c211934685d3044c0c585c10de6025c9169383131e1b540d48119260a0b84085940500ba0ba43bb8dff1b42361c70b809102ca055c3a4874f10ba20fc390873b077e03223bbc18b0da6195c0c5938305d2044c2e086f3012e48b44c786d50352046498282e10216501402e85b114aa097460292af0122086c3bb8ea5101e1ca43a883bf1b5a0c940ad43bf822612348a883be94ab044c72442e98b82384c089818b0b821bcc04b922d2706263c36a81a902324c14170810b280a0ba412e8c0519d630446d68a551b2d33ae369865699d336ac52a8d949823086c048805d0b623a9495784970eee36cc6cd880f064a059494f42e9822639349b48da505d2024c9464c059b1229546d145c18b822b6e916838c95af385c6d68d9704ba295619281652485263e9c1926f27910c8e36a8097270606a408c922d1c4e36246d183231bfd17060c5806f1b924fdc1de8495022601bc6de82c51b72097498282e11b76086c6e6805d08224f5c1fa44ada6e24e3471343bf980a386c6d78d991ca20c8e0b292d48317044c2558ceb00de12ac22484a5180a122c02e8dbd1b92372c6e382c501264e9a089c06f034a4e0c02e86d30daa062c0898dc31b523a1404b81a9264200cc08c8d9302ca0c8c04882cd0c1a39f422d8e7b091612842538c051cfe3a0420681d522bd0c8e089845105aa38b2089c18b27061b7c369811306464d2c16b85c1095a0874257809b08ae116c9f193f48647044c03793830da61b5419183bf0136116c6e3803303510efe191818b270e044c03781a527061bcc2e082d51d4250349168e331b46074c193c6d5012e4e0c0d48119021648b403781a500ba024c24c860d1bfe36246d18165064a05543a7883f0e760324075926f1acd0c8e0c59387022601bc9c1805d0da61b541df809b08ae116c22e803500660edc1e092091b8a37446dc92cf007e101c24e83fd0f9e1f443eb885d10be203c3e4870b0eee0f5c93d806f034a18bc2c6805d0d924a1c6dd821b255e4bdc00b8261064e0c8c26d923e877f062c341868d077e48b428a45c18daa304210ec06f2731044e089821d01ca037c0c5934b095a1b5406c938315ad1506048928c895b01bc0d293831b9637449df9316843b01bc08984ad01ca03640d293830da61b5410e85411b8e06a4018828b1c62183474a93bf1d2d12b607280d900de06949c186d30daa128c70784a71b963a8c0d4860d00620a2c71a421d8d06044c072806f27061a3425693bf043912b6037844903164e1c07280d9034a4e0c36986d5077e48b40d480310216046414584ad01d61704674860d24de35ca2e0c6830d16178471c8c1715b50efe03781a51ba2263c98b411381be03649c186d502260efc56b86f2877f01bc08983bf0892062c9c38a54877f039406c806f034a0efc253940d0b812956079848b01ca03649c1805d0da61b54379922d035200c40858119051638c47098dab1b2a02441928165252112b6245806f034a0174256809101921ce4426874d14aa183470b8dad19da365a52ac05d1b6a36746768e24895b122c07280d900ba01ac2568dff1b46) (q (ReplayFast.packedGroup 6 0x73c0478e271c6a38dc07a87dc8eef12ac2b9857500c2501437086df0da61b5415c8485123a0d043bb8e511aea0a3c5998b31087e2cba3bbc061039e023c24688311ad635dc07a80c90e7221343bb8d70906312341a080ff00c201940e7808f0daa03bc23280c910622cbc39a828f10ba36946ee87e302f2012c25983ff01052476a0281cf011e389c6b38e351c6e03b43eec48d01921ce4718884d0eef0ef4204925a895b0184a0281cf095a1ddc1a0821b11823aac24687dc918312b4023853f22fa1d3a3eec0ff011e395c07a80c90e6e217c3ae878304da0a3496192250356366c3e7c10f03291dde02380651c721dce29f874f0e9b061497d44ad8dc21b7c36a82b9090a12b41a087730e9a3944755828f0a7e2cc23b9c6e10dbe0ae436a8d6b1af214fc5988dd70e9e1dbe025917c8e9f1b8436e83b50fb11d3636a8465165e3034147853f1cad12b636a8d671c7238d429f84ac8e9350140e7808f00de34bc6a58d311a6a018407a848d0682086c064873710be1d743c1826d051a0a3c68d8d2b012a014491280f91a3e02d408781ab03291c260ed851288af18345fe418b8da61b545c88b8d087e2e2208ac11503be48740ed81158316026436a86d305aa0a2c013806f08ae349c08080e7022a37446dc8dc91b864d6434586830dbe17846e385bf0e12367c192874d17ca121437a84a31b9d115e0c584572692379222bc115270e1b540c586d301320b54145802726b24afc38487490c8e115c70b8dad1d4635cc077883088af1b7c9ac848501324d2416a86d30daa0a2c01384630d061a2c2f0826926e61d3c3b784571c111dbe36f8485064a36bc6ae8dab08ca301c2df837b196d1d3e9ac82690da61d343b78de30e9e386a3a6c6d30e9a2f3a3b7c6d30b7e3a5c6b8874f88ca2eec3228bbe8e9b2f7c21f8bb88e931a0c34685190e131b540c586d301320b541458031004e4d2423186f382f20582323c1090c0b128c07341158316045436982d50cb91706077928c8977005c9d08730895b11946068cab06f62ed2231c06f1a55116e96280a483171a2c34186d30daa062c22d9399039e39f47058e2d1d0a18342f08e7b097616fc0c98c2c88b7116c6e193ff0891116e9ff93c288af04041d78451830a083496080808317062c1c64241948e0dd452e418b831609049cc832702f2019c150437f8c1a30ca193c06f0d161a0c36986d51a5e34ec6a38d57068218342f093f31a850a860b0801d2629090608a93f88317019c0ab928700de34c47198dff00c2062c71e849902f20a8406482411b760c8e1918e38854338cc71e84991bfe018439c884d0fa60a82120d151048238d2191ce3d0d161a0c71885e1182e4e1217ac17501010a8671883bd182e0ff20c5c06f1a62019c0bc93f91c661c1c71a848d1bfe01840378d3102ae4a1c255818b019209060778d67043b011c97d418b9c6638c41de8dbb1c7214fc246806f1a624a1c39b885f0fba111422f84651c5e359c02692fa82af055c16582c91c15055e6108e2c8227399c061c53f1ce1030616d830480df1b549c180c124e203049c186d30daa055c04d806f035200cc17a845a80df030403793830daa030c93a8dba8187044c0378dbd1b7209740ab8dc70316031405d80c30182069402e868b0d06087412085e1259e2b6455b92af24ce1c4c91e840d1b95087606086d305ce4eea0abc0c127061b4c36a8157012e06a401892a50daa055c04b9383035200740188113018201bc0d2821d05d249bc9338b75046e375a10ed21f0181055e06093830daa49d406093830daa055a0c5c0c1043a49e40c5421d864603020c5c21d01364e0c36986d5031606a4019845b01ca0a820c5c21d02260304037805d0d161a0c6dc8dc71b7a0974161818b0482178424e85bf27162304939421d81824e0c36a927101820874191c32326ce263a191c0f1018201bc633421d81824e0c36a821d057e0e4a10ec0c127061b4c36a821d012e06a401892a50646044c060806f034a017403586d5064e0904174849d09324b9432386491c62097456f826b23650c9e191848b260e0302191c0c105420b7c1918091012638ca191c06f034a044c060821d05420b7c17382e904820174064873510ba1c84191860d0e12385a150c6d527060e4c060421d822603041b7806f1b7a37246dc821d09161264231421d84ba01bc6e4809301824e0c36a927302af4ef410e4113a4b20306037938300ba1b4c36a81130182370c6d48097245a06a44c780310066042c08c81571cfa116c22c8e7b01ca122c25484a1094e1174228828b273e3a0404881d50e9a03220abc06f0182370c36a8097270606a40128031034a055c705934b1c5a18348928e8482af024c03780c11b52370c36a8097270606a408c8d9302ca49540d58113131e4c8472192d50e46217c397815703aa3a04747926f1ade1194051415782260304721806f1b52370c36a8097270606a408c8d9302ca263c96a872110ba1d24085805d02ad0306089806f2706017436980c101360a849a584ad0b820c9c05d80c50892129c2b9940f08ae0e341db83c108ba48b46e386050b020fd46e587cf22c61dba193c6d3013601bc9c186830daa1a34193837f1b8d0c9e369809b27061a0c36a868d0e9e0c9c379474d80ba1cd439c885d109a1f8c3a6876f15fe36ba3b7c40d0969) (ReplayFast.packedGroup 6 0x62e15d815781f60c12040c08100d2030c91686830d1a23f4018826d2411044e01983ee8103030c04b86d503b206a401880810da61b5493d40818daa030c04b81d903520074012810500de055c04081131a75020636a809703b206a4085801d004a00c492a810524de06240d2922d0dbe062c22b808102c607ec174844903e6454c243823d071a37ba0f9c1f30dbe12141c68e331d5236b47518d730122074c0aa849301de4a5a224c6d5012e06a408580250312069491686df05b61c1c0738485091612ac22483271c6636b47518d7301221702193c3270fb10ba61748da688af01bc69c418b820a0ebc8bd87d900de1b7c6978d471a4634c4192843f0c1a062c6ab870709090efe715860d1cf10e363ec83bf087e062c1928dff0c1a3892193c43f03150ba61928e088317062c5cd426d83ca144a0f9c05f00c23682061c26d0186397c06181f2822702040c28e5e8187115c061806905d20c9c2568113071a39e2089c2e50fb24c4c08944ad81fe19ec34186dd030a022404092c10422083419e81df0d7e10bc2c3432785d203fc061832700d21b8436e83b5030a0224040801f00d219ec34186dd067247fc12b446180d24ce2174c0c326960ba423080c285d301bc6a382e91aad11860378461044634aa230c2e524f9115e061934b064e01a4715806f1a6203fc7198e270dc21b7c0c2876f01020ad40248047258201346c48d671bae38bc24381ad08ce28fa1c6c4571ccd0c9e061806926960c9c37092150dbe11841c682ba88c3041416b8302864f041416b832706090e360239315071911460ed80e686ff00d41f7432780de0ebc69c432382be1452144c0c90e7620fc40685668187030c136cdc100de349c3b78db68187030c0f98e5e843b01348a741f380de34ec3b78de483330b84330411580ca012c04240c3811e045403781cf280a030c0cc81df22a207cc6a38e171c9a3aa47518061092603d4064873510ba1f8c10e883101fe01941068215258215d4136421d80de351c37086dd064e0ed20f9c0c3022a06648a8855f280a073c04786c903e6087424c845106460a243a7853d06fe2e8c7048e6b0c0610fc03080f5131e1b6c39a886310ba21943f18813230212d42bd84091cc90dfe36a8bff18d60dec5d24289822a030c0cc81df22a207cc10e845106461264a0281cf011e01bc36a828906fe34bc9068e1b00ca03fc0c2820d042a4b042ba808307fe12e43f587bb0e7e263c492837313410dfe04781cf022a5014061819922a207cc0ef821d08a20c8c1bf80610932454494280c90e7221343e9806f22a2352c03084991a860ef42df83f70812353a144c46105110c8e1918e408317062c1b98bbe88a30454061819922a207cc10e84511c56115e36986d50682115a228d15103be0874174837f81fe0194228421da80a073c0478e5b1c4a3abc030848d01ea032439b885f0eba1e0c10e8e7900de11846ab426d81060ffc25c421d80de355c07f81cf011e38f49b0821b04da0a341478d7b258648940d587cf1b3907ce36e9151280a073c04786e1072a0ed4256849903e60c8c144818500ca08743b7818501fe019404c86e10dbe1b4c36a874c8513026403786d30daa34bc942806101924a2c39a828d10ba0a243c9822525da0be20f9d4050dba1b841da84ad03e60ba43b78dd522a20ba43b7818500ca0e540e7808f043a01846eb929d1be50ba603786d30daa34c41a0837e83e71b4c36a82e9269a30ca0ccc19900de351c6f7876f1ccd06660cc806f03e61d246a88e7108c303fc03280990da61b540c2876f08c202020ccc11500de1b8436e83b50332351c193c76f1bdd066636e81150dc20ed4061806f03e612b42b18d2f1c42019429f86f512f20c9c0cc4563895a0c8c03081990fba01bc8ac8d510dea2c1c9aa92ec833312641918099280a073c04786e10dbe1b4c36a819901ba03442b181850ede1d3615e8289003e02022b1c06f22b2354497780c90e7620fc406856c895b01bc6ab876f1bf90c8e04c806f0da61b5469a80ff030a1dbc1918461803e011c9658288864701bc9358d3483e7045403783231a5e07cc3bb4327808e1d32191c0c3022a0c8c19381f30959066604c86e10dbe1b4c36a9265050d030e08a806f0dc21b7c36986d50ac6026417082870516007c0138225057a06640618d470e9a399a0ccc6d30ac60b8498040c38dbe1b8408a86d30ac6026417086d5050e0a2c11282bd01f2009c00f9405039e023c0cc80e7094a12ac959877308c21d34061874e88c31b5417086d301320a2c112806f1a5e456494292ed279611823b9c06f1a6a1dcc72b45638da6158c39ec0e32701158e08a9405039e023c037873d1a8e385c719806104360d042b1804722fa399a418c1851ccd158e7198e4d0dc21b7c36a82b91ae60a3c0768b3104da2cdc3c1885f0e6e03242b18ea722a23a8c2478e948e7b1cf40f9d15103e51f76023917c8f0f1cec06447498a7e1f6239ec1150e921cf46ff83410f0e011c8be8e088f0f380c6ff8e1b0dc21b7c36a82b9090a3594232828f165d1dde4608e208e7b04543a49405039e023c03084ad095615cc3bb80470fba0d0410d891d051a20c4136917d0f0e203c39e8e6b131f1234971491d808e025407f80650d161a0c36f86d3258602e40fe8481010610b42ee8656906345f472047dda80a))))) (q (q (q (ReplayFast.packedGroup 6 0x133a6d3c4dd0a0511fe156847e9b4b20ec40285429b430b6408283a505fd367e0f383909b3b04241824d9b89263e126ccc06703ce039a6cbc5810429365603a8d93a68a028a6c6c11702ee05120f4c1e902c1362602c83ee9b0f18ec3144d7d8c5222ba6bdc1e705b20e841c4445180ce11426bcc58b0b5935de1d282d9244d35d616692bc9ae3160410940c386820b2c06187811ade004413943a7874e1bba6b7c341039e06526b5c2d906090e1e1c380e69acb0b640f586469a9707ac6a54d618cbe19746aec5950c51355e26e87ac9aab0ee41fa46f383ce019c3794d51895633b26a7c01507e9352e17391889a8f16542ee4d43861a0d0a69fc469014534ee3909281056d34e601a823c9a6b0c6c3ce87bf072d34c68cb823c9a5f4ba4695d1a3002d0c9e07c832685630ac415786ee9a4f4b7c4304d23806a0faa68fc8190de21c849ae8077000e0fd268dc819278d33b6173865e99d713cc09c4ce983020cca633c21b0f0209cc19f8388985f4bac03b4aff81e2108c57f4c2d8e221e6a611c04b24d530861dc83f688ff11fc05c4c17822e058215bc1cd02224ba2159c2b70dda0aca608c237045218a2606c63b0ddd301e8cd85ac980b03f423e80b897fb18f415c4bdf87460cca5e7c107041d2eee36d87c507312e8e1e283c30d2d2cde0e88818960f1af419a4aff892612d256dc2e707212b6694092e895af0c6c19487a70f352ade07f8a5582fe012493549a18eea468c0ad432789a20c9c26642f5809e070c17a49998222056a22dc08d08b5263e03092368df71b2c37d49798d464c62492c62d2321247604993d08e27018c38948fd81224d0a460c0f3282915b624f856c90e3125c954486d811a4d1a435c6cb225921a634c91ac90cf178c8db486580aa46d242fc6d523812176082917090ab02349ed484d8da24b82425c6d12639212636591f09087108c8d4407780ba01da039c05d00e501e602e807880eb017403a407b80ba01ea30ac6cd0c29184e36686128c231b3430845478d9e151a2a1c6cf0a85065604781948493018412440a5811a0292137c09104dd065e04781968337023c0cd43f980c60fe21fbc06307ed028604680a0888f024c22343f580c60fd21fec06307f90fee03183fa849f0184127424b80c2092a126c0610499056e02f815a82b3017c0ac415580be0552222c0930889028e04680a284e70244139444b8126112a37bc6cb0ded0d0e36883428a931b3c2a445458d9e1512420c6cf22610d263688348868f1b441a343458da20d1237cc6cb0df11bf636586fc84e30244138483f8d32464a064c067019111860bd846090772154424482b90aa20aa3d5c8550f55207e42a881e906b2194425478b90ca1e2a386c84d0e191fee42687fa8e8b21343a2481990ba4e3a3edc85d10751f1e42e87da8f8b1f1c3e247b78f8e1eda3d2c7c70f491e463e387908eff1f1c3bf476b8f8e1daa3acc7c70eb1205e40c8816900f206440347f590321fd23b4c8190ed120be4218834905b210c416482190862082388c8710e2108864388220904f21c4417481190e2209a3ddc7bb10211ffe3dd87fe8fd71eec3f547cd8f761f32407c80f1081203641f880c8ffb20fc3fe470b90be1c2a3e5c85f0f951b6e43686da90c721ac36d484b90c61b6a422c8690db51db643386da8cef212c33b4711908a19da110c76d0441005e38880168e1b1c3400b470b8e16005a418c061245d1f8607b804724d51f7603488fc8fb3019498a47d38d5648023e7c6ad24091e5e04c91c88d8f1a6436347938d32460a3c7c055237d1e0e34c91848eef041c8ba44538136114a05cc0950171115604d845488b3026c22c46258da6189212bc06904ad0956034825484b301a412c428b81320a2a141c09905050a1604c8284850f02641434773813244fa1acc6d506b11afe34c86be8a0b1a6c28246298da618a20b0c06702c1020e03280828113019404440b7812a02da05ac0950169142634d85088a071a6c28145078d36141a313c6d30c4d18ae369862a8c471b4c311408580ca0212360c6990d811b1634c86c48d871a64361435f8daa0d7a1adc6d506b50d5e36a83568ebb025c89341a3812e068a0d0c0970341069e04b81a683e710f40f9475b809645aa3a7c10322ed096e034825a8e9b01bc6a7474980de352a39fc06f1a8d1cee0378d428e7301bc69f473780de34d239ac06f1a611cbe0378d1e8e4b01bc68d470780de3552379c2e726211b2603380472629170603381db02f605822b1c1db00ce05cc92344ad8b3600da224c725109a1e5c17c43bf90861e3a1c6c0f125a90c9e23f915c85eb03e404a80b7016a083417a863f06ce0ad217ac0f9012a02dc05a820f041a18fc157915485d3019c0ed86f2854318fc15a426d80ce076c0bc82a084a71c0c1b3913483e7496404041a98f761f82064c04905e9030e42e875a8103032473380810192397a040c0c3019207640c481a501024d2c36a809703520094018825305ca0efa040c0c303121a0c91680c9034a1b7404086e1076a076493786df0d1a0ba4193848522a2144a064c0810186025c03786d503b206a4012801d25fa351c69d809303b249540dd81ab24de48b40378d351a464bbc68d8d1f058a017c0e9804103e60284397885f0e6e263c0648d4b092e45446a841f380de0a3414793271a61) (ReplayFast.packedGroup 6 0x158c43f490b865e0cac46d8929005603540b080d7071205ec485490f860a0aca2e4c5c90d2d242e48588b7012e25dc0c8902292170354065924d0dfe084a197c929065e0cac494890f0e02242a1a4c6d11a4e0d2249fc23d0575243e06a802b02c2243c195899e9217242c1bd89aa921f0cc492648e3908a20842d3432f865e243c1b988e2926725f41bd88f2925f0ae406b80cb060922b600d802d047922960c8897090ff025404b8f6e8c0f1b4491745658c5e264a195c0d511b624a406b8563065622ac2b2839301aa00ac4798e8102c225ac04a86070412255c38ecfdd035a3dda303c097205e08244ab4565925223cc0a8893d12650cae06a802b0ac63a0446d892901ae025c4568389065622844718191121e0dcc2e09022865700ac06a816102c61c74195832f86e24962195c151065606442a886a30626026c04a808b0132025c6e283451f4e40747aa87b30f6a01043d58807127a0cbc497887f23160b2426b85211dbe151449f80eb00ea125c2b2927e86571a8c18986d10136026445488a509ae15341b8832b0f521ec442388352236162431686071af91c76351831302a23e9445283710e393e9601585c1249522b606a802b02c208244564959a3aa21d2456c02b0ac63a0446d892902a2025404b85c1115a256482b923e92b300ac0a88e810b8222b44ac86a3062606440a8925b00561704740837b249614744b448ad914222b4454851d1f4a30461b78c109f4b1a8c189871c92b3025c4568959032204dc7d2471d86561adc38e885aa4b70d148ea87b2a4b30dec49f525589a21212927c30d23b947ae2b0854492d70dec4be493b807601d49a2885491b724a401580d502c2054449d88da92af255c28e896a92bf257c28e897e927707ec49d5099812a025c376924ea0af23c428e88f49277241c49e893a9823026404b9029213a0d0485c493d8d460c4c1b891ea91b700ac06a816102f624a406b92550dda1b9c1b583690712026c00d8099249a242c49e88db06e2426413589971822415a92ac095012e493e2b181c8a49b1ab4361483b907621d272dce5b0ed93a5e74b84f6a497025404b923ea48f207441a866b0b51490e35687010d853dbe8118f6f035a3f3a91fcfd7205206b47b9523d85ae488291bc053017148ce3ce8320a45f18cc135886125be0d0a118c23104661a5a911c697046646c2910c22304a93a8e751836b016d487e24c83bd0b7e0ff290ec5bf07f5483604984971031481616781d7257947fe0b48158a3e31a9437c51c9820a47060ee80e6a36f0ebc18051b5820a46ce0ef80e6a35b08941414c2381fe308a644c5ef191146a631b919c90df21bc4275193a2761ad28c8c0670a2d46262c685aca30b1a8c359518388ca117c79c518191f244826e5cdcb07e945ee7a081691e5145de315863b08a545d637f86ad1f130ccc3614f81820e03e479f4d9b9b363e2424c8f809b3712346cd517180aa052a8b5c1cd022206528b4c81710c5458e079848d224933ae0228cea8c9f1834327515f81320b7c07351598c7618928aac0f3084601d28a9c41d229f13cc2984743883a13cc3a18074a27f04340888f2a8e871d0c09c51358b0215ca898c125240d44b60ee8390a2571efc1cc512783ba03441c8512580be493a815c05904793f6602c80369f0b034c068865c81570bf41b3863f01560ae27bac49d0b6a0fda72ac1e306a639523cbc3530f2d3c46309836f04d20d5a183c0fb01710c0618380d106013bfe8e787c09d670dec890912b0f3d3ac6123907c9d5f162c2d44eab9022206a0a7c7010ddd05260a7801d02913aa616f83909d4f0cc43614ea5863e0fc633985ac87cf0f9c01083f09d4703f405c4ea186163a763d2831a9d2f1fd44314e958ac2152c2bd4e938c5e387a747c6730b4d3a363f7881d0b4e19c427b434786e60d1a744c6430ded3a1e38185869d0b0c2c1ba832a9d07211441786149d0313742824789904e1e2273fc7b3239e45b273ec27d06b939ee1b783589cf31da44314e718792140a733c5610a8d399604780931c1e135c72fc8051cb71fc427c4e578d3e1ada72ac2df071d394642886b69c93392418e4e4d8286141a70bc5571c2d392633486b69c8712bc2bc4e4186c61bba707c54d1c1d2aa655483989c7b08040f880e69c7704fc2824e37826e06da71ac82f108938c696f87649c5f09f43124e2d8db6198c35b4e2b91f21aca713c27d06ad389618683489c4308941424e1f812602447094e1b91f21ada70bc08f011a06d2709c58d0c29383e26b85489c170b7c1a9930a9c0701843eb92b724764af4006824a9bff024c24c88189bfb0254a0c4df780a602da6f9d277280e0f042444def80aa08f26b8c1071ae1379696887d09bc7098c1de84131bbb0fdc3ca80769b9f373c77b82d31dfd18160ef81070c0921c602f8871234a056a6ebc03f01e2098c20f80769bab16543114dcf858e0b147884dcd807e101c1fb8dcb8f2a01d26e2d02b1fb206b47ba4dc3808e02da6e0c1e1023e06826dec63f090d36de026916882ab074c19281549b6b03bc0218469014936ce07284cc855b041415692aa9b63076c1d282149b5f042418144ad8b3a12b22cfc59f0d2d0ab691281c3009e0ab40a7869b075936b616c83909b570b641d08d9c9b5336a41d6c3b3075a1bba6d4c1c722ba0c1418380e50166)) (q (ReplayFast.packedGroup 6 0x407e09984fe9a6b0c2c69a4dcd8772373280ec06920793bc603480650812108c778501b80ce145280acc2d0635404e467831a9fef1ab47f94ed580d2019c0328ff71daa05ac7ca4ff780d201940b481671d813fce033895b89ba1452477c95b048e23ba7e6d19101be036c2b949a19342093a7d2c0250032052a7ccc7c510f1229e06e80cd0609220645388809d873f3476182611f793e5e46d916c9f2309748254f6f807e101c4364f638032009c11e4f5381be0334268493f8dd624fa7a6c7270faa10341fa800700e91c4e389824a9d4b0d8c1ac4e8f8772100c1fa4dc585a2092a617c4b3185e1f9a6bec04701ee020a693c47718230f042294999a40649f24c9c3650ddd066e29f819a931b07344cc498580be075499a497d8592093a4bac1d302b525ae07b808492d3161c8c8912e9103220409b888a914f04bc09988a692bf01a412a802d01cd2006428881d0b4d06d640081b492af1b541b086ee91e718d447949438e0646aa27dc3d1128613ec33886750b5a2546467831c92871fcc3fb88210f4a3a92499c673063d24a62c685a691ff199c334896a91e70f3c2f785a691e307748af48ed8d3e1aca473c67109da16b246cd1cf103e3a3c18e48c58dca113424248b5806e447c282813d02760832451c54b0ac2150a360c36b0c7e02cc15c4113803a044a29ec09b013235720b6c6c102da14f4451481189aa45022b2ceed20fe101c840453d8e02241c2b2853d0d8515964c685651022206c7574811931a264c2c986a9118a091c40885c50c8a269a451c5fb114522ae83a90830c1a4232451c6c101ae00b493e816d120e23144c6824721151b060b685e3114622ac36088c5131a17ac4cf48ab914623144c685eb0d5a267a452c701107d228e45286ab114522962f1816d0d82228e11b899e8d831c0436048a18eda15ee8e7831a85270a4c494453d81b2035c04d80990d0a1aac29e4293852615ec4cf4607805a49f22bdc16d24850d268b4857a8527241c195816d11b20d2430388b512ea035c04a8099005a025c2a8819106261b4480d8f531fe60a4c36d87b7068a0c9493e9018911f026c04a802f003618ec4a848838fea13da303c20313090d2646c83490c0e220c0fd83491169220e368888f1156220c2a588a12295223e3688095012e0da40e4812b111e152c31b924e911f223c43f914a91432144435c6371069181e2ba88a106d221aa1a4c8d90da2229404c80970aae25f41a4863711e21b6c3b588f30322137430388a3203e09ac47f48a38d36025404c80971eb6407c04f828f11da408431d83ac8c0f155c29388e70f5a23b404f81b4869325f42ab857511b21b4431b86db106a1edc42883492242255c0c8884b12d10d260b688d9069215d419580d901ae035404d809909ba15cc28991870d5e14f632f862a8693155c36886370db61edc18981ab0aea0d2445183451822149c29e43498c6e0c4c135860706920644499453d8356025404b895f1286137445187ad0a7a3d4a4bec8d90aae14744be87f5026e13e433389ab8d6e25fe919885092fb1b4431b886290ff21443ce916c82db05b443f88d892a3121c24284c307d9248e18e87a510b61ada47ac5a9119f20843d048cb861604bc18e48b786160c720b6c16d12512236357851490d71b4431b88f5111a45b43d286db0a9623ca29ec09f12a10cbe1bd886a846f17c4462416d865605b414683af046e0cbc45b42378a7a08dc1048338846f0e8c1d780d7005a49f41468095003608dc467897d1196248a4bec6d111ea18dc2ab8977a3324ca2491c28d003600b411b80991245253e6b0862691a321443ce9328919f0a3400d802d046e035c93e80950132228445b892311970d047b1828f209922be2c685a8914b035c06a809b07260202451c8a5115d14f60fd833882db1c040b683690746080c451809b06d20e8c0408203075e1c0434c8095012e1bbc0e4862d025614f443f88cb119e2344368916d0a96466243fc01b005a08f443f453d8c5a0c2c00d802d051a08dc18e87a512ea1b3c29e86da8c2310fc3084923a08a3fdc19290368a7b026c04c854f0a96248c4a7863b116e25fc29e826b209122a604a802b0036025c45448e18a3e22ee26b84f89147238447a830d111a0c743d288a29153052c0e448a38da2026c04086990dde23cc3168976911b025404b8885825607220b6c33102da00ac00d81451d0105b6198875702da2384478830d063a1e8c3b488a10ab606cc0c888f28eaf1d5c097813711191d5e4418133115105b606b802d24fa0cac44288a306260c743d187570662220c015801b028a032c9358099012e0e8c0b68d271355221601583310036051406b802d24fa032c935832b12fa221445d830b063a1e8c3ab83af074605b46938f9504ba3e62693cd7d02d20c947e3416d82da3b1c1928ec092fb00ac198801b028a0cac06b802d24fa0cc44be80cb003649ac19580d701aa026404b83931a4e26ae4d58f9c9a4f025c6be83251a4e24ca6becec702d23f72693c1911f4126ae7cb83411f2125f61898097111e0c740c8879b1f223e8496f8325068925de2a586da92e310fc30a496b89f2242e18e88db8f4a1fda45bc0950132025c7a69013051e405243fc09501320ebc159432f803600b411b432b81ae035446d832b065e242c1c9802b01aa05840bd9243116e) (q (ReplayFast.packedGroup 6 0x15347324d7183be35c223fc0fd08fd215607588549b73023c0498dc91b8e02446dd934b1b724edc6e8868b0d06484a949c6d5034e00cc369925301c6501c0f18080a51f07947ff528b8dfe49324b5c04712d549d619892428ebb07943ae477385ba1dca70fce1f0c7a0234316809111ae0a643c889730d9e1b6a937c5bf0009498e04780911c49387e70f8990a4bb12ac17080e6a42716fc2f0898aa41b474418e4e1f8d9a18b471a8e1ea3f3088c93e51ab8bd218dc757519985ae09626e5c031003a08f2000d41d0002003c6e5517780620d7c93a8356a213088c12b5105a2ee1892865c0f1000942461dc83f88e2712a4170861f0cb500160028712a0db07ac2b9497d843625f2834c05502993c961e991889d9b18bc31a8cb88e3b1c748174ecb94020f4c50448679d96219a42fd1b1053a217a421cecb1e4a210c7934ecb9d963b32832d24502b1370e07b8dc2a09f03bc249845aa08f15448fc501d8d2e2e8c80bc599006d404634f92130ded40361c9839106c246c2805c103085e020a7ffc127240d3fe625385729eff18ec2cd844f0c45196635785d68caf195c07286589efb09f415a4f7b858a03d49a74f79882a11a402180ef091e0ee474787d1256e1f2c3f383d70a3e12ca7a9c3b9091e36d43988f49a56e0fd2778c04d085a020a76dc20f12860832768c6350b4d3a8e350858b10021ad26e2c6352279037e2df8dc480b7019c1ff80df00b63a8c208840d201e3d4c033805b01be3a8c208840d201e49bc2c090109d47019c0328edd0812498c76d4b07837a02da43ec54d09ae13da2bfc12b1d01016e06f805b082210348d58f6320d9016e1ff80df00b6100c204806524c63a8c78a405b81b601942bf8b07021a3b4406f91ab1e46123c43e8f0d00b603741c8487d80ca01a47788ef280b701a40328ef300b60ebc1d18efb1e1a0b0c07a832503a621f49484ed180ca037c2bf83ff01b603340b18ed11e2e10047918f4924ba08527a4c12b1ea6142494b4ef1864a240a768c3ff1d4715fc0958e8123312c1e8d59108864f0434974415583aa4ba206fd28b01be0ffc882925d1ea5037e94780df1ec6413a06fc3ff252615fc94580650e76055406f8f631da108ee1d88b0682ab08ec0b280f1251e00f41ff83271de20e34390872325024b447b181551ef6108c7be4155805200640aa845d07d50c9e095802900320c9c3cbce8107d10c9e1938f6320d10c9e238845d02ca03c401e80730e421c8c94092d11ec6407416181550eee0c9a0aac027014602940d6828d051e055480b8797208d0c9e02d8f7f1ef20754906423b81e200f4032873b07fe01a40338019004e3ffc806825d084605ac80580730e464b4406f8f4921961174052828d04763fe206fd09101be033400c832708fa3a8a0aac0671ff241940868154a5274a2c94991aba4ba46aa94bc2091103080c4405293a526108c20e90f2a52743d420c9102a51f0ebc45341c7838e1bba834d069209d4a2e032857f1e3a4a2c273806509e63c4c1ff9198a51704ac740896285eb01040d68138855b0ab491282a505e94a2603492878d5e1772942c6af0a3149fe42b86b8a4f7159c3ddc7bb0ea51c5638a84b6a4f31c6c35c527586ca068a938c7a5064115fe2bf926f8abe46428f2c6b523ca0c72932c0f104ba0b0c40c91250e42000c0395113881e106c7895109a4ca44168828411081a435a882d0c921ff108c8635093a12643d421390f8a127107420f910a9e3f101c209841122013b2e208840d0826445274dc02500320dac0a2457f9e3e3a6c208840d1d963f342bf926324de435a833c21b131d3a2e31b83210e7f233c2d7457f87fe101c2088e8b0afe1cfc8334e8ba1223a2a39fc411080e01bc1ff86ef0e7e160487f50678822104c203840d07fe445487d909323313a6e7658f1f004e3a6c88284231bde419a882cecd07fe49c48644e9b9d963f3478f85811d3543de16492c6a197037c06684cc8e7f037c066873ea0d3097480e4e9b8afe01bc1ff80df019a44248658e9b083a108c87b910524de41a22bfc57f081a10442c18585222515fe93a90c92196108c2bf90c6a4eb1bfc38183349e3f3b2c1ff806524c6219c932927524e23c7a93ad26500ca219c1ff927524e23c9a93ad26500ca219c1ff840924e23c92939c86f267549c60c090931f4949be0c08025003207140a2526580ca3c1478484091e0d498e7e6925d8b02464278ccf1f08063c62849c5df1fee17e2848c02900321a6c1f650698dde1cfe23d84cc83e707cc39f48bb8a9a22ea7f4c66906393f964288fb78f3a22da778c06921263bc48484ed1a0d2108c8334ecd9d9a108c212910a9d9b440c21391069d973b340328ecb1da23f942118fe69da33b347f4858123553b3676683ff1da23d4c2068f631f6d3b467668411081a3fc42c08fee9d9b0194768925d07fe3d4c766525d80ca1604766cecf08123b3292dc7d5256e468c95e800b25d149663d0837d04cd49462c6862f0b51492e34886850a2948be2c585a69fe70b3ca0445df8d5e3fca2edc5df0d0a176a8eac411219946ae1ff8f52a33300a400c83eca2d31a7c37b50578c7e02cc244504d87fe17fa824c1cd24a14116428903d8f3a0c6a43fc87f0d7140de31b85ae800b00540028ddc91df152c37d48bf91de22fa811c72124c20fd26f2cde50145) (ReplayFast.packedGroup 6 0x50ea3f6c54d0fd95106a198356a87f1a7c35186a117c950f61b2942d03ba0d62a1dc35906b60264a195439812e02641ad54378196035410a5435833e339aa19c315062e00daa18c097012a07228b1c09322c550be2a58cf4a85b072407c8214a8571b3c3668cf09c5b216c71654298cde19a470d5373a6e6121a899c86123ae44caa13c3c108a9509634f8922a84710fc30a53e182564f8294ed29d0a8950862aa921ca3e3478c5074f118b26191478891f093eb14ac29391e313e94ed613493b4a697135433a934aa83f06241ac53e789aa140a30ac54b0d9a21848eb8845105e158473388a3031219c433386150df609a49f3534ba696141a5dbcbcd0a9e2edaa0ec1890a911e36980878ca8331b2c3678cf2910b1db442291cf077e0c7c14c809d1109505e3b691cf282b4e845f354138f7e0e6aa08cdc917cd50362a9854b1989407636a8037062a4072a05c3c108b14c1e26e9306a80b17bc64554038d3e1a8c5f554018c6e2de29f0d3e10cc619bc49153f1a67640f689e88510ce640f2652c6692025320e02780b4942715542a58ca487e32dac31b83f10a0a1eb409f8c830a5a284a1f8d3f10d6e04ac4288507103a1e741e483f0a7ff04fc28453fb8c6e2df2738ce710b594fe64678eaea7ef155c0d953f38c6e3a829f8c9ab1a014fbe0388170a7db02bc1f2848899cf46c41ac82df050932ce659854b0aaa32aa659ccb30a9e339a2bcc4b10af14fae842825d1e0d4fa6538854b14e54f9e1b7835a95fb4bb457e441b8842106c20790f2a7b71a4c1ab520da39e207c18f93db0b5906de185812f241a06da9f2c05707d54f8e09588b6a7c3386c95fc76d0cd24afa9efc3c902564f769d38dd0a7b70f240958506a7af23d41904a318aba28c29e9c12b0a094f4602c80550a0d39ee8fb81891cf54476177911ca79f473c9d053cb9782152c5e153c996aa152c5ab4a8da792152c2a88a8ca793330c2ab8a8a9a6b0dd469a48838c5e464c49448239106208a54bc55b152d4f1e8cd8928a78b153490e53c3901e1f5a1f8c3f106351c5e9e18cf316fa345468186cf0c6e147438b53c38a9a154c67153c18a360f4427b4a978a9a154c54b49938daa264a9dfc05907d918ce31988629ca30c2c4238e50a77b0f4c74648e791ce45029dbc51d24394c562a6855319cd3eee09993149f6b3eac7dd85bf1f694ed60c4835aa76703e405a53b18cf219f42eb4e1384d2384a9d6c55314a14ea618586a90e214e9e4678320a74b17c457d53a381c20832822d38122411d6618590450d6d13d635b8851103a1e746e884f5064105be3fb875902dd4e4e3509392a7430c2c18d539f89e63742938d2710db53a8675086daa73b12a40734b4f8c6e18d45a752e5a5ca1782541c51d026e4c5253fca83273a29fc2aa8a8ca73b155c2ae8c96950715642a9855b15054e6e02880b6a7330dd45dd53978a3a4c5647f9314a72b0dd498553938bca1ad29c8c7a30f4a1fd436d866d09f94e3e31a8ea2a71b10c40268438a71707640ee835aa7130d5c0f181a2a70f1b349c2c58d0c5e4e0e8cd85a8a7030c2c822537f81620ae29bdc6af0d2d390636a8e40a6f3158c28b5375894213429b9d407094212229b8c0e307214dbe333879ea6db23643b64e4d87ca39329b4c367029d4d9e419881f1251251e02d8946a6c30dd49625359806200cc14580e5280d4c7607080e326394d5e0f1838ea69f00cc010814aa69b07249a5c12b0639131626280e6a69304cc18e53478d321bfc3774e138c5e384a9a1c5f1162d4cf635383750df14ce60f680e6a66304ac0c481c8a65b1994359532b8d5e143a992c6af0bc1493e368924ea64313f498fc7f5104537ae6f5916ca63b0a2c01a9406a5874b0c43a4c2d861630b445b46858d221a14287531983c24c5e08f81a2a62b1adc94fc8510f3a1fbc94f5313820e1342986d0450d714c2e38c88b6a5671b2c9594fe9906a1db442891cf1fd21ad2983c6ad0a1d4c1635585d6a603473c19052ff8f360c6a97ec137026626d297dc4d711454be609b92f0a5ef00dc18b886789ca1a5a421c86710851fb626b8e0f0fda13da979ce8d10a14bc645b8eff07354bbe2c692ed8be244f28fec13123f94b9e010823ca5cb19e437752e3804e037414552e185fa0af20a7c699029d134e26986b8a5b738948efd1df265121be43786b6a5ab130c2c352cf80b21222966c4c525970f8424452c78f4a0c727f2cfe522414b165549120a587214c99d52c1955604dc66e52bfa39e0c7295dc1d901cd4ace41a885126753a0e3668e82a5631b2c41a885111d94abe16a8304a55b214435952ab89fe236c19052a98bc217ea953c11902994a960ec8212a543089411e52978d9a18bc94b529f89f24a7633a831ca52f1634741521d8d961a7c70d48f991f21ae2902c3351cd930be0798c2e9d671a9c7594de3892a378a4bcc6d112f13a8e2f28ea2927f1ba449f4f4d81e63d32156c6df0559424e030920490e307544384f258c5e3c927bec63d1ef936c60828db085eb043c17a4f1f9e3e424a470c54d11c1066e0e8819aa427127490e4c898bca322269fc0ef1a7d472616c91c89ccf152c73348fd859623f28f7c15123dd15b60eb856c90db00ec436422d845a095a7fcc1e51ff146260f281a29ccb0b6c8b34dd18c5e46226e4c3751091371e0f58ada9b77)))) (q (q (ReplayFast.packedGroup 6 0x2bd631b87169383110430989c10c5e152c90e49c186ee18bc220854b0c264f8474048e789ae21be428884f100644a473d8544904f1a7c4374441a802184c2208cf30d3e4fc42f88b008977346c2d4444186ca209c34d84dd283250048f186130882239c34f84bb164627048a58851109e48e48948f1116ca1abc673819d02c21452473d41916d22f5c35184ba904f184c1bb869f11ce1474457882691cf184c1bb88e7281a2d9c4b6c6372439239e30983770d3e18bc2c692ed15ea154c90e44bb8b1a12ec5e94827998a16349768af4897718dc25d84d50f230c2c18d87a1104239c2309c29709ba184c2a586cf05e22dec38bc76d103e473c190831b025619cca3d85068c930f24284461385e233d2222c5f116350dde14b82f106ee1c5c317901486ef185466d93a5270d0a5e1788d0505e22dfc4b682970612154c1788b7b2856228214bc96d0aa60bc45bd942b06ca47c414b8cf10ac220d4430887323ae47ac0c4835917d20dbc42442978b1a0bc45bd91f10aa650ac1b281ab0db62184422913b0f4a475c410829704d20ddc5ea830b0d4e239c18f42978aa621144108dd107aa0f2c1e88861104e1b6c3c8858d252e184c14c82970c9203b4051872d0e661f1c3f58445096a15842be51f18aa650ac36d87a527422fc289dc5531e492dee31b862f16f5426631b8321273e50a280ac51d0aa650a2728c0f50969384e34986589a37208493f4cb3a6ce4afa584c52b1411284e07a82c7245125b61788cdc92c317942f88b0892031a8c72844f589ea13bc27893dc91b737442798320915f18dc3178b5a910b1acc89d88ae8c67236c27e457b87a60f4463944c587a60f4463842f185e233fc17884c527be333a262cce50c5e1b342a68ea117b512ee185901488874c54669444186ca00c4a1a42f185e21c0434c94191202110444284430a965034509896d0975110e93a86ad0e021db48e787f10c6613142218da70d7e3a041e485e302562362262d4511c25110e9d08bc4888311049ef94728883163431792750e020d9422188610eda475c3f8857b0ac2110426b945123d6062426289d2888318bc220457b8af625824e7c30b269115ee8e7857b06420c2c09989ce92c34f3c5e044c5906a21cc353884922820dbc2624901a8320bc448093fb19e62fac2a58ea092031c0431789011fee110c25d8cb2920318bc93a86150eda473c3f88901279e275ca288bca92032844a2c8cca910b18b44c94633a7422f4230ac5530a96332a25dc69913261ab46ab84dd1b4e393435f8e8107ba17f409e901d21321452178c2f1169e50641b284bb0c2a18cc44294230a96506441a88730ac25042442c5610a9620d44398dc9177918ce1788b4f2901185617884bb169e0d946358c4928463192262c30906b112ee1788b4f0975110e3568da70d7e0f2422144bba83247c2221c5e328ed0dde2b0854b06ae46c41b781890df60d26333884085e30d94a0086ad08ba5064a4091f10a960d248f18377282e478c2b0854b08820bc441a88731b922caa178c58d0ac2152c1b281ab0c6620d436d88450c2a51fc40388730f22208404984430c1a47ac6e48189120222146e8829705320c4418783d505e212ec05144419d422f1a1bbc54b18ca2cf462893870b1a51fc36d88450c2a178c3068791104210f435f82991ba21b9404e83c9090d0d26a009481283247c42b0854b06ee286c1a4851f0a5233646ab8c8a86ef5064a00948123e251f42b0854b06ee11044e3851f06911106273858d0a9650041b286330c2a51fc403860d23d60624262830911090dde2b0854b06ee271c5ae8d57069214a45a243778ac2152c1b2845d108a1854410809308820ddc6d383c91ba10dde41a87bf141225841cc837706f20d242be839b0a520bc468d547d8a9627ac63288450eda20843f88dd10792369ca288c50a3e333bca3e91f128e63a845e9547da7be51cca3e8cc6a7bf369c9ef8e80a903506467b854b0db61e949d08beea8ff15842a5883510c221cc8eb88270dfa47ac309836f276951f60999270a80318bca00547b879216b29e5c553279551e62a993c8a3c337248f093a0a57f16343095223a57e1bea3c6c78d0531339e36a922319cd51de36693c6a8eb40dc14c8791104951ce2a9945aa8e34e8446788aea027404c457546f873251b677f831ca87b091c2e253ff87be4ffa262c365287a339a25ec4bd09894c7e27e931f125151ae1e48da6a8d3478c5ad4e13a7422742417c133289d1fce07f80888fdb10fc1e9887d0fda1fcc0c4882f1c2646c25a7c62f169d3c96366919b1e49519e17289988c671b3431954658a5231eaa31c05b1289518692087d0a8bf20143f8887ca8bb12c463c5449a892242e02981c891c304cc48588e09d5346c47548358a25b46c416f912ca8b7152c663543d803e00c4a1e545982660c82a2bc83510e61bdaa2ac83510e61bf2a29c4a708a9215e42b882d0b89514609988e0a89f0c2c8ee544d8cce386a7ddc5251f7506568c0921d17b9005e0ca8761002d512e26b8840a893072407c80b8a88f1b3c3668ce2a8331b34a0c54299c5a1e94a14831aa3d7135c8f54c87990e27e2a22c51d0a4214944f94c878a3e148c64354438ac61442a1ec14b2879285e177839693f3285c4fc851b1415495604a809b0196036492a488780b6221a011c0970046) (q (ReplayFast.packedGroup 6 0x30a263bc4dd1c99219e357886698eb025c04c91b0980b4274851828f1ee52f4604d8bd098030dcc1a24b7585aa0b6c312426b84d60d0a39ad23516ea0a3c39a4beb808634fa5f1c1e117b3047c0b04bd1878200da5e6c2df05152f1601a8031240e49240718bb7a81e02025d6c3c708a51c6638c831a93ab1e7c42489d4970f3c24851825d210d2dee17182548cc30b9c3304b6b8d4e3a125b4cc3d06e22fc2572c37307312b2e2028f1c932b26545654adf86e62e1a56ac03d00e92b4e5698adf06e22b92561cad526fa2b0a5b3cee71f2240ea5b2c1eb0a2d2d6e20584251e092d3e0298c04968342a4787825d211d2b561ba837b15a922f602d88bc93e727cc4f8852b18ed27ce292851d13e52c2e0309264959730041bd8ba693f3321c4fc946519a12ae619a90e0944b3c2c852825d2115287e56585611599287688f8037027a14124fac30d261927b6059848493ab1a945f149d186e227924e2c319174500060318000937b015c0a5499797ee0dec5ce499586ea0dcc5ca496d8f5621d24a8c11b023a1a5a480c0d301c6085246dc1f926712356449907704c23bd2469c8d1267522be1b98b92912b2fbc1b88c3a879b12c41e6489384be098c77643cd879a146c87d4885a58645a21c3c385070d131e31e86d3128500a600c802900ca0fbc21b42f1802e080c1784443a5da2be2178c2f10886500426380170e2e4f7ca01940527e2323c29691e3143d131e22182f12802005c0fe84c719b2149450d44c7a83222142c685251126283c4e984c713d5224e2928ab9142122166638bc70b1a506462884c719bd1d662f88aba8e7f1cfc290852513791cfe5a0852d137d110ea0084431a221634a158cf51a2e2fb42638c688df71abc2ec45918e7e0c6a178c59105e1179e23d8da685e30bc437d85e70d2a141409f86b1066e0c540a187588fe314540f4850e8fdb10e49c6926a8f5b1a7c3518bee8e2f0f7c26187ad0a12137c38b86e5038612223c8c5ff21c11c5e2c381c3232a120a37dc6fb0e2e0bc23acc23f20bd1c5e9ef8d108df70bc400b86ff0bce1a543448e3b1f11179e17885e70cef06ec74045e7802e0d940f88ea88a77179c68644f58bde17c457442f185e2500429d84f51a264f1467744f5a852153427a86138d3e33da29dc017198e337c66c869f243a163444286b70a9e178c2f78851193a31e440e84c30a7616b225fc5f115c50a5e1e9829685e30bc425f80170406005ca158b7b19ba33d42a684d710c61fd427c813303fa28944f6939913a912fe00b82030d121bfc1f886c285e312fc30982f10cee50ac37d8cbb19e20f4c43e87f1169e1db237dc4bf0c260bc433b8b4f06ca1bec3f68cbc8df73c946544677897e3374309c01706ca1b542c7c641268d12de90584b6897f12fc2c745918406005a2c7cd1119ba50ac5bd801719ea153426b8e9707920f4464893870bc6130c218453b879210c2263c6a71d424e848f0830b0f4a14ec33b44bf802e080c221c01725160fc60fe833286ef1aac37f920085e30bc42a6854f193d0bc6664855919510a5e1e88c74832b131c25f80e6825b0c2c37d4017802e33fc1bb83090d2a1c5c0968297002e0654221869f0b1a18bc27a89d0832b18bc36688db1d422f0a096c297002e04b48228bc30a9a2f32096c62f0d9a065200bc377062e0c5434a82f107e2005c09685050a0604fc0a1858f13ea14ac1ed8893112a50ca2c7c997132a287401b852907b63232096c3f10c2604b42a5904517a104b61bb86130612500474e8e2c802f0fc414b80170a3a22bc5e28cdb0d9650347504017852e0fc4a0181ab067e1d64a0c879116ce2df446a88d316b62ca426b856112021adc2c7859110a2213c3f78803225221f427c91eb23ee0f5409680168f23506431b8ea117d625b45e847598aa61d645e24017839e005a1f8c37706121a541f887178a0a140c09583c90c2b25446e843f187e21c5c28e858d0c5e1b3430a869f25da2b24a2d8ea08c2b18547508bca8e2f0fc41bb83090c5e1b3482293cb11411bee4e2850487e30a5c1bb83090d2a0bc42c6862f0d9a4834a17876c86ef1bec1bb82f10f22511c6718d0116d618dc26e87170a9e32b41f886a317b12bf6366854f2265271609591dc8f231bec26e89c50b1a18bc36683770e2e1e4457e85ef227a2c0665285a895fb2edc6ab8bac95eb1abc34b85978b2e405a4e2c37705e234124e0c36f283e151237dc3770df62dac31b82971a061a7c9f885f116151bee37d858d0c5e0a5c1bb89c10d3e27444e28ab98a9a236e31786cd0eda473c40f88da938b18bc2c68afc8df71634317829706ee271434f92ed15ee18bc3668e1b0a9a1bea4e8d2ed15ed271614b8377138318bc3668cd316e2110c3b691cf103e426237dc4f5198519261e493e688830f74283437786ca184c220854b138214ac28e864906ee158437d946913891bee34f86cf0c6e1bea1bbc6490c26270429584410a961b3c1bb8b010c6e3a848f189d08c93184c220854b06ca19242b0869f0c5e1b3c37dc6fb0eda218c1b791cf100e0d6418d81890cea1512324c4410a961b3c1bb862f0eda473c40f83211ba204ac32449c18882184c1b289c115ea50044b685610d3e152c35b886f0ce24bb455c4b01a3c627124b6c54b12d92bd64e084410a961b3c309837709ba2bd4a0091811651) (ReplayFast.packedGroup 6 0x19e433f8514a62f1a8c96bd2d727410006a478e730d021bac730886f07fe529c2148e63057e39a4247931701e600046df8ea9039e0e2c72e4d3980b234e41f64df18ce60c6a511c6990bf526d6a0f807490df1a642ff4757a4c21fe2384c7090c0e26d407f80890eae21ba4dac70902d61a6419c8d3690df49ac611804d1bcd1d5e3f08c231abe37e42178df11ef237a2384c7090d322882384c69b141214844fb851d142a04dc27884e90c0e1a0437594af0abe1c244da89af11a64cec43789ac8e13288c3ab901b0e120afc30384f3295e1484a54869f0abe1a641018581067a220c4428e691cc6123c9d583faa95f19e433f850ea95b1e546ca54ab8c6e2c02384c7090402529aa54c58b0d421ad4428881d0b55529e371896901cd529693087c8a947123c8b2d1651b29528623b83ee81ef10dc21c80f7293f11f46fb4de581de36542328de4a93b074c193549b8b16238a787c0f31e1d525e1ba8aa8a8ef18bca3b4aa98d462aa2976d01b0cf219fc97647098cf219fc0ef870892d315bc4b44a9382662a4aa4ad4950bca525a3abc12b0dd61a6ca188756a93314742928a14a92f149450c54958d36179466a54938cf219fc28784a30871523e34086eb291d406e33c867f2035523e63a832a8c0f523c30394950a4a525ca4989b8a92f523c09b8a32a92719e433f851500ce04ac37594310bc61a64a499450a92b181c34c8b18a92719f433c867f292a143a303d48f0d3217c430381331441181e2f885f3292e524c2f1867d0cf21a6433f899b28a210e428a850f0bae177403f815f09560b9430354938bc6523c2f8867d0cf21a6433f899b28a2267c09b850f0bae177455584a32925525e34c8c90a92b175c2ee84ab29270b9446d40f781fa03dc21c54918d325142a47d48f0d321a6c2f88cdca91f1a6c57c5229808a48a2a46c63d287b165431250bb8d5250f2803d08b200e0c9485d477d8efa0992a45c55b23b9522634d9146a90f0f1ca0352ad92a200da746ce8d2559521613c835c9a47007c691548381fe083a680c4ab1a01415625584a71ba94106775904104ba415276cc05d00be018c76c548180ba03c41608786a8ff00d40168027003e0d94a20547d844637ba9f8c69f0c6e4fc28b4c56122d151ee5db83c1010151b626e8e810a06015c6c654699d02015c281546586f60c4c1a153b984fa0d6c1ab81252311318e25593b897f702641708e2c849b0b3c1264ba198c62fec1bd8ba0a4df127493750158d52091c80a545fa0c6412c12f903a8693158489491d706921bdaa2dc1070b0d51662ad88349a8f19746a3865ea8a35164a288b18a8b317c42f28b0ea8a317a468646078c0e039aa23c031028950d62f88a32a85f465c6f7542d8222065aa14c17703d1509e1188282a6ef129c60842f3a6ee0bcaa11c5cb0d2d507e39387fd0a61505e01d8074a8231284a13540d84723afa4e2c01d138950161898344a80745b459a52238d96488a4e2c03307d51f3601a803313891cce3e68732a7f70dac31e9346a7cf03fc0ed8214a7c3040c21784d112d6132c2508486a7bb08ac16e927ca79f076ca1651bb809246ea9e5c0ff0429263e0078015131d4f1616d93d922c14f0e1e09452a7574f0c3264d2b865a4df402f8d2aa07b0b9412c4b01a07a1994580503da07a1ad211fc05906fe08fa9d2c059047d4e7e37f883ea6fb0ca419681d325d120ee41d879e96bf129c2294b578d2a1a2428949bf96ae270c28e89be93932d7c5b7851f13912d5e295852516ad4d9e369863b029d4d2e88f8502a693139428a5339a32a143a98ac05917a14c3637f86bea1970b0c86549598d4e256442452ed8c0a143a970c27f04ea005a94cc1d9012e041c94c52c38382068a95fc05d27554a469018256a4ff0754193526589363a3a92dc48f1d1d492604c82dd01cd365624a83bd07e90a1e20e84671b2908ce14382830466188a91cc11f23111d0e01e8742873f0ea41cf86eea46b07540ad52298772100c27983d6a41b187c9d7520181fa128423a91f1816e47660108452a13b42743df51d1a10e0c9485c519b81e201da8c0c5951c5d45de2a993969f6f3edc4394f999b923e64572513b86e2423a899c36506b142a621e8622a14b187c22a509d8f62423a84cc137116d423e1868344a093466c76850178f3a1b44186934b0e21405618983710651389e1b18e269faf058c19c4f919c5e09f49ed4e2f8c7a38ba7a6c48f1e990ab637482ac952f02cc6de4a8d952e2a32494c62f12513df61b18f7c990f1b2c6434c378d9630da5e2c6d517893e2618a91769e4b017c9484da981fa36a2633c2c918cd3c4602f925a9e1f106401f80749deb023c8244e9d85fa0bec0734e858a9e1db273dc13722d939c602b83e89c5b041c9884dd1a08e34fe8e8916c95532aa435a4d1b8aa2135c09884f923b2411a680c2db236933cea368ae499df18bc6884ce79fae3c240b2900499c715844244cdb81524b82669c04d010d334631287730bc10c0e5ba83029993025404d848695973c7c78b8acb1e4d331618683730e31330e3438689025132ee344851480470d9406a80d70722008a2eac5d50d2d272e1b989ca995b04740e44ca583b2481a5b4cb6918d9323e01b819f28751cdea2f92fa8e6b157c3cf47258e6e1cd43924c8d861a300261bc6d10d9a30da643c6cf0da2))) (q (ReplayFast.packedGroup 6 0x190c08481591ab6356479785db05a23cd47968dab22ce46dc1d782ab053a0a9c79b80e51e62457410d821509a205ec2148f291e720c9412792b50ebd4ae620092b8a9f346647974f119e220fd2832c32520ca093289fd23b12f93c962118f4082b3056479f8f250922541a792c1591e7e540ca808f2f039651140ed81d903ba3adc7948f2b227e3cdc04782cf064a53e4792550381e6531a7f9c03f1e7136be2008d5482b3531ca86950329f25404797832503960564a808f2f01c21d4491d8daf04ba53747994dafaa023cbc19281cb01c23fcc41880f11e5a3cc4799829d1b5d54360ee8f36aa1708c4145550988e21332a83c1df1e85541607894c685f30b1c17c4a17942e49aaa81c1db1e51540607094d2a9ff424479c4b6583ce2d92a7ed27d1e5d15ae932856b29f720343ea54f983b645eaa7bc1051e6553d690a8f2c877712341dd8446a9e7123c3f392b71d1d26860e9805f064a002c95e928d25ea0044127400b801600344d054f185c63cbca678f2c8fd31fa432654efa42e3cb2a76c601051553ae009801525d249141254797809a1e5a3ebc7d50fae468c91d92e90022092aa74c0650202039aa73c09105964af2a72c17b1e693f665d18fd8a9c74af495b94d71b2953861d08f34a9bf10bc04454dda44e536e1d78f3480ef03cc03b54d98ffe14daa6bc4091e8120f6a678f2f044620f495b94d70b62095aa6bc40d093a0feaa6ac07904c23cbca69d1f91e59521e2539486a0cf024483354d19e623954795474f84be09747a28f2d1d6e533c3a78f3ea99f504475b876f1e6953362df849d256e4bd41fb801501bd504607a82d104ba1034937480f88e250423f4c80f0fd15026794917b2811367e2478d9f107a1f6c95b87e307ee39441dc845d26ee3ce26cfc4a7013601a40e582c701ea123c3268601299a0fdc95b87e71ca212e422e857528a63fe40198f2b039e073479b8f2905c6039c6cf820502c153361db9194a9973ca4a64cbdf1e69531e75b94459e6a1dbc796500ba56e0fea207c1e7288a058400e8f41081210442078f3f1d6e402c7a254459e6a05f48b5ceb720e710447a04bdf8b8205ec08f8f2b039e2f7c79b4f17867e4cfa50bc17d1e691d7e2df83b9093a0ff22e6c98d0ebe45aa2e4c5cd0b91281e50b8eff063527e64fc8f17081a43ea4fcc401080e3c8a4f9c9f913e651142968527140d346e31b863516a530c662a8c0318ba346c53d4be584c641ca5d0cba118620dc45f254c597420dd41b98b8e93a3272c4e889ee9397272c4eb4b69932a2da24e6c363139929ce28e813714e52726629813714f126fe4df89c8a3074bf45064fe1a3063f827f5d4c51fd6119c79f54c588d2117c79e54c3819248f691e8e6ca98337d40008d80a97f070ca5e493b81d624eaa5ec04f029952ee029869b29430f04a50437f8d36007c1bf52058d324812a5cc0f3084612e410f8074a47b00046c75041a41612d27e4c25b247a0aea7dec699066a39ca327c2cd0c9d3b9e8928f111da7004c1fa4a25a0c640ec1308ee6939b0d740f1835691ab235451249cb9396273272fc4d71cbe150a761cec31f7a3b4c12e8fc8a07304940d04fbd9f7a097c7604ee3a08240e4771904120723b924f8c4f3080627c256fc37515bd52de5e58c1d06e23152771c25f1dc552ce0268084882f105c88153a587da00d49d254af803e00d41f6548b8ab6157464c4afd8c622bf2362c4dd26f508de11b86c4a86f04dca4549218d9e1b444905431812a02645fe46c5933e52bc06a80cb0bc620fc38082130e021ab4a1b86bf0d8a1b9c0c094309f7b09841318fbca9630a3c7d754af8bc64e7c4cf54a98c7a14f28a3c63f228d33ce1868cf2a07309841319038a91f4adc6ca54718132025ca0fc36106b5496692c831e92ff17c44bf933aa7d318bca3852e385760af49718e98a7570d8c14f82d92362078c07352ed8db2307e2f88b00983330642a8854d14c53066532855b1831299e5338c1f0aae2992533c5510a96299a62bd3e90aae154462b52a984fa0d8c7be82bb01f602da756c373213a2b9249fcd53127e3ab2826c4a919d939a62268622927f103474f4709a7ba4c92303c6810dd600b404c801b012a31d449f829285e703cc0788e4e80034eac384860702f639cc826870902f605e469b8163007a000473480f300ea1c849308607283d0006384800102f605e469b803d02c6523c97682f31adb08e46ef42f3857e0e5437586e3051a0bec1da8e3f05c603c4702807504ba0bca000d48f0e1205ec0bc8d37007a181c739800102c652a40fc94b1209a35b473480f3296e52ba6b6c70902f605e43038e731a6e4134a5881db0cfa19e434c92ed01ca52cca5b80eb01e235b471f82db28364aa2a5bc1ab0e1205ec0bc8d37007a058c303874300ea004c39187270f961ff41eb8535296b18d458054b38d32398421485fea09b1a6482654b18e1207e40bd81791a6e00f43038e730002058c34c84f3209a52be73994af1cd203cc03a872124c2507e7398699283d52be73092ed08524d8aa54c70902f605e469b803d0c0e39cc0ed800102c61a6410980e9020e39a421180750e424984a0fce63091e0fec80dc5b10bf5000638481630c0e15d410481fd03ea081c80d93ab02f605e469b803d000213cc20e85310ff21ff4930872700ea02fc7478e62a757) (q (ReplayFast.packedGroup 6 0xac0ac80e92a06039c2518f3e8017002c79780df0abe0a14795812700624a1412b400b81be3ca4005832507423cda005c3411e663cec1c48f470b7e066c06f8f2903aa0d2c085824f00164a321d0c3411e663cec1c48f470b7e0e840cdc0df1e52042c16a82d91e623cdc192819b24690fce4d08f3707433cd41d0922687130d0479980df1e5207541428f2b0696042c0ac82db0e1e0d7c892928d02c60c9479b83a5020a0e240cf820c86bf00cc1af43418682531a1c9c5bf0e9e0bfa1a0d50501be3ca40ea8f3b069600cc12e82ff0b7e3d1c1a0835f8122024c7988f3d0952187ca03434181be3ca41a581d5021645ec89242ff9c06263c1fe428581be06246619348849f3cec06f8f2902160094015815901d2540c0738f3f094612847a188711e79092e06f8f29004a00ac0ac8d6502123cdc9fa83251e5d066e922897c824700c412b40df9e7600740cd80d101be3d1c1728f2f05b63ccc12782e11e62048c79a821b0696092c17f8eb700c25414142811f1e56023c1a0872326a2125424783f31e7a3cfc8cd914d1fe50d060cd80df1e8e0b9c08f82e11e563cdc798801d05ca3cbc796821b00624b249fe88fc85ff05f4935424f84ba285c75b41238336037c7a382e51e5e018408f8f2b05ce3cdc1708f310682086c16d8f332a0a0a14072808f069600cc3b892f525924af413984950c020bfa06fc2850336047c795808f0696048c79982d70726037c79d8f2f00c212749a89503049e3cfa06fc3930ee2066c0918f3305ae3cbc030811f1e560b6479b82d51e620d0410d812106be0a14047834b236e4d4479d85bf01be09b479a8eb700da05ec4f04393823e3cac0cd81231e660b6479b82d51e620d0416b8f2f043603941a58033259209cc300860d05ff501c79e41239e760bfc79795050ada3adc01881210246172408f8f2b0242048c1a580310726095a2e4cd5b1ab2098c7a282570ba2508a2b6c19b01a2007450b42ff85fe1d3c79d440f884e3d0217fd1b72a0a531c1428061023e3cac047834b257a3cec83994cc850b066c07280d1023e3cac1a58025005602ec0e881cf1e863cdc6a5944523920b8c7a38eb71e663cbc12e8f3b20e649ba0cdcf3b050a3d1c17f802b004a05640cd80e70ba63cbc1a580e9288a3e04a6b926f1d6d0a160cd865f02b2047c09082851e6e15b42e48f3d0b62103c79d45c98c3e40322b6c19b0cb9103e17f802b004a05640cd80e701d2174c797834b092a51147c094d7000a3ada17fcf3b005600940ac819b01ce0a1479b85d31e5e0bfc7a3874f1e663cd41d0912685ff00ac2e98f2f0336484c7a281230242356c6ac85c90cbd066e1428f370ba63cbc030811f1e56023c090834b0056034c245840f033615b479d82ff1e8e1bcc25584a90de23cfa17fc74f1e663cd46bd83a106ba0bfa2b6cf3b0baa3cfc2e98f2f081e066c798848b00c2047c795808f069615b47a384ab09521bc67a18f3d03a2538a2b6c21b0916047c795834b01be16fc3bc906726ba07442b68f43077a129c79e45d5881e066c798848b01a60a1479b85d31e5e047c795834b00561bcc2518f3b1e8e3d0c2df81d120cd103e1428f370ba63cbc08f8f2b2a061c3c79f8f470946128479d8f431e7a16fc29f94451d6e03c47998f410822093c63f815d098236c20d4cdab1e69066ea64848b01a60a1479b85d31e5e018408f8f2b011e0d2c3c39335257a1bc43b0923b256e06a40cd8f47081e128479d8f3f0b7e15b400a80df0e9e3ccca7083048adb122ca6b83f6881f047c795808f0696122c2e98f2f00c21e1c3b086f10352066c7a392bd256e0a1479b8f3d1e7616fc1de840f07ed066e245810b006212ac2548f3b1e863cf429f819b077a1752142c5d31e5e018408f8f2b011e04841a5810b00620dbc0e7856d0e1e217c3b08285091612ac25486f11e763d0c79e81a90a7e066c1de83410ec6112a142c56d0e1e047c795836f0ba63cbc0918121005600c46ad8d5922d616c42e48f3b1e8a484c95a82851e614ad60e7834b0066086c1a0906721ee12543b88f3d2592501c3008272a427056412f82611e6653a475b4285850a18749bd516b8cbe15b242fc56d0e1e047c79581cf0ba63cbc030808f06961e1c42f848f1e75217e2b6811f1e56073c047834b0ba63cbc030870f0f0e00ac012815909163e04073470f804a00ac0ac80e92a06039c2528f3e8adb047c79585d31e5e009401581591e8e1c3c074950301ce3cfc25184a11e763d0c79e853f0ad91d8e30082851e6115b690f94fb0ad91c3e7a3811f1e56073c2e98f2f00c2023c1a591b7257a4adc0ae8f3b0ebe484c79c83ff19a645aa142c28b1d4a0a122eac44b067e53b21c9cd591ab60e4c7a3849d0b62023c35786970b963d1420994c90e1d0d2e1a582bf0ba700c493e43938ba617521a5cf2f059e3cdc1618f3300560d2c01291c886973cbc1678f37057e05641c982d11e8e12a479e8f3b077a12ac7a1802505923cc41618f33059e3cdc063810b00660074015833f28660d4c1a58f2b0a7e066c3b181a90896180442f8f2ca42f15dc24894b8a36f127479d4bdf9e6e074c5ef8f28a33709748cd516785b64c4214ec29d1e5e093c3a78f32853b00fc1dc849d080616c41fb935d0e564adc03193331e6603c403a8f2d22f6485c79b93dd17be539c798424f8b62) (ReplayFast.packedGroup 6 0x56c79f806b024e3cbc16194451d6e0974a828f29032616c40cd8f47017a178c11b841307ee126c7a180031e6e352c925928880070974192824d0eea49b48d1872112ea000c8cd419b80d6049c79782c32a0a066a0c9c06b024e3cbc161950503263d1c0cdc49d0725064e0ad8f3f00d6049c79782c3288a3adc12e9505017a16ec209891d1e7a1c4c79890f724da1c848bd807a82b701ac0938f2f0586511475b825d2a0a0564a08834b081a123c7a380050b62056c798809905c2039c0338f29032621ec0cd419383a60a1479b415b824e3cbca228eb700d60974161848f2a0a103400285b128223d1c1a5821b02b63cdc17381a9050a3ca46cc809701363cac79e83bd0cc20be430087850fbe09cc0c9844a850b07546a88f428353049c7978091091e511475b840d00d60b0c12e95050337017468f415b824e3cbc048848f288a3adc206806b05860974a82805d1a3e074ca65412780d65414a228eb700ba534c15f82e505ba0b8c7a38f311e6e02440938f3f09263cec2068f2d044620f40d485b10ca2193437a860d1e863cf48158d9f25723ce2093d4d305ca3d1c03594451d6e049c796819b04c63d1479a84291e763d0479c829d02b5066e15f82dd1e620b8c79b83ff01ca5414a228eb70016066c142872100f63cd4230917a850b0244a8294451d6e01740ac881903ae44d47a1419b85ca46dc7a341279e5a01ac0cd8f45288a3adc13180690016088c09393151e72107c5744127844601aca228eb704c6534c16e8f3105ca3d1c15f80e501ae01a40058f3d0c1a049c6eb8f3900b200dc1e28f3b0c56104c573419b83363cea128c2232055066e0cd81a9a2123cb20cdd4d305ca3d1c24e82dd01ca01aca8294451d6e16c42e5825103523cf40608f39007e0ee4203819b1bb906a67a38f31288a3adc21e860d0c56066c57384071e7240ac796419ba88a3adc7968f3520563ce414e8f4080d73ccca6d806b05a10306214950880d73cec0358285017a3d1c24e8f4503360304a228eb702b2356c6ac81a906023cb479a8f3705560a9c8ae84d1042a10a40bd8f411e723ca41dc832503a60ff48d291fe85a3360c79742859e763cfc24794451d6e1034a81819b01820174a6d82851e620c1479a82d91e6e2f7c80594e6850b05644538e9884974f7490a82ba83370394a6e40c1a9b603047a3819b1e5e16fc79d419b8b624662035c06b0b6253e403585bb1e7501ae79a819b00d603749ad406ba88a3adc0348f2f04c2019c0358f37059e0a120cdd4451d6e066c13083a083370e247a38237288a3adc0ac94f51e5e0b4474c80e71e62066c87b926d0e42092ca22840f1d6d092e03d8163049645ea168c2d1288a3adc24583f31e760fde209800487e7511475b824f00d50e2611b815905b6039c0ac823702463cfca228eb709523cf479d93cd256e024c2558f430916540c16d8389074353d4797438982b2424c79b83a507210de6026926a86bf123c2008c2086973cec7978f2d0586018ca81848b299e3d1c25484ab1e7a3d0c04983bd29ae497c005815903aa3ca4a228eb71b2a4d74395807b0683058c0b042f984ba5414005815925d601ec0b1816122f50a1679481d32811056e7a082c72a0a10448848f2f0e9e49ba05ecf451e6a02f479984a502b251140838eb702b6097479782e50b9e257a0adcf412a0a129414283411e621c8417c8f2f05ca056a1a0d4451d6e002c1a0807b0b8245ea1a0c4111e750be6005815924da43dc41885b10b823ca41928f3705ce0e8c32d860118cd0a16a228eb7020e12940ac809905c22fec228805b1e7645ec03d87951b2a3cf4389861f0b62203ca7f415b8b9e488479640bd9cca3cd2035d17b1e5208dca828f332a063cfc0ac806b03363cec20980bf017602f40ad8f430c8e128c0348f2f242616eca7587d707ed056e8bd8f2900d6066c79d8413017e0a140ad83fb00d216ec797428588261f549ae91a30e56055400194d483373adc0cd824fa9ca092e005815902c1066e794917b2a0a3ccc16b8f2f05b23cdc13082db1e8e16dc05d906482b7056407495031e7e08dca828f3322ce3d1c0738f3b0942056c1de8f3c82b7104c7ba412782b201a49248f310e521e6439087db00ba08dc07393f505ca0b8c7998f471e6e541413184991bfe0be41bc864e824704248b3400b9e76002c06fc49b091e3d0c8a88f3e80170094015815900163d0c093815b1e8e12ac0738f811e76048c79794d7005600940ad8f4700163d0c6808f330496511475b90cb0b62037c794834b00be049c0cd835f1a3e074c6a88f368497056c7a381231e5e002c7a18025005651146808eb704ba3cca0adc12700163d0c0ad8f3301be3ca40918f2f03360d2c79d85bf07e5056e79d81231e5e002c7a18127004a00aca2286051d6e504479f412782463cbc79d80df1e520d2c0ad81271e8e16fc4d08f3705b20b7c7998f310e9e53c487b8f3f0ef24d7490f875f1e7a453479c415b81ca048c797800b1e863cec06f8f29021602eca8195051e7e3ccc12582db05aa056c7a38f310ea216fc89f412782463cbc06f8f290696042c17382e11e6e3cc40e983250a81048ea228eb7024616c406f8f2900be174c16b8f332a0a0d2c16e8f3101220b8c79b81d3257a4adc1428f2b024e049479d8d5b1ab20fec35784130d2e172c7a2419b804a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144626e85109e574bf47944e4987321efc3e0879d10a63922794cf9711752a4e1b586eb0dc21b9c376945b03b23b6a4d9c9b3025e2a4a4d9ca0b026e26ca792c1af1d593c7609791829e37157c8f041298252165a4efc37313bd0a7614e8a209e2b0dcc1b88a5a9e27341428f8cdc9daf34fc43d4ec5826e279a4efc375172526b64ef8a63026626b24efc137025e277a75bcc1b026e29a2753c15d24953a36185837128dd344e3178d129cf318bc5f34e658c5e319272fc62f1435396e35687cf28da1452167c6a3177d0b2e16782cb20e939466fb82b29c8333cc68b4e3786e6209a715c13b028200da4d0c63513412b9e3b08ae69c07154c9e04dff8a9a397a362c69b0d89378e1b193b891a717c44694ddd812252026cbc1df1b2d375e2498e5099b70da466d4db18ab638da1ddc45f077525f6380897c8b931b4c2e44daf891e36ba392d2670e4936ae04a941a9b3f05d48dd4d998da64fea6c1c0eb282d35ee0bc93e69acb12a49064d5b82ce49fa00dc02f003511860e1846089ff06ec27f4d5989ba51a26a8c6d30d061a2c2ee865681fb03f4a4f4d1f8d964e62680c4011ea5323e1b28c8e93ab47dc4ea4ce78c5e404a661c62f263d284e2498a12845708ac7c44cb38c6e51d214cc63705311e3631b878c804703c46f1401b8036008a644c57528f131fe3178cb298cf15348f54c418ab62a0a053c0a72599308607c8df697f7478c0d14b0781f22c1a5efc05523e90e9e2509508873b0e741d349f985c2187c7104249849227e4208840908063c52124c24917be107420a8f1a97bf43cc2118f128493092487a4b7b885e10b482b48f385c6096240fc55507a6147474644d38a56134c8fd48158eda38ac40f866511e515e629385791026205440e8853265a23ca585d2f30d711dc63b887ce95cf200400b4a8b8f560ca2400c63f13250d5631f835526fe50ca335ce2b0d6619ac4004a178c8622124f6c14113b30f8c28349cb8eba14524d0c5592779263e35784dd0a1d25f63558ea692eb18fc720495f8b1642ea499ce8109ba510a124c249220524762fb8792914f2dec12d835690f704dc2ad81b290e304dc9ca485f9d460f249c98851202e213a41ec5a9119e45b241dccf703222ab2418ccf903222aba415cd0d0c8a3442407c18501111f7e62a813714f50a6e04f855d22720a6a3edc5950b320a2a3ebc6290c460b8432f4215820a08523ccc515022e1fc23cac28104691e1e9d38eae8ef30c4c41d47758ac247ea3b8c4dd1d02140c02b83eb0066143ca1485148ec747a419447618c76264a3afc6a311f51d4641590ba8e9f1b2c5dd44b5891e12d2399c04307ae1ccc0514729908a1b6c41087a50e511d0e31b881d0f3a1ca66f885a88de7395c379885a8e1f14ac72b46f38f8a2b92378c8d11cad19862938e568af715ec63c83cf193915e62aa85788cb704bc0998a6e8b230c342c846518b9e40f2327c5e50d424b62326c28f208518ae06893a28c1b1c0c4ab46058fa21c8c1fa80bf00e917561b8837b1881174e08787428ba3015402881c88b971db433585a68b9318f49b4456d9cf2411a2a0c119034513fe08c81d90345118607c844b809e02da224c99517e1107e31482bb0952349a006c00d0bde14ea129c6790d06094a207c39306410ff628e8e2a810f012c04343f78c7a09f41b182ba87e720743ce89330b510f161e98ed0874319ac89e4393919e16aa1c4c4e30a290d2e33188f88263156c0988e5a85ff00cc010814485f304cc0978a9085bb04cc0978a8a85a3026c03482e527390b0e250847524ed0aae04d84a723650a760978aaa850b130c244424f8c6a329a126cce7049a3e6c0b58ed6849b05a40b38ec4849327e420c8f1c843716542fc41a98ab604dc7cb84fe83370f7c28441938c7a09f4314415b8c7618fc00b4159815e0f9424341278d361bba06fc63f13d9030624881d7103101ee17391c080ef0464961406b939627441ba837b13b1004631f8488801b3224648400b8cae197c2548628800f02541b280af191d001631d8dd48007000c0828f33000a0b1479b82c3000d001600280df1e75001ea778f2e800b00140058f2e800b093ca228eb722f6003400180e900223ccc00283950892003403b400580223ccc002824f1e52000ca228eb7000e01ac0ea8f431f023ceca088dc71e8d01de0018f8101d2511475b8f2500f501ae0088f33049e3ca4a228b0b1d6d00460828002801b000ca228eb704ba53da003c091011e5342002c00329ee511475b800504ba001c79682231e5d001600180e9288a3adc02e824f1e523cdc0e98005257a4bd494a800b1e5e0c94035801112e9002e00180d129a5001679b824f1e52000c06880cd00160244049800d1e623cf47968225262a3ce400380050e4249b403591f91e5d01ae1928248800f000c06894451d6e0974a7e40058006511475b80051f01000e0018f3a800b00fc20c8076800700140628002800b049c797815b1e7e001c03582c3288a3adc12e950520e6001205ec4a10181001e2df80bc8007000c0338159092a001c79e415982b63cfc03581271e5e0b0ca228eb704ba541417f8393017b16ec05e8f46800f056c79f94451d6e056494d907302b63cfc03581271e5e0b0ca228eb704ba54149378f47017a0b842dd8f3121ee1de4936935d0e420fe4003919a8007) (ReplayFast.packedGroup 6 0x58c1b3828d07160a24945818102f60614740818d031e0a8c7d48ecf1f3e3fbc15b91a31e9a3f9a151c2a323c20abe523813717150a8e53581371839063e2af82a3055e0a9c1b8902f21da40240c78f0c855f0dcc572902f21da402478687bf0f7a023c087851101e61ec489486fd0f3e124c3349125059a0d0a153ca5b026e2f2a151cfa91fba031c1b9837103222f5a0c6d253031a0a8c1538a49173e2e7409b8f28854f0dec81790ed1e1a0dec1898959031f0adc8d18f4d21d106369298bf714ba24444898bf9026e039c7d48ecf1f3e3fbc6ff82bf031e06348b142898dce07d41c585870abe494c14482af14ba2e1459f8c0306161a8c1538826855f2e4c8f08c3d14d60c2c96286a3124604ac168428985120abc1b892c5205e3e6441842af85120abc5eb8a5b032240bc81481b303020b4609b8e81296d0abe71b837314b22f540c8902e85130a245d48ba714921a7c413830d054f248c09581371d02265a144c28903023a04151837b1d6627247ee42a398ba31543ef8f28851340a485c80c706f6064462e4241818e09020eec14d030d05be02f836306d607d4929816f06ce40a46b881ca82df017c0b7825502f6428c02f825502f60a9c82f416f86c60d9c1c5805f0b02058c2ba836b06ce05bc90082a3055e07740e7828920d641c47fd853f092e49ec15b428982f605e486982c5039e3c2402e80f121be023c29f84970511077687790eb213e074429f84970ace202c40692951bba0adc786918b201105be02f858102de145c0bd90b882df017c373858103ea516c0c4816306d60d8c1b3816f01da0774168838d200a158c86f923f0a7e031c532438d858a3bd424b90de85a3017c0ee818902c60a3412a856302f2434c8a68f09218648fc7b790c884ab160428b41dd80be16040e5c17b0a2d05be16281631f163dcc0c0817b030a000c7a58eb9056e03c48d18ef50e4e125c24f838d1f063e3c1688f66818f3c540638a7a8263160449940c786f6292202fc36b06c60d9c373828d02de356474081451d360bfc018802b022e04640638ff503ba017c6d38d590b0e40d42b8856f0c5622d46fe838f236a03a407f8f5b205e408477082c503a600ec0e590331822117422d848f2061031e0b78e8106d635640a28117005600c417f8e9b09ba04c41b183670dce18ac0ee85870abe15c42b791b5116a0e3c07f80c70bc6126412a8e5b0c86404419b89952171126626e888c84ab3a046ac81450062137472d833704aa435c78490c921c6421ca0890a2818f0d9c1b5828d02de3a0474d862b0dce04c46ac8145022e07742c3856f0ae237f41b1838f0a2200c417f802b116a03fc8da808f0236369c26e85750dda20fc06384990ad237cc608845d1aae12dc0068ed921e244548588f8d1e4e4464162803b209d12de1b186e10d8a1f6ca464499911a197a063c0e90dc21bb421e80c71f0a358432f861d0d89031e21e8511011e031c7c38f4b1d723e347b68f771b36017c2128f7a818f12640638dcf0cb6119425b88548cb743b416290ac8ad342ac7909111221a443c131805d142512662888569091a1262288c1cf039a402224cd00f1e46445c0e684990a2115a604785111e463b74232805f0e291446047805d00764af40e59295201e43b48569115131a098c1ba922a83bb4544288416f826205bc1b581491e5a15c42b7856900ce196c7f3806306c60dac9298fa900ce0d9c37586e10dda0a3431585811db6462c6fe838f1fde03a40828ecf0e3a000c2478fcb0076073c16281cb08b607747f6465b86c60dac929814906ce18ac6fe865b071e1c7216ec2dd026e28122b4c36306ce0e2c1b1836b1e5a15c4929856f029204c40b783670dd61b84376828d22a23b6c07480ff01f2041438e85690cb726b41b9812f1d8915a67d48f9f1f963fbc7678003039e017c162803b03963fb40ee845b091e3f9a0eec45d08d230447f141cb88ca2aba0d4cf2b0b9904c60b7857506d60d8c1b386e702622a4c2e681cb03b607740d4812f0a2205246188fa91fba3e7c7f885691852307445d87f70f4a196a2b4c371032226343dd8568835328444f2819113a240ba098c363190e0dac2b892530abe05bc1b386eb0dc21b9c376828d0c56160476d838f01d203fc07c8105035224ac4f28c29025e06cc0c68a631d023fbc767871d00063f2c60e803b058a135c0988dff08da2abe246845a94c705bc1b186ed0dce1b84375836706d615c476d80f903522794097814909ba298c3d2885b172e448472d8c3c94c70d8c32dc8b7172d06ce2a881b30ece1d948e791d7253906a62b8862b071e16046439253035231744f78551032204bc0d8cd3f036506a6186865b02923c747f780031f5237440d88ccb23ba06a423683c9091232aa32dc4dd1d0204ac32d902f0322392472d8cf88cb73a0409583711ba22f5a2e6d45b041905be1b18367071605ba27cc10329bd05be1b1836b1e5a15c49298367155e26c4797814902de331432d416f94ca306453189ad0b9a135c27c815102dd3cbe37384dd1d0204ac72d8f2f066e291c52e837521713cbe1868cf3284a29e2796c6e70dc21bac1b586ed28b63b6c795c1db0a2d196e5388a6f0cb63ca22e6ca5d135a3e7c7ee8fa906ea1732557ca9d14d60c347958a951ab23a040958145063a045c3d2885b12b61a7435686b7155d)) (q (ReplayFast.packedGroup 6 0x4ac74084b783ba2f1a0d8c23105a2017c1b583630dce12dc0d88c2b0d5e0c843d187f5102e22ec8fd8c1b0abe13743e7946d0a2512de02f836318561b9c3e9836b06c6302428d8c1b0933137472d41dd86e20772168c36705a2316224bc52927dd0b461b18c2505a22f4a1c7c37117a508c61b58a9906d6017c54f836706d629dc1b5836314d2295c1b8836b265221343cd912919c620ea09ac499092e08c409a838f0a4e21fc2fa836715c5127e35191e48933125c118830d0da204d402f836b0dda45b43cd91d725be126424f84b71bd6479433386a10c2615440c891dd1c4a1524134843d0c12340c6ae8cfc896f0dac09a8231092e126424f805f0bea2c3224fd16d0f4a216c3d187690cc220ec9fb4499826a08c4746805f06d6294409a823122da1e9442d84971d1a448c1b58a28892f08c418686d1026a0dac1c784971d1a126424f8a4b1aae12dc2a58555150112de6ab91dd0c6a293224fd16d0f461da418686d10aae411c8ee8bab1aae093a24cc135071e017c1b58a8d272e08c48b687a30ed22a448238cc6892f0e3c09a805f06d60d9c62b9397187e314409a823100be0d9c1b58c571aae0c3436891dd06ce18d4624438f80be0d9c62f8135046245b43cd92df00be0dac54f838d032233921c6d13b17b508c61b1805f18560d8c1188135071a147460d423186ce0d8c5ff84dd06c60dac02f8a67026a08c453286cf071e149c52f8d5714c218d40968a46871f125c428879d071e0c7224bd121148d0e3e1858a46846304d4118838d86c626ac34f8c3a8463149c1c6813504620bac24b839a84630d8c1b5852b0a4e0e3c02f8fcd026a08c41cc8497a4661efa1c7c4dd0a060f24740805713b605146ab811713ba4e3c44689e0871b0d8c1b5805f14ce08dc49089171aae246431a87288463137428183c91d020d8c1b5805f14ce04d41c681b9013a08c43578c8708b60e3c0968ea3171d116e56f8c0a846304ec1b186eb0dc21f345ef8e2b04620aca1c7cd5706c618d4609438da6021d9a1a1d21127c106ce07f8114835317bc31a8814826b06a40d9805f06d60d9c09a8a73026e28ac2f889f4835306a409b813582563a0409a8bc6835304ac02f836b03523a041a18aa10a3a2a521a1ccc5036506a60d9805f06d606a43798aa083530dac0d9834303522ab21a1c6f315390c4e2f792791c0506a62b08e3682df42741cc413582563a040b7805f06ce0dac168812b208a3a045398c5080bf017c0d4813505a30dc4153d12b05131e749d041dd8f5e50120e5c4a908a504d60d4836300be06cc09a8e8109ba510c2af8288826b017c0d4836306d604d41b381b3055e07740e582a70abe4de2153c05f035206cc15342afa72a30f2153c363051330ec7db8dc883bb1a8c6438375296e30a4535830b09ae22dc8f294370f36168438841cb826a0d8c0d9836707160cd47e741b386c60dac0d8c12b1d023ada0d4c05f06d606a41b18b92835306c4679812b1d02295c09b8bc103223ab209ac36b06c604d40d48b9703632f5c52d8551032206c40958e81054d06a609a805f06d606a4556837119ee064442641a9826a0d8c61d4135a5160dac1b386e70352157c09a41a986ce4a2c0d48ce91d0106a602f91e100be0d8c457836300be0dac0d482af061a06cc5278bc11e4a064460087b50f6e201c43c936f0a8906ce09b8a5683530d8c02f836b0dda06a45c68b8b1832135c91191ed2252475c37e879f0a86190c352843d0c062e3c6ea8b90835333cc02f4135826a145a0c7c62f2565063600c802500ca077202fc05f06ce0d8c1b58e8102562ffc8b687a3031a29da09ac17b03b6173202fc36718a204d4373836b06ce06a409a805f03964a2a02fc36706c60dac02f8c59051a06cc0c78289167e27248238767239e39ea144c52117e607d60c881371dad06ce1b3836306d604d462c854d0d9e1b9ca2d85870dda0a3496a84c10a2e0cac0bc845105a207d49958bad0366081e32a8dd483eb1b9c2c3836709820d8c1b58c5903ea081c21e914d175a10dc28785e30d3a0a2435a42d185a231b2144c4d70a9a21443ce88030a9229dc0c88288840f1bb434287d683eb1b9c2c383670982316493b86850dce161c260836b06c60d9c2a686cf0dda1f5c0d9cecd10c61da45ff8a77032221ea09ac36b06c60d9c2af813518b207d45fb8a6f13ce064409781b283eb29dc0fa8bfe831f29e42908a6c826b16042af836b06c60d9c103836706c6058c2af836b0dda0a340c782d1251606040bd8185026a29745fc8c1917ee0a2409b84d70f361e8c8eb87690fea150c0dc84fd087a0274233848517e904d61b3836b00be0d8c2b8838b190e494c2af85750dda04d40638a71149229bc26b854d23be51941c683430a860c4c402438d8d4e1de21a1c43d04d21624307862914e90c4e8e79328826b0d0c4cb8c4d0a660c4c0c887fd026a40b476f872722a90d0e1a18b9f03eb04dc0fa434386f604dc189cfa71fb63e7476382b7084653643a942d1967e29e462d8c53174e064443d8e3110950a2684c8b84831f0d9c1b1836b0abe2ffc53b8289031e265a151c6b106690a268fb88730f62423c0c781911899081e53d8c0318ba1f7c0fac1910365063e09b916d0f4606363b4904718b105be1b583631d6d017e02f86e702de081c2c3856f0abe0d8c1b581f524a6) (q (ReplayFast.packedGroup 6 0x6471e489f8032352a323c0190c8d039e00c80e6913b00648974037803200da44bc019223d224e1068e2e912318d4639488b8c5e322a444c63716891d864ba876105e1221e1cb826905d61b02442d44d1d2d208e31f9368830f15641e981870cca199c4118ed09103162c18593a925fd21fe09993a690f70dac0598a97039210f4a0e484d8b2a3342418c36926cd207e31f80b3057512b61b1884c878709f49ed8192852f1b2c649424d852e31ea106c019095901a631e86ee80cf09e4059806707860f1c6de406780320d94647803706a632b2032c6cf2285016e0ec81bb0419009e1ee8502804b0414957401980b62514034881f0032009c1269275004a3fdc0a58fcd1ec6019c0328377117e04cc75f8f9302d23ee2034c81f0032009c1269275004a3fdc0a58fcd110201a240fc24d004e49d444b469d87720f5a308c6310c2109361268fcc8bbf18f4312424d849a1a7419c424d8d3a225c013801900ce019412680250bbe1a76104802680d301a476a8fc68bbf080c0a240cda61a1a1c2824027819a009c199449f891e0fd2013c02728c50c963678e8485470c2c24f40dd8b16103a013c0cd03023a04013896280530dac0144027804e07f47e64029816618fc15e402781ba240c0148027026e22c2013c4e7003200940a68069004e230c123823d1f55085e05d8074831b34ec6c14029931200a42fb899a8053139c0328439042e130c01441878c6a207a06ec2a30199036e31a858b209103360c3887f019a036c06e889d1116355c6d385df11120f249c7889081bb3f340c680dd030e20c409581fd00ce01946ab8da712b6177c28b83c90d3a35c421c85e323ca0c2c474938f11ed0636418887f025624dc4d493951211036e06680db025620c444b40dd80ce063206dc87f019a266c8c8855f00ce492c27391771302063403480250032052c44f8fd31f7e21ec44885bf0b762212066c87f1336224c06e80db00d2019c4578391019a474480240cd81ba036c4578391019a058c106806700ca09340dd81c5126e01a44ad86891d52221c0b48f01064a3bb2457c0db019a058c106806700ca09340dd81c5025624dc4868cf311ba3aa434a8cba9127058c03380651125221e033893d20020dd4496418d83fa06320c3c05b11ca24dc0338065030e221c126812b116e1e743df839906ea2522449cfa50499061e02d88e500ce01940c3812b10fe251c351893700d2019418591e525e2224c45e487fa8c6037443485f7126e036c1c880691206268c4c488c306ea3ac242bc58b10ad21ee0349289264a178c50b4879850246c2431c0571215213613e8e7d06b61a4c0f58adb1c5d20ee34986890d1e1a542ee94671c2520c60328067030d0b86311862905c2509a415c6d9255501260248084904f025c95d481589ea32442f98b18882f017c15e4405880a105a406d1012216100488a42d3858e0b4c853400f9dce003c788480b811a024c7ac47f7894e2eb23efcb8105de31aa3edc36306ad1eee1778b7e814b123423284b3241602923dad11f0a0d1ece1bd8bfe8f5f147457c41298d2204a23cfc2230ecd1de624984b88ecf012c11e41099b3a0394084476383be161a103c2070fad1c760c984a91c5d1c56028823c8dfb155451846f3853a30e47208c688dc31b2c3688c3c8d0b310466f46698c7a167413d86248cc31bd44d2465b86c609f45fe462b8ab604dc938461389524292307c09924b918260478b3689a3078c1a890388483033c07184d0818f09040638a6a82df162c0b746038b36167471545f591a21aca2e6c36106ad168603280492559003600685f921c115a617c81371361159ea5880028a8b0e2ca198ea88a870e2c85b4533a34a0ada288c3012141126604882c12579042608484d088934e4418e439b9056345a1c7c1e5094e4824019940e871b1a2434985d8855f02cc31f9372846318dc31a8b5083bb4ca40d8c5e927f105be2f485aa826b06240b7405f826a0dac02f8aab026a017c67a81b1032204d402f918c836306c409b813500be0d8c43d8767239e22dc8b68b94836306c40ee8e8102560d8c02f8135055e14420eec05f026a33d42888191026a017c1b1836703ba11240b741b1826a337402fc51100be0dac1b183670dce0a3424c8a8d03620e3c118838d0736306a25bc76307310e6e373836706c60dac02f8511093206c41c78231051a2a341c68191096d0e360fa813709ae14cc36785430f461e943ce87690fea1b6c3df81b910f622ec27e839b01da146c021846f249a029449d8731252a0adc1088181071a061475d4543826e22dc5c9453382c608421c7c36b15321b9c1b58499198e14441b18c251cf61e743df838f073106c602f836b06c606c42888ce50dce12646158a9f032207d46668bc322761ecc57b87ab20291446288836718b1144609a851106ce31a2288c6e706ce0dac288849918a114461b3836b06c62ffc0fa8a76871b05ec10843458f62200c1a2867510810b460f2925283630d9c09a81b105a231a2157c2af17290b46168805f026a06c4118828d231e45b43cd87a325be1da41c6819119e90e3664693f71a110b4609a81b1046204dc2bf8cdc836306c411882d106ce0e346e8812b026e3a04628438d85a208c40d8819100be14441c68d3f27ed0e360c8916d0f364b7c1c64511846204dc16881b10322) (ReplayFast.packedGroup 6 0x2cfe8ea8f0a8827104c59f4b4396863c1c2048f049687104487f4b3f9e16436c20690cc960b2bc421f8b04966f18fc76d4b31896232f2592c0e525b92c8608384ce95270e6c5494b1789ba3a0435687989623331c2a88a90952b2a542a88cca85ab00a428c82d52a152c2601486c120ae037c112809900b20f04495890326b12b865708be716121b640968b0096131b3409693848b971ad44288853103a172a497c099012a24ba57bc67109f917ae45d887d025617aa57ac099012a0aea576c021280d15061b185408b4f1b342c685a70c9319243884541862a09e48d889cd0a812bae52f89f695c31a8c09692d695bf1a8c1a286b4955309e448840258052009428c42b5a7ba0ad21a2c34510a12a8e2fd90e09543415c47b80de8ad315a417c8a089527195c871475f8aaa1d7a143c0eb050d1de63588978830f14740c3457981ea1de2280c5ef0af10e8633183a0823b140408e43c386c60f0a48bc1071b2d202e047880a8883137c220441f883e18922b6c6d10ad91dc636a891686ab1ab43b8434f869e0d521fec55307f9248604a8920850f010c14343a18dae0e822e9c16b0ba515ae24d856a94e718f495449778da225da488d439122129c635784dd0fe12836290852d1419297e290852d141128ee51d85511661258651c8557164921ee590945914711c5e2f88adc8bd70f2443d412d902204b438b85eb15461b3453986a323c62a4c5548a5f155d248e37286e705691c5e2f581fd025917ae096892314e21c5c4918a671d0225842f5812b0a563f9238bc923025a1c5c538ca6d14611c5e2f184f512462a84358812d0e2e3a04533812b283246e4a27830b0a9e0c743ce87bf040629c41cc837519ed2646749899092472abc408892315bd0c1e154830695433b342618aa095bf17c44dc4ac5978e14944e94aaf8be22be2554c5f10f5d2a8e2f88b1294e717c4345c62f162504b627a8a730d16178c0968aa187be10c2096ca73102250643d68ecd025917ae50c85eb137129ce53985f11466156c57c4a73902217c45198b1315f21b343178aa094c72f6c28e8bc6946317945f04a0594e6522c5024a2b8d9628c2345c68b0262298c27a868b09863b34408830b0be22be4a1b8a32825b0c2c2f88b1314662bbc2c6855d025920462f88ad0825b2044096468b89ea28ac6ab8a1d0d624c6c3459450945717c45468a2a8d171abc2f186592762176c348868b13312a8609b944e952717c45864a8386162e4a540d00102d23c0253dc1e315b529e61ef8488871b1a543448999071929d6a628ba090771a0441d49e9989e14944f44a73a9162a3a538c5e50be22b82537ccd70a3a33f2536d1e314cd29ae5a9855516e1299e3578a5989ba1e647404a4f8066138c3f84a4b97ba14745e543238d5e0c8a516ca591786155c52746fd8dfa2bb42ab8a2c8ebb1d7428b4a2f945e156c5254a65861604dc224c3d30891298e36586cd2685284e50982b494c30c2ca1b4a5f8aa6386a52ecc730aba29f24c4c6b11311296e74082ff07d5256e31f8126910b1a6c4ad441396b63c1c20990c68e3724f4740466d8d461adc38d888509ef19b427b4a598ab64eb2491c6a3061604cc292892294a332249e4854d16c52936a4c8b09199d047608e89bc945f2bac2ae8a2e949715645164a4994921ebe3d78b0c949317ac67d851d19a9291e67d8aa318823352518c6cd162d28ae57c8b0d150628ca50ec0d101ca133a392c72515f107ce0f98080942f034405b4a13a7360ae2508c0d301c6084a502c559150927d61ed88f093cf17942f88b1093cb08cc31347258aa6156457641f383e61c924f0d469006d27764ee85050a060f7449e49dd89be225c49e83e50a111c5615a871505710fae6ac83eb1b4d0a6e31c829a93b74ca477f932e93a339bc70d49c98d96483a4d6c3631f21262640a8988935715845a149a98232051a4c4cbaf270226221a2c79d27c63a020c8c37b19c615840c8834510e5268e2af893293370c2c18e855f0e3e1e6a4bcc979192123be2b088ee92f320544bc8c09175e324c1bd898910a21ec44d1940492f320544d483691812266c649837b1312214c4bc8deb27e206240958b45039202cc448cc8111220c9463949a988b62ebc5548c3e931b06442a8898c934729f40c88c809337324c4698ac4932b1564959498d90c24b7c42549898d6a4cec3518bb08bab194c32a80e688b7116c5cc845b0baa2fca22dc45b06e22b7c5d849818616193a42fc69b228915262c586a110bd06d60da854892c70c5c3f8495b89ba24da4acc0d11b652526068916e928f0674486481f994a072228cc36b103d079e0f385188317062c15a47b597c64f3a0b7c8cf02dd006600c87b48c1f006430748278032209a094c0190251180e00c8602928b00645ef493d803238aa2a2c0190a890d5600c83548557006415545978032165a49bc01915e9001e00c8006925b00647ec492b80324c52091c019024501ee00c807a924300649d549198032529a48bc01925ed244e00c934a92230064a20490d80323a72485c0191c59242600c92989207006464748db8032236a47bc01917a10e1e00c838691e3006450e41958032065225ec019097923a600c943291cb0064a1d48dd80324072468c01911e1230e00c8e98917f00648da48bd8032457a45ac019239122c600c8dfc915f)))) (q (q (ReplayFast.packedGroup 6 0x2482229c63d2952415448643f386160c3456042318d6208c41f9812d136e111434f85f108a627fc53f8c970e2d114e1f985f10462111434f89b7025a1ac422986fd14fe1c5e469871688a729cc01094510b2a114a4dbc3f3025a08c43af8203088a1b2c2f8881115f228cc6268a6091a7316c40843f387e6131c60f8b1a8e4b307c57944c78c6a32fa1f9c3f314fe131c65289b715dd131e1f98aa5088730ac4698b0c87e7131c11889ff1d9a0fcc99d8851103a51ac2d743f38462131c4ff8ecd154a4cec428881d03f60fcc99d88510d3e1b2c51387250b1a110a4ffc63d1efa0fdc66d8095015a102c1c3871d0d2608340cf8e7c87e749441f989ff0266326a552c203098d289e2ac8a2694ff18d44db8c4c898f131c99d88510f3a292453f445383261c742294a7fa566307c37e4a49a742313a4bfcaeb18821422263c23112fe1a6c2638ecd1492307c5774a6b8d3e28cc9778aa49493307c95989958aba28ca4bfc209132a15a44bf4a278c6a20d24dbc8d3182526566268c1f145e4aca4a3c6a317951d7e34d84c68e4b33fc65c818719b11ace34f8c25183629a48fe89e2881709f41e1941f135a12a44a34231881608c422286b30bc60e8409646b38d961d6435985f10e4a4fcc40846b38be2204457793f30aba080c51943a190762e7a118c995074208c453793f10d962ad4559875f15610e864ca86b31a3652ac1d08a6b0e5126564db8209132a29ba4f3c8cf206d26de35994ab1701102e35894510816279c513823114de29249f889b7156a2acc295942094df52ac55f4a49a3c61bf462b4a278462307a4f3c2090d620ce42fd9062932b080c99d88510f3a1d0c4db8a2711962ac2359d33b10a21e745a68c1e8817265420589e714921b2c72b88510be21c94118883488172654a1f86b30816464c2d78eaf14de4cec42893f107e613cc5ac46b3932a50fc35988510f3a29fc9d08ac694ff265453f823125da1ac42fd81fb067239d447c4a7f94fe2ba44f38a4904624872574ca7f287e2ba4205919325663abc5374ae994fe50fc35988510f3a2d349588ae8969b4e8462e4ae9903a31544d08eaf196d26561018ae904621ac4a288995256626046874ae9a5da28ba205c40b0a3a2d32258c4b115d1029607780a4935f190c85444f78fde13da16ec2dd135d32962aa92b2932b2f1c5de899517dd325e586855515dd323e214858690fb33dc43e8cde991b309443e8c1a87fb2d741fe8b6c99131c14a4448ff826e23fc94f86b28c6704dc319909898fb2d7484c8a4498f72be484c8a3295d729cc02983f689ef13dc41a4a5f948a2cac46589c6941b2bac52f852518f127ee5068c7d0a4a27ea636c52110f9317631a8637163d316e36885e306f6483c321865928a1315e34f86cb267623ec428886b0c6a2aca62accd715f646ac5b04c5384c241ea20fc27b083d1eee3dd8b18985312f424444f98fc213e42414c278196035c1829430982b305421f8c2695e32adc21c490f8132025406580d7121d2af650e8d9c946b28d4578809f15791eee3dd8c68959f11340734acd84fe039a2cfd1970b3d0c1e028830695932a6c1238c4e953718d465a4a8795922a6c2a78a86959315742a88ca882531a4c0944ac795922b345638c29159d036e1e980da989f18d45de4c4d8c6a2bba5ffc2591dc518e631c8b7e9693207c5a494488adb15442b6489d913a10ca126cbff049918e631c8cbc988329cc02783f6953b18d465745678ace3eb23ebc4ab0fad2a5654a855b15392c46588855b0a9a2a62521ca430ab615445aa4c3d8c6e2caa600cc010c6e14745ae4c318c6e2cd25a4c053169130a62f28186948729042a68a42983b51cc672854d199d306631b8b3c982318d436d46598b2a19625a6c6350c6e2d32606c3d326420f1254ec54d1539302e1ab839103c70d5c0f191b0980718dc5bf4c018c6e2db230bc59d0c2d19ae331866a97eb30041bd837517e930065c4837317352e5e9ba84868c2f083430b8099172d2d2640f80b9019e481a545c3d90c76113c2618480901b03949b8461d81a2034c32f46178cae083430e861701ae2f4237cc6a70df22a2c43a441b8d96515a202c4050836300487e840921f11016202880c881718d431b8b48880b101487d840b21e9300620a8403220d2e2e31a8cbc932f52dc4cb837306ea2e2a5ffc3cf07a2327a540ca8121712fe6261863b09112fde31a8a0097e71b4c6064be797c64c0c1ac4bdf8b5e3abc1e98cb497af337c28e8d0697ab32bc28e8c9c83cf1a2434a81eb03cd2f462cd8b97233e197a5e7c44f1b0d2f0e7898a20978318dc4e349f38bfe20544f94bab879e0f4464b4b858dbe1b4c040947b17091c1e2ff870693e727cc870498d931a2fa2383c8150e0d133625184cc974f1fc4019933896b70f445044b05960a2c52565cacb1e3e444c5ad4ba19fd63f847ef4b9f8da6165436243ed80660fb2258cb0d09622bba5ced40b0102499c90d939a954f082c2ea498d986e34545538c35131a33c2206c40d1dd916ee84381691ff916d62da85b70b76433a2dad0810b6a4232206d081081a4212005c00b0c490c0e08283029733210c4bc4b978c4a189c04d820c972340fc774825d20a52e3e02b83ec971b45745e74b85891249da0a3c0330042051a107c0d101c2083a5b8c03d0076000a5adcf1f1e31) (ReplayFast.packedGroup 6 0x80c0f780070d360b3c1b486b1065e0f241ef83e5010626240d782930c762fcc1d884dd0506104c2ca86af173e0b8489884770391104e2fc8412850718ec23e83a72626207c07284a500620a0c31342938d6e214440e89290e862de20d7c2cf0156080c35b8851103a0cbc1e48929000e0f9414981ef025604f40d7820d0d0a4de20d7c743035e37ac59943fd89424c4a197cda7000d0abe21985fe800f02ac1b482cf03f622a40ff81ef000e18fc05986550d621acc19c89f3055e0ecc17d824b23960ff461483e124d6115c19791470bf639ca157c8a90d8200a46e58659044a00dc1f082ae8d6f4cec35c86b50a931a8c2a446b386d207ec45481ef067227cc31082fb121a12f422680de8c4318fc05986c1005209ec13b823d07c230a22d3c6591289102e205865a87fb1cf409193bb01bd001e0038655280202ac00b8c370f5a52ac1fe4487a9562d82197d2e50d061782003c65501560b3c1b486b10da618ec19781fb067222a44f983030cfa166c2ce839f12060f8400343038d6207ec19c81ff03de08e431d86d306061a143598487207a17eca2f8e7321ca29bc1cf8a1f0b4e401a2facf7f22b20a0401b44878baa1aca197c655015607ec19786650b2a17d2003c59d0b361a4c31d85cd000e188424346658d621992359c63b22b2188c9708ace8d0b18ec2b9930f1cd117d6a1f94ab0bea2cd2197c0ab03f61ac432a82cf0cca321ca558a51065e23e2332d4ab137d12ee9d08c3c865f30c461e832f17010b3e05586850406199425d8a27227a1a7c16744bb8156478c25d46658cca19cc96c44bb8c6a44f434f86a309762f72342c6850caa257c58046858d7221443ce8a491601196601a92e68cab080c055418f831e240a2d3cbe302c20c5c899454997ba292c2938d571761111631b93828157152405585a7088a12fe18583750e3102ae2a480ab097d169e4088549a62e15222d2c36304fa3df41fb84df012a02c44748911101a03ea2a4cbef14ae4cec428879d064204dc2bf8bc68887162c9d4419184fa302a0c7c2811221049e34f86a3031d02ae3d68795024e17bc4c48d570d621e54093812d0b4e08dc2a486550b2a064413e84430e3a02ac1c38de3283e4c645ab4191951a17c42d28a6317ae28cc0c88b028b4b321c35b8e1b10a216943f7887d0de2323232ac5e5148d15261b3863b0da61c0c3af82090a921bba2d3c1270bde1e542d386551aae262232ac1270be2195432c8a368cab049c2f886cb151a19546008a630eda473c63d46598d0a341a32ace57243a214431b879d18fa2caa2d3c795024e04b431d85ef0b4e1a6c306877907be142491282848b4f049c2f886550b4e28dc5c08bef19ee337c31b830b0d9e50da2d3c795024e04b431d860d162208243ca81270bde262426186cb0e0604b411b85e30b4e214472b94950ec62a9c32c46558caa321c54a8b8127e62fba32ac795024e17bc3bc84c304121b2c58886b30b4e21444398e57158a3a1c1bd87348b4f1e744358a5e868b130c1ef85870a061424a4392250905049e093931717dd06bea558b7c831f52ac596412790f6169c3ca863f024e06bc34d860d068a063a0d7d33b10f6214431786cb035e2a3441a41af824e169c3ca863f0caa1832093c1270d3e21ec44183c90b4e4cec3ca862f10a21ec43ce86cb256651640d7834506ce1c0c89b8502835f306c5e3884b035e45b2093c87b0c5e049c535487b824e4cec428879d2829169e093940127e221ec595933b10a21e7440e884f0d3e0c2c2d38c7c90f74fc4093933b10a21e749d08b2889a745a44d788a2888709f4713871d01560e1a1a2c3450a96154454f434599ca155c54c4127824e0d1447341918886064456e4345868a4cea093c8e7024e1e5443d933b109e44a45e9890714ae2f6c8b4856109a6190c4e98f7f0cd21c6a43dc87b27e2258243dd33b10a21b2c43d48e7824e4cec428879d274228b452b8bc714c623fa43dc86b1655049e3ca81270da618ec4a1875f0cab1ac41048549867205242b48d8e824f1b2c99d8851145e20d43ca85490b2a049c32a855110f60cbca558a3a90f752ac59146558f2a295c534832fa67621443d8832f28ca190c13491588a931b2c99d8851145e20d43ca87b10f3a049c32a8549116e52ac0d7884b1475152699d88510d9652ac593887b0a922c72093c7030c761b4c1b0812711cd1956a558654945f1e5431d8637267621443ce8b2b18fa4ca434d860d1669195698b8a388a5709f48c08655181512ee31a8dc509761a8c29589d694530f44636429b85d60a6a513d317189d1e5651385f10f2a2bba513d317189e2c023cac795296a157431a8995902211143658ea091c70c345414795a86a52d2337c3150f29198e09b8320846308c42f89317189e307a118caef046218d43318995097e2b4468f8b1a8cc7198c517855d15be28a2331c6352566172c33783c907a604ac2848afa8b97172c332866311c527fe2ae863514c906a629381a8936f1b2c3b6466b8cd629320d4c635035119ae26e888d14e204845cf41a983520f3c335495f8c6a2f52490cdc31bee10ca337cfe90cc619bc8f248e7a956290a469c5e912bd1e562ce879489bf166c5e7402789be009a38bc54d11cd1bf63678da485c31b4c17041b58aa206d2033c09900cd0c4e28e8312869f025c1a740fb81f6)) (q (ReplayFast.packedGroup 6 0x1bfc34c8c7909ae18cc2bd863b03ea255c60441b7975e005c153409f813e4a2c9cf85e3175e0fc441893e91915027e37f8017192631cc31a8203187e0d5463c85590e9d005e6498699175e0dd41bd8c3f18121c041b086d50fae027c0db80170ec2163a0dbc09f1916324c5d78375187e0c2c353829714fa06dc642829b18f20ed4097820913ed0ed62c6831f0c2a19243cd429b826e0c7c3d088210e6a49420dbcbaf0fae222418582970aae228204fcc93175e0dd461f837b18120d843e2936714fa1f5c5a28c93175e0dd461f837b18120d841b78c7314ba027c14d89f7025e06dc9da878c8537324c5d78375187e1f5c5a2837b18120d84380836f052e0cc414d83b48faf1f1453e8c93175e0dd461f93a10f4a0dec60486d506c21c0414b87d7111618ac36d8c7912b629723ebcc93175e0dd42e48c3e8f8b324c5d78375187e4e848e7870106f6302434c876111211eb6353832912da2122249c51f09251df62bf8c788cc74e84177877c86db1e7433141c5838a0db23cac0ff1b6d1e466d389fa8ef32dc403a46978d2e465c092892a8e7f2d0439f826304c241e239fcef704be3bba39ec0630126125495e47378e624adc80d835e8e6b178c9cf4719a35e145a378c42d19a5138637386e506024dac46182ba890b141428484e11691025604a809b09091ade73e8693032502be057823c82df05bc99446b38716020234fc4c314f11a762f4858b0b8d1a16357879889a7214442788032252134a24cc0ed093112d6246845f1181100620084b48cd74a04930849b1da6055232fc65f13760bbc4e3466596ba0bbc628465f85de27aa32acac315a5188e07293d88c43097c77d459ba7ba46641594589a25a3a921f6c01d07d915264dd93f113dd1496252865e89df12ac2f044bba102126c84444939d2a479c45d448792d2039a226c05127651106383895a8827415c06f83c9087a1cda1eccb9709950cde31b8aba85ff0bfc2204127866e049a1a5c14310c6141a19bc14313b10cbe682855519790c0e291901e81b7156406d42d3804e31dc47842cf8b16301a142c58b10790a0e6828b3119210856a52869c841b040c24440698da601a2093c9f5122500a631d844f07b21202002c00715c218ec05586d30d6200a4002836b024e130c2ff84f51f7a4572093c02506d6309c31d905701be02bc226844f1b9608f4106827b0cd2089c09386c1173e4f12093c63b277e07c44578b750c410016014800701561ac40938005098617fc27a91e30676066e11c9062800b00140938029000e2b8431d80ab0d624fb48f1833b040249ac0cd8b431311049e00280290606049c2618a0c815f02bc9674127860600140148ae10c7602ac1418293040249ac09385e30871049e0558029040207c4002830305062b844478285024e0d9410a42858b2a175499293dd22b10a0e4c4873f0bde52aa10ac00715c200a400280ab111e18ec14981f115160a142c3812711d208547544127800e049c35a885b0f8a214440e8283248e0b3c91784ef132e0e6462842cf93d229d41cc4293815e4b2a142c029000a15c42b7800715c2223c05582cf024e1ad4428855f0506491c142854d0a4a283a142c007024e1ad442791290d62121c4cb89d4800b00a40038ae10c7602ac36986b1000a0dac0598c27004a48148a3830306760cbc2618285118a0f7c1f08dcb22e20a4c40f40058052001c570863b01561ac4181833b000a0cbc0cdc3df0336070c14240058d62001c181833b060200a457080ab111e0cbc1ff84c303e2080400294511545001686b90a308ba18042d885950baa00148ac90e3089a234416984930fd2375a197c6b10bfe13d4870430380520bc60fe80aa842b130c545863b037a067c14288c507c20852167c8e9042a067c7544215841a17d4676818e834b1f5c31140298d6202ac57081a50bde26242f89451005219ac9ff87ae835f113c01b41a5800e2b8431d86d301561ac40d78337034a085464489f2842b00946e580b31aae0dac8b881c9103e067410a865a852709f432d84df116a24420d2c0070d6206bc19b81a50526355c3c84293834a06bc6ab8e811312369c095852d0a4e0f2474589c285071b6414941a5800e1ac40d78665066e069414182938c6e2f047dd8b5c85071ae44288e6f106906be05591e3035e0a0c35a88510f3a4e8453141af815606bc3588007066a058c14980b3051a11742ff83ff16f63dcc49d8f088527001c3588ab8835f02ac14991e318020a0c0d742938156478c35c88510f3a12ec0d2834b034a001c358833513a10a0e34f8548835f069447d86cf29562d5428e8b62834b52ac52840078caa001c0d285f1192e31344ca41a58caa069400385f10bde26244dc8d570be22c34408914b10a21e744e78aae834b07ec0554029a08a2042003c0ab040602ac16780070d3606bc31f80b306d21adc428881d03de07fc14183c907be0f741f2925500521b4c5f983ad0d8209dc07385ab118a11342c484a50c4500a640e89290f6202ac16780070d3606bc31f80b306d20a4c0e48189034a0eb4360802904d208947128037033e30ca149c12b24650a0e05582cf000e06bc54b90570942355c98941af8156080c003869b059e0da40d786d505e2056c1cf947105061a442cd8e4d031d0a0e34d86d50406056c1cf9471060506be05581ff03f6) (q (ReplayFast.packedGroup 6 0x5cc02483ff01d210ac776908105823ff4268908306a236547b287d501fa468c0e083de89a33bb4840908709a21002246c3511ec90b0610a853282e70854160907f00ae05cc7fe9085058241fc02490810af210b42468eec8af32bc4024453380ae05ce08b81728a1b11947b2450ba4c24a041fa801325d105ce0b9814a85832adc05280490792142c7fe908501d20b04776450b819210ca24cc5331b5d0ede052845d08d2112c7b24049876e012483f90871dda114620e801687774a9c80c43b78776420410a80e9210e1264776841108a21344842848f076e4d743958d83297e3d921dbd081042a0fd41db8b8e89a303a423e84711eca0de48414451a10208540748e7107821144841449980ae029404243bba10208540748117023247147fe9019056e468c84384990e4e03a42088f4d1b06421423e8f6485833c3c3909281058101260528048842b42042b183bb210a08547fe848d0933469c776448d81d23d348d182c1856e13fc80c421585820ffc84383bb210a139c07480a509ba420410a8e3b027a369c7788eed1e9a468c3fe85310aee42240ef81bb20320adc0b08ffc842b0eec16090811aae0ffc843908509ce03a4052844b1eca085483f83db085a3bb47a683790ffa420c29884618aee2d7c8444455856e3ff210acdaf008611a410a42c187760b0443484dd211610e40ba888d28a10b061dd84390582369a1ddc3bb1b4d1006052845487770eec052840108ab12842674401880210ac77683bb2102421c84180e908a30de42308f64884b1d5c29a440189960eee1dd908087bf0adc80c43bba10e03a46d3847d07be11c47b29083234e3bb41bcc41106a30ef424a90231b0503a60748163184640ea1a0cdc3166e4c22160c0a506f109be2329164840b0b6c254845081d33bb4074908683d322b42d341d1884a005a0e7ca4d1785048607790410145034e5f19018818303043e440cb88d21cca052c0a5019641fc08390852102034c06780d111623d9423481d08197041c84280cb091e4202065d08701fe3bb406580e98b7605ac2b18fbe8197032c776826f0efa034c06780d111623d946c18721250203a47fe82b7203213441a881ff26ad03a6137812103d2081489340cb84de1a4c34486950efa034c06880cb1c0a382483e80f91eca03fc45f8eed20ee0b1407481cf03a640647fe90810f8a360c39092611b2a420c34b903a81d33bb401d808d04de1df407492bf16ce089c815426f8fae421c0839085058241fc1378f79210109be160907f04de032c06980a501a222fc83b80ff1dda421c3be8107210a360c49d87210e560a3414787c70fd640ec83a8aff1c424234300861f0776420a160c26f0196034c05280d1117e41dc07f8eed0efa0b0449d828d051e40ec83a805926a50bb624690828583032c05280ff1dda421c7028e090b7605ac7df81170a1a142c5d18945207509be22e80a5020e4214232908308d24ddc83f41d1820e421407484010fce4adc6d740c1a4c236ba052c107210a42240528577210d02960839085211212443be908101f23d9407f81051dda41dc01d81d12106119406080a505da30ba0e8c0ff1dda00ec08290770682041c84284910efa03a40e884b3185e1f945b392d110aa0a3414786c683a3041483b80ff1dda02340318107210a12443be80e901a6033c22e84690af241fc83a83c105821154300826f0f0a4b249b292eb26a226146c181d11ffa058c5ec901884df0a3c160806304de086400a903b12563d2424c81d103aa406408f8ffc8af311742348613078241fa1a0d08d0fd202340318107210a12443be80e9019e0b1c2bc87e70fc64bac40c860901fe075480c8eed1ffa360c08f83408fd3041483b47d781f23d923e2c16317c50306776803b00ba41dc0468107210a12443be80e901a2119405284b3185e0a3414787e316ce41d430480c1235a40641a9907c8efb041c8429087084603fc776474fa6a641d239ac93b051a0a3c81d86c793f241d2324c3710269124e58d8af913722c342498b028c2b1b5498e92088b1f135c09b8c2c826b04d4095916d0f361e7496f87bf110e350a09ac0b306d604d40e4456d86e602cc57287bf0f3a1ec48b69331211d0d3e1b38e2704fa26b41e184df06b612a48b0834e8a7b0d9c31e827d135a0f0c254861d22c2284a28cc63f097a0a4c550450f8fea2bda27dc5fb28a2439a272c82506164b1a22bc133105613ea1f8c53d0ba9002e32b82e504b6002a1dac0ff101d0b4e287851709ca1702153c6a90d4a2fc214dc5cf05ca488214bc6a110ae4e4a0dbc01f288d050e0488d74825f050c44b41038042040c22b80210206005c36a812f24620202097c021006600d447b873b0e72100c3a641038daa25ac04280d3020648645c24017802e26246484017802e06dc61f409f8a3209e41694017854e324c04f8c85002e1a64380812f14fa1d8460493290f362ebc8948ce3190104be38082a7053627dc34c812f052e25d42e48c811812222c2b64297853627dc097809f190a155c14b888924e10a9e14d89f7013e321463985550c6a0a5c5d7882f0efa513a14dcbaf013e32146499275187e47842b08c80813f06dc61f809f066225f42fe86c6813f027c5d7939f0bc617f49f48c8b05362e7c7408d59237d0a6e0db8c3f175e027c53e939f0bc64fa46458c810aa2) (ReplayFast.packedGroup 6 0x1ff41eb85310aaa11bc2be407b9ab646949324077a102421c0218fbf01d2421400480ef035606b480c80771ffa003c7fc90890aee01ea007c48f01d20294702857500f64224155858323120b4415f8033001e2d7c8ca81d317e60d3483e407b891e19ac2de4077a472462c743917e80e73bb40758015a10e420c0218fbf1dda00f40748015242e421200ad0871dda02942508015099e12840218fbf007a03a40528e051c12117423a847108e63d9483f841d00ea100439081ab035a1ee494090191ab6209c9528ffd057e0e541d6839f1b8241dc83e833f0e6a075c1c186f5211900568438eed002a130c238845120fd00562ba908700863efc776803d01d2005403987270ffa45348a9907e802b3bb40528015017a2354512830721023d9405d8077203100562ba908700863efc01e80e920fe107427989b4802752b403a4009801241dc0658eed002640ec02c80e9081a21b4146807a8013032c20680cb017e0a347768013207601640218fbf002a043c80c8097021a3ff4004810b210a03bc02080e9014a10046c1845d08ca4bac84183c111ee2d7c112908920ea12441028da1211a41f40eb81428197004c81d8059002a010c7df810d0fb23ff205fceed01d21034436401580863efc02080e90026032c05f80151dda360c39192410272139c436828d0802117411f903a80f70a3c3a74015a10a004c84380cb017e010c7df804101d2045c22e801502721d1c3ff9377211215dc2984015a10a032c00983c1022e117402684e707d210b408f908b00863efc84384e908d611b48429081091e004c84380cb017e026c07780e9014a381c25c87e70fca4adc3fd92c907f6127c29b85b10b6a16cc2dc8015025a12a4389807b2282180483a907d061a0b2c139411f88ba11848434117a10a42042478013019602fc0218fbf00820482065d087002642140218fbf008203a4052908308ca032c776811707fe52ca08bc0431f7e010484290831bca4202065c4230801004e842907f002610548434013a10a41fc07480431f7e421c5f587310e8a03bc2798ceb0026032a076c0431d02014ca5040bf87fe0f0405280bf01da0e9c84240ed895e0ffc0218797081902fe1ff80a508e252cc20640bb893612842ba809b00863efc07480a5013a01040ec8827210e0afc07680bb03ae075483e8ffd05be22d408f907520ee0a3c05f80a10356068419f82e91dda10443bc87210f0249846a7933e817f421c05f873081db421c04684a10136045c0769077024622d4846907d0dea15ac03c41178936018c95e80bfa56e499403cd14d20fd01de0218fbf035a421c02bc0431f7e043c074914d20fe013e932946119d50126787821f0969010e8408043009e369a021c04900ae3d9402180791ff9010e0a880bf014a012402b8f65190618fc027907f008603a47028e090a2e15c402f807722b6406424c908480af010c02b90850ac6095205fc0a50092112c7b28057210a010c2b18ffd017e160425d40bf8092421c027907f0806010c2ba80e91aaa1f548d187fd056e14dc80c8231023241a202bd087009e41fc2018049008615d424783b701de53cc259404f809e4214840908724223bb4208804f210a4844776804901fa3d9402b80e91b061c8439392810ffa02fc273814d022e04641ef8ffc817f421c021857501d214c2027d081210e012407480a50812013c3f392eb02e6420c05f8f651b060a1a05fc4770895013e84080bf009e421c204848f00ae010c2ba81471dda03cc259845d07dd051e0528a54809f421c204848f00920f040a3908302e61f9c027817f1dd9013e021857501e6013c28684b282e7421c204948e817f42048438409091e01240218575014a02fc1e08027210637dc7b280ef04dd02fe2739081210e102424780430aea03a429887f90ff649843f38d9521064de42538b5f1a4e11747b280ef0965013e02480fd210a02942259087008615d40798423009d012602484d081471044843404f88ba11dc17684b280932adc024907f0356010c0dd9019009e03a40e680a30b02422415b874b24d250b429f914d2105028e08881cd01d22b648428eed01d21c846c18423210d01268438049009f158c7fe40498086013c3ea80492101013e07484548093496c93290850b024222021c0e9014a01241ff8173058241fc027821503560eec22e84751eca010c2008eed019242047fe80bf01461cc439692950cd60adc8448ff9203102fe024817301d20ffc10a81ab0776117402784751eca0b0483f804308023bb48409087014a03247fe80bf1d1e1f5422ac1bb23460f7a200cd8301d6364a1ddc1730802013a10ac04f02e6029410a8475089508560528215050f295477642159eca085408c901900920ffc0748d830e424a0408b8454842b0854834903a80f3045ca5e404f814a01e40648eed210601241ff80e9210212340e1804f042a45e403cd08302e601241ff80e91ffa01e421790811dda0d446ca8f650faa468c15b901903b201da03cd08700f2015481d40799ffa420c02483ff01d201e48408d950faa468c15b9019037603a402483ff210236543ea91a3056e406410a817f135101e67fe9083058241fc02483ff042a03a4776803f050e01e43909281056e0eea03cceed01d201e46c188d5144a35fc7b24287858241fc07481ab050e13460e18f648583))))) (q (q (q (ReplayFast.packedGroup 6 0x30741e883028177354c74f84071d2102e605589b2816f0d9c03440b58f9a4f92052c8d31d5648ba051c24717d1020e60a8c3480f742e485984111e0101e6377868106ad01de01389e080e71bac34091b080af277417f40538baa4602027c36104ea0e141ad404d89ae134a024cae10e0a01a2023c4d70bd5010e05682b88067010c0198047262e2caa023c0332956010e01982390bc61d64a28812d066a204431b93a1000a17c43d28aef1bc21b6c2ac83a115f100ce18087bb04720cd4825401587e60c72009c6a1054d003e77986211e4d0026007908300863efc0749081092a005400981ab001200cc0bc821d20fe421c74787d1248233ac08582e88067420477680a300863efc0048013001e420c84080e91c0a38241a88d951eca4d743958ad501e241dc6d4903b00a211fa004c009002a42041ff804d0819002600981ab00123d948428015008e03cc0194047801e420c8408d9526ba1cac00981ab00123d9400a80431f7e03a456a80338d923bb2009c0152102003c84180431f7e03a40239085006645fc776840d007a03cc0094033808e421400a81db2102003c84180a51c0a38242ba803302f20d047b280ef08ca528c1ff804c8067011c842800f2106420424a8eed081a00ca023c0152102003c84180431f7e03a402385750b02421c844804902f23bb41bc84111eca365407e87d520fe1ff48a74049801e420c0218fbf01d22f8c74090190a7e0b72023c015001e420c84083bd00863efc07480a522fe3bb401e908706f210447b28d950c0a03f43ea87cb20fe1ff491484f308ba14d49cd82308067003c84180431f7e03a401e80f3009201d483f872b0fd612cc22e846518423d92010c35317990056007908321023ff400a80331b2a0ffc01080a5022a40ea019c0431f7e04340079083077a125407480a50fa21f5496991a3088e055415b949d2112406483e8097113e382c45540219ffa4204007908300863efc0748eed007a00840198d9480433bb40519080802b010c7df8ffd001e420c840849501d2117400a907f08ce3d940108eed0aca01146aa80338faa4d748d1872b042e0c9a010c0431f7e04340079083092a03a40238dc3160e06ac80c9087039a100c675850b0e8100567fe8015210a117484080a500423d940198eed0856133428b4033801e420c0748379210d00867fe8015210a003c8419081092a010c7df80e91c0a382407e81bd20320734010907724223bb401e80f1210e104403a850b0e41008607e805308fe36a200ac45d001e420c052846508be3d9483f8053184248dc58381ab2032005407a9077055240ea00ac1cd00863efc0869081001e420c00a874b252a49a439e8197057e14fc84481df116212ac84682c7059a41dc14f9074802b07340218fbf01d20c9a007c00f1eca0054023908700863efc0529081004202dc22e847508ee421403b907e8043008484490872102010c7df80332032043c0078f6501d206ac02780ed20fd00560109089006640640078f65210e10f4776801500e603c4842907708ea0c1c840841100f206ac02b407980863efc07480fd046241fc279842524c90086010800f1eca11dc83f8475210a117484380431f7e01dc8404021894e003c7b280a50042476405c4021801e3d9403c807b20fe008425380431f7e00cc80c810f001e3d9484380e9014a02dc0d58ceb0e8249dc300836b035640640528e0500d20aac13b9075018641f41d4838a80f7003c0768f648043129c0078f65210e010c7df80a51a4e41fc1558021058649dc840908508ba01de0609228804318040218fbf210e003c7b284a71a4e41fc2798045067e00cc80c810f01d20afc13f9075004204e43a0878100f609c410c828d23e640ea010c00f1eca02940d58077016e00845af40778066003c7b281ab0136113c03b88e900f3014481d40779cfa113481d4041803a0c5c73e80b48067003c7b2809b014a01dc84484a703ca039c02081ab2312494c018801d0066049405b80b5232a389c23c827506c60b6438a404180824214843800f1eca01dc84484a71a4e41fc0218fbf01d201e47fe810d19d61d04930925b210101ee30082bf067e09fc139907480f301dc844800f1eca06f491c4077801e3d940de8077001e3d9421e8041210a01cc84380431f7e370c23b907f0a1213cc5484077801e3d9421e8041210a01cc84385770922010c7df80e90356370c22e847720fe13cc20a807709661f9c3fd80ab0a7101de0209085001e3d940d580f520ee35fc81d40739dda03cc00a4041801e3d940de9200801f421c0218fbf00823bb4075800f203206b42e980790011003e0208eed01d2421c84084111b061c9c3fe872124c2010c7df800f229a41fc2798e8f212214d424e85e5052d003e21e804100e6422477690872102104425380eb210a00240d592392342003c7fe4041a10e4204020907f229a42142048076808342048438041009a3ff40218fbf080601ec03b87772111013684380431f7e03a405281790106013483f850913e10106840908700863efc07483ff00ee12bc8a6842f20fe13cc0208ffd02f202ec84492650fa2490417a80d2817705e448b87830a12001c5054041a1020ee40218fbf09e6018c020808d01d2381c086807b01763a3c84880c5064e34bc3a9830f0ffe193c29a40bb89e601043e887d50f96) (ReplayFast.packedGroup 6 0x18d43c3422d9712313c14242058e5e208a0add2430e020cc40a483af0756051c39786990561051e10e825b04ae09640a382a1003e285a0a7c5c104da034a09cc13903be145a09cd24307560ebc19881490e0220fc3568699149e0b4c28a924b0d1a056c11c813903b216042b7820b190e053c5f989210c5a28145d68205043a1bc45d089fd193220bc5dc4205a07a096c88241d9a906083c12c821c8273490c11c868d09aa0eac1d783310292178ca4381d90272087412d825722a2007c21983c92766159c5ac8a4319862dca0ecc641029d056e35685150d1a490c169833102921c0441f85c9290e07643f086f1085e04e40ad8ba1181e374465141d98d5a490c16983ab075e0cc40a481d9043a096c12c814722a20a84068892083b31ab492182d30662293c0ec8d890866128c2c08b2083b31ab428a868d24860eac31f93470e320812069c0311b96095c10e401d80da09ac00e924307460d84356924306621a64069415b951e294c185815b10462a1200ed2430746490c11c822d06c20cc40a486ad0d3251c413983590b9a2f8c0ec8255043a520c07f801d0a2e15bc5664273a4860cc4356826e81a751c4069801d949e00743f8869506b24c643ae427197c6272c28b426f8d2a258a116c25b045a23cc2e6426b80da490c198812b1d0215a212ac3af24850816356924306621a6416983ab22ad07ce211801682cb104400b415b8ab218d4224406d80da080c38086ad0d7e1f4c2f1924306621a640b2883115ce056c6d383c9040a1a6435686bf0bc6056c00b807103e614a49ef8cfe82b72b9c00b825500e2056c0f9425596b6081672f859113c5059638087d3002e490c198835509960f9c102816514020f3450441658fa60d5400b852904aa3274a2e816484ab005c294857b08ad081650a8ccf1756056c22b406d80da081438086ad0d7e178c9218331162e2f8450c8cd5153604cc2728bde840b1c0435686bf0bc620c45f093e91a1507ce3f98255228e08e477441658fa611741e7835509960f9c87d406d80da16c4052c7010d5a17f435f406da4860cc43808699072a029445285e30d762c5c0b28b2b16ba271c12381330b1601b445b88310ec21e6c61b830b0d521e9c9d4832d09aa054428a4165a4860cc408fc5b1023e2f1c4e9887f0409047e9d087a1104246aa052d2430662047c3808395107e2c5c2f18b7b0149054e7e280031f8634047e0411fa4860cc43808699072a22942f186bb162e02948a38831229202cc5d381f2814b162c0a980a506de047c354830b048e2b5a0a9ca09178e3274354830b048e0592052c58b014a047e4e98c4f177a04cc75788cf023d029614685b100da3b2c5fb8591014a278c32189ad254501b6123830b0d52162c0999233116e49643bd87a910521e8402e806d04ca0cb419488d30b8e20841628153093a0f144a982f682cb18d4757881b104a1e9c3bf87a5065a099c0b288b6803b00c400e91cd0ee109563f9874c847f372c8b8402b80562712081c103176d087e3f086f1027249ac5fc8aec843b3ebc75f825d1f55085e7d08ebd04ba3e8a10ac0d90b2e13ba106cee301d108168d58be083cb1b6c60387a51be1047e18f8675023d076e9948c2a805700c401589dd07d9075e2c5844483ab162c9d085e911e9073609b81bb8642103c28787a28343152c2b09454832f18d42aa872882b714a42918cce81eb2d9c07440f38a422c2a076cb19002b005405540e98322005451980e9161a155c0cb812b16361b2c07a80f2802b2b4458d86cb002a31340cb812b01d2325ca274015832e04ac0748b0d01da2b7456881a1137200543cd87a525be216c8a58b191d1a2b8c1b481bb15f2056c1bd8b1a82b7065c09589b91d1a2b8c9b38b130e02056c186826b1576369c41f895b0de21d320ddc1a1137203a458680ed15ba0c344708b02834303a45868197025603b409f8af922ee2c6460e8ad115ba1b4400a879b0f3a4b7c3df927515c60dc4324911b289e0e5c1488aba82b703a4586851f0a52056c57c40ed832e04ac0748b0d01da2b8c58d8ad1116e0dd43cd912919c62c0a0adcd57002d03b6074815b06ca1b540a78b19163606843d780ed1cad0686074815b0daa0d940a78b19032e2c3409f89b90e1e03b6428879d032e04ac07641979d0203a457c8c1d032e2c643d78ad1224221440028aef189a0f4c27b4197832249d40748af9137204cc249419195a22c6c25f8ae282e71b3c2c740ed916e2b42074cb1b01da2b8c56886a706ea03a4519887115f23a04499812b1335010e1b5804282ab18dc6bc4147a212166a09cc6f109f104b6677898c824f16545e841258c7a107a090c55b0c65047e2ac8c0c822f165430b411580b24e92077c12b272903a658d80ed15c62b4407481fd137103b610180ed041226e2076c0ef01da058c0a4810d8d5a03f626e879881eb1a2c369862d000e0cdc9b48b1881e7513c56840ef81562c62076cad11d022be417c88b706161e6c3d187f516361b2c3538b0309ae22ec3888523002e0ddc2c58b0e81d303b40748b0c81db0dd40768af91d0204ac98540ed9606058c2a680ed1f762c62076c39522e903a68f085611605039e2c9861081a70d3c29e40478fde200c02340cb86c60642062c63112e1030e26e812681831f7c58d40bf8cbe26e2044cd7d0112334c10640bd999e)) (q (ReplayFast.packedGroup 6 0x1a4c38b40ef800a02ac0618139004e2d4c58f80ef1d0104e609c8005027a054c5df8981196d054e002815319322ecc2f2837524e6158464a4153800a147472b8859102e054c74a8bb482a714749b0413d800a030c5a88ae10b2a04e4002863d027a131c5ea8c9d1cae0134653413d983a00143928bd5243904e60028cae81b317c400a40c3800e0a3405ac6b10065021e04c809b01ae03644a7407b8daa1aca038ce81004e00b402f84dd234e158c28b888d0a2a077c6b8868909fe17e47548b98804f1374282812723c6009c19c8070804f021c09c84dd0a06009c09e807a80e301c40168127234e021c4bc853b001a17e459f4071805a478c09391a7010e001c038407b80be137434d86af173e030c18c4071867601ec05a845b00d614b478480710ca902d61c5833b02563c0485c80b5002e278c2138deb0546275a03dc38b06762da403d8016804f021c01691e3234e049c013833b15c228841c58b69016b158c5404027810e1374281802d234e04e4093869b016a009c3e686af12f217e44218203099502d6043815309ba140c09c813d005a1a6c0ae894505aa02d20aec02d02ba094c1f5415d8ac6145c26e805f0cee0d2c09e808702a600dc0ff8503005a46548b980df1a45054e26e832b111a05b2043c4dd027a049c02f86770696478c016815303fe021c4728199260632ec63a408789ba478c8d3813d005e1fc434486af17ce021c2fc8517094604920a9c05f0fe21a2489691328273478c26e86830da61b545d3808126060e2c5928513040641b2093d1e3162d049642180168187465c2ce81248107017c4ad802d06a901260b490d6805b020c5338da707c6020c6ab81530092001c0168e810256051408d811901861d7c73e8b8b0dc204e2016c4dd0a0a04f46d383e307b6355c0618127005a23c2061c1530092001c041839b0cae0ce427d40a3a6be0af2024c04902a6020c19d8da71aae139c0b7815d1d02369c1f183db1aae04f401680a3018505be2ba83ff15c22a4c1cd86570a5e1fe4930940b21aa3654867415d9d02020c6d383e3028a0464055811b1cfa1bca024c15300be1a6c02481531a1a355c6d38b8b079213749e98bed0b1622dc3d088210b59054e0418b168273238c0a940838106369a093c035014718f42ce80a281073a0409d808307b613744f68d57005a180c0ae871a805b18f4016809901ae049c09c415d810618f41ed8d57014709ec09c40839d02355c8f184dd13da05bc0518231010600746778c37079208c400e8a87237a223468694512935028e041801d23c6355c0b7823102ba0f6c1e484dd13da017ca1c88e5122223a498c826904f222344538d0d0cae0e6ca2885fb18fe425c0518b14810705741ed84dd13da017c0c68aa901063a048f184dd13da46f2041d1e302de057426e888d0a2a355ca05823107921ab40418d0c831b05bc1ed890f0e3505be0ae83db09ba27b402f816f254224420b7c18d09ba27b434d8d310d5a30dc5708cef034d020e5b48335216a2c140b78082834f1abc3568d0d23c6355c54383c9059d066601b88e9290905768f18d5716ca05740d38b250331069e5b2815d1d02478c6ab8231034e02640d7801d133d069e09d83db09ba27b48f1818d127a23a413c8885237a069a0d7d1271b5a39420d3d24b11e608d20aec3db09ba27b48f1818d0d36069c357888d232e057401b832b035e3a020d3ce81034e2d9426e89ed23c606bc592838b041215ca0d7c5410479069e0d393070bf5069e740817f09ba04ec34d818d03d21a2421c84dd13da08f411288ad02762d941ed8d5700be2fec2a2900d041228720ccd21924ae37dc45e82b2831b355c02f84dd0daa1b4c36f85051b4e502c0408b25243606348f1819908962d9497141998da6502c04086d5173a2d9492b418d8d0629620a9c32f23b9053e2fe8868828f026c0d741398c4a072c314411f9596005a07fc059009610ca069c58b0bd2111205ecd8f1b221bba044c6af149d021e1c3835880df03449b1406d93ce4e8200ec0e9003a01b4037924306621aac38086bf0bee29649218331029215a4044857b07ce3b240438fb28113490c19885690292034c05e86df01121cba069d2430662178c00b856902921c0434c83d1178e4fa466c87f3016e503205ed2430662178c00b856901a605242f192431d1648cc3aa83310d32125c19087a10f4620843fa8925017a1fcc4a1940c81a703fc4d8406f8e021aac35f85f70bc6490c198869900de005c03889d31362226c1858ce71436034c2b480ff94122d6c2ad81ba81a7165452784dd1d022e7ca3481b712a223a418c40a58bd21e1a00ed24306621ab452c801d248601b4198814904d60294380883f0d5a0ebc0a7813901a61f84378842f0ede45f407f82d30a2a007c0ef825703b215bc10f8bad1742047c15985c903323ed208fc149023e054c1238b1e81a701b4052826b003a490c380833102920ebc0a78139075620fc2f186ad0d321cbc0698239043a40f412d825704b20e2400f822f01c2039410793b3220a159ca009407028e130c24183c92806056e3d08821245d051e9d9814907de19045c68ba1147e2cbc6e88b4a81a701b400e9243014a1c04135833102920ebc06981a7029e04e41d5883f0bc60ffc0a39109042e056c0018205045a3f1c7ca8ec102d20632116c247045a) (q (ReplayFast.packedGroup 6 0xfc6f340b98bba5142039c0b900e608e40db80e382ae377a05cc07304721a6403cc3391bbd01ce03c81b70d320bf403980b90672033655b923c817319fc446817d298501ce0df81c700f20bf417d81c50d96181c0db86eb0d321a6c374867f0396038c48c8c1d01722234066932b29264f743ee824b0c8e114c2f182af19de0f241bf80b3263201cc9e3812c8173072c24580e3036e06fc1ff80790b621a6433f83391cc60fec3e89269074a397444680b903561bac5f18161182e36fc08581c91ade0a7c71441cb80f2181c0db86990cfe2434191833903de02e637586e30d321a6c3748149017106fe03c86990bfe20540df41c7800e01e20e2c079000e1a6468b40cd80f206dc33e86790cfe0c8c06641578cfe22340bb94c080f301e40e286e90dd606dc33e867f05b2055c12593251b8e4caa03cc6230dd206dc33e807916ea489a03cc699066a397433e86eb0cf61b8c3748ae116d201e49ee93af2649071634c83351ad906de34c85fb0d3251440db81bf875e39ca0dbc69928a23ef205cc0b9017906d613b8b7517f900562b08014836318dc88e41af86d615b20d4c3012095026604c809b1b0d069e18a8878831f4ca475b8320831b220436b81d4811f023c7b04187848e03a20b7c36312922844413858882db4e8477f933682d31af4793408d86ca063a007c08d001d05762a8854f1512478c5014003800634aa0a9c0030e1504f6001870c824f000c17b41178c3a195c29284a5074e081a077c7b318d5033648684ef2655030e9438ea70b2d024e31b872881230c8436c81b0811f1934825408d811a09741319094811b314c858408b8812005a02dc403002d011e0518766802b011c20988131c85000e00180150006016c42889050d4617c435a405b81860234045808f0f3a000c02d839506c60a24475831b061252d42958a30811b02340558002811b030c045808f04fa016c1ca80030d62023404880b3012607f419d8f6881871ec43ce92630185023e3c5808d01220a643ce808e81874e8446f4093809a000a047d3a1118d022e570800280b7000c00389388007030c49c805b0006235a02dc05b0186064202dc2ef011a024414a83bf0f864cda001c003011e024c046805b12f622e404589671c1e20243b58db081172674045805b130e1bfc00181530105016e045898300b6017c4ce86ff0d3201a202dc99d0dfe016c0498091132220e441b87b7100e03340778551252d03be4ce86990186023c049809112620d1c94b891f0aba25d44a640cd811e024c4b785511c1e151c4d1895c8117016c2ab899d011e024c046808b12f6385c3b281b523ae135c2a389670abe4c1a045c08f0126385c3b291d71cce25ca02dc8b3000726740618003011e024c4c18939134a25cc7338561100e21dc6e489048043045c0c9400380060dac6cc80210dfe049c0b440218126023404886d51b7200846b3816d1ae500866dc8bc50daa02cc02d802105160204072927680b736e491680930122368c71991ef071e38e2001c08d0122000c6dc93272646359a001c0c30dfe023c046809101de04f40c68e1f019a07f42c387630402000c02d82ad1ea2202c3fb86192786514c281934e8007080437f8587000614240ae40038116024c0468091246e4ddc0018f831ed613c40b786ed289212141f183db06a6063c32040cd831a04f407786ff099213040f881fd0b02069c0c38509191e03320c3c18d1c3e04f44a985590dda061a0d3c08f011a024402d82ad1ea2202c30c9276831b03bc1bb818d0982022c9a386ff0d32023c04680910b02071c0df88af1eba3d4440582df1aca3d543308f5e831b4d1c1b2898b0dfe1a64047808d0122161c3b18201038e06fc7a8860f0ee63d7c7a785bf1ead04f607781fd0dfe1a640d3863b068a04f43b0818d113104f609e88cc834f1bfc07781fd0d3202349a38993038e071444c869f000604cc4b240efa73e178c07793471c3e1bfc0468091034e11742ac8355119a25041e78cb2834f254c37f86990ec2069c49340ef83fa0d9444c81a9026603bc48a85231b76247a0d4c365011e02440d492db123506a61b281c51d01069e047809125b5063609980ef1192023404881330f19061e9a38e1f119a04f40b7c94b0a9e25520b6d3590c2905a634c9347228e387c0aec9650ab2254a0a9d2931b7104f631d895d011a02447498789053103be73f9262818700744ce404d8d62001c077807101862db409e80c3009a054c280898882a7054c4d58b4682a715542f781a8827b030c0028b5101de04e600386b100e103ce13e863d07861adc53d862681df01340028c1d01de333c262813918e22a740794139800a03bc667804d098a307431a898901e717bc07940ef809a04e4077804d131204e4002831309ae329a09cc04d000a04e46378bb30a4e44844288289176504e609e85ef027104f60268988827330740d440ef89ea061a026c04d0c6a03bc60e813901b24aca09ccbef19be307431a83d317ae19b2077c0ef009a18d405580c3004e369c5368e81079204ac7518b77272a2c9a077c04d0c6a001c05580c301de009c6d38a6d07923a8c59d40ef800e31ac0038c51183a013431a8007276e317a026c007000a2b8405580c301de312c6238b39173600b4621851d1cae213c894804d17ea338c622404d8c7a0dac6228561009a) (ReplayFast.packedGroup 6 0xa560028b8a852700146014291800a1b82147c00505390a2e002839a851300145b44287800a50aa142c00519dd09fe002899e84e70014634426b800a327a133c0051979098e0028cb084c30014555425f800a2f2212ec00516dd09560028b8284a70014682424f800a345a126c005198109260028bf0847f00146704235800a30e2118c005172908be0028cdc8323475c89489c1109104e6099924e81db001468840d9800a2fb205ac00516fd02ae1238bee808f25ac3ad8046811b158405c402985de2e92003c63b052600a40464005800a04e405a4005800e06440558005262e2ef2055c0d9000e0644055885301d9036631a83d30ab203642e5422d87ba08b200cccc9003102d600380b4832317c40c8404d809a0932032c6cb00ca182c20d41938d96152c2b088ef10c2199c8eb88408043067c13e80210326189c0218595278908b61f288f082fb18fc0be421fa18a42fc29f9024843b04dc5ae4153849210cc00b412782a61f4205bc6a70bd2091c46991db04ce0994163864b070203c40934001800202da034c00100d1085e000859e841f00041c642078002219a102c0010ec1080600082e083d300042d041d980022b9a0e5c0011001071e000839c838b000430641c3800224da0e0c001125906fe000942e836f00048a341ab80024a420d3c00111b905f6000894282bb00049014157800226620a6c001075904fe0008ba2821700048cb40f780024572071c0010ddd02f63af807081574cec4a386b4809b005c2f7804d267621443f780ab145202e2055c0170bde001405580bd296a2eca05ec0170bde0134a4b80bc809b02ac026800507ce005c2f787910d72214442980e3194203b631a83250171038e3ce89a1177e273c501404d85e20132055c04d015607f405e80170bde02ac07180ed004e18d499d8851000a03da076c0170bde038c99d8851000a02f4076813901ef525c3a18b1e81db005c05c85ef079e153c2e540e38172001435880070676005c2f780ab004e369c68d80e3079214b40ae85ca817b005c2f78007017202f4628852114521fd442c88ed230a2ea205ec0170bde02ac00386b11d0204fc19d8005027202f4071c3eb149e1abc00640bd8a5a152205cc0bd003a02e205ec0bd18b103362948016817b33dc25f8bd28177281c07440b9817233d40c88005049e307a05cc00719e901e631b88a080e70f4400b403f800225d2018c03105020c549c481a6807b50f42ca8708800300f4000818501c500f606680008047105400b40018d3203b401e80790b6200fc01180730dd61a6437480b904720ae405d80bd1a5a34dc0e08d530bfe038c00083c9086500061ff8d3d297635046a68d45077a00040bd8d2081c71a6419c40bd8dd201cc37582390e2a007c15c86591b961a6434d82f304c6097470c8e230bfe02f40b1823f1b0a05ac70e40bd87fe16c405e8e0d1e1e1c84930835f1c2102f634d94bb1b12384470a80b3279a05349ae80e31b0902ee01e86e900e61bac01f80b904721c5400f82b90cb2372c03c85b100461a6434d8e4f1a66380471f82f3038239642ff83ff017a391472394bb1b12394c72580b301764f340a6935d1b16038e3958ad4817b16c403986991c8e123c7eb8dcc817701cc34d816302d608fc6c5403d804601cc05d8239044a4d54146823d00b2015401e8e4f1a6635a47228d8b08d2106449d816b1ca500f601e80bb044a08f402c8239051a4d5401f80230d3202f4131825d1c32358c7068e231b6a1cdc70840bd804602ec9aa803d044a08f402c8239051a00fc34c8d491a5a346469e81c11b6a354c39b8d4081771a6401f80ed0173042c694825d1ba501e601f80730d3217eca288d531cb2388c12e80ec807f1a6401f85fb28a2096c6fc80730dd61ba411181aa807f00fc11c86991bbe038c19c403f807e008c03c85cf127e005c21a82511bf101e6011867d0cf21a642eb85ff086601cc37586e904a20ad201fc0730dd61ba40db80731bb200fc131803c807f01cc37586e9036e34a2011c1c5004606fc03c403d8d3203b2011c157007e02ec03c85e3038a03dc05c80bd1bd2008c01e81c31b0102ee05c80bd007e01e40ab8de91abe00ec011c6990176008a0abc03f021701cc6ec40b9807e02e42388dec817300fc05c94bb1bd902e605e803f00f202e4085807302ae376401f86e900e61bac15e8d5f00f2098c01f82310d3228d20abcded0dd6055c48488628217178c33e867905ca175ca4840bd807e34a205cc0790bc619f433c8699017101e608585b1007e07141ff8d291bf237a421480bd1bce05f40398dd901e21a6403a816300f1071601f80171a5237a42088df4821700fc5118df8817b042c694403f817a00fa0e0c07304c2097c69941bf8bc610da05dc5b128a100fe05d803f086d06de11193dd03571c5411c403f8d3200fc19c8699007e17ec33f817b111900066e5823900e61bac34d86e900020fe468e87d5047e37bc83491a302c6028c15b81c11a4902ee437801701761a6440a41578d360f0423883ee807f00fc73080bd80b201cc375869b0dd208e432c823d07de11f4051403f80e61a6471f8d37007e055c73985ff0bf60ffc2d88e631cda02f4004919b02fb1c849309090817b01cc71f80f10dd61b8c374829b28fa39dc05e849d02d637320abc0731c7e04b613180e88217)))) (q (q (ReplayFast.packedGroup 6 0x3b430186290502039a054c083005a0ce40544081811202bc041802d004e008406f85e71b4e0f24101847d08e24c4c07284a5164a02e44f28233010203b442f814d28ee0ec42a5808f04b9037e04180270065022607e808300e2369c1e48e81025600b41f580df0206478c01080890402056c14d4103853e23644db823081fb02bc04180fd23c60a7c05c86cf1b4e0f24740812b01be4db207ec02d0106132c1f580890001026631f8af504f6180c15d84770c51002e31d86d311d2026433788850015039e14f80e6815f00b404180ae81ef00b452d40df81060a5206bc16b21ad03167b89027035a3f52016c083018a035c000802d0065035e0628e81005a020c26e8685041200ca062ce8109ba035c3428a6d111a367c09d8141005a08e423180c50bc608dc41d81c2818b137406b86af1d021a140a0813b131e29b44468d9f005a08e423180df01ae29b4041802d1d021374342813b02820a7c4c786af1aae0a5c6d380c507920f6c0d380e78522467206bc083005a355c14b829b0bf651442c580830472019c2d48dfb23c6208414f88448107020c74040d5a0a207cc77240838d5a03f406a801d01ae039c37f82ad126600fc041856f0716040a073c13b0282137471d86ad01ce4cac4468d8d02be493436e80df0ae5039e0a084dd1c76035435685151b1a053a06bc0d701d1037e07281570429035e06f80d681c702348f040df803a0c0206bc6ad09ba035c0ba851481af08e409d80d50d5a137423180e701c6037c0ab815d01ae01dc4ac40df8d5a137406f8b6681cf08e4073818116cd039e231814109ba38ec06a86ad0356055c0ae80d7127a0aac6c6905b0116417a071c4dd0d5a037c82e40d58d5a043426e80d50f9e037e0bb851481ab369c36e802d0d5a08e400e830109ba035448e8869035610b407a40d58dba00b4356810d0472007418084dd0d7a05dc0c1888d03560832062c0d50ae502be2ff906e815320542ff906280871b2c1274021804207ec02140678672066a021c3390036019c533801b008608e40e7905e80cf51442fd819a8087080c010c033003705641018067033a067c0108e55015203b431e801b1b5a2b6c02140a980ce056410180211caa06746d686c10c5e02e4127827301b2099c2a78d1e8043056410180710042389c3ed826904ea0564101806701720a1405480ed033a062400d8afd015e153411740af8b1a3a0c21e8267032a037a010c0b9004202a626b822e8043056403383090172062410180a9100a21d405780ed0c7a00844d6843d0c86383c11f8c51267a097a057c62f0b1a1b3c18d876d0f361534388823f0d4e097a054d1cf06120c6a033c15904061b541b280b900ce0d6c1ac826904fa09e4184831701da163405480c51066473c057807103e207f40b0814b03920a94071858316ad02be056934c815318fc05980f7039207f42448aa127da26f2033c15900ce02a42c1803e815305641018067095a0a140f58c6306de02e41b280a91d520e44344869305c61784076829b0516039c05740a985420562033c159040607f4054806706ca3aa4344831702c2144a062c0c504cd02a60f8815880cf05640f884e301721a5473e81590406006c033819306ca1b541ae827904ea047405680a9054a066444b80e3022616140fe81a1009a1fb43f082ae823b1a443438203039207f409781e9023a227402681a1867a087a0c9c3c708b1019e34a835d04ea0d9431f80b300ce0654431848882b302e412786cb06ca064c0ac81c704fa39f41ad869306de38bc12982950c8606820e3c0ed02b2098c0c9824f04a60364133843f0ac216341b286a7039619d418488a306b2201c1b7887719c505660c981d902b21c1413f81c68327094c1278189032603b42c680270ac21b2c06c822f0d4e0c2c26b91d32895072e133843f0dfa135c013822e8327152c12781890d96056414a8193135a190c0e5419382b20a54127818906de064a00ac54b056200520e5c34910c1071e05981ef03b218fc1b281c9009e07fc1d981fb07522c240518359097a0f6418b822d1379010e021889282b309f431e86d5016607643608705038e0a8a073c6cd01ce153c71a40af849a09ac352854d1391027e6ab863f24aa027c0e5823d015e0ff40ac41cb83961c0431f80b306d60c5413c80a328fe078c6d64135826a09ca000c70304aa17eca2882cf02fa000414586571d690b3ea28829b059a0a4c3c34255852a03a414d82cd014908c612a824d04623a2a100c09b0639075e2c5820103ad0b362bf8203003a0a62165cbe1058f17a407442b797c20adc07441318262436c6698f0b03e64382131c54b0a9e098a03ac3ff00e90b161ff83f485870ffc1fd4017880e005a160c419002d0afe2108016856f17b400b42b58be6005a159c427002d0ac628d8016855b1bfc1aa41b58c7a06d202bc6a923b500be017805680a752a402942ab8d5e0e22153c3630a55026604c85f4854751c4205420f8d1e083a150c20300e1080636c93d6817b1abc26e863b0b2a02f4100429f81721544130429da8ee03b2118c3cf002d085e2188405002d05ce3548172823319646e5821702160c6204dc30d061608c2020d39b12fd00661b18031013602c423b8037003204640204057806a015a002c00514410a6e0028d0c853300149604283800a0a0a14bc0050c71) (q (ReplayFast.packedGroup 6 0x204dc01710b9026635f8000812f1bfc00040958d760002044c6ad0001021e35580008107005c6284081802e24d203fc017189101ee00b8a3c80ef005c53b4075802e0e2a038c017042501b600b8c6480d7005c63040698bee0002033c0171749019600b830080c3005c19940558d860002029c0171679014600b8c5e809f005c635404b907e0002024c01718a212fc5e34045805a2a42021c017120100ee9cf80008073000437f8f1b0b0d00d601a905c806f21a400040358002013c48e8037012e013c6e58239051a00e486c90c701fe145c24d823d03c208641128223240e426c004833f006a0b2499f8785256e0b1416183bd0b7e434482690dc8073000494586ad006e3fe48688239051a00dc0278e6b218e03fc24a83bd047a0b1410c82250446042c3e8909b00124a3c96482c91e2d00de000886920ba22b432c8dcb0472010c0cc803704320894111909b007200ec0744039802e013c4568dcb0cb2010c01b822300120184112909b043208e40cc828d0072409c03f842d2182431c1dc8049008a04f43c288fd0a8501160228ab71fa90126088810f200603247ea403b802e0a34027902700923c1c9f590a126d60aa49a08f71216e03ac01d88fd27aa01d2021c04f0072435c813807d00b2014402a8f0721823dc40628fd501d6174a01cc04f0092014c021828d06c641748e1823d009600e402880551e0e3dc406280eb01424d1403a4053802e01240358542809f000402780530d561b0c37286e720ba011e023823880a7435c7838165218d013e0a78000809b002c69c40438086012602680491e0d013655b826d1faa400c0b390d680930124801856301ae3f52021c017017e144201ac03511d209e43ed4041802e03040d4402f802e08e4060830101aa00ba01ec017047203041808dda805f005c11c80c10602414a016c02d0aa202e2016c02d199e000405c86cf273e178c0498001273e178c37f938716ba336402f8068805b337c00b8c5101c62f1a013c0170421008603981ba803b4a2c0004017803a0002009c00104b2055c3489304800b3c24861801721910006005824f0d9608bc0008c1d005e094c43091d7002600141b0802701b21a9c05c856109ae4bec6338191087a062418486b700ca03b2002c001046a307401789768003004c101829f002608bc0008235005e082409c8004802700b4010829f005e0a649278012805b008414c829f005e493c0164021804208bc144809b007a09cc05d80b4807b09cc1448235005e04d413385590da22eea017c24f045e00bc019c4d7017100be06c93a10f461fd43cd912906161a9c117862f01da1b6436b862d08861c4414d85a3007a13f4321829902664cf400281fb04e5004e0098234805b009c11a402b8e9a17dc39d808b0e92453403d401b8e2a088c4914013805600b4893801b00260a6c15381e700a5006e017802d224e006c015801904fa18f4043836300663df4509805109be23a415380b90536162c13080d902e608ba019c02f005a20341b7801b0056006413e829f01f635fc34985a50bbe0a543218261139208fc12489ff049900be0169127005635ac32d402d803600ac1e189ad0c3600b432d81050cb60d8c0da8304805b09f43ed8315062e26b41e184a9005a47c40588146805b09f43ed831706c601041ad401984fa18f41b1802d0d260c5c314802f06b600cc00c8041819e068a019c3150d2a0fdc9e8823c805f09f401686930bbe1c7431e8629224e33b4029801926d6196a00cc63d00320102016c27d0c7a0d8c0658e27139a03446d682e71426196c3138019889e0062015c28500360a7c139824f1a3e0362000c2090daa009c00d800b0292000435782cd0e0605f402f8339041607dc015826f04e2013c63a848680570f9c0268fd0804f008406c800b05320a7c1498043289d003618586a7096d002e041802d102a020c0338339010600bc015802d00ce0014013800b1b4e0f24740825300661e3c06680ed173e0032033c4dd0a0a002c0168659115a020c01585ff004e24f41148227044a088c033817f023e0f249f280330c7e03b431281170249019e37d8d510d8900be0158027001600b404184dd1d0201c400086af10ca05fc38381be805708e4005c02b005a020c005802700be00bc74082090e0603dc55b8440805f020c0058027005a00bc002826101b2094c12788cb019a1e8c40b8775017100ce14f9476805f020c0168033050612bc005863f012a009c14f805f1b4e0204740400b8056020c016802f016a019c8f18da7053e0f248d4800b050d019e04180b509ba01b41e485070256019a036c0b500da0362033c083000a00b401987431d161d5401182c102e100be10485ff00cd00ae041946b0112478c04c829300561b3c05c402b853e4672005c0830526478c01984af005a13741418da7005e18ec74094690056025430180770016039a04cc08300e10226041807101060ceca35802d01120a7ca3b80ed0da602641088da71ab204c40a285f90436046c103409981060a3c7d8408981060a4ca3580210b2208d2040c9dd07920262019c081010601c401940818112020405780a91b4e11c423d8da70792020c14f80df0002071405e829c81bf369c1e48e8101060a7c016925513ba037c02f809981320a7206fc02d24aa27740418da707923a0414f829328ee) (ReplayFast.packedGroup 6 0xa200ccc2b153e07d405c4015800a002c003823b002a00fc0038c1d00d2178c00e801f0032291200fc02d148100760028007002201a41da802f183a01a42f186cb008a01cc8d44015800a001c034800b00220ed411d85e3007e00bc00a86cb008a01cc31b85af104a20843d2801d2742295a00ec55b108900562f18015005a156c00cc21d0041005651c803900f5004e00280070476004c0ec81fd00c1004e0028061000a001c11d8013001601a40db83c900220ed40fe81ed03f2307403485e3005e1b2c8ce9401010e18ec1f8884c802700140038069076a054c008c005000e01a43bb808705a5003e034874d00561ce402d873a800f021c04c86e7012e004c00a809b019a032c00c80070cb609f49c588b0800f00140438099012e008c009801b0016006400a80cb019a026c37386e501ae05ec0c286dd0cba083c2ec810b0b3203e408382bd1b96070421d80111d9a461c2af8045000e341c365862b153d001e00382b1001d001e60e8a2b000d00660028019002a008c03a80870132025c04d81850026006c0864019800a021c04c8097002a008c04d8181030a004c07680c500363b0c09b8e8100590056009808701321b9c372802301ae07e40f6801501fa03ec9fa82db0bb5005604380990026006c00280230302004c04380990dce1b9406b817b002a06f405681290bb900560028023010e026437380130dca0ae49ee82bd014607b406b8185012e08f402c8217086e176c037890a8027002c0438099012e004c0218113012e009c37380c8802700140c28015087200140bd80870132025c00980e50225004e0028185002a021c21b801d010e026436e883b027e1b949ee927d0026007c2cc931b07de11c43144015810e026404b86dd002a4c4c03784a50026176a00ac087000a026404b8065076a005401880e901ee006415880e900aa07440204055800a0264084823917c900c603280150182012400c82b1222a04b4791401996da03a4028816d17b5005600a8019215e0acc77c401983e60afc77e40159df642b40e890b0800f12c42be400180ce00046628b92800339e40008a5700ce18b400c836304fa00c45e3871506da0baca09400180ce241c05e80b317b606bc5c980b90002196c5e380eb1aee00544d68123000d013631a83d30d960792023c073024207342f182b7010e02c2020c239056a3baa01ac035006f12fc595403585de03a2011c0610009006e37386e527ba006c16b9215013d00762ed8d470ca64c6a004c00b0105001605486e50dce002401193dd000a006c07e8dab0495001600493dd003a002c0328035006e01041588047000a023c5b6400592d60014045811a808f1e7c08a81108083002403293dd00823014941905e8083014c00e8b6d0082038c595403780162d7400580830012090c01b85e301d2198c5e3403581521b740048089024a06ac05c8041003a008c12b88f30456002c60e86cb0dca4f7401b86510d221894a00876d239e076c2b0825901ca15cc0954023819e03840048037003a002c12c927d00d2007ca5782410109002600481df1e55002601b85e301521b9400e800b183a01040118125001210bc21680b50176045c28b924b094e06942408ecd0069002601b85e3003a002c60e8041001200d636587288013008c02380e916ce002401a80a90dca1b9c06b81250dba0224564804d1b9602cc36080a3047a14642e8827704ea3ffc08c404d824a02a437386e5003a032c06680711162028c11e80a7159100d6023810e80470134011800582220012011c04d008e02a4372896b004606cc20b40238472007405486e5006e0d0c01a905f00464162026c0370f2a002c0238d3901e9011e054801d0016011c0738035009a047469c83e700ca009400e809a809b03f407f4047806e178c00e800b183a0104365872901d2011c004824700ce013402380410d4a0154175804106e64cbc3de808d0e3d015607480470012091c09280bf00ca040c73c89ad1725013607480470012091c00e8bda808f0494175804100d634d45f0404181d20104023812501d603f403280a900be1b9402680090156343a026cdab1f91011e098800b19be01cc82f804d2185010602080a100d2021c02a809700161b9c37280e9023e337c02380730202430a020cd0f01d204bc12d80a90dce1b9400d80408263002c00e811e825f02ac004404184720102095c23920c1049603480a082032e1c128905e808f011c82f40ff82021d6c4b580fe823f341c1588cde823b047401181f31e05047686182c11e11046e5a78034822f044c0bc81528227468428b411182223c1422890bc8223016c0b28f028193158c0644085810a054a045c1f301163c12087c23901e9043639f80e880532e440744017802e00a204fc0170315006600b80188003027c000402b802e00ac000410b802e05ba084c169000103be00b80ee81e7005c07941058fa60002060c0170181040e00b8dac81ff005c27040fd802e188a07dc017244d03de00b866481db005c32a40eb802e4daa073c0170211037e00b85a481b3005c15340d7802e24ba06ac0171579009600b802481a3005c60c40cd802e2842065c0171291032600b87b4818f005c73240c5802e031a05fc017278902f66cc80008177005c6bd40b5802e4f2a058d30d000102be1bb80008153493400040a18f26))) (q (ReplayFast.packedGroup 5 0x20a400486f70b86171424d8063048a049c16240038046058c074858b0bd200540c684d909b6091c2f486a90616162c1ea84ed116e4964919879b00ba1dec3d4882904ca015c9be832d0006234c34e80f1252a074c110849d0285003600482470019004e2fe8000801b0dd499e86f910ea19cc3a8400580d20006005800d0092000400f800d097e00ec0284001802e154c0068001009a2ef2000c0050aa60034365800100261ca200bc0050096006c2a9800d051a03a436586a7097e02049d087a10f361e941be882d22521e9c36d80b7018e01ac2ca808d1d121bea002c2390016005c0028237001a1b2c07482b5004a04140578c1d0032006c013806701a23a82013c0e9001a1b2c0d88036804b03a42f4800d059612fc035401780160094002800d0d9603a400b806727420ad42f487a5239e01ac0578c1d18221db403f80c701be0342012c005001a0dd4009c2c70025006601180c300fa10dc9c68ee307c20352002c03b001600640028c1d001a1b2c3948093189e00945954019804e0064071800c8033002c0028c1d001a1b2c39480d1004a0062013c00d17b612fc028400581d2008c003809b019600145ff400d801a00f436886d717de03a4a0c8c3b03aa343c41d80d8801b002c66f800b007630745f7830b0046013c4d393a100f21e8c3ce8ea117021da43df8d13098e009c55680b30c9230ec079800d0cb612a416d88da804f002c60e92f9026e0e640dc82eb002e027432d40218016337a00bc01713be225200fc03b17b5007615a8020803318d403f401781de019a009c00717c10036334863d06c609f400689ac801f07744ed8c4f000200d2004c009001e178c36580e900262cac00580650472005c06981d7178e13c482940138d96002c5e380db177a02e4000854d0e51003e07485e90076002c07480090d9630740698bdb1656065c3948001177900366bb871480131a94365830b0b160034007800906ea004c5b5815123c20e642af87bf108e1354289400980120634074400980660022006c187001900561c993a0801b003400a830b0c8a190c01d801900a202343d6401986de01b402989ad01dd005618586cb274218dc3d0879b239e20843d3844302aa3abc26a83c90b6e471c3b684eb0a06020a009c7ab0f820e62006c375001900160c28004802308ec002400f812a0012003c00b000a003c008800700d20ed41f38152801f00140038069076a003c003800b0026005400c804500d2178c039818f0f421e8c41087f50b5616bc33886d909fa011c75b8077198a2ab200cc005002600540058011000e01a41da809b0196011403480190562054c69c94af24fa) (q (ReplayFast.packedGroup 2 0x12fc5f040098002343a003c0070025000e000800700d5000600580010106000c07485e9001a2f1a001c0210003002409b800314ae03a42f48003000200440338bef001e1b2c06d8b93040a2ef2004c0e90006029404885e92466162c36b80dd003a0c841e583d50f362fbc35280090622136c388400990e6) (ReplayFast.packedGroup 0 0xe001400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36251 : (runProg 6 (evenMask 217) (s36251,get4 s36251 0) p36251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h50 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s36251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7248 u28 28),(R u1 Z4 1)⟩,⟨(R u80 Z799 80),(R (R Z4856 u56 56) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨Z2719,Z6406,Z2719,Z2719⟩⟩,⟨⟨(R Z188 u84 84),Z3974,(R (R Z7590 u28 28) u99 99),(R Z188 u84 84)⟩,⟨Z1067,(R Z5004 u109 109),Z1067,Z1067⟩,⟨(R Z1971 u110 110),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2953 121),Z6592,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4357 u56 56) u91 91) u120 120),(R Z7813 u108 108),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5168 u84 84) u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4662 u56 56) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1572,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1572,Z1572⟩,⟨(R u80 Z2489 80),(R Z6114 u18 18),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3517,Z7022,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7349 u108 108),(R u65 Z23 65)⟩,⟨(R Z833 u18 18),(R (R Z4901 u56 56) u120 120),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1835,(R Z5561 u109 109),Z1835,Z1835⟩,⟨Z2764,Z6440,Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4064 u91 91),(R Z7692 u28 28),Z268⟩,⟨Z1108,(R Z5041 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5716 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z6652 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5212 u91 91),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z5962,Z2256,Z2256⟩,⟨Z3351,(R Z6870 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z646,(R (R (R Z4725 u56 56) u120 120) u127 127),Z646,Z646⟩,⟨Z1637,(R Z5438 u91 91),Z1637,Z1637⟩,⟨(R u50 Z2561 50),Z6184,(R u50 Z2561 50),(R u50 Z2561 50)⟩,⟨Z3568,Z7055,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7499 u18 18),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4927,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1885,(R Z5597 u127 127),Z1885,Z1885⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6496 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4171 u84 84),(R Z7743 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R Z5752 u127 127),Z2061,Z2061⟩,⟨Z3119,Z6735,Z3119,Z3119⟩⟩,⟨⟨Z481,Z4475,Z481,Z481⟩,⟨Z1461,Z5248,Z1461,Z1461⟩,⟨Z2313,(R Z6002 u99 99),Z2313,Z2313⟩,⟨Z3412,(R Z6897 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z4776 u109 109),Z683,Z683⟩,⟨(R u65 Z1692 65),(R (R Z5465 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,(R Z6256 u28 28),Z2633,Z2633⟩,⟨Z3616,Z7099,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R (R Z7528 u18 18) u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4968,Z980,Z980⟩,⟨Z1926,(R (R Z5644 u56 56) u120 120),Z1926,Z1926⟩,⟨(R Z2877 u127 127),(R Z6538 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u91 91),(R (R Z7764 u28 28) u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5122 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5788 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6775 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4577 u56 56) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1530 126),(R Z5276 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,(R Z6048 u18 18),Z2404,Z2404⟩,⟨Z3446,(R (R Z6949 u18 18) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4821,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1751,Z1751⟩,⟨(R Z2665 u99 99),(R (R Z6363 u18 18) u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3670,Z7147,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R Z7261 u108 108),(R u1 Z9 1)⟩,⟨(R u80 Z803 80),(R (R Z4865 u56 56) u120 120),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1823,(R (R Z5529 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2729,(R Z6412 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R Z192 u84 84),Z4006,(R Z7594 u28 28),(R Z192 u84 84)⟩,⟨Z1074,(R Z5011 u127 127),Z1074,Z1074⟩,⟨(R Z1976 u110 110),(R (R Z5699 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2957 121),Z6612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4362 u91 91),(R (R Z7827 u99 99) u108 108),(R u71 Z370 71)⟩,⟨Z1235,(R Z5173 u84 84),Z1235,Z1235⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5852 u127 127),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3318,(R (R Z6844 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4698 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1600 u91 91),(R Z5420 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3527,Z7030,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R (R Z7358 u28 28) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z4906 u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R (R Z5565 u109 109) u127 127),Z1856,Z1856⟩,⟨Z2770,(R Z6454 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z287,Z4084,Z7703,Z287⟩,⟨Z1114,(R Z5053 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5730 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6672,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R Z4412 u56 56) u120 120),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5218 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2260,(R Z5974 u18 18),Z2260,Z2260⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u109 109),(R Z4730 u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1642 80),(R (R Z5442 u91 91) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R u50 (R Z2582 u18 18) 50) u58 58),Z6200,(R (R u50 (R Z2582 u18 18) 50) u58 58),(R (R u50 (R Z2582 u18 18) 50) u58 58)⟩,⟨Z3574,(R Z7064 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R Z7506 u18 18),(R u65 Z63 65)⟩,⟨Z938,(R Z4953 u91 91),Z938,Z938⟩,⟨Z1895,(R (R Z5605 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2839,(R Z6508 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),Z4199,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R Z5766 u109 109),Z2074,Z2074⟩,⟨Z3124,Z6740,Z3124,Z3124⟩⟩,⟨⟨(R Z489 u90 90),(R Z4510 u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1472 u30 30),Z5258,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z6010,Z2320,Z2320⟩,⟨Z3422,(R Z6910 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u110 110),Z4782,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,(R Z5471 u91 91),Z1712,Z1712⟩,⟨Z2640,Z6272,Z2640,Z2640⟩,⟨Z3632,Z7105,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R (R (R Z7548 u18 18) u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z4976 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1937,(R (R Z5650 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6550 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4326 u91 91),(R (R Z7778 u99 99) u108 108),Z334⟩,⟨Z1177,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨Z2140,(R Z5828 u109 109),Z2140,Z2140⟩,⟨(R u126 Z3204 126),(R (R Z6802 u18 18) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z555,(R Z4588 u127 127),Z555,Z555⟩,⟨(R u126 Z1542 126),(R (R Z5291 u109 109) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2424 u43 43),Z6058,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3456,(R Z6972 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4833,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R Z5504 u91 91),Z1760,Z1760⟩,⟨(R u50 Z2670 50),(R (R Z6374 u18 18) u99 99),(R u50 Z2670 50),(R u50 Z2670 50)⟩,⟨Z3694,(R Z7155 u99 99),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z7287 u108 108),(R u1 Z15 1)⟩,⟨(R u80 Z807 80),(R (R Z4882 u109 109) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1827,Z5538,Z1827,Z1827⟩,⟨Z2740,(R Z6422 u99 99),Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4030,(R Z7613 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,(R (R Z5018 u56 56) u120 120),Z1080,Z1080⟩,⟨(R u7 Z1986 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6622,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4370,(R Z7839 u108 108),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5186 u84 84) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z5869 u56 56) u120 120),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3323,Z6855,Z3323,Z3323⟩⟩,⟨⟨Z609,(R (R Z4711 u56 56) u120 120),Z609,Z609⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5427 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z6132 u28 28),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R (R Z7379 u99 99) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5580 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2780 62),(R Z6468 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R (R Z4110 u56 56) u120 120),(R Z7728 u108 108),Z292⟩,⟨Z1121,(R (R Z5058 u84 84) u91 91),Z1121,Z1121⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨Z3071,(R Z6700 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4439 u109 109),Z453,Z453⟩,⟨Z1439,(R Z5227 u109 109),Z1439,Z1439⟩,⟨(R Z2264 u43 43),Z5984,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨Z661,(R (R Z4748 u56 56) u120 120),Z661,Z661⟩,⟨(R u80 Z1651 80),(R (R Z5453 u91 91) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2613,(R Z6220 u108 108),Z2613,Z2613⟩,⟨Z3591,(R (R Z7085 u18 18) u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7517 u18 18),(R u65 Z67 65)⟩,⟨Z956,(R Z4959 u91 91),Z956,Z956⟩,⟨(R Z1918 u109 109),(R (R Z5614 u56 56) u120 120),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R Z2850 u56 56),Z6516,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,(R Z7754 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),Z5772,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6745,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4540,Z493,Z493⟩,⟨Z1485,(R (R Z5265 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6020,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R Z4809 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 Z1726 50),(R (R Z5484 u91 91) u109 109),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2648,Z6292,Z2648,Z2648⟩,⟨Z3644,(R Z7129 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z161,Z3881,(R (R Z7561 u18 18) u108 108),Z161⟩,⟨Z1047,(R Z4983 u109 109),Z1047,Z1047⟩,⟨Z1951,Z5656,Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z6560 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4332 u91 91),(R Z7792 u108 108),(R u7 Z340 7)⟩,⟨Z1196,(R Z5146 u84 84),Z1196,Z1196⟩,⟨Z2149,(R Z5833 u109 109),Z2149,Z2149⟩,⟨Z3229,(R Z6811 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4636 u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1554,(R Z5297 u127 127),Z1554,Z1554⟩,⟨(R u107 Z2434 107),(R Z6076 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,(R Z6996 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z788 80),Z4839,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1764 u114 114),(R (R Z5508 u91 91) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u50 Z2681 50),(R Z6382 u18 18),(R u50 Z2681 50),(R u50 Z2681 50)⟩,⟨Z3710,(R Z7167 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4895 u56 56) u120 120),Z811,Z811⟩,⟨Z1831,(R Z5543 u109 109),Z1831,Z1831⟩,⟨Z2755,Z6430,Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4039 u56 56) u120 120),(R Z7643 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u7 Z1993 7),Z5712,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6640 u99 99) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,(R Z7851 u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5954,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩,⟨⟨Z623,(R Z4718 u127 127),Z623,Z623⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5431 u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7042,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3809,(R Z7490 u18 18),Z35⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4922 u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5584 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2792 62),Z6484,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,(R Z4119 u127 127),(R (R Z7737 u28 28) u108 108),Z296⟩,⟨Z1126,(R Z5069 u84 84),Z1126,Z1126⟩,⟨(R Z2055 u56 56),(R (R Z5747 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6727 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4459 u56 56) u120 120),Z462,Z462⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5236,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2268,(R Z5992 u28 28),Z2268,Z2268⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u1 Z1663 1),(R Z5459 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,Z6244,Z2621,Z2621⟩,⟨Z3606,(R (R Z7091 u18 18) u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R (R Z7523 u18 18) u28 28),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4964 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1922 u109 109),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6526,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4244 u56 56) u120 120),(R Z7760 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5110 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R (R Z5783 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3191 62),(R Z6757 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4564,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1496,Z5272,Z1496,Z1496⟩,⟨(R u62 Z2365 62),Z6030,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,Z6926,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4813,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1739,(R Z5490 u91 91),Z1739,Z1739⟩,⟨Z2661,(R Z6358 u18 18),Z2661,Z2661⟩,⟨Z3651,Z7139,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z165,Z3886,Z7579,Z165⟩,⟨Z1054,Z4989,Z1054,Z1054⟩,⟨Z1960,(R (R Z5669 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u121 Z2949 121),(R Z6568 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4353 u91 91),(R Z7801 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1207 u56 56),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),(R (R Z5837 u109 109) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3233 u64 64),Z6834,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4645 u109 109) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1563,(R (R Z5307 u56 56) u120 120),Z1563,Z1563⟩,⟨(R Z2475 u64 64),Z6092,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3506,(R Z7016 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z795 80),Z4847,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1789 u43 43),(R Z5513 u109 109),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6394 u18 18),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3725,(R (R Z7208 u18 18) u99 99),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R u80 Z800 80),(R Z4858 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1820,(R Z5520 u127 127),Z1820,Z1820⟩,⟨Z2722,Z6408,Z2722,Z2722⟩⟩,⟨⟨Z189,Z3976,(R Z7591 u28 28),Z189⟩,⟨Z1070,Z5005,Z1070,Z1070⟩,⟨(R Z1972 u110 110),Z5689,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2954 121),Z6596,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R Z7823 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5849 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R Z6840 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z586,(R (R Z4663 u56 56) u120 120),Z586,Z586⟩,⟨Z1577,(R Z5312 u127 127),Z1577,Z1577⟩,⟨(R u80 Z2490 80),(R Z6116 u18 18),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3519,(R Z7023 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7353 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z5562 u109 109),Z1836,Z1836⟩,⟨Z2766,Z6442,Z2766,Z2766⟩⟩,⟨⟨Z269,Z4068,(R (R Z7693 u28 28) u108 108),Z269⟩,⟨Z1110,(R (R Z5048 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2012 71),(R Z5727 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z6656,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4396,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5214 u91 91) u109 109),Z1352,Z1352⟩,⟨Z2257,Z5964,Z2257,Z2257⟩,⟨Z3352,(R Z6874 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1638 80),(R Z5439 u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u50 Z2566 50),Z6188,(R u50 Z2566 50),(R u50 Z2566 50)⟩,⟨Z3569,Z7057,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R (R Z7502 u18 18) u28 28),(R u1 Z42 1)⟩,⟨Z917,(R Z4929 u109 109),Z917,Z917⟩,⟨Z1888,Z5598,Z1888,Z1888⟩,⟨Z2825,Z6500,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7744 u28 28) u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R Z5761 u109 109),Z2067,Z2067⟩,⟨(R Z3120 u108 108),Z6737,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z484,Z4500,Z484,Z484⟩,⟨(R Z1469 u30 30),(R Z5250 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,(R Z6004 u99 99),Z2316,Z2316⟩,⟨Z3413,Z6898,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z689 80),Z4777,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R Z5466 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6260,Z2634,Z2634⟩,⟨Z3617,(R Z7100 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R (R Z7529 u18 18) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4969,Z989,Z989⟩,⟨Z1927,(R Z5646 u127 127),Z1927,Z1927⟩,⟨(R u57 Z2938 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4320 u91 91),(R (R Z7765 u28 28) u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u109 109),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6793 u18 18),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R (R Z4578 u56 56) u120 120),Z546,Z546⟩,⟨(R u126 Z1535 126),(R Z5285 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,Z6050,Z2415,Z2415⟩,⟨Z3449,(R Z6950 u18 18),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4823 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5501 u91 91),Z1753,Z1753⟩,⟨Z2666,(R (R Z6364 u18 18) u28 28),Z2666,Z2666⟩,⟨Z3689,(R Z7148 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7273 u99 99),(R u1 Z12 1)⟩,⟨(R u80 Z804 80),Z4866,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1824,(R Z5531 u127 127),Z1824,Z1824⟩,⟨Z2731,Z6416,Z2731,Z2731⟩⟩,⟨⟨Z194,Z4010,(R Z7595 u28 28),Z194⟩,⟨Z1075,(R Z5013 u109 109),Z1075,Z1075⟩,⟨Z1977,(R (R Z5702 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6614 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z4364 u91 91),(R (R Z7828 u99 99) u108 108),Z387⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5174 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2228 107),(R (R Z5863 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z4699 u56 56) u120 120),Z602,Z602⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5421 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6126,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3528,(R Z7031 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7364,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4908 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,(R (R Z5569 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2771,(R Z6456 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z289,(R Z4092 u109 109),(R Z7719 u108 108),Z289⟩,⟨Z1115,(R (R Z5054 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R (R Z5731 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4417 u127 127),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R Z5976 u18 18),Z2261,Z2261⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4732 u127 127),Z652,Z652⟩,⟨(R u80 Z1644 80),(R (R Z5446 u91 91) u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R u50 (R Z2584 u18 18) 50) u58 58),(R Z6208 u99 99),(R (R u50 (R Z2584 u18 18) 50) u58 58),(R (R u50 (R Z2584 u18 18) 50) u58 58)⟩,⟨Z3575,(R Z7082 u18 18),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R (R Z7512 u18 18) u28 28),(R u65 Z64 65)⟩,⟨Z940,(R Z4954 u91 91),Z940,Z940⟩,⟨Z1897,(R Z5607 u127 127),Z1897,Z1897⟩,⟨Z2842,Z6510,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R (R Z7751 u28 28) u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),(R (R Z5767 u109 109) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6741 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),Z4515,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1475,(R Z5260 u109 109),Z1475,Z1475⟩,⟨(R u62 Z2351 62),Z6012,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z6913 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4799 u91 91),Z705,Z705⟩,⟨(R u50 Z1720 50),(R (R Z5472 u91 91) u127 127),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2643,Z6276,Z2643,Z2643⟩,⟨Z3633,(R Z7124 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R (R Z7553 u18 18) u108 108),Z141⟩,⟨Z1032,(R Z4978 u127 127),Z1032,Z1032⟩,⟨Z1939,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1939,Z1939⟩,⟨(R u57 Z2942 57),(R Z6552 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4327 u91 91),(R Z7783 u108 108),(R u7 Z335 7)⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨Z2141,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3206 126),(R Z6804 u18 18),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,(R Z4624 u109 109),Z561,Z561⟩,⟨(R u126 Z1546 126),Z5294,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u43 43),Z6060,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4835 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u114 114),(R (R Z5505 u91 91) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2675,(R (R Z6376 u18 18) u99 99),Z2675,Z2675⟩,⟨Z3696,Z7158,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7308 u18 18),(R u1 Z16 1)⟩,⟨(R u80 Z808 80),Z4885,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1828,(R (R Z5539 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2741,(R Z6424 u99 99),Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4034,(R (R Z7614 u99 99) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,Z5019,Z1086,Z1086⟩,⟨(R u7 Z1987 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4372,(R Z7843 u108 108),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z6856 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z4712 u56 56) u120 120),Z615,Z615⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6136,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z7039 u18 18),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7384 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5581 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R (R Z4111 u56 56) u120 120),(R (R Z7734 u28 28) u99 99),Z293⟩,⟨Z1123,(R Z5062 u84 84),Z1123,Z1123⟩,⟨Z2052,(R Z5737 u127 127),Z2052,Z2052⟩,⟨(R (R Z3092 u58 58) u64 64),Z6708,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4440 u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5231,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2265 u43 43),Z5986,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4749,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R Z5454 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2616,Z6224,Z2616,Z2616⟩,⟨Z3593,(R Z7087 u18 18),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R Z7518 u18 18) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4961 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u109 109),Z5615,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2863,(R Z6518 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),Z4237,(R (R Z7755 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R Z5773 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6746,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z499,(R (R Z4543 u56 56) u120 120),Z499,Z499⟩,⟨Z1487,(R Z5267 u127 127),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6022,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 Z1729 50),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2652,(R Z6350 u18 18),Z2652,Z2652⟩,⟨Z3645,(R (R Z7130 u28 28) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z162,Z3882,(R (R Z7562 u18 18) u108 108),Z162⟩,⟨Z1049,Z4984,Z1049,Z1049⟩,⟨Z1953,(R (R Z5660 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u57 Z2946 57),(R Z6562 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4340 u91 91) u109 109),(R Z7798 u99 99),(R u7 Z341 7)⟩,⟨Z1203,(R (R Z5147 u84 84) u127 127),Z1203,Z1203⟩,⟨Z2151,(R (R Z5834 u109 109) u127 127),Z2151,Z2151⟩,⟨Z3230,(R Z6814 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u80 Z573 80),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1557,Z5303,Z1557,Z1557⟩,⟨(R (R Z2451 u109 109) u127 127),Z6080,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3501,(R (R Z6997 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z790 80),Z4842,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1771,Z5509,Z1771,Z1771⟩,⟨(R u50 Z2682 50),(R Z6384 u18 18),(R u50 Z2682 50),(R u50 Z2682 50)⟩,⟨Z3712,(R Z7178 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z7333 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4898 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z5548 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2757,Z6432,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4040 u56 56) u120 120),(R Z7647 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5034 u109 109),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u7 Z1995 7),Z5713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6642 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,Z5956,Z2253,Z2253⟩,⟨Z3337,(R Z6864 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z625,(R (R Z4722 u56 56) u120 120),Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5432 u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6160,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7043 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R (R Z7491 u18 18) u28 28),(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4923,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1870 u108 108),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2806 126),Z6488,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),(R Z7739 u28 28),(R u7 Z304 7)⟩,⟨Z1127,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨(R Z2056 u56 56),Z5748,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3106,Z6731,Z3106,Z3106⟩⟩,⟨⟨Z470,(R (R Z4460 u56 56) u120 120),Z470,Z470⟩,⟨(R (R Z1445 u84 84) u91 91),Z5242,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2296,Z5996,Z2296,Z2296⟩,⟨Z3386,(R Z6894 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z679 80),Z4771,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1666 1),(R Z5460 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6248,Z2623,Z2623⟩,⟨Z3613,(R Z7094 u18 18),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R (R (R Z7524 u18 18) u28 28) u99 99),Z88⟩,⟨(R Z969 u91 91),(R (R Z4965 u91 91) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1923 u109 109),(R Z5630 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2874 u120 120),Z6532,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R Z7761 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5111 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z5785 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6759,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4570,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1497,Z5273,Z1497,Z1497⟩,⟨(R u62 Z2367 62),Z6032,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z6928 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4814,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1740,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1740,Z1740⟩,⟨(R Z2662 u99 99),(R Z6359 u18 18),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3661,Z7140,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z166,(R Z3903 u84 84),(R Z7584 u108 108),Z166⟩,⟨Z1056,(R Z4990 u127 127),Z1056,Z1056⟩,⟨Z1962,Z5670,Z1962,Z1962⟩,⟨(R u121 Z2950 121),(R Z6576 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4354 u91 91),(R Z7808 u108 108),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5156 u84 84) u127 127),Z1210,Z1210⟩,⟨(R Z2160 u58 58),(R (R Z5844 u56 56) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3234 u64 64),(R Z6835 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4647 u109 109) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1566,Z5308,Z1566,Z1566⟩,⟨(R (R Z2477 u16 16) u64 64),Z6100,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3509,(R Z7017 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z796 80),(R Z4848 u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1790 u43 43),Z5516,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6395 u18 18),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3727,(R (R Z7211 u18 18) u108 108),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R (R Z7253 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R u80 Z801 80),(R Z4860 u109 109),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1821,(R Z5524 u109 109),Z1821,Z1821⟩,⟨Z2723,(R Z6410 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z7592 u28 28),(R Z190 u84 84)⟩,⟨Z1072,Z5007,Z1072,Z1072⟩,⟨(R Z1974 u110 110),(R (R Z5690 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2955 121),Z6600,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7824 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5170 u84 84) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5850 u56 56) u120 120),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6841 u28 28) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4664 u56 56) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1581,(R Z5418 u91 91),Z1581,Z1581⟩,⟨(R u80 Z2500 80),Z6118,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3521,Z7026,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7354 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4903 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1837,Z1837⟩,⟨Z2767,Z6448,Z2767,Z2767⟩⟩,⟨⟨Z270,Z4072,(R Z7695 u28 28),Z270⟩,⟨Z1112,(R (R Z5051 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z5728 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z6660 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4409 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5215 u91 91),Z1358,Z1358⟩,⟨Z2258,Z5966,Z2258,Z2258⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u80 Z1640 80),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u50 Z2572 50),Z6192,(R u50 Z2572 50),(R u50 Z2572 50)⟩,⟨Z3570,(R Z7058 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R Z7503 u18 18),(R u1 Z44 1)⟩,⟨Z921,(R (R Z4934 u56 56) u120 120),Z921,Z921⟩,⟨Z1893,(R Z5600 u109 109),Z1893,Z1893⟩,⟨Z2836,Z6502,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5090 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,(R Z5764 u109 109),Z2069,Z2069⟩,⟨(R Z3121 u108 108),(R Z6738 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4502 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z6006,Z2318,Z2318⟩,⟨Z3415,Z6899,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z690 80),Z4780,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1695 65),(R Z5469 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6264,Z2635,Z2635⟩,⟨Z3619,Z7102,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R (R Z7532 u18 18) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4971 u109 109),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1928,(R (R Z5647 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4322 u91 91),(R Z7766 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),(R Z6795 u18 18),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,(R (R Z4579 u56 56) u120 120),Z548,Z548⟩,⟨(R u126 Z1536 126),(R Z5287 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2417,Z6052,Z2417,Z2417⟩,⟨Z3451,(R Z6961 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R Z4825 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R (R Z5502 u91 91) u127 127),Z1756,Z1756⟩,⟨(R u50 Z2668 50),(R Z6368 u18 18),(R u50 Z2668 50),(R u50 Z2668 50)⟩,⟨Z3690,(R Z7153 u99 99),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R (R Z7274 u99 99) u108 108),(R u1 Z13 1)⟩,⟨(R u80 Z805 80),(R Z4867 u127 127),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1825,(R Z5534 u109 109),Z1825,Z1825⟩,⟨Z2735,Z6418,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4012,(R Z7596 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5703,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z6616 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4366 u91 91) u127 127),(R Z7833 u108 108),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2234 107),(R (R Z5866 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R Z6852 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z603,(R (R Z4700 u56 56) u120 120),Z603,Z603⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5423 u91 91) u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6128,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3530,(R Z7032 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7365,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4910 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,Z5577,Z1860,Z1860⟩,⟨Z2772,Z6460,Z2772,Z2772⟩⟩,⟨⟨Z290,Z4096,(R Z7723 u108 108),Z290⟩,⟨Z1118,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1118,Z1118⟩,⟨(R Z2024 u99 99),Z5734,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6682,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4418 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1365 u28 28),(R (R Z5221 u91 91) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2262,Z5978,Z2262,Z2262⟩,⟨Z3372,(R Z6887 u18 18),Z3372,Z3372⟩⟩,⟨⟨Z657,Z4737,Z657,Z657⟩,⟨(R u80 Z1646 80),(R Z5447 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R u50 (R Z2585 u18 18) 50) u58 58),Z6212,(R (R u50 (R Z2585 u18 18) 50) u58 58),(R (R u50 (R Z2585 u18 18) 50) u58 58)⟩,⟨Z3579,(R Z7083 u18 18),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7513 u18 18),(R u65 Z65 65)⟩,⟨Z942,(R Z4955 u91 91),Z942,Z942⟩,⟨Z1900,(R Z5609 u109 109),Z1900,Z1900⟩,⟨(R Z2848 u56 56),Z6512,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4215,(R (R Z7752 u28 28) u99 99),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),Z5769,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6743,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4523 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨(R u62 Z2354 62),(R Z6014 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z6918 u18 18),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4800 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R Z5481 u91 91) u109 109),Z1723,Z1723⟩,⟨Z2644,(R Z6280 u108 108),Z2644,Z2644⟩,⟨Z3641,Z7126,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z3879,(R (R Z7557 u18 18) u108 108),Z158⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨Z1940,(R Z5652 u127 127),Z1940,Z1940⟩,⟨(R u57 Z2943 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4328 u91 91),(R Z7787 u108 108),(R u7 Z337 7)⟩,⟨Z1183,(R Z5141 u84 84),Z1183,Z1183⟩,⟨Z2145,(R (R Z5831 u109 109) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3208 126),(R Z6808 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4634 u109 109),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R Z1547 u90 90),(R (R Z5295 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2427 u43 43),(R Z6062 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3477,(R Z6988 u108 108),Z3477,Z3477⟩⟩,⟨⟨(R u80 Z785 80),Z4836,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1762 u114 114),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2676,(R Z6378 u18 18),Z2676,Z2676⟩,⟨Z3707,(R Z7159 u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z7309 u18 18),(R u1 Z17 1)⟩,⟨(R u80 Z809 80),(R (R Z4886 u56 56) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1829,Z5540,Z1829,Z1829⟩,⟨Z2744,Z6426,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4036,(R Z7628 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5020 u127 127),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u7 Z1990 7),(R Z5709 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6632 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4375,(R Z7844 u108 108),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5188 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z5871 u127 127),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨Z620,Z4714,Z620,Z620⟩,⟨Z1606,(R Z5429 u91 91),Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R Z6144 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z7040,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7388 u108 108),(R u65 Z33 65)⟩,⟨Z859,(R Z4919 u84 84),Z859,Z859⟩,⟨(R Z1867 u99 99),Z5582,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 (R u50 Z2789 50) 62),Z6476,(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨Z294,(R (R Z4112 u56 56) u120 120),(R Z7735 u28 28),Z294⟩,⟨Z1124,(R Z5066 u84 84),Z1124,Z1124⟩,⟨(R Z2053 u56 56),(R (R Z5744 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6712,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4457 u56 56) u120 120),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5232 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2266 u43 43),Z5988,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4750 u127 127),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1654,(R (R Z5456 u91 91) u109 109),Z1654,Z1654⟩,⟨Z2619,Z6232,Z2619,Z2619⟩,⟨Z3595,(R (R Z7088 u18 18) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7520 u18 18),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4962 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R Z5616 u127 127),Z1920,Z1920⟩,⟨Z2864,(R Z6520 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),Z4239,(R Z7758 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5102 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z5780 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6751,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z514,(R Z4559 u109 109),Z514,Z514⟩,⟨Z1490,(R Z5269 u109 109),Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6024,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3433,Z6923,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),(R Z4811 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u50 Z1732 50),(R (R Z5486 u91 91) u109 109),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2657,(R Z6352 u18 18),Z2657,Z2657⟩,⟨Z3647,(R Z7132 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z3883,(R Z7568 u28 28),Z163⟩,⟨Z1051,Z4987,Z1051,Z1051⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z6563 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4344 u91 91),(R (R Z7799 u99 99) u108 108),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R Z5149 u84 84) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2154,Z2154⟩,⟨Z3231,(R Z6829 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z574,(R (R (R Z4640 u56 56) u109 109) u120 120),Z574,Z574⟩,⟨Z1560,(R (R Z5304 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨Z3503,Z7003,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z791 80),Z4845,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1787 u43 43),Z5510,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2686,(R (R Z6386 u18 18) u108 108),Z2686,Z2686⟩,⟨Z3713,(R Z7184 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7334,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z4899,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R Z5550 u127 127),Z1833,Z1833⟩,⟨Z2758,(R Z6434 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z247,Z4042,(R (R Z7648 u28 28) u108 108),Z247⟩,⟨Z1103,(R (R Z5035 u109 109) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6644 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4390 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5208 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨Z3339,(R (R Z6865 u99 99) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z628,(R (R Z4723 u56 56) u120 120),Z628,Z628⟩,⟨Z1634,(R Z5433 u91 91),Z1634,Z1634⟩,⟨(R u121 Z2551 121),Z6168,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7044,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R (R Z7494 u18 18) u99 99),(R u1 Z37 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4924,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R Z5586 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6492,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4142 u84 84),(R (R Z7741 u28 28) u99 99),(R u7 Z305 7)⟩,⟨Z1128,(R Z5071 u84 84),Z1128,Z1128⟩,⟨Z2057,(R (R Z5750 u56 56) u120 120),Z2057,Z2057⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨Z473,Z4464,Z473,Z473⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5244 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2304,Z5998,Z2304,Z2304⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z680 80),Z4772,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z6252,Z2630,Z2630⟩,⟨Z3614,Z7096,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R (R Z7526 u18 18) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z4966,Z976,Z976⟩,⟨Z1924,(R (R Z5631 u109 109) u127 127),Z1924,Z1924⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6534 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4314 u91 91),(R Z7762 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5786 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6760 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4575,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1498,(R (R Z5274 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u62 Z2368 62),Z6036,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z6929,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4815,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1743,(R (R Z5493 u91 91) u127 127),Z1743,Z1743⟩,⟨(R Z2663 u99 99),(R Z6360 u18 18),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3663,(R Z7141 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z182,(R Z3915 u91 91),(R Z7588 u28 28),Z182⟩,⟨Z1058,(R (R Z4999 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1963,(R Z5671 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6580,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4355 u91 91),Z7810,(R u71 Z364 71)⟩,⟨Z1222,(R (R Z5165 u84 84) u109 109),Z1222,Z1222⟩,⟨(R Z2161 u58 58),(R Z5846 u127 127),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3235 u64 64),Z6837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z580,(R (R Z4648 u109 109) u127 127),Z580,Z580⟩,⟨Z1568,(R Z5309 u127 127),Z1568,Z1568⟩,⟨(R (R Z2478 u16 16) u64 64),Z6104,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3512,(R (R Z7018 u99 99) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z797 80),Z4854,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1791 u43 43),Z5517,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6400 u18 18),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3729,(R Z7217 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7255 u28 28),(R u1 Z7 1)⟩,⟨(R u80 Z802 80),Z4861,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨Z2726,(R Z6411 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R Z191 u84 84),Z4002,(R (R Z7593 u28 28) u108 108),(R Z191 u84 84)⟩,⟨Z1073,Z5010,Z1073,Z1073⟩,⟨(R Z1975 u110 110),Z5691,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6604 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7825 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3317,(R Z6843 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z596 u108 108),(R Z4671 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1582,(R Z5419 u91 91),Z1582,Z1582⟩,⟨(R (R Z2501 u108 108) u110 110),Z6120,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3524,(R Z7027 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7357 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4904 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z5564 u109 109),Z1838,Z1838⟩,⟨Z2769,Z6452,Z2769,Z2769⟩⟩,⟨⟨Z286,Z4082,(R Z7701 u108 108),Z286⟩,⟨Z1113,Z5052,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6664,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4411 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R Z5217 u91 91),Z1359,Z1359⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨Z3355,(R Z6879 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1641,(R Z5441 u91 91),Z1641,Z1641⟩,⟨(R (R u50 Z2581 50) u58 58),(R Z6196 u28 28),(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩,⟨Z3572,Z7059,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R (R Z7505 u18 18) u99 99),(R u65 Z62 65)⟩,⟨Z926,(R Z4952 u91 91),Z926,Z926⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨Z2837,(R Z6506 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R Z4195 u91 91),(R (R Z7749 u28 28) u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2071,Z2071⟩,⟨(R Z3123 u108 108),Z6739,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z488,Z4506,Z488,Z488⟩,⟨(R Z1471 u30 30),(R Z5257 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨Z3420,Z6900,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4781 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z6268 u99 99),Z2637,Z2637⟩,⟨Z3620,(R Z7103 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R (R Z7547 u18 18) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z994 u18 18) u28 28),Z4972,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1931,(R Z5649 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6548 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4324 u91 91),(R Z7768 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5134 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z5822 u109 109) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R (R Z6796 u18 18) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4587 u127 127),Z550,Z550⟩,⟨(R u126 Z1541 126),(R Z5288 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u43 43),Z6056,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3454,(R Z6967 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z4828,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u114 114),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u50 Z2669 50),(R Z6370 u18 18),(R u50 Z2669 50),(R u50 Z2669 50)⟩,⟨Z3691,(R (R Z7154 u99 99) u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7283 u108 108),(R u1 Z14 1)⟩,⟨(R u80 Z806 80),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨Z2738,Z6420,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4020 u109 109),Z7603,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5704 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4368 u91 91) u127 127),(R Z7838 u108 108),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3322,Z6854,Z3322,Z3322⟩⟩,⟨⟨Z606,(R Z4707 u127 127),Z606,Z606⟩,⟨(R Z1603 u127 127),(R Z5426 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z6130 u28 28),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3531,(R Z7033 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7366 u108 108),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z4911 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R (R Z5578 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6464,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨Z291,Z4108,Z7725,Z291⟩,⟨Z1119,(R Z5056 u127 127),Z1119,Z1119⟩,⟨Z2030,(R (R Z5735 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6688,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 Z452 26),Z4432,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1367,Z5224,Z1367,Z1367⟩,⟨(R Z2263 u43 43),Z5980,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨Z659,(R Z4743 u109 109),Z659,Z659⟩,⟨(R u80 Z1649 80),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R u50 (R Z2586 u18 18) 50) u58 58),Z6216,(R (R u50 (R Z2586 u18 18) 50) u58 58),(R (R u50 (R Z2586 u18 18) 50) u58 58)⟩,⟨Z3589,(R Z7084 u18 18),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R (R Z7515 u18 18) u99 99),(R u65 Z66 65)⟩,⟨Z943,(R Z4956 u91 91),Z943,Z943⟩,⟨Z1903,Z5612,Z1903,Z1903⟩,⟨(R Z2849 u56 56),Z6514,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4224 u109 109),(R (R Z7753 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z492 u90 90),Z4528,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1479,Z5264,Z1479,Z1479⟩,⟨(R u62 Z2356 62),(R Z6016 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4805 u91 91) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u50 Z1724 50),(R (R Z5483 u91 91) u109 109),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2646,Z6284,Z2646,Z2646⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,Z3880,(R Z7559 u18 18),Z160⟩,⟨Z1046,Z4981,Z1046,Z1046⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨(R u57 Z2944 57),(R (R Z6555 u28 28) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4330 u91 91),(R Z7791 u108 108),(R u7 Z338 7)⟩,⟨Z1193,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2147,(R (R (R Z5832 u56 56) u109 109) u120 120),Z2147,Z2147⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6809,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4635 u109 109),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u107 Z2432 107),Z6068,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,(R Z6992 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z787 80),(R Z4837 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1763 u114 114),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u50 Z2680 50),(R Z6380 u18 18),(R u50 Z2680 50),(R u50 Z2680 50)⟩,⟨Z3708,(R Z7163 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R (R Z7313 u18 18) u99 99),(R u1 Z18 1)⟩,⟨(R u80 Z810 80),Z4887,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1830,(R Z5541 u127 127),Z1830,Z1830⟩,⟨Z2746,Z6428,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4038 u56 56) u120 120),Z7632,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5029 u109 109),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R Z6636 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4376,(R Z7845 u108 108),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5189 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3331,(R Z6859 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z621,Z4716,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5430 u91 91) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7041,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R Z7489 u18 18),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4920 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5583 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z6480 u108 108),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨Z295,Z4116,(R Z7736 u28 28),Z295⟩,⟨Z1125,(R Z5068 u84 84),Z1125,Z1125⟩,⟨(R Z2054 u56 56),(R Z5746 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6713,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4458 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5234 u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2267 u43 43),(R Z5990 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨(R Z677 u30 30),(R Z4751 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R Z5457 u91 91),Z1659,Z1659⟩,⟨Z2620,(R Z6240 u18 18),Z2620,Z2620⟩,⟨Z3596,(R Z7090 u18 18),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R (R Z7522 u18 18) u28 28),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4963 u56 56) u91 91) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1921 u109 109),(R Z5625 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6524,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4243 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5107 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5782 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),(R Z6754 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4560 u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1495,Z5270,Z1495,Z1495⟩,⟨(R u62 Z2364 62),Z6028,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,(R Z6925 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4812 u91 91) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1734,Z1734⟩,⟨(R Z2660 u99 99),(R Z6356 u18 18),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3649,(R (R Z7133 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z3885,(R Z7578 u28 28),Z164⟩,⟨Z1053,(R (R Z4988 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6566 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4350 u91 91),(R Z7800 u99 99),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z5150 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2157 u58 58),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3232 u64 64),Z6830,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z575,(R Z4644 u109 109),Z575,Z575⟩,⟨Z1562,(R Z5306 u127 127),Z1562,Z1562⟩,⟨Z2459,(R Z6088 u108 108),Z2459,Z2459⟩,⟨Z3505,(R Z7005 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4846 u56 56) u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1788,Z5511,Z1788,Z1788⟩,⟨Z2700,(R Z6392 u18 18),Z2700,Z2700⟩,⟨Z3715,(R Z7203 u18 18),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7339 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z830 1),(R Z4900 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R Z5559 u109 109),Z1834,Z1834⟩,⟨Z2761,(R Z6436 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z267,(R Z4046 u127 127),(R Z7656 u108 108),Z267⟩,⟨Z1105,(R (R Z5039 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6646 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5211 u91 91),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2255,Z5960,Z2255,Z2255⟩,⟨Z3341,(R Z6867 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z631,(R (R Z4724 u56 56) u120 120),Z631,Z631⟩,⟨(R u80 Z1635 80),(R (R Z5435 u91 91) u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2556 u114 114),Z6172,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3566,(R Z7049 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7497 u18 18) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4926,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1879,(R (R Z5595 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z6494 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4150 u84 84),(R Z7742 u28 28),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5072 u84 84) u127 127),Z1129,Z1129⟩,⟨Z2058,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2058,Z2058⟩,⟨(R Z3118 u108 108),(R Z6734 u18 18),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z479,(R Z4468 u127 127),Z479,Z479⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,⟨Z3390,Z6896,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z681 80),Z4774,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1674 1),(R (R Z5463 u91 91) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R Z6254 u28 28),Z2632,Z2632⟩,⟨Z3615,(R Z7097 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R (R (R Z7527 u18 18) u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z4967,Z977,Z977⟩,⟨Z1925,(R (R Z5635 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6536 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u91 91),(R (R Z7763 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6770,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4576,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1499,Z5275,Z1499,Z1499⟩,⟨Z2401,(R Z6046 u18 18),Z2401,Z2401⟩,⟨Z3445,Z6931,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4816,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1749,(R Z5499 u91 91),Z1749,Z1749⟩,⟨(R Z2664 u99 99),(R (R Z6362 u18 18) u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3665,Z7146,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z185,Z3922,(R Z7589 u28 28),Z185⟩,⟨Z1064,Z5002,Z1064,Z1064⟩,⟨Z1966,(R Z5682 u109 109),Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z6584,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4356 u91 91),(R Z7812 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1229 u84 84),(R (R Z5167 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u58 58),(R (R Z5847 u56 56) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3302 126),Z6838,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4660,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1569,(R (R Z5310 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2488,Z6108,Z2488,Z2488⟩,⟨Z3515,(R Z7019 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z798 80),Z4855,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1818,(R (R Z5518 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6404,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3732,(R Z7220 u99 99),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36251 ok36251)
