import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s25015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561923440716) (lf 90117) (lf 90117)) (node (lf 1369129474381414416) (lf 1130514566271811592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1558297154224209946) (lf 7453340366678639755276) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391789)) (node (node (lf 112711552966797) (lf 1116987273641803820) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115557171377) (lf 1130525562998865952) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 936845484885409814) (lf 57731273252903) (lf 57731273252903)) (lf 3539297)) (node (node (lf 102814874558611) (lf 9150503897146556252218) (lf 102814874558611) (lf 102814874558611)) (node (lf 15503777987) (lf 1130512370872401982) (lf 15503777987) (lf 15503777987)) (node (lf 974931) (lf 909828290536620064) (lf 974931) (lf 974931)) (lf 954857684640038923)) (node (node (lf 125905692565637) (lf 8412697194487219961932) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 7453277314084833198088) (lf 130306155323533) (lf 130306155323533)) (node (lf 3260675) (lf 1071984266475012144) (lf 3260675) (lf 3260675)) (lf 8486367050803601473564))) (node (node (node (lf 106663500726404) (lf 136354072559706) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819308723) (lf 1103478675124649996) (lf 12819308723) (lf 12819308723)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 3288604689) (lf 105560230330420) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1130507971215212582) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 909835981346619414) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 1279039888305586188) (lf 8265042170506912530496) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745221) (lf 138004682801220) (lf 57730333745221) (lf 57730333745221)) (node (lf 1126034062429536434) (lf 7453250307880231714852) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 981896874993221643)) (node (node (lf 10994736873683535806474) (lf 981901274113589332) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436448841) (lf 1071984263790657544) (lf 5436448841) (lf 5436448841)) (node (lf 3195149) (lf 882809986475393086) (lf 3195149) (lf 3195149)) (lf 9150611967044938924060))) (node (node (node (lf 10000375941) (lf 94565113954348) (lf 10000375941) (lf 10000375941)) (node (lf 1414162721943142426) (lf 1130507970007253012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589553824) (lf 7453367392674450538516) (lf 140752589553824) (lf 140752589553824)) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 1008922871206674484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926090784102505085681668) (lf 1130507971483648042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930564976683) (lf 828755800259641370) (lf 59930564976683) (lf 59930564976683)) (lf 3391869)) (node (node (lf 6375596059) (lf 9150539929242110165056) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035209) (lf 134706148016208) (lf 128107132035209) (lf 128107132035209)) (node (lf 1693419988264583256) (lf 909818390100131878) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119857237147676)) (node (node (lf 11068532857727317475340) (lf 9150621008329054142554) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 765688905285681164) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 1071984268622495824) (lf 3227927) (lf 3227927)) (lf 14630469684))) (node (node (node (lf 1188989885118226438) (lf 8043735273822407524396) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1432179870104240158) (lf 1130496975293464602) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 107598678076773038304280644) (lf 999883785980035094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841)) (node (node (lf 12416458901) (lf 7527136375461634375738) (lf 12416458901) (lf 12416458901)) (node (lf 125907840311429) (lf 1130514568956166192) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 7674755346455666966554) (lf 15906676941) (lf 15906676941)) (lf 864776894657298443)) (node (node (lf 2885984291) (lf 8043735289215570313288) (lf 2885984291) (lf 2885984291)) (node (lf 14631395522) (lf 666607517547266056) (lf 14631395522) (lf 14631395522)) (node (lf 2007229) (lf 130853292933162) (lf 2007229) (lf 2007229)) (lf 1116978477548339228)) (node (node (lf 8707709976289488486540) (lf 1130491476527284232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967005383) (lf 738667310608580620) (lf 14967005383) (lf 14967005383)) (lf 3211553) (lf 109964048269376)))) (node (node (node (node (lf 155659) (lf 13691076684) (lf 155659) (lf 155659)) (node (lf 3959857203) (lf 1103503963624030216) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 7674728317161321299980) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 918828892453707908) (lf 954865381221548084) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 141300197695649) (lf 1130494776941264932) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 12348751894) (lf 131407277777095) (lf 131407277777095)) (lf 3506533)) (node (node (lf 119857237680274) (lf 954865382698156090) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166964805) (lf 138001460691006) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 7453367399271520305184) (lf 679987) (lf 679987)) (lf 105557411659787)) (node (node (lf 125355869642884) (lf 8412724216084984234060) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 909828288926007304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3416479) (lf 130855038550084) (lf 3416479) (lf 3416479)) (lf 9150485866255372320796))) (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (node (lf 12752191666) (lf 1103490769752735756) (lf 12752191666) (lf 12752191666)) (node (lf 53332287299617) (lf 720657310145576980) (lf 53332287299617) (lf 53332287299617)) (lf 3375425)) (node (node (lf 1543675923) (lf 981894675969933364) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1130512369261789222) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 130855440302102) (lf 8121032805) (lf 8121032805)) (lf 3424627)) (node (node (lf 88521223348365) (lf 9150485886046581620800) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852041) (lf 1130525565549002822) (lf 48933703852041) (lf 48933703852041)) (node (lf 958549) (lf 936849888569327652) (lf 958549) (lf 958549)) (lf 1008926169741606923)) (node (node (lf 12550774955) (lf 9150593983432754987092) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556937) (lf 6124985642184786214924) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162383) (lf 1071967774739873854) (lf 3162383) (lf 3162383)) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 8043645201829859950636) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150620029082) (lf 1130531059751780372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806339) (lf 7674755343157132083220) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 117108525670547) (lf 1008926169741606964) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 1130514568553513002) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355929156955920744490) (lf 8191120065332397817882) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506557)) (node (node (lf 1318945) (lf 9150566950839874437184) (lf 1318945) (lf 1318945)) (node (lf 1044949476249747592) (lf 16846274648) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140754200461496) (lf 828759099868315690) (lf 140754200461496) (lf 140754200461496)) (lf 136349911810076)) (node (node (lf 103915460059301) (lf 9150612004428334268512) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (lf 3162395) (lf 868404))) (node (node (node (lf 221195) (lf 9150539918246993887276) (lf 221195) (lf 221195)) (node (lf 1564859) (lf 138004682457114) (lf 1564859) (lf 1564859)) (node (lf 128108474425541) (lf 130852621385750) (lf 128108474425541) (lf 128108474425541)) (lf 3440987)) (node (node (lf 12349341844) (lf 8486367067296275890234) (lf 12349341844) (lf 12349341844)) (node (lf 8412634141899923931268) (lf 1130525564072607792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958118) (lf 999883785980543002) (lf 1958118) (lf 1958118)) (lf 85769020735499)) (node (node (lf 12013838499) (lf 8265123239698251857992) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 25636552766) (lf 130854233178160) (lf 25636552766) (lf 25636552766)) (lf 7822257242551085383708)) (node (node (lf 1450151) (lf 1130494775062216712) (lf 1450151) (lf 1450151)) (node (lf 1818822) (lf 7453232280287582666764) (lf 1818822) (lf 1818822)) (lf 3227941) (lf 123158187999296)))) (node (node (node (node (lf 548899) (lf 125358553464916) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 134706147426312) (lf 1466531) (lf 1466531)) (node (lf 1126020317460381850) (lf 1071967771384430604) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375413)) (node (node (lf 9961593097067841011718) (lf 1035930175722176564) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9445602264933595545760) (lf 1103490771363348516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 909831583300042774) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 1286173) (lf 981886980462428218) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 1130512371275055172) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007251) (lf 7674755349754201849888) (lf 2007251) (lf 2007251)) (lf 918836583665713163)) (node (node (lf 161635054706694) (lf 1026932872340865100) (lf 161635054706694) (lf 161635054706694)) (node (lf 6376005711) (lf 7453340364479616499720) (lf 6376005711) (lf 6376005711)) (node (lf 3383707) (lf 936859785516154954) (lf 3383707) (lf 3383707)) (lf 9150503880653881835548))) (node (node (node (lf 4630618117) (lf 15435907174) (lf 4630618117) (lf 4630618117)) (node (lf 1581241) (lf 1103509461450686476) (lf 1581241) (lf 1581241)) (node (lf 1585320401054597152) (lf 7453250299084138692628) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506497)) (node (node (lf 10403094675) (lf 954875276826345524) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 1130517866820010022) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 7453205266386399789082) (lf 128108608659657) (lf 128108608659657)) (lf 3424633)) (node (node (lf 846764701413228684) (lf 8412634137495366893632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 1103496271471706186) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007253) (lf 909817290588504100) (lf 2007253) (lf 2007253)) (lf 123152416636939)) (node (node (lf 1417261) (lf 1117009263874359380) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 7010429357724455305228) (lf 15034097868) (lf 15034097868)) (node (lf 3293455) (lf 1071971073677459524) (lf 3293455) (lf 3293455)) (lf 125355869110316))) (node (node (node (lf 188423) (lf 900814490588217388) (lf 188423) (lf 188423)) (node (lf 12953559227) (lf 138000118136854) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1071971070456234004) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 117108525670533) (lf 1117012562409111604) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747322053) (lf 1130531061228175402) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315742797) (lf 909828290133966874) (lf 7315742797) (lf 7315742797)) (lf 3408255)) (node (node (lf 10625756967207516225552) (lf 1026926275271098432) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 5460866824533992112136) (lf 58829979639883) (lf 58829979639883)) (node (lf 25502318700) (lf 909828291207708714) (lf 25502318700) (lf 25502318700)) (lf 864776894657495068)) (node (node (lf 97318390243469) (lf 1117018059967381604) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 693631314334793740) (lf 48933972254741) (lf 48933972254741)) (lf 3293467) (lf 112162668904506))) (node (node (node (lf 42334217805837) (lf 9150566939844758159404) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223028256) (lf 1130507970812559392) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 909818389160312854) (lf 128108474179749) (lf 128108474179749)) (lf 3244383)) (node (node (lf 1269787) (lf 8265042167208377647162) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 138004682637360) (lf 1630279) (lf 1630279)) (node (lf 202317388120144) (lf 8560027928508030550048) (lf 202317388120144) (lf 202317388120144)) (lf 12482723851)) (node (node (lf 12013887651) (lf 1008916274808094792) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531386436) (lf 720650713075810312) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17249018049) (lf 7674728336952530599984) (lf 17249018049) (lf 17249018049)) (lf 8486340029205837201436)) (node (node (lf 1564843) (lf 134702523547656) (lf 1564843) (lf 1564843)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (lf 3260711) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 123159932829786) (lf 1597573) (lf 1597573)) (node (lf 1387172460461703204) (lf 1130491476795719692) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376087631) (lf 855765297221779476) (lf 6376087631) (lf 6376087631)) (lf 3522869)) (node (node (lf 5435957261) (lf 954868679756480564) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 134706147655716) (lf 1597507) (lf 1597507)) (node (lf 1071984270166769830) (lf 130854634897430) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3506539)) (node (node (lf 18143888187405) (lf 1116994970223198266) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 138001863344196) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 1071984265401270304) (lf 2056371) (lf 2056371)) (lf 918839882200645643)) (node (node (lf 1400875) (lf 1117004865827848268) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1071964472581062664) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 130855843856464) (lf 3260681) (lf 3260681)) (lf 8412697168098940895260))) (node (node (node (lf 9463472261) (lf 918828887084269612) (lf 9463472261) (lf 9463472261)) (node (lf 32439015923739) (lf 1130491477332590612) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668560) (lf 909828289731313684) (lf 140752589668560) (lf 140752589668560)) (lf 3195205)) (node (node (lf 1220629) (lf 1035940071326974004) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 134706147672102) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542600) (lf 738675007189975066) (lf 128108541542600) (lf 128108541542600)) (lf 3539321)) (node (node (lf 2214846487) (lf 8265096213702441074752) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147913) (lf 134706147967050) (lf 128106595147913) (lf 128106595147913)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929)) (lf 102265050841116)) (node (node (lf 59926403964941) (lf 9150593986731289870426) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107586579) (lf 7674512144379207122956) (lf 6107586579) (lf 6107586579)) (node (lf 3277077) (lf 1071971074080112714) (lf 3277077) (lf 3277077)) (lf 12482723892))) (node (node (node (lf 1188959098322862084) (lf 8265060173910305767468) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953559197) (lf 138002668584982) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1071984264595963924) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 152833659912198) (lf 125351439925300) (lf 152833659912198) (lf 152833659912198)) (node (lf 117111478853765) (lf 1103489672657010736) (lf 117111478853765) (lf 117111478853765)) (node (lf 892973) (lf 855768597501820954) (lf 892973) (lf 892973)) (lf 10469212171)) (node (node (lf 15101075617) (lf 7822338331533634011208) (lf 15101075617) (lf 15101075617)) (node (lf 119860459299010) (lf 7674476113383164837896) (lf 119860459299010) (lf 119860459299010)) (node (lf 2105589) (lf 7674755355251759988778) (lf 2105589) (lf 2105589)) (lf 981870486713958428)) (node (node (lf 130303739076749) (lf 1130480481410842632) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497220) (lf 720652912099065868) (lf 134154714497220) (lf 134154714497220)) (lf 3473693) (lf 125356808634426))) (node (node (node (lf 81000834017453136196747268) (lf 1026915280154820652) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106115691389089) (lf 909815093511405600) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003056068993060733092) (lf 855780690384781334) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408225)) (node (node (lf 85231410240267290920763402) (lf 7822338323837052616762) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736542807803314182) (lf 134704134553680) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974965) (lf 765699903489130528) (lf 974965) (lf 974965)) (lf 868363)) (node (node (lf 55528894341157) (lf 8265096220299510841420) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 7453232278088559411208) (lf 114912724082885) (lf 114912724082885)) (node (lf 3187075) (lf 909823887658270768) (lf 3187075) (lf 3187075)) (lf 7527136358968959959068)) (node (node (lf 1958079) (lf 1103489669972656136) (lf 1958079) (lf 1958079)) (node (lf 1794139) (lf 792710506137124876) (lf 1794139) (lf 1794139)) (lf 3195179) (lf 125357748158536))))) (node (node (node (node (node (lf 155653) (lf 119860458373196) (lf 155653) (lf 155653)) (node (lf 12953460909) (lf 1103496267042521096) (lf 12953460909) (lf 12953460909)) (node (lf 1558295504352788506) (lf 855760900920426508) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440941)) (node (node (lf 94568470126724) (lf 864793387331960884) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115557105825) (lf 1103509462792863776) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400238713586335814) (lf 96762929217558) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3391845)) (node (node (lf 120407060603027) (lf 8043735281518988918842) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457260597442) (lf 1103492972131467326) (lf 126457260597442) (lf 126457260597442)) (node (lf 974899) (lf 101165807894560) (lf 974899) (lf 974899)) (lf 981879282806915083)) (node (node (lf 94569074278532) (lf 8486484170782192386124) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027697860) (lf 792708307113869320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3285391) (lf 909831590682116158) (lf 3285391) (lf 3285391)) (lf 864776897476165660))) (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (node (lf 12416606375) (lf 1130500272888872972) (lf 12416606375) (lf 12416606375)) (node (lf 53332690018385) (lf 693635712381304852) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 5436088337) (lf 1116998268757737524) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 1103489671985922086) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 936859778536783894) (lf 8121032807) (lf 8121032807)) (lf 3441009)) (node (node (lf 88521223397525) (lf 8412616123096857378880) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 1103496271203270726) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 765702102512386084) (lf 2007157) (lf 2007157)) (lf 1008918473160097803)) (node (node (lf 10994736881380184383498) (lf 9150566961834990714964) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6510223437) (lf 666609712141336588) (lf 6510223437) (lf 6510223437)) (node (lf 3244301) (lf 7453376422963449479230) (lf 3244301) (lf 3244301)) (lf 1116978477548781596))) (node (node (node (lf 11074117765) (lf 1116987273641361452) (lf 11074117765) (lf 11074117765)) (node (lf 105015911211163) (lf 1103489670777962516) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 882786896731209748) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 10182981059645083369476) (lf 1026937269984591924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681079912863791333380) (lf 1130511270018580522) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630362445917470794) (lf 7453250302382673575962) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3416479)) (node (node (lf 4228112407) (lf 8265123235300205346880) (lf 4228112407) (lf 4228112407)) (node (lf 1044949476249747652) (lf 138004682899536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1693419988130267224) (lf 1071967773129261094) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 123155772080156)) (node (node (lf 11068532859376786243596) (lf 1117012562409242714) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 909804095509020684) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 130856782643288) (lf 3277079) (lf 3277079)) (lf 15033172020))) (node (node (node (lf 13490004101) (lf 8265096202707324796972) (lf 13490004101) (lf 13490004101)) (node (lf 12953575611) (lf 138001058578458) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 130852218683414) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993)) (node (node (lf 12416360585) (lf 7822284280641524072506) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182341) (lf 1103496269726875696) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 909811793030365210) (lf 15906676909) (lf 15906676909)) (lf 918820090991050763)) (node (node (lf 2886000675) (lf 8265096218100487585864) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 720650709317632008) (lf 1679437) (lf 1679437)) (node (lf 1941693) (lf 909828291610361904) (lf 1941693) (lf 1941693)) (lf 7084387479601361141788)) (node (node (lf 8707709974640019669132) (lf 1103472077786349576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899888326) (lf 6272640659568023879692) (lf 14899888326) (lf 14899888326)) (lf 3244321) (lf 112163071557696)))) (node (node (node (node (lf 548875) (lf 136353133035596) (lf 548875) (lf 548875)) (node (lf 3557187619) (lf 1130525561388253192) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868874) (lf 1071964472849498124) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178801)) (node (node (lf 139275) (lf 981886979388424244) (lf 139275) (lf 139275)) (node (lf 141300197630113) (lf 1103475378200330276) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777063) (lf 15973416982) (lf 131407277777063) (lf 131407277777063)) (lf 3359079)) (node (node (lf 119859250954395) (lf 9150539925943575281722) (lf 119859250954395) (lf 119859250954395)) (node (lf 57729259987013) (lf 1130525565012131902) (lf 57729259987013) (lf 57729259987013)) (node (lf 13651122103079349665842) (lf 882793493800976416) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119852807651339)) (node (node (lf 1368103) (lf 8486511192379956658252) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 936849886690279432) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3449251) (lf 909835988728627270) (lf 3449251) (lf 3449251)) (lf 7822338307344378200092))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (node (lf 12349489318) (lf 1130512367516958732) (lf 12349489318) (lf 12349489318)) (node (lf 1585320401457315920) (lf 7453223277486374420500) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193)) (node (node (lf 1812111379) (lf 1008916274136809524) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 1103492970520854566) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 122052099637270) (lf 7047258185) (lf 7047258185)) (lf 3252619)) (node (node (lf 103914654638221) (lf 7822338327135587500096) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729796874249) (lf 1103509465343000646) (lf 57729796874249) (lf 57729796874249)) (node (lf 958517) (lf 855774095059959844) (lf 958517) (lf 958517)) (lf 1026940568519524363)) (node (node (lf 102815948431523) (lf 1026937270387376212) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159329734856) (lf 6272559594774731063308) (lf 123159329734856) (lf 123159329734856)) (node (lf 3211535) (lf 999903577189843006) (lf 3211535) (lf 3211535)) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 9150449846254446313516) (lf 13221798021) (lf 13221798021)) (node (lf 9224227824150619963546) (lf 138004682407956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 909808494495481876) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 10537312389) (lf 1026940568519524404) (lf 10537312389) (lf 10537312389)) (node (lf 117111747289283) (lf 1130517867088445482) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941613) (lf 828759098794573850) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 53330676293661) (lf 1008911876761583680) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044949476249731208) (lf 138004683014238) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905574121656) (lf 7453277332776530870314) (lf 136905574121656) (lf 136905574121656)) (lf 6862963500321660567580)) (node (node (lf 95119232770189) (lf 9150621011627589025888) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 828747003226963980) (lf 14698569875) (lf 14698569875)) (lf 3195163) (lf 16643981364))) (node (node (node (lf 352267) (lf 8265123224305089069100) (lf 352267) (lf 352267)) (node (lf 1581121) (lf 1103472079396962336) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 909817289648668694) (lf 128108474425509) (lf 128108474425509)) (lf 3473755)) (node (node (lf 12349243528) (lf 864793390150582330) (lf 12349243528) (lf 12349243528)) (node (lf 8412670170696942895236) (lf 1103509463866605616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726385) (lf 130852219191322) (lf 7315726385) (lf 7315726385)) (lf 11543085063)) (node (node (lf 15235063971) (lf 9150566955237920948296) (lf 15235063971) (lf 15235063971)) (node (lf 59928551710733) (lf 693629115311538184) (lf 59928551710733) (lf 59928551710733)) (node (lf 210014640521278) (lf 7453340386469849055280) (lf 210014640521278) (lf 210014640521278)) (lf 8043618171436002656284)) (node (node (lf 1564849) (lf 1130496974085505032) (lf 1564849) (lf 1564849)) (node (lf 53332287332425) (lf 747674509863337996) (lf 53332287332425) (lf 53332287332425)) (lf 3162407) (lf 125357211287616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126458065109076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466515) (lf 138004682309640) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 130851279667212) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 1140957193) (lf 1116994970222805044) (lf 1140957193) (lf 1140957193)) (node (lf 9445602264933595480224) (lf 1103496268921569316) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071984270166999238) (lf 104459510726678) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391851)) (node (node (lf 18143888236565) (lf 9150566947541339553850) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 1103496271069052996) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 909815091565248544) (lf 2007219) (lf 2007219)) (lf 981886979388424203)) (node (node (lf 1368227) (lf 9150611993433217990732) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 8560145008904202862600) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 111063023157322) (lf 3178761) (lf 3178761)) (lf 8043735265026314502172))) (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (node (lf 2039993) (lf 134706147459084) (lf 2039993) (lf 2039993)) (node (lf 123710025113761) (lf 765693306419363860) (lf 123710025113761) (lf 123710025113761)) (lf 3522881)) (node (node (lf 14161191059) (lf 981896874993221684) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 134701315194918) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 720660608680460314) (lf 136904835915977) (lf 136904835915977)) (lf 3449251)) (node (node (lf 846763051944411276) (lf 918839884214009920) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 1130517869235929162) (lf 110514274869385) (lf 110514274869385)) (node (lf 991351) (lf 999889283538681892) (lf 991351) (lf 991351)) (lf 125351439925259)) (node (node (lf 26941055131685) (lf 8412724223781565628506) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097864) (lf 7231790286609372577804) (lf 15034097864) (lf 15034097864)) (node (lf 3178773) (lf 130855171981382) (lf 3178773) (lf 3178773)) (lf 126455380754476))) (node (node (node (lf 319495) (lf 9150485875051465343020) (lf 319495) (lf 319495)) (node (lf 12685107373) (lf 138000520839190) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 999880487445659668) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 954848892909928580) (lf 1035951066443415604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840344261) (lf 138004682588202) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742765) (lf 101165405241370) (lf 7315742765) (lf 7315742765)) (lf 3473791)) (node (node (lf 12953329821) (lf 9150611986836148224064) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607107) (lf 630578716099051528) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105595) (lf 7453340383171314171946) (lf 2105595) (lf 2105595)) (lf 900805692213329948)) (node (node (lf 103915728511117) (lf 138001997799494) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623812) (lf 1071941383104970764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3375389) (lf 116560715481146))) (node (node (node (lf 80999653353768227677749252) (lf 8412724198492798189612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1441187619047604256) (lf 1103489671583268896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 792726996127137814) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 50029725442067) (lf 8412616119798322495546) (lf 50029725442067) (lf 50029725442067)) (node (lf 56629748359235) (lf 134703329247300) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317388120112) (lf 7453232291282698944544) (lf 202317388120112) (lf 202317388120112)) (lf 12885426187)) (node (node (lf 15235113123) (lf 9150593976835685220424) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386380) (lf 1071944681371467784) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248821441) (lf 882802289893998640) (lf 17248821441) (lf 17248821441)) (lf 837755299711893532)) (node (node (lf 1958059) (lf 138001058430984) (lf 1958059) (lf 1958059)) (node (lf 1549291054346960968) (lf 7674611223571009454092) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309863) (lf 112163608428616)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (node (lf 1387172460461703188) (lf 1103472078054785036) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913153249393756454942) (lf 909808493555531796) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359035)) (node (node (lf 2214731785) (lf 981890277923356724) (lf 2214731785) (lf 2214731785)) (node (lf 4765294659) (lf 138004682539044) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 909834881834975254) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307)) (node (node (lf 1279039888305635348) (lf 7527172407557188288576) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852101) (lf 1130525565414785092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859795) (lf 7453232293481722200100) (lf 1859795) (lf 1859795)) (lf 981890277923356683)) (node (node (lf 58827831877675) (lf 8265123246295321624660) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465225) (lf 909801897425715208) (lf 5436465225) (lf 5436465225)) (node (lf 3293449) (lf 122058139484248) (lf 3293449) (lf 3293449)) (lf 981870487788011548))) (node (node (node (lf 10000343173) (lf 954857684640104492) (lf 10000343173) (lf 10000343173)) (node (lf 1414164371814629418) (lf 1103472078591655956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709957996704) (lf 101165002588180) (lf 123709957996704) (lf 123709957996704)) (lf 3227973)) (node (node (lf 29139004465171) (lf 112157300195380) (lf 29139004465171) (lf 29139004465171)) (node (lf 55530505183301) (lf 138004682555430) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093896) (lf 7453232287984164061210) (lf 136355080093896) (lf 136355080093896)) (lf 3187075)) (node (node (lf 4228128799) (lf 8412670166292385923136) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035269) (lf 138004682850378) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528440295513) (lf 7453340380972290916390) (lf 66528440295513) (lf 66528440295513)) (lf 105563585773596)) (node (node (lf 26941055082509) (lf 1026940568922259546) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 666609716570521612) (lf 1745107) (lf 1745107)) (node (lf 3326229) (lf 1044946171204403274) (lf 3326229) (lf 3326229)) (lf 12885426228))) (node (node (node (lf 9740205138888510980100) (lf 8412634126500250615852) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992669) (lf 134705744510998) (lf 12684992669) (lf 12684992669)) (node (lf 59930430971941) (lf 855768595756695574) (lf 59930430971941) (lf 59930430971941)) (lf 3473749)) (node (node (lf 152834129715206) (lf 1117018059967332404) (lf 152834129715206) (lf 152834129715206)) (node (lf 125907571875973) (lf 1130511270421233712) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693645) (lf 8191210137324945391642) (lf 7315693645) (lf 7315693645)) (lf 774704900767711243)) (node (node (lf 123158188531868) (lf 8043699260418551283784) (lf 123158188531868) (lf 123158188531868)) (node (lf 13691871426) (lf 630578720528236552) (lf 13691871426) (lf 13691871426)) (node (lf 2105581) (lf 909820589123387434) (lf 2105581) (lf 2105581)) (lf 1008892084880834588)) (node (node (lf 6936768500368374268044) (lf 1130484879457419272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154714497172) (lf 1071944681639903244) (lf 134154714497172) (lf 134154714497172)) (lf 3490077) (lf 126456320278586))) (node (node (node (lf 95118293049477) (lf 9150611975841031946284) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691323553) (lf 1130514567882424352) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 882802288551657494) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993)) (node (node (lf 85232590831888008332066826) (lf 8265060181606887161914) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736546106405347334) (lf 134705745166440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 958563) (lf 7453277327278972731424) (lf 958563) (lf 958563)) (lf 16643981323)) (node (node (lf 10773132750418740527108) (lf 954875278302806092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082829) (lf 7453250292487068925960) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195139) (lf 1071967773800349744) (lf 3195139) (lf 3195139)) (lf 7822284264148849655836)) (node (node (lf 1071961176731369638) (lf 1103490769484300296) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232909840411) (lf 909828289194442764) (lf 52232909840411) (lf 52232909840411)) (lf 3244331) (lf 126457259802696))))) (node (node (node (node (node (lf 286725) (lf 123158993305676) (lf 286725) (lf 286725)) (node (lf 12886352044) (lf 1130517864806744072) (lf 12886352044) (lf 12886352044)) (node (lf 122610245066955) (lf 8560145011103226118156) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 112160656171140) (lf 900822184887795764) (lf 112160656171140) (lf 112160656171140)) (node (lf 106115288670369) (lf 138004682506272) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238713586335782) (lf 130853695258646) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424613)) (node (node (lf 120409073885339) (lf 8265096210403906191418) (lf 120409073885339) (lf 120409073885339)) (node (lf 1646665) (lf 1130514569895690302) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 7453340377673756033056) (lf 811091) (lf 811091)) (lf 1008900880973791243)) (node (node (lf 125355869642914) (lf 981896876067078220) (lf 125355869642914) (lf 125355869642914)) (node (lf 936861435992506508) (lf 882806691161735176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3293443) (lf 936856486981271620) (lf 3293443) (lf 3293443)) (lf 9150449837458353291292))) (node (node (node (lf 872488965) (lf 126458870415456) (lf 872488965) (lf 872488965)) (node (lf 12819308711) (lf 134702523580428) (lf 12819308711) (lf 12819308711)) (node (lf 53332690018337) (lf 8559982885914686996500) (lf 53332690018337) (lf 53332690018337)) (lf 3277119)) (node (node (lf 5436219409) (lf 918844280247222324) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 1130511269750145062) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 111056580591638) (lf 7047274569) (lf 7047274569)) (lf 3457393)) (node (node (lf 88521223397517) (lf 8486403099391829803072) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259970569) (lf 1130517868967493702) (lf 57729259970569) (lf 57729259970569)) (node (lf 991349) (lf 792723700276658212) (lf 991349) (lf 991349)) (lf 112157300195339)) (node (node (lf 10994736881380117200906) (lf 8412724220483030745172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223433) (lf 5903624713299868942348) (lf 6510223433) (lf 6510223433)) (node (lf 3260685) (lf 7674755366246876266558) (lf 3260685) (lf 3260685)) (lf 102266124582956))) (node (node (node (lf 13221601413) (lf 7379535393577343860780) (lf 13221601413) (lf 13221601413)) (node (lf 102816351084699) (lf 1130514567077117972) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 10537312403) (lf 116555346772020) (lf 10537312403) (lf 10537312403)) (node (lf 97926681115941660810297348) (lf 1130512369530224682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630362445917470762) (lf 7674611231267590848538) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3441021)) (node (node (lf 6375596055) (lf 8412697187890150195264) (lf 6375596055) (lf 6375596055)) (node (lf 8560226109437932765320) (lf 134705744511064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303956185273) (lf 999890383050309670) (lf 141303956185273) (lf 141303956185273)) (lf 125354795368476)) (node (node (lf 103915728511147) (lf 8486529217773582450784) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728707) (lf 76971719704588) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 130857453813848) (lf 3293463) (lf 3293463)) (lf 15301640244))) (node (node (node (lf 13422895236) (lf 8412670155297269645356) (lf 13422895236) (lf 13422895236)) (node (lf 12953575611) (lf 1130507970409906202) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076771388835266596) (lf 909815090625380374) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359067)) (node (node (lf 12416458889) (lf 8043645209526441345082) (lf 12416458889) (lf 12416458889)) (node (lf 8412670172896167502018) (lf 1130517867491098672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 8560199061995336056858) (lf 15906480301) (lf 15906480301)) (lf 954848888546885643)) (node (node (lf 11208532131) (lf 954873079279550536) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162635) (lf 909801896485765128) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153058959936815292) (lf 936849889374634032) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 7379535384781250838556)) (node (node (lf 8707709976289488437388) (lf 1130493675550572552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1818834) (lf 6494001588452941152268) (lf 1818834) (lf 1818834)) (lf 3277089) (lf 116561118134336)))) (node (node (node (node (lf 286739) (lf 119860995244116) (lf 286739) (lf 286739)) (node (lf 3557187603) (lf 1103509461182251016) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868826) (lf 909804096448970764) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244337)) (node (node (lf 253969) (lf 1008908577555300404) (lf 253969) (lf 253969)) (node (lf 7121298999747529801888) (lf 1103478676735262756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608413863) (lf 882809985133166614) (lf 128108608413863) (lf 128108608413863)) (lf 3408231)) (node (node (lf 981886983818403986) (lf 8265123232001670463546) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 40136939708425) (lf 138004682752062) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7453376406470775062560) (lf 2056437) (lf 2056437)) (lf 136347495333899)) (node (node (lf 161630826807302) (lf 1008918473831350348) (lf 161630826807302) (lf 161630826807302)) (node (lf 5436465227) (lf 101164197281800) (lf 5436465227) (lf 5436465227)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)) (lf 8412634117704157593628))) (node (node (node (lf 1409392645) (lf 15301689444) (lf 1409392645) (lf 1409392645)) (node (lf 12752191654) (lf 1103496267310956556) (lf 12752191654) (lf 12752191654)) (node (lf 1585320401457315872) (lf 738671708655091732) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440961)) (node (node (lf 1812127763) (lf 109958276907060) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 1130514568285077542) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 127550328864790) (lf 8121032777) (lf 8121032777)) (lf 3375481)) (node (node (lf 720662262378037388) (lf 8043699256020504772672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745161) (lf 134706147934278) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 7674728330355460833316) (lf 2040053) (lf 2040053)) (lf 119853881704459)) (node (node (lf 12550758563) (lf 9150611997831264501844) (lf 12550758563) (lf 12550758563)) (node (lf 123159329734856) (lf 6493920523659648335884) (lf 123159329734856) (lf 123159329734856)) (node (lf 3244303) (lf 130854635110462) (lf 3244303) (lf 3244303)) (lf 119858310889516))) (node (node (node (lf 7231862348606289805445) (lf 7527172396562072010796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9224218816401005428890) (lf 134701180551190) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 8560199058696801173524) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 14295474325) (lf 1035947767908483124) (lf 14295474325) (lf 14295474325)) (node (lf 125907840311491) (lf 1130525563669954602) (lf 125907840311491) (lf 125907840311491)) (node (lf 893035) (lf 7453277323980437848090) (lf 893035) (lf 893035)) (lf 3359103)) (node (node (lf 10625612834976808796176) (lf 9150593972437638709312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 134706148212840) (lf 1663051) (lf 1663051)) (node (lf 2056411) (lf 792726998811541546) (lf 2056411) (lf 2056411)) (lf 9150359765465805717532)) (node (node (lf 103915460059277) (lf 1117015860944126048) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 7010456379322219577356) (lf 1744981) (lf 1744981)) (lf 3244315) (lf 105565599039546))) (node (node (node (lf 614411) (lf 8412697176895033917484) (lf 614411) (lf 614411)) (node (lf 35738356162593) (lf 1130496975696117792) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 90165859352598) (lf 130307497681093) (lf 130307497681093)) (lf 3490139)) (node (node (lf 12349341832) (lf 9150449853951027707962) (lf 12349341832) (lf 12349341832)) (node (lf 8412670172895966150788) (lf 130853695823920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315529777) (lf 7453223284083444187168) (lf 7315529777) (lf 7315529777)) (lf 11543085067)) (node (node (lf 12013854883) (lf 8412724213885960978504) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1071941382836535304) (lf 44535388872717) (lf 44535388872717)) (node (lf 25636356158) (lf 1071961176730484784) (lf 25636356158) (lf 25636356158)) (lf 8264979100320919928860)) (node (node (lf 1958065) (lf 1103478674856214536) (lf 1958065) (lf 1958065)) (node (lf 66526963769429) (lf 8560036924712169029644) (lf 66526963769429) (lf 66526963769429)) (lf 3211559) (lf 126456722931776)))) (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1130484879725854732) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034767) (lf 1071984264059093004) (lf 53332690034767) (lf 53332690034767)) (lf 3424565)) (node (node (lf 2214731789) (lf 900825483422728244) (lf 2214731789) (lf 2214731789)) (node (lf 9445602264933327044768) (lf 134701180977188) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071984270166999206) (lf 999903577189629974) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441003)) (node (node (lf 18143888236557) (lf 9150593969139103825978) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745223) (lf 1130517868833275972) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 1071967772726607904) (lf 2056419) (lf 2056419)) (lf 102261695397899)) (node (node (lf 15503515811) (lf 1035940071595622476) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 1071961174046130184) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 130855441203274) (lf 3211529) (lf 3211529)) (lf 9150539909450900865052))) (node (node (node (lf 4630683653) (lf 16643981418) (lf 4630683653) (lf 4630683653)) (node (lf 16711688377) (lf 138004682342412) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 7453277320681902964756) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 12013756563) (lf 1008918473160097844) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 1130525563401519142) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1071944682579427354) (lf 136904835899593) (lf 136904835899593)) (lf 3473785)) (node (node (lf 846764701413179532) (lf 9150503900445091135552) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 128107132035271) (lf 1130525565817438282) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147495) (lf 7453250308979743342630) (lf 8121147495) (lf 8121147495)) (lf 136347495776267)) (node (node (lf 26941055131661) (lf 8486511200076538052698) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 936859779073704010) (lf 3195157) (lf 3195157)) (lf 11543593004))) (node (node (node (lf 581639) (lf 7822338316140471222316) (lf 581639) (lf 581639)) (node (lf 12685107357) (lf 138001460477974) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 1044916484390453268) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 1252017190627065862) (lf 123152416636980) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 112713432342661) (lf 134702523875376) (lf 112713432342661) (lf 112713432342661)) (node (lf 893029) (lf 7453340374375221149722) (lf 893029) (lf 893029)) (lf 3506559)) (node (node (lf 15100813469) (lf 9150620994035402981440) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 6124949611188743929864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 855777393594843178) (lf 2056429) (lf 2056429)) (lf 918820090991247388)) (node (node (lf 130304007577741) (lf 16846274677) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623764) (lf 6272613637970259607564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3391773) (lf 119859250413626))) (node (node (node (lf 81000833945388945089052676) (lf 1008900881645305900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 175926222913568) (lf 1130511269347491872) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041039229124) (lf 909820588183601174) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 50031738724379) (lf 900822187169611834) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027628456416746422278) (lf 134703463465030) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 202317387923504) (lf 747685504979615776) (lf 202317387923504) (lf 202317387923504)) (lf 13690830859)) (node (node (lf 8338730055520019054755) (lf 1117002666804592712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124496039062568972) (lf 738665111585325064) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303889002688) (lf 7453376415266868084784) (lf 141303889002688) (lf 141303889002688)) (lf 9150422815860589019164)) (node (node (lf 1564839) (lf 1103486371437723656) (lf 1564839) (lf 1564839)) (node (lf 1549304248956297300) (lf 765688908372852748) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326247) (lf 116561655005256)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (node (lf 11363716796102272647188) (lf 1130494775330652172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321435) (lf 81369766215700) (lf 15101321435) (lf 15101321435)) (lf 3391803)) (node (node (lf 3288473609) (lf 1008911876090232884) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 107758045659158) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 1279039888305635340) (lf 7822320312737077985344) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874309) (lf 1103509465208782916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859763) (lf 747687704002871332) (lf 1859763) (lf 1859763)) (lf 1008911876090232843)) (node (node (lf 58827831861283) (lf 8412697198885266473044) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510223439) (lf 999873890375893000) (lf 6510223439) (lf 6510223439)) (node (lf 3326217) (lf 15973417048) (lf 3326217) (lf 3326217)) (lf 9150593952646429409308))) (node (node (node (lf 11074084997) (lf 981879282806980652) (lf 11074084997) (lf 11074084997)) (node (lf 1414164371814629402) (lf 1103473178103300116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668512) (lf 7453340371076686266388) (lf 140752589668512) (lf 140752589668512)) (lf 3260741)) (node (node (lf 46732801187861) (lf 1117004865827602484) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042054213) (lf 1103478677137915946) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080077512) (lf 747682206444732442) (lf 136355080077512) (lf 136355080077512)) (lf 3219847)) (node (node (lf 2080595991) (lf 8486457142587358347328) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 1130525566220091472) (lf 114912455598217) (lf 114912455598217)) (node (lf 13872496543863466164312) (lf 7674728331454972461094) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 109961632350236)) (node (node (lf 11068532859376786292772) (lf 9150612001129799385178) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 8559955859918876213260) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 130855440416842) (lf 3162391) (lf 3162391)) (lf 13422362676))) (node (node (node (lf 9740205138888510980100) (lf 918828889097732140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564735) (lf 16846274582) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 909811792090447894) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 1252017190627065862) (lf 136347495776308) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125908377247941) (lf 1103490772168654896) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693613) (lf 8560145018799807512602) (lf 7315693613) (lf 7315693613)) (lf 85765396856843)) (node (node (lf 1335331) (lf 8265060189303468556360) (lf 1335331) (lf 1335331)) (node (lf 14631403723) (lf 1071933686255026184) (lf 14631403723) (lf 14631403723)) (node (lf 2105533) (lf 1071967773397696554) (lf 2105533) (lf 2105533)) (lf 1026906483658752028)) (node (node (lf 8707709976289488486564) (lf 137997836271624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098995421161226388) (lf 7453223273088327909388) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522845) (lf 12483117114))) (node (node (node (lf 112710479093893) (lf 1035922479409578028) (lf 112710479093893) (lf 112710479093893)) (node (lf 141300197744817) (lf 1130517866417356832) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041038983332) (lf 891809487940616214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490145)) (node (node (lf 85232590957989897477251082) (lf 8412634134196832010298) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13490512067) (lf 16846274744) (lf 13490512067) (lf 13490512067)) (node (lf 958547) (lf 792721501253402656) (lf 958547) (lf 958547)) (lf 94561490010123)) (node (node (lf 10773348923200854310916) (lf 9150539935839179931724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 765686709349597192) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 999895880608448560) (lf 3227907) (lf 3227907)) (lf 8043645193033766928412)) (node (node (lf 1450033) (lf 909801899371872264) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 936849886958714892) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715) (lf 13422641224))))) (node (node (node (node (node (lf 548869) (lf 125358016593996) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 134699301928968) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 7453367388276404027404) (lf 122610245001371) (lf 122610245001371)) (lf 3506477)) (node (node (lf 112161729912964) (lf 918836583665713204) (lf 112161729912964) (lf 112161729912964)) (node (lf 141300197695665) (lf 1103473179177041956) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 111063023042582) (lf 128108608643271) (lf 128108608643271)) (lf 3457381)) (node (node (lf 102265051635858) (lf 8412670162993851039802) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535120453701) (lf 1130517868430622782) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 855771896036704288) (lf 811059) (lf 811059)) (lf 94565113888779)) (node (node (lf 125355399856260) (lf 9150566957436944203852) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 891813890416492552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3318163) (lf 107764488273988) (lf 3318163) (lf 3318163)) (lf 8265042150715703230492))) (node (node (node (lf 1409359877) (lf 15033253984) (lf 1409359877) (lf 1409359877)) (node (lf 104465954128038) (lf 1130507969470382092) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332689952801) (lf 7453205263087864905748) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 1204243) (lf 954873077803057204) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 1103490771497566246) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1044946171204288534) (lf 66527500755017) (lf 66527500755017)) (lf 3482023)) (node (node (lf 86322065875085) (lf 900825485704495168) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333810761) (lf 138001997561926) (lf 57730333810761) (lf 57730333810761)) (node (lf 958565) (lf 909828290805055524) (lf 958565) (lf 958565)) (lf 116555346771979)) (node (node (lf 11611234467) (lf 1008922871877861460) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 6051198665889813790732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293453) (lf 909831584239665214) (lf 3293453) (lf 3293453)) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 8043618180232095678508) (lf 11074183301) (lf 11074183301)) (node (lf 9224227824150620029098) (lf 1103509461987557396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 891794095985967124) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 14295408787) (lf 1117009263874179124) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853827) (lf 1103492970789290026) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630362445917274154) (lf 765696604954247194) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3473789)) (node (node (lf 6375858207) (lf 981890278997311552) (lf 6375858207) (lf 6375858207)) (node (lf 1044945627757707400) (lf 16443621464) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140754200461544) (lf 1044926379995103270) (lf 140754200461544) (lf 140754200461544)) (lf 10469851164)) (node (node (lf 130304007577771) (lf 1026943867457142880) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 130851279126540) (lf 1728659) (lf 1728659)) (lf 3326231) (lf 15435874356))) (node (node (node (lf 106507) (lf 954857686116761644) (lf 106507) (lf 106507)) (node (lf 1581247) (lf 909811794976522266) (lf 1581247) (lf 1581247)) (node (lf 107598678076773038304034852) (lf 87966836064278) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391835)) (node (node (lf 10738630792) (lf 8412580091001303466042) (lf 10738630792) (lf 10738630792)) (node (lf 7822338331541218279556) (lf 134701986283568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307430383788) (lf 1071971070858887194) (lf 130307430383788) (lf 130307430383788)) (lf 981870486713761803)) (node (node (lf 11476967587) (lf 9150539933640156676168) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 74772696449032) (lf 44535388921869) (lf 44535388921869)) (node (lf 25636552798) (lf 101166881636400) (lf 25636552798) (lf 25636552798)) (lf 7527109337371195686940)) (node (node (lf 1450155) (lf 1103473177297993736) (lf 1450155) (lf 1450155)) (node (lf 1720518) (lf 7231871351402665394188) (lf 1720518) (lf 1720518)) (lf 3195173) (lf 119859653066816)))) (node (node (node (node (lf 548883) (lf 123159530176596) (lf 548883) (lf 548883)) (node (lf 1532083) (lf 1130531058946473992) (lf 1532083) (lf 1532083)) (node (lf 1126021967331803290) (lf 8560199054298754662412) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260721)) (node (node (lf 253959) (lf 1026922976333217844) (lf 253959) (lf 253959)) (node (lf 9445602264933595545776) (lf 1103489671851704356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 891817184522125334) (lf 127008828350631) (lf 127008828350631)) (lf 3457383)) (node (node (lf 119859250946194) (lf 8412697184591615311930) (lf 119859250946194) (lf 119859250946194)) (node (lf 48933703852103) (lf 1103490773510832196) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 891800693055733792) (lf 2007267) (lf 2007267)) (lf 864793387331960843)) (node (node (lf 1324114368157466630) (lf 9150593979034708475980) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436465223) (lf 130854232850440) (lf 5436465223) (lf 5436465223)) (node (lf 3514795) (lf 108863999901766) (lf 3514795) (lf 3514795)) (lf 918820093004709916))) (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (node (lf 12752142502) (lf 1130525561656688652) (lf 12752142502) (lf 12752142502)) (node (lf 1585320401457250336) (lf 7453232284685629177876) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473729)) (node (node (lf 5570256915) (lf 1117002666804314164) (lf 5570256915) (lf 5570256915)) (node (lf 15235342531) (lf 1103496269055787046) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 15972630550) (lf 136904835916005) (lf 136904835916005)) (lf 3408249)) (node (node (lf 846764701413228692) (lf 8265060184905422045248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 114912455614661) (lf 138004682817606) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 7674755351953225105444) (lf 2007269) (lf 2007269)) (lf 1026943867054456843)) (node (node (lf 102266125508770) (lf 1035944469642133588) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027423944) (lf 828743704692031500) (lf 14027423944) (lf 14027423944)) (node (lf 3260687) (lf 1071984267414536254) (lf 3260687) (lf 3260687)) (lf 123156845821996))) (node (node (node (lf 73735) (lf 8265042159511796252716) (lf 73735) (lf 73735)) (node (lf 9224227823600260169882) (lf 137999849668630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 936830092259754004) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 14295408773) (lf 119853881704500) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 1103509463463952426) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742821) (lf 792718202718519322) (lf 7315742821) (lf 7315742821)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 8486529200181396406336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 138004683096168) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056379) (lf 1071953479746322474) (lf 2056379) (lf 2056379)) (lf 837755296490618908)) (node (node (lf 103915728511141) (lf 9150621013826612281444) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 7453178237092054122508) (lf 48933972369429) (lf 48933972369429)) (lf 3277083) (lf 109963645616186))) (node (node (node (lf 1155085) (lf 981879283881033772) (lf 1155085) (lf 1155085)) (node (lf 175926223028272) (lf 1130500274231050272) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1044925280483049494) (lf 125909316706469) (lf 125909316706469)) (lf 3539291)) (node (node (lf 101165808386184) (lf 7822320309438543102010) (lf 101165808386184) (lf 101165808386184)) (node (lf 8412670172896167501956) (lf 134706147754032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047094321) (lf 738678305724858400) (lf 7047094321) (lf 7047094321)) (lf 425995)) (node (node (lf 15235080355) (lf 8486511190180933402696) (lf 15235080355) (lf 15235080355)) (node (lf 59928551661581) (lf 7453205256490795139080) (lf 59928551661581) (lf 59928551661581)) (node (lf 17249018081) (lf 7453367408067613327408) (lf 17249018081) (lf 17249018081)) (lf 8412553052910864777244)) (node (node (lf 1400999) (lf 1130500272620437512) (lf 1400999) (lf 1400999)) (node (lf 66526426865737) (lf 828755799320117260) (lf 66526426865737) (lf 66526426865737)) (lf 3227943) (lf 12885770304)))) (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 1130488178260787212) (lf 12550824083) (lf 12550824083)) (node (lf 6510338139) (lf 792714901499068436) (lf 6510338139) (lf 6510338139)) (lf 3506485)) (node (node (lf 3288473613) (lf 918839882200645684) (lf 3288473613) (lf 3288473613)) (node (lf 9445602263833815416992) (lf 1103509463061299236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1044962122311188646) (lf 1044939574134423574) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457387)) (node (node (lf 15944730714125) (lf 9150620990736868098106) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 134703328460868) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 1044923081460219936) (lf 2056403) (lf 2056403)) (lf 1116994970222804999)) (node (node (lf 1892519) (lf 9150621000632472748108) (lf 1892519) (lf 1892519)) (node (lf 6375989319) (lf 882780299661443080) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 114361558040656) (lf 3227913) (lf 3227913)) (lf 8265123215508996046876))) (node (node (node (lf 4630814725) (lf 900814488306352172) (lf 4630814725) (lf 4630814725)) (node (lf 34638576050203) (lf 1130488178797658132) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 792714904183635988) (lf 141302345375905) (lf 141302345375905)) (lf 3178821)) (node (node (lf 945853788618653843) (lf 1026932871938015284) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 55530505150531) (lf 1103509463195516966) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093924) (lf 7453223280784909303834) (lf 136355080093924) (lf 136355080093924)) (lf 3506553)) (node (node (lf 2214846491) (lf 8043735284817523802176) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614601) (lf 1103509465611436106) (lf 114912455614601) (lf 114912455614601)) (node (lf 974951) (lf 7453277330577507614758) (lf 974951) (lf 974951)) (lf 10469408796)) (node (node (lf 24741897609229) (lf 1008926170412744794) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 8560226109981379395658) (lf 3227925) (lf 3227925)) (lf 136350985551916))) (node (node (node (lf 1122313) (lf 8043699245025388494892) (lf 1122313) (lf 1122313)) (node (lf 12953559213) (lf 138002265882646) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 130851816538132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391829)) (node (node (lf 1252017190627065862) (lf 1117015860944044084) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125908377215173) (lf 1130507971886301232) (lf 125908377215173) (lf 125908377215173)) (node (lf 893005) (lf 7674701303260138422298) (lf 893005) (lf 893005)) (lf 3539327)) (node (node (lf 123708011454621) (lf 1116998268758081600) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056381) (lf 7453367404769078444074) (lf 2056381) (lf 2056381)) (lf 954848888547082268)) (node (node (lf 103915460010125) (lf 1103458883646619656) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308434414017740820) (lf 7453205258689818394636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3440925) (lf 123157785346106))) (node (node (node (lf 81000834017446539126980612) (lf 9150593961442522431532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691421873) (lf 1130512368859136032) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041039229092) (lf 93464394285078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342687)) (node (node (lf 50031738740763) (lf 9150485882748046737466) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 134703731900490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657384043480219696) (lf 7453250305681208459296) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 15435874315)) (node (node (lf 1351717) (lf 8043735291414593568844) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 8560027915313891016712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3162371) (lf 1071965574777061424) (lf 3162371) (lf 3162371)) (lf 7379562406379015110684)) (node (node (lf 1958055) (lf 1130507969201946632) (lf 1958055) (lf 1958055)) (node (lf 1549304248956297288) (lf 7453277316283856453644) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3162411) (lf 123158724870216)))) (node (node (node (node (lf 1597603) (lf 14630600794) (lf 1597603) (lf 1597603)) (node (lf 1387172460461588500) (lf 1130496974353940492) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15034212570) (lf 130851815997460) (lf 15034212570) (lf 15034212570)) (lf 3440955)) (node (node (lf 5435957257) (lf 1026926274868150324) (lf 5435957257) (lf 5435957257)) (node (lf 5570601027) (lf 1103478676869480486) (lf 5570601027) (lf 5570601027)) (node (lf 7047274597) (lf 130855037599766) (lf 7047274597) (lf 7047274597)) (lf 3375473)) (node (node (lf 1279038238836817932) (lf 8043681241621995257920) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 134706147917892) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 828755800930730020) (lf 1728691) (lf 1728691)) (lf 105560230330379)) (node (node (lf 10994520700901422022666) (lf 8486484175180238897236) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750395977) (lf 1044909887320686600) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 7453367415764194721854) (lf 3178765) (lf 3178765)) (lf 1026906484061798428))) (node (node (node (lf 13221568645) (lf 1008900880973856812) (lf 13221568645) (lf 13221568645)) (node (lf 1414164371814563866) (lf 1103478675661520916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564843680) (lf 8560145015501272629268) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342661)) (node (node (lf 10182836931262867980292) (lf 981901273039798324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042086981) (lf 1130500274902138922) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930565173291) (lf 1071947981114359834) (lf 59930565173291) (lf 59930565173291)) (lf 3375485)) (node (node (lf 4228112411) (lf 954868681233039424) (lf 4228112411) (lf 4228112411)) (node (lf 128106595131529) (lf 1103509466014089296) (lf 128106595131529) (lf 128106595131529)) (node (lf 1693419988264583272) (lf 7674755353052736733222) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 116558702215196)) (node (node (lf 11068532859376786292748) (lf 1035947768177016922) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 1071938084570038284) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 130855843070032) (lf 3211543) (lf 3211543)) (lf 14227767348))) (node (node (node (lf 1188989884648439812) (lf 9150503889449974857772) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362592315) (lf 1130491477735243802) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 84668301131798) (lf 59930162274341) (lf 59930162274341)) (lf 3539285)) (node (node (lf 10805747849) (lf 7379562422871689527354) (lf 10805747849) (lf 10805747849)) (node (lf 117111747289221) (lf 1130512369932877872) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315497005) (lf 7453376403172240179226) (lf 7315497005) (lf 7315497005)) (lf 837755296490422283)) (node (node (lf 2617548835) (lf 918844282260521032) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 7453151213295266594824) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007277) (lf 999892582073565226) (lf 2007277) (lf 2007277)) (lf 1035913683047710748)) (node (node (lf 8707655931444491223180) (lf 1103469878763061256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154714382484) (lf 7674584201973245181964) (lf 134154714382484) (lf 134154714382484)) (lf 3178785) (lf 136351925076026))) (node (node (node (lf 112711552835717) (lf 9150620983040286703660) (lf 112711552835717) (lf 112711552835717)) (node (lf 141300197744801) (lf 87968782680096) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 909823886718533654) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 918836585679126586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503794375) (lf 1130511271360757822) (lf 15503794375) (lf 15503794375)) (node (lf 974947) (lf 1071953479075233824) (lf 974947) (lf 974947)) (lf 837764092583575563)) (node (node (lf 125905692565667) (lf 8265123241897275113548) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1071950178929688584) (lf 114912724033677) (lf 114912724033677)) (node (lf 3252619) (lf 130853695586352) (lf 3252619) (lf 3252619)) (lf 8412580074508629049372)) (node (node (lf 4362477613) (lf 1103492968507588616) (lf 4362477613) (lf 4362477613)) (node (lf 1558297154224275482) (lf 101164465717260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p25015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290451cc0b1024e043251bc23d04121f2250cc0b11c85285e0b28182942b286451b8a150226285a51bc119022a28da50cca3914be045c50c416f8a5605ba762c1f9011d3b0e53d813914ad05be104816e9d831aec2fb4ebf8a9a2b247088ac49d7b15341ae8a2b06c6009403a4ebb8d5617ba75cc09d012e276275bc5e31d6b1aac2cb4ea780a63a9a759c05101ad3ac65568e1115513abe0288e649d5b0294048416f843205bc11e4eab8d9e186a515c54d1c220d74515837b16493aa6050809d13c13a9e01380589d4b1af42d04ea39c8e15aa750c04301053a7e035805302c63a3c0d085ed1d3b1af42fc4e9b80a63a3a74cc09100ea3a5e2d486bb0b3d3a1601c80828b0f155c01c803b026515e62f585f30af2161c2c986471d0915fe2bf8e958b5a0242749c0910b5216b42bc857f0b26190c742ce8500b93a4635586429d1f058c0c74e4d8a9a3932746cafd14dd3a2e02c800301a93a2601e8e009d0f1aac2e04e85800e0bda5a7c129169d3a0e35d85bc9ccf01447334e7f812238f671e85929cf31a742e74e5b86720f9a06ec1eb0dd5023e04781eb15e1023e06e808f0aae15540fe86eb83e20772212c0910b5a15fc2f7818c81bb10940888e6914d239e404781cb15a6297409e80dc8b07396c2f544259cf210945428afd14d2160c509804f1cfe15e42de8a5d0dd63a0609e80d49cff39e404781d115e2160c509809d009e109454285190b2601640138a4b01c239060fa822a95fb04947344583884a2a140728afc884b39e404781d115e2153472080a103ea2aec0298a5d16921bac06a85bd0af2177c0a78421084a160a73ec5790b7a035a73dc6bb0bd539e604781eb1ce939de35e85ca9ceb155c2aa81f103c137f61b1854d1c220df41bd8b2f16422d0c02a838f05360c1c7398b4b083e10846fe46418d761902739c38f00aa05040488e718b5a15fc32182f49cdf15e4736c5df029d39ae0a680911c7a177a734c54f0a9a042a733c0ad1ccb02442d68e638afe170406b408f83e22b4c04781eb15e206cc54d81b5146a07d455d816314ba010c0c1801b1c8629a409e80ad00a603540c68e618b861a742f84e5f81aa016472ec5bd1cb71aec2c94e598bc216d635e85b49caf0d8c1aa4e4d86f60d7206ec0dd0dd7029c0568e4c81bb01440fa80dd157614362e28163031a06762c385f2811f1ed42a787a503e22b4c0ce850d0f62133c22386eb0dda15343d6808f0a3209740fa81eb157608ac578818d0bde15fc2d68e570122028404e8a8501ca284a72bc87f06a215b42618e558da216c63618692831317cc04885870b6106160c280170311394e0b1818c8b07107c5a5408f811e153c2a681f503e22aec5698163031a17c42c185c31ca229a408780a701b22972728c13d14b9390609c8a5c9c7b1aec2d44b4f8082020a43fc54d072e0e54352cb2f1c222cea2c6c58d0d4916466e8853c8a1b15542a985150a1a09745a48e4110fe164423b84750a8e2d3c0258853064e0cb45a18df3142516467208e3d0b222202722c019003e060a366c03f1be51646720849d04ba21fc28b84cd1c8a13c434f85910d9a15b4727c41307c939367218a689c8b214c5a4831b06522c8450989d5807e019243fc9d51c8a12d4258888110fe1334725c5371c9315a4723c6cd0b221afe35f85509c8b15542a9854d0a2a143423a854705a60b24440887110be0d7c1a78b3a9c87153c2a6810e9c8339042aa85170a2a143412e8e4308ea2d3c24a83e71bee2d0c0f584ef15e1390e4ea849d1bab14cc6ea4e41844a2bf271fc51707cd38f62a9850d0466152270fc231042208a270dc3f1074a12b470f42d18a620b441ec416f9c36186a0b6c16d02de14822c7c58f0d6d38ee29a84a70a7938e607a811a9c6f1ab42c886cd1c6b14cc2b54e338d5e184e36186129c63380c0104e2f8b2218a2716c42b0cae1b0c33c4e2b829609c230ac531077603341ed458b8c2a09c42c5862c9c531b3470dc6cf0c21381610d86a98aa2381430a458984e218ac2c486c11c3515062928540846b15c429682350a91142e354850a8cb31acc32c46658cca1b3c2e94e278caa3896367866487730ee42904e238bae1a2e35986148773006c00e8456858309642b2429f8aa21afc36285910b161994345868507fa11842318501053e00dc242815f076e0ee416080130c6e1aec2bb4e218ace13c436686cf0d3d387e29e842b1c3b1ac4359867a9c37135c2a84e19802a00741734e1782d2059c7064e15849207c47064e1385560d62708c2ab06c1383e35d860a849b153c129824c9c1b153c1264e0b8d3a170a243c303090e1482704c52708ce381e2a886851c0b1acc3624e0382d205ac29048ed8a360f92425c84b04a623b2700c34100c937fe21983b2867f0cfc0324dfd85ea0e9c32086bb0ca537ee2a984409bf310dc2b24ded854a37b26fbc32f1beb0a8c1814df3867a01926f8c433083d37be19b83029bdb0de41ac4deb866e0eca6f4c55104de1b04361862a9bcf096c2b24de5869e13446f1c3fd1bc3154433286cf0d7d377e268834f098d3776292853f08c61abc341c6c30d0506f60de8ddb8aa2181435386c69bb313942b24dd7869e100a6eac53f1ba715a46e8c6ad1b9f1b3c3664dcd877e0f040104dcb89b207fc27b4dc989ae0dc26e3c1ff09b206f229ec5250a79) (q (ReplayFast.packedGroup 6 0x67c161844b09a6127c14f43a7869a1a92079c0f301ee2cd458d8237071e0e9c0fb854d06c20a9414c841f06ba08dc0cc825d0aae154c2aa854f03da15dc7268df1075207841498653163221140ff88de8ca7155c07881310a9e2b6c5118a6f061a3c7a2bbc069009e2ac458a816300560c3402e85930d7615dc00980ad14b10e9e2a680f706c20a9420f835d00d203c42ab854f164237f47958b43061a37c41d48a8502623c7a079c54d01ee2cd420f842106c20a9414c835d06c6384458d813f00d2013c04885a90b5a1aec355859f0ca6190c2e08e93162200ac0798a4f03d22b7c1d38a2b036a01da1d3c31f074d03ce59a854d01ee0d841528e11083e0d741b18299163601a409f804f012216a435d86530b5a1aac3218e93162200ac2d586bd0af6167c2108163002603cc75e8b2706520e9a749c04f05ea2c6618b830d16312cd609f8b3516522ab652b8e5f15592cd607b8b1b166a153420f8421046e04fc034838d06a23c540fb8e67168616f42e18df10d761a7454285df0bfa07a40a881a303fe2bc2739c519045d2cd6034813f009e02442d686ab0b82399c0fb8b349ccf013c77b8a5c966b2c6c034813f009e02442d686ab0b82293c0b18b350afe297259ec04f1e692cd609f80691ccd2ca60fb8b3a8d271a4c36186d10acd294677b8a50949f013c77b8a4e94a7013c06d8a5296372ad412e851915a62b160f7822e956b07dc09f81f3153a397c528439783e62b1207bc0f7072e2d2a552c1a5001a03e21cbc54d072e38447684a2f811e2c3250fc02500ed0e5e1fd8b3b01ef01a4027854d01ee0e5c50f8e1103e60d845948acd054a2c6c015830d154a2cf47268a2f012607b40fb8ae9156a06d40b1819f00ba2cce75a85fa954b01a4027809f071e07e4585813f1c79287e1cb80f700d2013c59a81ed03ee07e40f98ae9156a2c2c566809d02c604fc2bf83511d9d15fe0278e9888330e3402782a106260bda1cbcb33073207cc0fb81ed07f60504034854d1ce638441ae8e4d06f20d8414c8a1f1d1e013c274847f072e10645544397809e0e5c2bf8aa49d1f02740498a22954b013c32185ef05ee0c347478aa4943f0fec0a08069009e287c75f8ac3012600941cb8f169ce707cc0fb81ed009e2b245708aad013a10660b184e908fe10640c44b3383ee07b41fd814100d215347398b331c220d8414c82a51d963a4a78bc30d1c793a4e0a080691e2e2b945928b15013a0e5c1868e929e2f0504034804f013e0e447978f1915512cce0278b33155a027c1c881631d333b2c0c44e7383e60fec7998ebe81ef03dc0fc8f23161503de07a80f700d2013c74c8e73073207b40fc81f31e362b0478b8ad7012600940da8e9700e539ce74c80690a9a155479b835d06c20a64152838b00de07e478d8e731e493cde74c83fb03f22c12791c23703e62b3274cc2371d3207cc7914f3588fe062274cc23707f603d407b8069009e15341cb8f33073207cc5648a1f06ba024c01283631d313cce1fd854d1e5a0d8414c8f2f1e6307cc5654f2f80d239ce04f83131ce53cb60f98ac89e5728d47268b429e372c2c5838a2707f63c6a50fcacd143e2b2c1fd8e4d15913ca6003805a9e4f07bc56946a58a9a1a92792c54d16022c2c70883fb16093c8e75f83fb15993c8602780d69e3f04543b24353846e003c00880ff06a60692749c04f1d252cbe597839316753c762d480909e3739345824f1982c6062278bc54d072a0e5c5828e11160106260c4818e9e2b146412e822e9e23013c7884e7f9d6a1832731c1111cc5018673f80609cfb39f42c94f13809e0182788c02900b13c3e04d8e5e9d17013c015832500b5397e0278e8b0cea17cc0c6800d000a397a745c04f0b3617147454f0d8222053a312c69d0c493c2e05480d69e1302b42e6c13d00d608dc07c8ef71d0e1732783c6750bfd3c16534823715a518ee355863a9e07059c0f046498c4e192274bce9701213c0602181cb1dff059c0c14efd8b56024277dced704e93ade75b814c942f011c50b4ef99d6a168a77bc0ad01a93bd611b819e9de71464778c1eb03d208ba777c06b033d38be2928e2e9ddb07ac0ee4eeb9c8602c409a4ee984be09ba773c5030ad53b9605c80e68c3b1b0c30e4ee39d0e178a770c69d0bf93b7e2ff86750b4d3b760e88ea09db7054c0974ed982b2110276bc6b10c593b5629f8ed38aa21abc36186c09cc7053473185e29da3145c1f14e3d812238f402d410d802a00e409a810c8b1f163c32e4e1d9c3a10b2717c5330a7d298e73185fa8ccf1b0c333461b8a9e186c3ee8a630fde097c0a482711c5e18aa531c61b1da23b4c532827914c53b4e30d854d0a9e054c0854ed18a32097451cc23104511ac635986b08c37153c3ee85570aa6186c12e825f1471186e762861a8caf1b0c32b4e2f8d86187476946f98a56082410d461b8aae154c37c81fd0c3628e63f78231052128de104823c8c37153c3ee861b146d1be653885570aa60a4c56b87ef03fe2b5c0508a6514aa04e42a6881f0df2155c2aa87b51c5e078451c8a4101523b4c31186350dae3b42769c54f146e1f72768c56d08323aba717c1f31619383e2fb8e0f0401186e1378e2f0c353b3e0d285fb0d5617bc766ce8f1d9711fc2744ec984120862763c54f035e006c7214a398a9a153c51c4a5f8a9a153c0128027144e) (ReplayFast.packedGroup 6 0x1b42f784291cde16a221fc06d087e024457280a114f90d5602e89f2821b00ec2ab854d0a9e0432079c0f31ce607dc53440f381e60d5407285878a3208a21aac6a51ce503ce73980f31ce62ca473986a50be60d5479382370b0e17e230dc165030d109e1c68b4286ab39cc32385530aae0a4c0f785f306aa1534220841e86ab109c1aa823715d22a04136861a8b0f15342aa854f007600e42c3803f142a0e243b58773069e1d9a352c1f706cd194e17f83e68c9702442d7869d0ce6106a323c1e91ce5190e01e80648c3715342a788e507f62d2a2fcce3f066e01922fbc5af012117be1c68eac887f0e3404880a5014629ba213c553087e153455f8a6d159a2b2c13683fb084e250a2dcc0531e110d561fd8354874f0ce403243979d2e01da1b3c05d14250d565a58553087e2d0c2a6854f046e24342138a8486a31a742dc429f821e035600e836080bb3b1402e408f8d5617bc729405d80ba15342a7808f14ca043c00e80d506c22c1206ac08f01aa2a84079c1f7145d0356036805d011e2954532854d0a9e043c0588a411cd2044406a835514be3a9c2ca86bd0b4203cc0a28139161629c43238afd144e0d9c03a40f381aa023c02e8a5514ca15342a7810f016229041aa8ea70b261aec2de80a71e41023e2a6808f1c2238fa047c5f3053e023c2fb80f3074d023e2f9829f01aa17cc0478355155a03ce2f980d5011e017430d80f315e20e541a8838d072e2d0a079c06d0a9a153c08780a706aa013c07945ad8f4e097c3d2450d8286397a1aac09b013a3a3474740d583da28bc0f481ed0a9a153c047810f014e079c0278a5d15a62aec0a1850d01a90a7e0a18a5c81e702442d686ab0b82035602780d514b9023e02e8a6880c319042c9405d9d8a023c517854f0a9a0184554805d013a023c578829f011f017404e80610a9a153c0f68ab115522b5a02ec05d011e07e402ec0f31de601842ab854d0aa6153c1aa85f310fe2bc402e85f9046e2d2c6f88293150a09b447245f9961a17ce0fb8e7286ab03cc779806106aa21fc578805d072f155c2a68553145e2d2c6f88293150a09b43f3405d80ba2d0a1aac1f3156a2b02079c0f3011e07e4079419f815a04f475740f38be628bc07985f300ba0d54034804f072e02442d586bd0bf2172c030823701fe03f400680ab0222067c0d881b50366292c51a8a9b008e020a079c05d06aa01a402780f303de02442d686ab0b8229422f9c1f701e515fe0278058884b06c410040f380ba03cc1aa8069009e288a079c05d06aa01a407984250be62a82212c069009e02442d586bd0bf2172c1cb8061046e03fc07e800d0222067c0d881b5036615fc32140f3884a01741aa80f303e63afc54e8653060a01a402780910b561af4325806109d22cf41d780111cad0d5609f81370c8e28aa079c0f3072e0184034804f012216ac35e85cb0bf20d54550823701fe03f40068111033e06c40da81b30c8728747508a8886ab16b435585ef009e3b32079c06100d2013c2a6842503e62b0409f80910ca616ac182830d0d7a2b0c2e5864b1bda03cc79683550aef0d8c1d7442580ba3cc21cbcec51de62b5c09f8069009e190a02ec51900ba0e3c1c686a5074e0d4e0fc822e80bb0e5c047839700ba07bc034804f00c215dc517813f012216ac35e864b0bf2172c2d486bb0b260d4a02eca4f072e01a402780910b521aec2c98abb084a274c02e4425800a01a4027842486a703c43528ad31e0a0d4c42283a106a9190e04885ad0d561704529439783f207dc5278069072e2a840f985f315810e5e034804f0aee02442d586bd0c96172c2d486bb0b2601842a684e9072e08dc42280ff001e00341d08b3d06aa3ac21cbc57709d207cc1cb865309120cac56845f382c615fa2bbc5f300d2013c2bb8e51012115de2d686ab0c8615da2f9c1f70e9604fc2f9474b862601a4027874a8ca701a454e8ecb0ca52ac60f98abe908b0184034804f10892aa611b87d494a3013c5284a599dc60542527c13f027a2952515c13f02822c2a511c0910b5a1aac2e08e668aef013c189857693a70ca45a4484581fe000c02d4653809e02442d486bb0b26017400281888aef0bd414c82a10bd62cea07bc04f0ca503ce09f806100d2003c15080ff046e3cb2030c0f701e6018404d809d013e191c0f5857680c301840fa806101e607dc586406181e628bc0fc80f701e6153420f80610bee10840348aa11602191c70881f3026e2c1452a8ac1108a0d4405681631e4216f42e186bb0d3a177c2fe814f01ea0692030c0f300c228ba422c0f300d2013c52a80ad027a3992030c0f30bee15340fc8b0100c238441c68b0480c303cc034804f14aa2c2409e832900c1191e2a686468e9702442d485ad0d761aac2c986430ca73ca417a4647960e37c453845f386260e3c02781f903e62b0455081630be60bd414c82a10bd62c122f9c6470cea17cc765818e8bef0bc471f45eb8a9a0d82079c0f701e6026c04f809d0aee15340f68b431be22a122bbc54d14de37c4572429f83ce2b4a079cb1b046e2cd41a680f3053e0e9e0fb86a4853f153407b8361054a384458889d305320d741b1834d0332104c03480f10aae15542a78aa9074e07b456f829f14562c9403781b51be2078453b8131022a1d2a14fc1630056013c18f805d0b26165435d86bd0bd617dc31c818f034a))) (q (ReplayFast.packedGroup 6 0x1354522c551148318cc13842a985520a9c2904a358afe39745074a2f8afe288e2c986259d063aca2f4c0e51a7109862f485fa811f098404786249433391c2b345c1822e21fa047c08f04c2288c50c8d5317e233dc6618c75022a025c13685c094570ce43214a2384c22864661808f14462fc2513c6510d8d288e6a9822d18ea025c09f80e51cbe2dea50fc5f11c163aca50cc26102c6023c50c8bcf036a28760d085fb1d76284a50cc163143217ec75d818c943306940d08237036a3002047c261011e18966b58ccd027e352c11b8163034a17ec74386c918fd023e04782610c4a330c5bd809d142b354c09f8e5f18e91896130808f0c4a28545c88d050d56324250ac163142617b474e81a5046e2da465888458d563172312c1630c4a2e4450985ed033a3a742cd81a103622d3c3b58c3c8c4b058c50985ed033a3a742cd81a5034208dc0d88b69169e1dac610408f84c218940478d6b19f633346a5823702c606942fe8e79108a30d40718d6290ff02ac213408f84c2023c6488d5319aa1b3e50985f11c16283a312c0e50459098665d8d3b1a6a34dc11b813f0b0e2fa443f81b5034617f4312826104da33cc365c0e11a711b260568eb28b0f161c69d439780ce0e5a0c4c053031115e602a85788d870aac24346c180d63bd235ec54f1c291aee09c8f0a8d6704e479046ab82723c3a353c067143d1a76023818280bf013c02f405b809e016a232c52708c903e603480f8831b014c0c6407780ce01da03cc06700f1068603581a081f701a407d40ff80d203fa17cc05505f10bde02a82f680e7019c03942f580aa0bd217dc05505f503f603480fc831f014c0c7419180a6064206cc05101b1036e02880da80eb019c03a46978746372210ec52b0439086e295821a843f14ac10f43d78a520f5a1eac52907a908662958218834b01ac0d2453f8a4a14fa2a1c5250a850f4e29483d2834701ac0d144678a4e119a230c52708c1118e29384628a171acc28546858d661a1233fc6c30d81180636186008bab1b0c2ea457d8d5615f2331c6ab0cc517a635585e88b6f1aac2db46358d763c72319c6350c65188e31a86228c3318d430c46098c6a18222eec6350bb919f633f867c8cdb19fc336465d8cfe1972328c67f0ca1176e33f85da8d231a9c34b468f8d4e1a3a327c6a70c9d1a1e35386868cef1b3c34846278c4e19da31fc6270c7d19ce34e86728bcb1a742f2457b8d7a15ea31cc6bd0c71179e35e85e68aa31b2c2a846c78d921542360c6c10aa11b1636385508b0b1b142a840138b0a004a2c0c581002515f62be80128af715ec00940598136013c02c4261846e04fc1304a1380a6394a507c0ad141701447404845826e2112502c52b1d9111de29784768493153c12445478a5a151a1edc53107b510362a6840c881f153420744118a9a1042205c54d081511d6297847488fb14bc23e44798a5e11e223dc52f08f50f7e29883de87b314c41ec43dd8a620f722a5c52d0a9515262968548849f153c127424b8a9e092a123c54f048d28061a6810c93ef017450249f380ba28024f7c05d13dd27a602e89e893cb01744f249e180ba27824eec05d13b927ae02e8a0e93b707e46a149d99c1e06824e9c4e10ac9016675b8058921b06c40c145978bf61aac2cb876a90ff01ac5f48c2f036a02ac08b81a3052a03e2422c0690156044c07c46058d4e18123d2cc390ed70274753474b870237e2352c4e503b919d633a811502262eda33acbd7022e309a2ffc06b046e06942ff86750b4e109c00180728c8f02841368200884f01ac09f8237084e03e22e5c06b0bca178434e86bd0bfa172c552460b8ae6095c6ec45f981c6360a2f9c0e51b05170609f85c91dc605322dec5fb084b1aac2e085c8811f161c0478cc318ea04fc2e485bd0d76177c30585ef19ee0284136814d0222109474245ef81ca3542047c08f18ba17342f780a1196117be0a181630b9a32c413685f30d5617bc66845f380d6178c2fd814d034204440d88e848bdf014c2e08f0b0b9f038c61045cd81ca3342047c16300d6014c11b81a5011e17ea2e4c13f00a63bda2c3c5871975170e05685af80a2298a2c3cc71015a014409f8d35046e16bc08885868b5f31c405680510b9916ae056813d0b261aec2de8f208b5302b42d0c13d013a014c73e8ea68b0f298c03581a5034605840d88ea11a3510fe0558c1a884f069414acee10b9d0a3614a855d051904360f5809081e71aec2e440918122161a06bc067012e06ec01780728123191c079805d01ae039450089f700da39a4091811115fa01742a689ef13ba3ae44ec89db00a2050c016810d00e6168435e85ab0bde024450283951be2282a086c05d036206d476389ea81af39cc06b8b0901e62954538864715ae0284582806d00ba27dc086813900a239a408885a9160e01946f98337060a109c57f8b0101220a7473840d78c8e03cc02e80d714022b8453d80e3014209b452b8a450152014453d8ec30be5035e73980f30c8e17e4352814300a204342a6854f021e029c0328305084e1d2c06b85c30d3a16bc322843f1be60cdc53a8a77053a0bd2213c1f7084e0cdc597474b81e639a408886a502860144036874b014209b4735474b8c8e07dc57846a583ee29722fcc05d13de3aa44ee89e1028609b450c89db015201744ee80510be7398c73445a98142) (q (ReplayFast.packedGroup 6 0x4dc01c80e3185e02ac089829502ba058468d81d10305077e75285e0817f0aa4175408f8b6e168a02cc059011e07e46ca4059811e01640ef8d37199a352c5fb839d19f604dc04a80bf1702009435940bf81c62fdc6668cfb022a02542d48c35005a34dc09b816301560a5411c825d017e3a0c7598c7e8b5306dc529439d9a962fdc0728b81004a024c2bf8a0b0b25077e02c808f13b6077c050839d19862f3c0b181b5034217ec75a85b319862f3c0b185cf014204640168624873b0e742d486ab18e916ae104823a8b53058c2d480250e9516a60508bc3015a295c5ee85a90056301c2d58471030a06c42d78e9f067611fc25c45ab981a02845e180ad0b56303a2d4c5a90afd0e764ec81630142052402986cf108a2d9433a80e3073a00b45e148458d9e058c3a58bc28ceb038c0118e010cea211451781b5005a3a7c5378643185528be5db80350d9a301a1cec1490cea04dc03480a1176e31240da81a10bfa3a742f2839d1df921160d98a5300662eda3a5c0a1022a18960da8a5083bf276c02c81df19862f3c6588163036a025c0d085fb1d6a03942d9cb690b2f00942bf41df80b2077c5f88cf701ca2dec04b8c75004a28d202cc0590b2e34da0a6c625017f16cc2ef80bf029a0864309862b04dd1ace63f80ad145d1686214814e8b2f33346a586cf18fd0d46705858080b30d4402c8d3516f6165c6188c7501c21aac67b459b94463c422cbccc30156168463a439b83b2075c2b2416b9d0e283a02cc9db06a2166c02c884516d101661cd859b13b605ac2cb8041026e1acc0d88083010e04441bf86ab193600ac0ff80588d6702840b181a10bf63ad4743857f1e26000c0158305075e0dfc3598c9a8b2f05242cb80430e9606c4041812f04b229d2364ceab0d7d16ae1968f130b53298c2c945a7803e0ba21cdc9db02c6014c1a8859b0142169c5b48ce10b5230840208c5d19c604e4194842907363c4c0d885990106179478645a78b36276c0b585a70082010c2cb45a78b5e06c404386c90b4e2a740c245a78b4e328c2778ca68b4f02842d585a706560ca46dd45ab814236dc6da85ab065a3c4a364ca57014231ac6978a4f1a6116be09b80a102c6014c0d0839b0bf629b4651459b93b6058c1a8808f04ba077c5b48cb114ae038465b8c2118ba1d2c02180270ed602a40d885930b2a020c76085b50222166a2d4c16314e10e6e03581a10bf63a7475a8efd07363c4a2d3c5ab1e25166e0d2816f017d0d4601c85a90b3634dc6668d4b00a6058c03480e519f6038c61a8d79022602ac36680651ade0cdc01a83d106a235d22cdc5a90072169c66180e519ee04dc0718c311ab631d408980ab00ca0cf619e859b1aad169e4ed81630b4e039465880e318421b2462e80a9034204e42d74a6587a200d41a845a9811e16a40fc8d7a8b53023c2d489d983f235722d4c0390b4e32ec670805302c6019407280e31962317409c85a90d9300e40d881b30106021c54d8cb68b53029403581a11d3a13bc77e8ce5071e0ce466f45a780ae05aa1cec39d029d162670b818282d7023c4ed81df02d6038c53b416b94ee05240b180390b1206840d881b30106021c097856302d61b3c635459b806a0f4406086250b65162609b85fb1d0e162405581f91d6632a22c4c6c918350d4614d80c106a216020efc9db02c601ac047825d03be02742cd85a914f22f5c0da81a113b23c1c2d385890d4d29560708bfa9417058c50545a98b36077c04e89db02c616a40708bfb036a009452a45a98b36077c4ed874b036a2edc2d48bc28e97058c74f81a108fe17ec75a8aa88b37166c0ef89db14ae33b4021809d18ca04f40568d130e9606c46328087015a04f45278d1106fe34240158a2e949f02b409e83290f4b288c789474b82c6293a14ac0f9052a06922cdc1df13b602740b18aa5008629f4550859b169e04a40d88a65034209ac2fd8eb51e26017457b8d930e960ca46c8459b9542284c0ce859b0f492a865528043013a058c0708a130bda067474e859b03421dac7898aa10362312c194808706fe3122554c09d0ed63c4c5508c4b06520c5c6248df718892a9652b8d2714ae038461585a918d52a8604e876b0afe00ac6204a9d89c211c41c14a57813a06cc52b459782c6165c0d98c2b14e31dac2c98a0b9cf606322cbc09d02c6295c0d085971855077e0ef809714e22f5c5058b5695130a6c17b4a0b812e03945fd474b810a1d2c0ad43818702021a0efc9db02c629c45058bd716de06d40d08f070b4e2a745eb867503be309a505c16314162d5c0da81a10bf63a1c5078b649417037c0728bfb036a058c0d085fb1d0e282a0efc02d00e5076e0ef856303b529c65388a8916de2a760718d009513037c0708b8894e3023c5388a88953704bc2b1816b8c86060c0c2816b05a611d47448382951307e468a4a8589aa19fa538c9db14e229da540c2a306620baa53ec04303ae04ac0414a778d9e2d92538ca7714e129ee703846494ef06c4742815314eb07fc3f74a7193b6058c0d085fb1d0e03945054a6f989a13bc2408c49066e3112505cc39190e02ac5054a6d815a3a1c35944159c4a10541fe4a6580d608044ec860d000a3ad42bf4a639d061aca52fc3291a81297615182ea94af05840148a5583422ccc2bf49db93b6023a529c02f02c229460398edf0341293e2d781a09497) (ReplayFast.packedGroup 6 0x1be235dc15705211ace12e82488cf7176c36346758cee1932215c6790855189615a83d88bff041420645f988a200822f9c417080117be33485e98cb20f522f0c5330a81177e169838a8b9f19e433d86570d620f5428085408b9b0e8c2e5c4d706e5172606883dc8b87114422780208b8304142dcc3c3081916de036806b098f133426345b384a615922d7c0cd07b506fe0ff81be8b5302f408f459f8d221b122bfc6bf04123aac120457d84120902213c06d00ce109a2bbc06d00d60e7221fc6b10d2910de7698540884f0e8c1b9442580d2019c20ac14b0239102e33486b10a810e7622384c887030edc201433f8c9e176219ec01503050bce2b18382855b0114042429986ba0d84152838a852b011c0c3428b852a04f41454295852a316c0a28cda852b050c09f814718c10a2e0a0813f19290a0e150831903a908e6297818683bf00ac04e832500b5075617b81a580c2016a0d1c039010906862728388829b01cc0ef814e825700fc19f412382863aca079c3c3083a102a06fc0b10246041a04cc09900620db403b40af8052016a046c4570a41017615782ad0a41016602c80f3015e01740468b7b0136027c0498cf71ab22fc46618ac9158e037c6908edd0086068c09540df83d6057c6a98c750b9239840c6408d80ba02bc04680df19ee02540518bf11ab205340718d50829b33dc6618c310156044c01c806518ea0cf46ad40df8bde0176057808d01e6058c06f809b012601746588bcf029a0684610414d98ba02a450f8a1280bb02bc06f8093013603cc02c805d17ae29540a681eb180105360b18237034a17ec74385c90299017602c81eb00ba02bc06f809b01e6058c2e1816303432d3c0d88a1c80bb01640f5805c81170aa4173405d815e037c04d80f302c6022c029805d1a0a309c11b80ab004e06942fd8eb51d7615f414c805f1d360c14179847f0606343202ec0af01be022c079805900ba30e405580270342360a095c12b05160a0c2b241a182c6014c11b81a50bf63ad475d857d00be3a6c14c830505e611fc1818d8a80bb027c0d0808b03aa02ac013823916060a1402e8295073a01ec10242959606068c1ce812b825637e41028081076108e60b18053046e06942fd8eb51d0e3aec2be805f0b923a6c14c830505e611fc1818ca083ab1b3c60d41a182c6369411b81a50bf63a1c21b40df81e6037c02c81eb034106e61dd83d8834707541c041a1834206e4079829501c6360c2dc8c86834303cc0dc82390172068c2e78111034108e607182948347068c20a8b88837303cc0b180af037208e4212843f0aee02ac2138c01012a34122bbcc27012a2eda21fc1630116014c01c8065087e30f46828da70156028c6d286cd066e367c5328da2887f058c2dc843f084d109607981b90b6e03cc0b181b901ca08e65c8887f16bd06e60b18425037208dc0d285fb1d0e172411c44258222167c20a81a182c6068414a441581ca0a560b185ae83432fec74281b1034217ec6c18425190d08e66328113183506e661e81131a0902be02c81eb015e03cc11c81b8850310841d94239942a330a0dcc05903d602bc6a98b7b01e6354466180e3186206e45f8811701c6039409687468373038c61880ab027e00e4072806518ea33dc2e48d5b02263a0c19e85df0b423562057c05903d602ba094c331060502be0948cd5015e050c62e40af815e04a40dc80f283a30a042b241b99cbe31720a6cbc30b82306a094c0af01e601640b1814d192208dc0e881a5022217ec75a8f110afe31ac0128128829b16cc72f41299dba2f0a057c05903d602ba07ece831cd902be07980af01bf2da462e85cd1962037c02986bb0b8a067450940df9842038c66840af81e6058c035805300b204a406f85770b9e05344fe8b9116de08dc21385ff0b96069405781b9029e17f474e8e791dfa1afc20a80fc829b07f42f085a90aee058c64880ad052a08e42fc8c91015a34142bb8c3d005a05322f0c1630b8216e42f045cf82c604542e1cd05046e06942fd8e870b92319206fc59f0b9e17cc0b185c10b72037a2cfc163022e16bc0d1c5f302c608dc0d285fb1d0e172406fc0df183504a6079859f0252173c07981a301e601642f485f90bd232440b18d830aee170c0d081b11d0a04bc14082048bd3058c21385b90156178660d80e3190d04a62cf80f30252173e5c885b916c904a62cf80f30252068e60085b9178504a62cf80f301ca068c09485b79b06058c21380ab1871068e07981630346058c74281b1034217ec74380e51b06172464345b3827e04f4648459f81e6058c02c859f0b5f2e4411b81a50bf63a1c2e48b648b3f058c2cf81a3834630022cfc1ed02223a140e9824b0fba08dc6d44577827e04dc68244378b92328a0d1c237034a16f45e140f380b207ac0d18b791a6a34ec21b8be9012616bc0128cbb01e6164c02d859f00ea297c69f83050aed16be65d843717d2045408b8cf30d9630ba2c3c43302b510de02c81eb0b0d0e760ad8205086e074c0ea856483a303cc2c9857f0006001421340f3846e03cc76081d1001a06920e8c237027e03e20d1ccbb00b2074469c8be91a6a0e740d180e3185d068e08b80ab046e04fc2e080f902ba05842e88d1b1e0e00f448681a283a3016465d8d350bd233cc69c81d1073b07ac69d426182c20684130817c85a30eec16841d1846e)))) (q (q (ReplayFast.packedGroup 6 0x34162678d049a1b0f54684c50904353416223887e94a314a405e8a509a0314cc21b4cfb89aa274267bc3eb07da22ba676c4d5099a2362565c14b1595053604a814c81fb026c07e466589421992241c537090503de04f80f699b70f0c1f241a5813e0692648c4cf19b502ae0558c9080ef00bc03b40ff828203fa5fbc4cf17ed2fee2988bfa94eb14946ea4465899e1192534c4cd1785298624f8a748d4f024c3534a2780d201ac53081f314d1276e2b785488e0700e40324701810e00641ad46f58a0a100a377c105081a109e28f8e0c86e701a4035857c83831bbc29584cb144e132c2ad86ef03821bd4380806700da33b4213873106e60e6476c470199da104c0e0852b099601a403680670e0233dc36286bf0c9e38941ba8401056a0afc3968a570e4d1c066808ced0826070429584cb00d201b40338d0513b633ec36286bf0c9e38941ba8401056a0afc3818a570e01341629584cb1bb53406676871e8deb1bbc0e0852b099601b40338d010d8a1bd467687310ab60e6421c4d018382132c213864f149d33ee3838cf789c61cca679c06900da0ed41de84030e5133b6036806b098e132c295859e8deb193c1b941c18a56132c036806b03821384392859f098d07060e0852b09961ccc2cf85b68383070437684e50de90706265806b00ce05e40e086090a561542672c20f044d338600d8015030d001604e80048c8f147c11542f985360be20dac1b30c8d001600281b499bf011c0694cdb857e119266ac4cd09ae13544c84ca389b2219a4bbc97709be218257ecca315fa32ca3f9c4ab0fe5334625187fa999b1fe43f9c4ad105d1a8e15f82bd0fe5119e26a84670d4613ca661c521055232ee22a80208b2314cc2c88566996f122418140fd827a03f45074cb189b61182332c535088a199429f4cad876e0f4a654c5671ba215020c4c15f0311329e05c874a95972b2c2184ca38232044c5e84ca1827202a475941238152048a64dc1ff04e9325626a8550992300b408b80c0990f146c1ee4ad795ae13c203bc1bb00ed31fe2268474850f106c31385c683a30a1c0e8418d82be063263ac619043d163e2c783d298e314fc719821a98d7351c3558cac98cb14cc7178a790d59318671b8e2e98bb28044f94c5b841e0922626c3050979312621980e68c8b19147488e0b1d2a00247594c45889a11da620c51b07cd30f625e84bb089a11ea61cc407083d30d6309821e80eb046403a4c318a66159a617c4e501020e2a0eac25f1c69023e309821880eb01d404780c0800b004400281d498570eec1f34c2784de2b4e31986d69537096c54d465f8c26086a2e8c65f0df11696271847c8af3113424b40f78b32191418980f6846f01746f741b58af2063a07cc51b0a3e05d2039c253049100361528358800708dc0da807301f2000c0068ad280e7174473c8f070b4a1b040028072984309542b240ff87f603fa60dc3c505661482607c6c50d22130a606c6910cd52a761288a9c8ccb1abc3418460823b0ffc332811c980f14d429e4c0189be0dc25fdc3bb0a412fde15e8be9888e1182593c5010a062c9a5eec5030a7d2aa6266841715521414280869309852aa620b84cd15522f3a4fec4d507d612ac15e89fc96f311345bc4a2f88ee11d40258a2e97af137c03886c50c9e0dda5e7c41707f92f0e22584c2976f096c272808103c12e4616482db00412d0e2958b428d471a143514b898ae2151a5c0c2ff092d2dee2c2868b04312de6258847496df06ec5f74b69959610b25b2c159052d2d7e1d4844096af19741e94b4f8cfe1abc2a14b4b8436186435c8540969314bc271856494a329442a84b438d52281259ec6af0c26281259dc44708c52cd624e847696670d3c2614b2f869e0ff2594c3b707a92c9e1ea821b0cbf186432f4b2588260ffa590c6c50b1a13c258dc6910c412c66362868708c12c5634884c485070e4c1414b11889a1482586c59f09892c2e362858d09e92c261048e04960f105c1ff4b0587861042581c02500b63be43534b018b1a1b122f4c5e90b092bfe50f83d295fb045c5ec4a23864a11743fc480194463a2a15dc81110020aec3fa4af789a6392a11dc4d303361afc755823a95e305c40b9852082530a8c0944ae98b720d82572c5370ad129d626a8a7495c30edc1ff4465888e119256fc1ff1bd12b6e2798ad78b1a1ad20d2c38f0626069417d4ad3836a01cc76f8eee95a339e42d28074959b0edc6f24acb8cfa1b1a564c38d1d5d2b1e05a810e95870a742bd8594958318ac1384abf8096008255dc161036e3bba55ac4530a41022623d84e109c60222558c4c5155b09740cc8246955319b436a866b0d22130c552c4ff0acd2a86345862c953b098c10782469537020409a47c58f9612a43e24a7d83d60a5a53ccdcf0acd29de1d28e2094eb11142314a718ae21592537c0b1020d29b62b7854694cb135435f4a6387b2146c23a4a5f8d22131a52bc3bd07b1295629486c494a70aac1814a518bba047a527c52b0d890bbe33a837485cb0b9400c82ee89ef1b142c684f6946b01141be8a2f854a0b9a50fc65d0d8d287620b842c942b0ef41ed4577899e15da4fec6570d06118428283d2847f097c11f49db80ce01ac0df49d989ae1612486c4d7084d21fe36286910991211628d847708ea012c15382e68e970eec1ed46cb85ba11ea30fc61f0d16) (q (ReplayFast.packedGroup 6 0x28d651a84d109a6216251ac98d09be21d2253c52b0c2a21742a8867f0c321abc2c7844d1a4e129c409493992f213444d344a7894e1fd22c7c47b08ea05dc24e8bdd043109fe12a8e6309c211d423b82cd1c2e3cb20b9c25502e6398c270827f05a611ec2c4807d008e04ca13fc93902e6095473184e11dbe18542c783c308220ecc1ab8a1f0b123d0c23d827f146a04c250fc4e100fa34d22c7c4e1127205cc12a8e631dbe18542c8858908f611dc15a82cd09763d0c13f812f0172163c1da8ee31d82205c2948a1e9dc7138412a81731cc616442c4847b059a11dc7a1825d093a29d22c7c52f0a9e3b8c79d41739272138408285910b1e3d2423a82cd02e62a722c8c4e1003201f41708e588b1f3d1c7a48eff059a0b4c15a849d0202041430a84bb1e760ed42c78cf70b220f4c32e86b70a861f2a2c8c8bf118e230420b85908b1f0b340808f3b076a0b4c15a86150b1e3b0440b8aff10520fac3ff458f859a040479d82d30c2a163c7a783ed07de1fda2c7c3b5056a163c2958d01194713346514f4f901e0fc43fa4eff89c2095423d8eff030608541234f4d8a56270c4388af71381163e2c785429e971c0c0774f4988a2113c7964f4784c624e62ba8ede923b247449c4f458a9e3c9c2904f4384aa092410a8f2c9e8326e41db89a899ef33dc45788d707d6231a67bcf4119ee0fc44534f4191560fbc460491d87e224720b9c1731e593cfe79382469e7b06b40ba4f3b8a5e3b2279cc417119d3cde22584c49e6b0e8c2784f33895a1ef25a7c525169d3cc626f88ba9e5f3c9c1244c018ca23002796c2551e4e3cae0108f2982021af2782cf0513713c9e10a821700413c9622881749c0b14ac7024f23874a372a790c1ff1101383e2818e0e9cb30d841c440c1818239640a74f1f8d7e38946eb4f1d854a0d6a78dc34f179d3c16295898f10ee3c144b94f19869e2aa2684cd0907fd2b5e56b85429e2f112c5588ae49e2b133426c886e9d8313347604f0f9e1e1344269885e9e1f220426f89989e1b140412e84c507fe39ae0cc8e6a9e1712bc2a5485d899a2172784ce4718613a160668e849df73bec1ff4f058d8a0d3c32783a118013bf610382189df703c41244ef789d23662613cc270ad13bd61a78ddf1dba130c0cc825d0a0a092c0788dd69de7398c23a4eef869e167c36286bf03321a446e7824704ba3b7256dcadb1c5d3b8e10b85209dc3128c2784db589c236d276fc52f09c230825e7c6bf1c4a1b1434884170be62f3c07885050a0213247518ea783323a9a76ec4c309fe15a2139c25d029209ca68ac0bd1a293b4e05e8c749da308cc2a54ecf8cfe18ac13a4c5b84ba316a766c1ff09e93b2e24e84789d83136444049af93423b044d74ec98a9e008410a8cc2811f14cc0474ec385ba0f6242ec4d709b22172760c4171b153afe26c84d510f1377616e81b8811f38bc6ee86af0a0e023a75ec14b08593a862a78ea09d7305e43d74eb788aa1482758c1790f6d3ab60f782469a73149469c4ea98a4a10da753c25d04953a861078bfa9a73383c2c285031a713a7e1078bc384d2091a4e5cbc313953a6605081888d6738d407886b29d2f2f0c72a8ae49d2714b42a7820f0a413a3e295867e97d305e44084b57978639546c5468997d22d5c3444e8d85620f8a745ce0717d13a160a981349d0313746d44e6d8c3239b2610c54f1841234e712867711a539f626986c69ce30edc57f4e6f87da3992736c503043139ae078824a9ccf05e46fc48d3978623346b788d2873b06641ce45f988fa11dc17085f89ccb14cc7074e638a3a1af257fc52915fd388655685689a0b14d471041b7857e134429486c70b0a3414328868506ea06dc64846ef84aa1bba63acc750aa1216e267885a9073134c26888389cc3094410782630491397672e84dd09b6217272ec87909be264272bc1791921216e26984d110b5394e03886c70ca20dd2728c3ed1c9b02f46d24e4b8296291271fc3ed1b4b2c9c6d246a98d8e1aa410d865d1c6714241eb4e2789a2133c4c94df3817a2c9c6f94da98a6636a2710c4a10a7d199626d86649c2b34241eb4e0f8a5610da700c54f041e2ad26fec2ab06b5290652086d69bf3111c2678e0708c5303e22384cf181d16ce2a785b29be730d42a045c985be1722538c25714e137c6292852711b5037e06f843c9bdb30f423e4dd981e215f26a3c4d51a8d37561698c2e9ba314b42b785649b933bec2a0439d899e0e72584c52b161121fe37c8e331c5d1bd637a84fb09fa132460684028deb1afc43f8e250de936ee6f0838082e705cc0b384769aeb22fc6ba88c49b6f0f1c010497187da0fbc4b84c078946301a6dac2d316f136a61f684369b4b1504686c6af0c26195c6864da398360d8263fc4af18fd287e50f83d680e703c412e850b040e01ca6cfc4cd10fd365635084f09b230e942784d8b8a6e159a6bacaa9118130d661a86ae9adf0edc5e74d6b878e14826b1c3b70702389c1e94d5d8a3602da205c5330815356600c818694e314b45384d579c6e15026a9c3a90871352e169847a9a8f12a45a74d4380960e2a69fc2e11a77060423d4d398d16086a69bc5250a52231a69ac2e1071534be2548d278cfe1abc7174d2184be05ba3c4c3eb07da1e222cfc4c7099a167a21fc43f098d346e2938d0497ef12ac5fb4d158296046a688c6f91095) (ReplayFast.packedGroup 6 0xe7c42282b502e614a41da883d1152226c78a83a515ed0ed61db83b507d60f4c32a8e25160e03c413f43b58a5205cc41b88ad04fe134c20b80f10b1d0e7e1cf8173076a22d2213ce2507fd0ed630a839f02e622c41cf8173116614a40b98b110d7e389410788cc873f08d40b9861504aa0d8c588839f11aa23044648529084d0e7e1b18b11076a20f445f88a9113614a41cf8af78cfe1a8476643b5876a0d8c588837115ee22b21b8c3eb06e12bde1a78529179d151615c839f07d638b4656417382e608d42a2493d808a04ca43ecb9108e921162c884e10b1115162a28ed117b916267a484748a8b2f742a284b5093a2114295885d0cfe1a8427883a3074a246c4d7884c8a8b2f7425a82550a5e13842a281050b82398c43e858908f60b341e18f4490fb01f450f8dff026115165ee8edf0a8a21f4257849d108a185412a820f1c1e1334295893d0d8e19b457b8b070f592bde29586bf0cee1b1c3368af7160e207249ec52b0f561afc33b867f0d422bdc49e89af83fe13ca43ecb0b17ba21f442e84af108a14ac30a867f0da226bc6b780f10466378243ecbdd04aa21f4082894290fb211430a8bdd095e3b7c2a28d6910fa383e0788de184aa083c6d4ce0d03de08aa43ec52b1ade3c5458384170cda1b5426c8d8b10f935be363866d160e207a6b4c4e9040a24fc43381ff1ad126d616d84789337216477a886a908b095442289ca84ff138412a8ef305c209fa4c5c7af03fe1fa24a1ce6307863a4a422cbdd046a041408080f10a562f7430a82550a9e250c51a867f0d8e1afc368866d0cee35bc4bc820f131621ac57b88451369262e107852b0a9e0edc6eb885915ee262c422c4af12b221142ad8546908b12bc2268c7f08ee21145c882ff02ca125a4bcc99b1dea25e26b7c94b10ea14ac51a81ff1a6b19fc35084f319531274768494397ba3004654852b099a1b1c336867f0d423b7c078894307020d3469a8ed098b707fc7a48c5a9a6b138424e84b50a8a13c41cc8387024e04947a54ca9820a1644078852b136e21d44a583b71e9207fc26c867f0aa21b1c35086090cda100c1a68c5b89b2138427a84f3073212741c3847700de05dc0e14943820a3b7c768886b128607fc2578545040a13a46b44c018c2a203a558c6a10d3e16c46e785670ada13fc55842978ab60a5a5eec3211617095408289cb841e1af24cbc67f0da215b24bbc3c30a4125ce0ff83a3161525be35084f482e725bc0b98f0f0a5619fc3688321020a09542e0841318b615b24b7c3210b82104c12a81051cc605cc4bb897310ba0fb42958e0f1b4a154405c861912de04cc09780450292387460049738a5628d44b949778a56185442a89738d7e373c69a85c0927307fc56d468f83321312190c32112721f02242c6b50d1e121249cc321127223740b988bd069e235c30a8b111a6e32a249cc1730642185469b8939162225da4aecda9118924e612a842b91aa22d458884278d8e1afc3368dcf0cee3bd2190c173064210ac78784270a56095435f867710e2270c1078af713820bfc20f83e8884f24e441a83b70a5609544ae8f0f0d8e19b458380f117ba217c1078f0f0d7e19dc57b8997083e109a4aec6151e1e1afc33b86c70cda09544c7895d069e379407889cb0826109a49cc615127110ae0b9842b103225cc30a880c885705cc190842b12e635ba600c543180208626bac44d08f1109e73184b105fe125c1f181ef084d35be107852b146a1afc33b8dcf0d8e19b441383b704aa35bc6eb80f104aa1af26b7c20f0a56216457b898b05fe0fa469ac41318612bde57b844b156132a612a8bce885710ac30a852b10aa25de35f8dcf0a6625da215c61510aa14ac4bc86c70d7e19b46e786770c2a269c12a8ef486e30edc15c839f06e232b41a786571e7210aa1b8c2b9073e0f4c1b8864f0cb530060bb8eca92ef105c2b3497390ba39ba42ac85509be1344433485592f6134c42a458f9bc22b82190c615064233dc0b9897312ee34dc2c74bdd869e35ba2c7cb11041e153c363867f0cda1abc466858f11a1233612a8b0701e21af22c7c8b311520ae471d8aff0b1e2332588c8391e6221024bbc8b51156232451a82b91ce125ce30a8969916222fc1dac8c5069e35d2190c17306420ed24aec98f1e8226e46eb89cc894f08c425343b58c2a24e4107825512ba0ed40f789690d7925be043813292d3083c121822e876b3c3c29586c70cda083c2a78e0d048e03c412e8b07130e25ac7a682b907d625641da8afe92bb3c3c4c78973139a0ae478249399e1e14ac12a89a3135226c478d897c894f2a740f7826319c90c9e00b801f05cd0c8610781730c2a095425384cb064e0c822c7c3b512b10c9e2958d0107da0fbc4b8895d1dde25a2190c52b0b1e14ac19389391cca0c844b144a782e6129c295820f0c2a153c5ee849d108a25bc4acc52f1621129e30a84a7056a14ac0b982550b1e0c9e2958327127225dc60083f112b213444b24c01882e25862998ca8927334041f8895912c23c6c4b243278a5625e443189631336269c49c8e65069e1b1c1938c008b1f14cc6938e2f12ee24e4356841714f1129e0b984a70a56185442e85510cfe2f7430c86af093a163c422844d12dd10de2a886190432140c21b496f90ba14ac68086bf07da0fbc6e783e512de104c6c54bdd90ba349a583c3b7160d))) (q (q (ReplayFast.packedGroup 6 0x1504359c6af0d5a199c6e786b307fd20ee223852710de0fb441d84dd117218544ae483b8c2a20ea45cc4cf0d1e095445c48a5912e0b4444a486f888e21862938d46907b14cc6ab468f8c2a111c4a7883d0d1e21841f6880c90c313742938d00907b149c41e8e81117d216655a8eb71e591a3e4378861099e39ba223c615036f083c0db84f702e627244d689d110f6134c12a894f118a26f20dbc20f036e13dc2238979139906de27b844710ee235c0bc89cd11aa21642938255129a253c4dc81b70aa21afc3048e250d1e06644528e0c8f4f095413182311285111e223885909ee235429387a712fe270c35f8e25160e03c4730497f89ee25e646a8a9d0332210629388408f4f0414730444790b213dc46a82550f4e111c44088c510e1111e10784f7106a095427b885911aa1e9c29386bf1c4a1544304844701e22c1c46889490d1e25ce0cc8bc292d30bfc1a1468f82f2371a223c4f711aa111a2c4c58902f22342223c4470a4e1afc33b82550d1e3832452c0f1114a0e023d3c20f09ee20d408282551c1a0664124825d09ee23542e084130f4d253e12a81050d79252e1e28ab491ab1374267888090b313dc4d888591352095446a88b91345235627b8255020a26c442c85270d7e19dc1078e0d033222aa466c4dd0a4e19fc35f8df90d4219dc27981b311551286250882490eb1194433c3d1043d216626e84cf10cd06de4e689b910ee06dc4c744f789ee05cc411823509ee21644a5887511aa09540bc84dd0a4e1b1430288cc90b3253c585852709ee09544b4897310d621641a78c0e92e706e415a84cf0a4e095435f86c51b9e389433b868708ca05e44648ef5116925a626785270d7e373c71286771336149c26786c50d0e1afc33b8e251b9e083c4b989691192395c4bf4973899e25e24b4c4cf0a4e3bbc402494f846a13dc3d784f70fd224940bc87c29287083c7568ce4924b133c29388a5181d236612a8f2891a7199c1ff487980fa04d227bc23509ed1fbe25985468f4f22ac72a856c89ef05cc12a8b0b0f4e195427b87ef10f2234c78c882c91a7105c4c888b70a5619fc35f86d11c4a19dc10788cf03322a9426248798caa21b44c088cb0a5625ca3f7c25512a224c44a28f1b0a56227a0dbc34f036d13de29381730f4e195458582550fde21e445c88d30a4e154435f86090c32389427b81791b8e066477e88cf882e091c706825d01e23a8c45dc50107fd13de0ff88bb074632a427b487982e62c2c3d387ef0caa1eb42938af70746200a3f7c65510f2095445c87ee90f3149c32a892d128e226c42481790d8a1a1c2328c91056a06e449b47a78f4e05cc12a88ad16161854492894f119e21e44628864919f250c46c89ab0a561afc71288ce928707fc46289431185253e43688cb03fe250e2958d34924b14b412a8951128a227c20b852b0cfe2314368893b1b160eec0dc874b019203444a78e011d91231620b85290cfe23143688aa491a71afc7128615119e219a45cc5270cfe1afc3688e250cee22e23d3c7a70a4e05cc12a88ad0cfe1afc3688e250cee22e430a8815119f2c1c078820f046636a245cc417088e15b478685668f4f2c2c3d687a70a4e05cc12a88ad1616154445c8609119e05e4466cdc70332083c123825d15bd22e62938c0f114a05e43e047a782e62c2c3f387a7082e095445688b90fde149c22388c5882e19fc35f86d11c4a19dc2b68b07098a097473548b9915a22e4450893f02f20b440dc8927056a12ac70448b98a4e14b412a87e505a20eec0dc874b019203441658f271d922ac445c8895124a127c73348b989563642452c34d03fe149c2a88609038601bc362868708ca0ad44528af6916319fc3158c9a915b133475f44678956119a455c447098922a66fe83e6914f08cc2a443b5876a09ba452c3990709216e4fe8d94908b0af425583b70d1121063628447162920fe550821a90730e0441bcc0d09851a7e30a88668cb70af4738439d869e0afc6568d630cb603c4348839d1c19195642d8e5c8b1314a47038c908ae3107c1f2454588ea012c0c1417382e6041412a894317b90f4e6e98540876b1634317432181e22c9213fc5251a0105ce0b983b511aa09fc1e983b5064209fc25a817310ba22ec1d18b8902e61854462852910822bdc45043b582e60ed4464827f07a60ed4190885d0c2a09fc0b984b5117e22cc29483a3171220f457b889a885707fc3f343b584fe0f4c1da861502e60954460852908550ed613f83b507a70b4c2c884e1064212d42c443b582e618544b482550a5220e435f8e25160e03c44e5427f84fe0c821b8c3c50a4109fe0b9861504fe127425783b50ae23b7c42e896906e222d446a88c911560d3c1d088d30d3e13c21b8c3711e7222ec4568545119d0dc642e87c1082e0f4c1b888b90a6e29da1e9cf1911490ed613f84af093a05cc30a83b511aa2274460883f099a14a41cf43b5840a13a41da8899194620ec45383a503fe2bb427b43b5840a13a41da8841115a22841f581ff1afd0ed627483b507d60ecc1d28dbe876b14a441b889509a60e7e58089ae84ff05cc30a8235073e16441da88d5113a230441f88c9099a14a413f86bf0cfe15440788e250d4218241c0834d18b50ed611a839f0b22095442282cd02e618541da883b118a229c45f889919460e940ff84171e4e2ac427a43b5846a) (ReplayFast.packedGroup 6 0x8c40a9828c964b149469342cb85960a4c0fe8ada962b012c46643b186f60ec2588c4cd09ae20224ccce2713a2136c4cc4581853a00dc2c04b0187c22bc2576c04f1c792b4e1c982a105e90d661bd808500320d62556caad0c55216e1d284d510b52ad604e805a956338a437c4aad8c3a28da552ce0719612a862718c8708f503de1c780f694ef02040d048ab899e22aa530c4e51a7d1b2e27086ca80ef025c03b496b89c625aa4fec52b1be1273e70880908c8b01443224075805a01d24e6c3d10589272e18f802b00b5067e034819e938b00f471849c1817a1be24d3c04905cd234e07a88d292e3388c37c483f907e21ba4b2c97112ca0fc44d349b3899a135c4cc49b19c6e150a4d2c20303c9266e5b58cbd1cbe317a4c8c25f184d260618183e692ff1a146b549798a3e08a24bac44f059e11d2001c097000525ce23e8477089e0b9a4b6c51d04510f061de83c1021d25ae228817f08ed25a608180c50265259e433802092b700840808f2e9287083c115492583060594115492190de21122dcc41d0b7124761dd8cc2922f08244774905833216aa478cd4916de347a46cc54d11b123be12f823c91bb3b1404848d98d0a25da1c2c10307091516467856482d314740b48544867b006c19e48cf9dd604c2466c2a50041211642288f107de2412422c3ed10890d7e1af844f054a11ea45cc5eb0121228615883588b17162c10c48818a5634da43bc22b03ea08a243acccf04da32ca439cd1718d62e7a437c25f04e1219e1e5810306b61042430c02903492166342852090a7009c02d484587e223ba3d3c94104be242a130c02904c11a1610886848d13214c43b83eb10d11a16109802087a714cc1e946838ace15b429b891704be255232dcb910cab0f1c10985208c07373401080c907b5170608781328b130f941f483c5060515fe04083868a8314ac2bf446788ce24a44a083eb1299119e48e83ef07da2482232c949082e2532223cb3d1c5d0f5612f8ae4870b0f2c2064343874a0e8c4ad432188263192165c25d14e909ce3d383210a620954107854f0e960eec5fd80d107b209cc1658384864322b42938321068634bc0b9886511010d0e45683d502e606dc45683210686111c12a820f0a4e119446e81790d8a18144b98dc688cb22b429381730ade151c24e8464888f149c450895702f215bc2a3849d0b0a38243458866868705cc43289b0864322b41ea8173064221943db4321888e22b4585820f02e6119c1a187f10a4e154431986c70cda0edc107817304aa07fc190839915ed0d0e1a1894888cf149c2b78547093a399c3dd84658d8a15442c6863303fe372c13a839902921102223c689102d0c86137827504ba0524124832108750a6614c838687ab149c697439d857a3a2a1c2c45715e22f0a0dbc615036d09ce2a78858836f2184107852702e606dc139838507aa0e744cc89c3057e32b432c86550b090e760db827307aa05cc1c2865504aa111c1ce880a888f21c42c4898687ab06dc13981730caa26c44be83851346149c12a8eee870b10742e0427382e609542a784e71ba106de0b9886f11aa06dc4a783851362270c13983a90cb625d21c2c1b7129e23540b983d504e60ea41c283b7088e1ffa1eac52702e621a446382730752259c2558e6684e709cc0b9438584e60e641d4896b17ee12ac3418d9484e715cc0ab8440836f23542938173129e205c0db895713860edc2c2867f0d7e39c432c862b1c4a0ad415e83d512ea02e41d483851e4209ca1c2c3b701e20ffc1c08413069a10ec0928384836f1edc4a7881711aa05cc0db8343076e15021a1c817129e05cc468817903fe11944b583a90685119615e8466868707fc468817911aa0d0c03781c30c061a1459d8a6108ca12744e082b512d10d0e0b9854f02aa11042ad85591b460e1a0dbc5271292228c42283b7036e0ea47338aff05fe127415a8342908b2524422892890df05cc432c23313b51a3e0aa84408d1305cc2b78547093a1eac2938e670f7d17be1db85ef07fd109e21386be8a83249457f845d119913de5698568888f0af4255868884e709541248273025d06de4ab8955093e23320b9c20f088e05cc0db89c710e6134c27b89c90a4a09542a788d90a8214c433f86c50da21a4478b89c507761d2c1ec80d1198515062a0844702e606dc4e3887309a613dc4e4852504aa26941f7853312da19fc36286bf0da21a447128f17138a0bfc4a789b307d20edc209868f1d4517266068dd68a83111c0b981b7138e21cc26984f704fe27220dbc44709ee05cc0db89d10a820fb430a89aa8a8305cc22381b709ee274429288ad1a0106de1078615036e111c0b98255129e1724269886510da0fb41db8533082e15022e4c52504fe0fb4432899d1cfa14cc20b866d1d46233c12e8ac4836f083c22384f702e621ec46d852b09a606dc29882550a9e23644a789bd1e3619fc36289930da21a4478b83bb0b92273a41dcaad04dd111e10784468f5f0b4442b44478c2a111a34fc52108a7114c65d468f84ba3bea223c447104e1a7c3478447101e1ebc267852702f21614345868510e91a7e34781b7099e39922e4c5c91c023adc010468f8f86111e12a84470d1e20ec43783ed1172105c34f85330a4e13744a1495d895231924a1c1791d461614363825d0d1619b4124821901e2231628483fe8a83)) (q (ReplayFast.packedGroup 6 0x19145de831509322eb40508bbf03f207dc0f98bb117522eac09d826d09023a6c2f885e50502054224ccbb503d207b45d48c5909321fea322c6451c472eb470ec1ed177d19163668e8919222ed45d9830903fa2e9c5df81f31c462eaa17ac64505e90e9e00c83a6992332441818e371c3a2ea271bcbaf174a2e8c09c830308fe2efc06d81f30b8a2eac0ce8e9a813f027c0518e369c77028404e8e37974a2ebc5a84e33813a3c42576c09f15d937be19b8c911bdd38b62fa864905f138a619b8bb89c4f13bc5dc4e2383b606cc3d44e1d89222efa2c1c58300b5123e24785209c2f01ac74a41918b06064255fc2a9157d37e66fc8bb09c1f00a404f805a975f03945d74e0986f23c72703c4071c21380672f8ba29bf307e45df4df1866232da2d7c3db0b5e29ba6f3c25f0fa537864a08785017a228a6e9c6850451372e70585809b5327e46b489fe8c3714bc30d4da380320c0a6cac5bf1d3a1b026c8c04b05d92c0e0498b029aef01040694d69808a14bc2988d689adf01240694d69854a35a269dc027168933b602287f6801f3abc322800f05e902d605a8106994304540a64c87817a38cc7024c6b89a23c7a626c14b1c7130d61978474981f02f47024afd95fa31aa5f4c1ff0a4a3b3a41bc2d703710ff61a784d1106e0ff256fc527181d2b4e26c8ade907f082441f4ac582963b3a556c115029d17e627085f894e730d47174a6b89c211d2526c0c701d5292e16e8c870d95286e268867e935b00741e481070821241e2a7854d1221234e27182e31a75208e04281e28f2b11440bf86ca8d67133475444f784be13dc4374661841a02ec10d45a184be2ab4437408f941a023c59f44a19df21a9a088c313063e35bc595408f86262caa013c4a101721444047802701d6396c57d40278a46009c047852f0a5a144456983e68067027c04e8ae2804f00cc07281110942283452d8aeb004e02a404e85a0811f00cc25083cf01ca030450680270942023c0888a5b01520ecc59f809f0b43016c2c98e8301b1148e2898ef08223023c01984a1060a0f3c0728111141a0ca41d98b3e879f14bc29684bd15f50446297852d1899023e28883e508260f3c0198159094214bc28985610a5a14c42918111011e26b42238c61120e09741facac5048d023e250803302b20f3c28883e50826148c088808f094200cc0aa83cf0a220f9c291852d0a62108429783f50f2a198405d8e8301b2296c56984bc822314b429888170222144c2b085310fca318412e825f0fa606a412345238a220f941e7803302aa128419085a0879f00cc0aa81590292128428883e5083a14441f284130a26158429685310a462264451875111360f3c71786b30d5e234c44145238a5a14bc291882311b6292c28985610a5a097412f822f1d5a224a411ce2f0d5e14bc2918ced0cfd00ce05c803301cd0bee03082fa8f133ae441145a1817a14b43a443f38a0e0862088c1110a621eaa1d6c52f0a5a12da088c52f0a622fa203ac335097900ce25085590a2200cc1e8807507e62c743668a5b08822cfc65081391d0e178c2d08111075a1e1e19983e687e7144472d80c0875b14b42988cf7017a1e243ce83ef0f0d01d629785310a222a0c539803f15020f9a019c4a10a5e14b4288803315060f9c19c84bc806700cc6bb8429094214441f383f30e0603045188b3f14b602541d680a906c601d21f9c339066e2cfa060c52f0a5a12f2019c4a10ab21084220803301822a0c7448a6a81830fcc321870300ca286c01180950232030452640338ab2110421084a10a5e14b40198d9107e61c0c25e8a31012a04640608a5a87e71284182834107e619847418ca114b53646297852d15060d0425e4d778a62203a569c2ff096d023e26a808e8c6f0184569448382ae10f21f1c63705890bc624182f107c535be58e804b0fed258e0af818e8f0f258c05e87869ad30df41764d6386fe0ab26abc4d51633111458c49cb813e272a6a4c4cf1d15204601f8a5c8fef14bc2988a5c894320446a483ef07da1284408852f0a5a1fdc05e87c48fef14bc2548744894315646ab868f0a5e1fdc4118d370941355e05c851107ce14bc2b08d5702aa04d407383370e05355e3fb882305fe12826a4c52f0a5a316c296852f1a6e34fe3f987fe9a6f14443294d358a5e14b462d48118a5e14b429888110952205a697c20903360902693c5311bcd347e158840506c1345e5378410849b06ac12645a7802e169a680c4e308ed25fe4bf80208417082c10d4b63827a04dc5b14ce5871e35da2fbc04f013a17da661c01f002e095479f429582ca0a525fbcbf71e2103060548139018132ee01c80868893010c04342b791720a94048417d87760f92008c74b00920f62003c1bb0022001c2f68ea50bce01dc0be84d508920adc58c4cb189c211f245dc09300b51b4e26686d30d22130c76e84fb1c8d1b4e36986c509f215a22b3c4171b9e389445d8566994714a433f4c5989023162648c01900c931ae5dd8c23022a30a262dcc0d105e127c4194c27905e3ac43e54c0d8952128c415460f8bca183a5fbce7f04010bde2928f0885430a841c982f697bb01ac0348bc894b304e452c8eb2979f00f40c3818309c611d25e1c3410765168605185a0973f1134257847697132dbc2088f1d08f12dbe28d841105660d6a59ec51f07c92cee1e383e6851b) (ReplayFast.packedGroup 6 0x37e05e8b08817f157445340318aba229c66d841d0826094c12d80df09ae095c01880bf020e0dac299823703aa24ac1f6892e83ab12740ea853e846f23e41f688fa820f0dac11b8107125623e452b878a846f24bc2dc88fa820f12744d88e510f2102fe01880bf19b61074209825304b6037c26b82570ac2158c083896b016a2ee45b780f1136608dc23e817704c20bcc1f68791156237cc5ac42f3899a25ea130c92f11f6348445a423784b6094c66d856117722dbc53783c3017e0f9c20e82570666056c07340b58a3a084c43e403185e6336c018849d064100c62b0825704a6096c06f8cdb083a02fc1ad84d707860fe42ab85630362101c2c380b5160a0de41bd826108fa11d40e7818103921474274830510ee0f9c2e18deb014e08dc11287f9100200c45818bc701b21b3c7058be717da2f942cc81de806300c45aa86cf16a500c65b18b9900622dca400cb7f16062f8c5ea86ab17811fe62748cbf196a318c3558b6c846f08dc3fc8b5d17a62f1c5ed8c0b013604dc40047f996062e645b98b6d172a04ec018423797422c0c60a40b58b0e29bc05a80e7046e0f9a203c25b01be336c20e80bf04c215842ab855d0ac60b4c351839b07150d6e6da826085e7133441a410799b6107406f8bf2817f336c20e825304b6037c1e1855d114e0f9c05f8b050556041c28e835b0ff20982083ca530aba229c1e1855712b2098205fc41d0ac2155c20380b5020e2ee402e80150606113405f83b305e633523c8c7670ef21d543c8820917bd2fce12d826097bf14cc2dc8b4b11f202f43b34b598b72221a1b5c79112fa22f405e836a83ab1ab46e781d49363225c44388bd04be26c2558c92b112e39343bc448f8ac2155c247822e94af052c2bd426189aa133413049ad99f6133c417498f8fb2133c3ee457b8af617824b8c97101ad1dce26687730f91262626687c89263107466d47738ee602f448440df8aae1584129825b01be0b444d688b787861d2c5588c2b1a2e2ed4529478d8786345c3a540df84a6285405c855d01be295c26b82530f1a23f426788fe8f1b135c45b825b04ae1354498878d107e052c4c448b7916e133c3e4436b917a1e44480893506d6263a52bc3c304b6094c52b82cf05ba1d2c1ad8d16956331643a549c7855a076a4d5cab103a920f6089886e8f3f39343b145b984be20f21b5c14b107d09863cf87c9138e274472889aa81bf16e420e80de80b3137c26d84d100b20dac1b28bf316b209845ef4c59818e033c0104aad826e2ab24d7c4d9135d076653581d8935b0d5c4d644c5899a13122fbc06b0bed308604e8f1284e7116413941b788b206da001c13f00052f761958e0e890715cc24148bb804a22ea5dfc06717b900461dd8010923b14c448e468398621a0a10ac2151e79256e12a895a934b095c4d244378a5610da5dec4cd1db92bde26c8af697770aac74648cf8aae233a5dcc54d12ed2ed61088eb69767149429588d0808f011c7184aad812a2ab213bc27704fa1592229c0d10192114a224c4e107520b4c1c141d988f211d40ec8448976305cc2728c20975f116425b4bad89ae3cd25d5c44d0af207dc2494a7d832a05d2306c57304b229f4306442781ea109a2f3c4d90b0915ee76b886e841b12cc2a5417b875e10e206bc0bd023502ee22086cd01cd014e2708357059a0e22003c15f00a606ec01780670bda001c75285e70af6035c03b817b041a135c05d8e04975313543bf421d841208722e4c34f0b92130a2f4c5290bd12e9e15183e6974b149476a49259c8a1fec3428924949b1eac1f68a4d0f6e2e9425987a8974b1ecc24e87a9096a1ec426a8529150a1a8436884f10846362a526c3eb0f55118e29586c50aa21a1c30c83f308c523164538940873b133c1ce47f98a5e298446c46a385a632c22dece350da20ae630e8667118a08f2097c12f0572201a15dc01b003e0c9c2fc82ea85730aec09782b90ff104be35182ba808304c4020812e82c7058c2de86c090b712ac42d42d985fa0eec29882d906660cc434289eb149a08ac0b680208cf719ec71c4ba381620422568c041010900c60188095022a2b4407d4b5189ae2c92420c4cf10812a262958de8936b113425889b49417096c09747fb808e00f407546bb8446065411282b70c8b35ac55f43b5876a13ca31bccd514890a3e2ad8563051d18362b982590d75182e26f8e528b1f133479b458389c611ea2bfc0c5153512662728172890314a42c743a789ca15fa1bec37d00190a4e12c82928503059455f400f9c460a045d48e3b001e2d4424c8df886170ebc30583b285eb18dc02d41b592c600a42c1400f836a2ed40078bbd05022ea42408bbf1c3a2eb42778bb90d9a2ecc0f9830b175638b474d428183ee2efa0dacbbf03da2eb40078bbd175e2e940fb81f303f22ea45d58bb102c60a0423f818f1d7618340da8ba709de38a43214281977e07b45d6800f177a37bc713409f9b460192007cbbf001e2ed419c83a7196d003e5d1828117722ebc5d2809f17760e3c09c830f05ea002c00742f5861e0bd2140c49d05022efa17ac13905e917c61c78307151112665d181431c010a065de81ed175a0a0424c80e685030d041404499977638ec0f984991756164c50581f7175112665d78b511e260c8c18b8bb3176a0c561518df0849f07bc1274281977632445da8baf174a))))) (q (q (q (ReplayFast.packedGroup 6 0x317c2ae88a7199e058c21082570ac2155c0d88cd3009e015c5b5809d17ee32e41cd807917a2050c06d85bf1d4a1a9c26b81d480f31f340b787ba80af03940718cb3184602840548a58809f094c018825b0216000c0278b6b01ca21d466c81f919d5013e129803104b6042c0018c5f199e095c04e804f19b2089465e86ab1966397c2c3814519d1013e129803104b6042c0018c5f00a2095c12e814310ea036c2c38e8719d20fa459e822f1c2207bc6718cc7072a385a016c3951d29009609d8056800703ec001855d004a108401881b107d2384403c81c503a6073c027802d066e1b340d0817a809f02b46d3402d81e20a2c08b814f02c200b45078cab178a2d9c049804e805b16fc2e38e9d0c4e1b040168daa81f7000c012842100620fa470881eb00f335f46bc80791905000e2ae8025087a1084018800307d203ec70881f91b7903ee0f88117026e32ac0a08395005a19cc2fb80fa826f04f450785c70c4e00b40fc8dc2822f357c63b8079828204da001c55d004a10f4210803104b606c40018359039a075c03c813f015a053c08b8d5f026e31da0a7cd3318da04de1fd8395050e283a08bc1610d8217ec75a8e871c66283c07dcb6701ca3222056cd5b1a6232940b08d95141d01e66d58da702820fec1ca841b0ce23a1c5078c92800700942108031000636ac0a08c9307d2283c70885c71b4e189c016c3fb072a106a001c55d004a10f40168097000601e4644819f072a366a03cc003004a00c41f48e111b25000e04b813f0aba009421e84210062038407283e9000601e40278e11194a2e6c2868d4080f332ac5ce850d1a89000e04b813f03de07dc7088dbd009e314c6af81170005013e03483fb072a192c0cf804f16cd00b65ff80e101ca003c5e28b5b141e382c2cc876b182607dc5f54025804a00b45ff8433005a096c2ae807901d9015e05082010c1e0542016c025086601a40b1803104b600b402780ad00ae2f646148359039a075c0e98d771ac6344c67c8cef19fa029c685816100522b0c71940578842009401681370136015c5e28a0f0b8a3a1c705819d0bc616640a880fb17f2073c7888be081f738cc1368be1180607241128bf514262faa02bc433005a015c21080e7013604dc02781630062096c2ae856303620d640e681d703a62b446bb8d6316be029c0a780fb02d607d44538c3d196221cc1868d2318da1b3c68e430d8b36288c64e416b809e01a46498da71aaa34ac6d08a0f053a05840148350829f01a46a68d251af235cc64181611b96283a07dc09b026e09b40a88bf70bc605ac63640ad80ae3b92016c02508661084016814f015a382c50780fa829f10cc01285e31d0e283c12d855d16ce01e45e240ad884210cc012802d015a03ee63381370226053c0508bc503a6320a056c5fd01720094219842104b6157409e80e7015a01e407881b117b22bf40a780a117f207145fa86c103d6300a056c13d017203c421080ad17b22bf40a780a117f207140e78bf502c22f82056c0b901ce096c2ae807983462d7c381402d806203ec5078e871c16178c016807901c62d6c0e681d716fa05845ba4079801e07340eb8c3302c230b2016c02d01f604f4056805100d20c340718c2900f202840a7430d84b62d6c1ac81d71ac62e6c5ba8581172d01e603480f104b62bf41ac81d71ac6312c6168581188500b601680e3001e074c61b402d96b6074c5c140258866058c210803104b615740d885d100f2045409b8aad029a178c01680251d0e283c07dcc1d01c62d9a03cc4330826319c50785bf1c1639dc75285b50b3201e40718b710d4e22ec1b183050156342c1b4830d1a26384c68740ab9c3235ba03ccc67027a02b453f806f01e22bf461480bb01f602ac0168d0b076e01e41b783691bc51e467208dd282c7096c12981b1037205f4219874b14de0044210816301c6334c0dc842100221d2c0be843302c6038c6b18bff0e96038c0be8433084217466448a0f1d0e178c5568d0282c7358c2b085570f22058c61545978126165a0b1c0c7077637dc151869f01da088462c816d15e217445e28c0317ea058c5f545d18ba21e745b38c67004a32823ceca0f1d0e178c5568d0719f2058c67a479181da358c53780c718be32cc5e88139012a30ac6fb87910446266a3c8c3bb0ac2155c34f45d1827e04f4649411b8236175c2e9868b1c4a34221b5c5d116510d6e1a7889683ab22042c2868b04fe0d6a018c93106d62c14129825b0f2200c41e183d9054a15842ab88b705a222a2018c3c3081a02fc12b825b006206c444085850d1607541adc35b1095075612b8253006202fc209888103aa1e9c4cb41d584ae094c12d83c3006202fc20981b103aa1e74440867f0da20fac40088f70ca61a0a400c88110f91e7644085850d1626a446b891513821e720eac88103aa200443ec25f132d200644085850ff31a2c1ad47918a6614941e1836b081a104c0188a188f1705b4117436b8062336c1b5841305ed101e03783f983fa076a1b5c25304b6336c537841301e202fc12b803103620daa1bdc25f0d7e3a8c755850311dd0dae50a836a83ab245442587751126052c0ea436b910219fc2c286bf0d8e1b443458eab0bb60dac48a884b0eea224c68a890a86d70d6c12f8ee711dd0d6e6f086f9114509860f881da846f052c43741d58a562da2083c51d10ed) (q (ReplayFast.packedGroup 6 0x50618084e880b315842ab86550062025412d8257027e01fc12e803901ca161c209856300b200641b8814104460a8c1c181c503f633540e48582838b073c2c18cd480b3094c12d810b01f2075c0e281d3039e07a402c87d083af096c2b18cd51366075c0fd81c908ee080624e8c6483af064c0f780210302271c2c140f98ac60e1c0d081cd03a600840c981fa80ff096c12b80950b0e052403c8413007200c42b182710c52373c03f83e7078e0f141b08261044a08041c381a103ae00840f880f884c302542098261028104f60fc813c80ff05241298079012a09c43148dcf04b603dc01c80e10062042c1f0807f0a3a0abc05b888104ae096c2c384130062094c1b08287034238d42b58913123224042808de4850f170c4c7407f812a0f840a4807904e218a46e7825b04ae161c01885610aae158c32a852104220a1c03f828b00420a8c17e8383097611d466a428b8826098203fc35d0556294c34282d500fe0e2a143c561012a0f842ab8521029201e413886291b9e096c01882570b0e104c1808685027e09860d082019c6a26ca0d0c56300fe0e1a04ac0790ac2155c2ae8563087210f459e88ed07d205f40a483e506e219544408095045e09740f881f903420c0c24a83af097a2984010817f01f106861d4814f0c6d02561cc819706060ea40a78cd518b62204590403984b6155c0d088770a3e084c1f381d5012a00e407541d581d203b401d80d2834300440dc8107033d024e1038bfa80f301e42ab8093037200440cfcbfb0237046c342419d89b61f8a0bdc2cf18b105ae2998c708127024c03c855d185606e428e874b1bee11040708876826f0c0c620409380f206e422180930aba095c12988a7056a1d2c0d8844d017204dc47389510412133470241378a5602e426a86c50aa21a1c30c846109523442049c2570aba01e445380931145046e1518c2a8127024c25684a9112a20dc44f4093964a2d4426a88971bba227a03cc2570fca095c129825b0062000c03c80930a52157421e814908720e642b08557023629b424e83e9167a0cd402e8303095e04dc0bd816b0f9905ee5d48b20826f14a43e4889f073a225208dc25704a6096c018800300f2024c2ae843d029206c408d813702f6212c4518de11c72175c34589c082f70fbc46f889502d703d405e89708237095c129825b0062000c03c80930aba06c46a9811a82c7170c0c0847c829f0cd461a411b8aba10e42b183e911da0cd419782ff08ea14a42ae843d029210e41cc8cd50d8e1b142ed866d0b1a053c08d87851dc21e0208dc0f50235053e4258ee111d1046e06b838106b61f22049c55d0efa239444d8209114e25241f7891f1aa6053a03cc2570006157445380790062096c049811b12921df449b889b07de082448f83a9029f24b426b8c0e8237024c2ae88a71102104c12d8257023614241db89410ef603d40a784011e12095c2ae88a71282024c20981610482188c36b8c3082c3130449f414f84ae15744538941082619b436a8c308237024c2ae88a71102104c12d82570236250444c877b0a66082407a842707fe19a4337850b0c4615f425f893e8237024c2ae88a71102046c03c41378f0a0fbc3bb411b8826000c12d8257023604dc1f78785084e05362668956826f096c12b8777084e1334493411b8062104c12b83a90236135c266893282370ea412d8257084e04da049c55d114e220412b8253000601e420980310362212c47288e307de0edc46f83a911c2379447540798aba11040a4803104a6104c12d82570362229c08d809304ba1cec3e680791136051607a85bc80f338d4368861d146e01e407a89368237212c3c288a31292378407a811a81271574220809504a600c412d810b082615842ab856301260a6403f813f070605041f082a30d0a123c1178521016e064c2e18456828315842ab8c4107ce195428f83c5045e064c010413f9a3e38441f340938aba229c440803104b6094c12b8092827b07dc11740938fca024c09b807911ca238456688ea826f1df43c18acd0ef1024e44d8897159a1f2203cc0bd0df218446e78c308007096c12982570aba06c40018441114e01e4049884b110603dc3cf88e28127095c12d80310006157421c8441114e01e420980f712c2231445189491bc20daa03cc0030aba10e42098441029201e4049412387ce045e4bc81f50c8d00e601c801905fa019201cc0db0ff6018c01c8303032e08b407dc1eb04c103de008874b037230ac07080f68127157400184410126038404a8011037230ac07bc2a301b71a143c8409581c2096c04a81eb03e207d411582131aee337c0ed409581c2096c2b0855712da08b432a81ef1aee337c0f481da81271574453803104a6000c22084390826096c085874b012602544b08893015b02f4485409592c21dd2049cc23183a313c5078e0b01262d840728c3a8127166407b89cb188e310c62b831518aa0cac0f68c21186d01e612f886f00af18a4027cdcf0ad900b602584711501000e129803104b6042c0018cd3009e094c018825b0216074c00181cf0362015c0f5802c80af317c5e88cb9005e10846598139029a025457e80e303d2266a016c00304a600c412d810b009e071466c81d3177e2f4412b858701c203946748c2318be0fa41458b6b0246014470880931d0e00b4671404f84a600c412d810b0006) (ReplayFast.packedGroup 6 0x42c2928557022a07f413a862b0c5a184c358821b043e140c33f853f08b60484168883711fa286c3ee41218092051208ac74b04a60fc406383bb07b201240a58113021614942b08557022a38ac315862d0baa184c35881210436087c037850302ee392c29f81db08b604fc0a2c0f911e504fe1638c5902fa2c04615411584ba0eec1ec874b0ac2155c0b0411382161494001803104a6095c2b085570226045444688831116052c09f888907761d2c06383d9028a0fc444282d1106e0b1c443888f18b2136c33f85510c56177413a8121008e2bc420341458296071413886310cfa05f42098ebc827f052c1f685cf1439045600187c3022600c412d82570a72042c08a889b029605140be8413027d0516089803104ae045444d814b000607342bd41158226095c08580f5022a052c20b814511320fb42f74145882e15842ab83bb0e960f640a281c584ba058606783bb1856067c151851d0f1631620a2c1450225045607a85251c7219ec2eb85d30bba176c32c8e250d0218c408a82371132105c2168401085e0fc41b288a4822b0fb459441138006096c3ad811307e20fb43a98757037220dc3ae82d10eaa0ad41dd86650ca61d7a089c25b00621d64001875b04a61d3c12b81c50ea1042e65380030062096c0898257022a058408581cd91920fb445f410b8f860fb444c875704be042c0a2416184ae000c089811502c2073444e416182260454018825b04ae058444d8a570eb1058612b8031022a044c653816104b6073c3a880f508162c1a0e7c1c50229058645f81c51131050612081610be5044e089825b04ae050405e873a828302e43a582570fca044e0e780bd01721d2c0fd8115006202e43a581d5039e149405e8113028107ee001880e83af12c462241d5839e02f405c874b099a20520e7c1cf01721d2c12d81d307da1cfa0e9c00304b61d0a0e7c115039b097c1e941c9889a160a0e2c4170b7105065628b430aa215040fe81770bba06640ed806f082904f62768430822b02e43a58253028204f429281151a8e223a08ac2530282096c3a78003111a04f412b81150a4a07142c28acb0d620e8c1d28c07110e22146da8890838b094c12d87728283094c12d8141017a1ce20a0c2530fa504f6129825b000602e43a587d307da1db405e888c822b02e43b18883017a1d2c471411381ea2032085c8c1082e22fa07dc32f087102b644980ad0ee903de31984eb04dd037e07a85a080b3133465140038aba000c0dc8c2b00b237dc03cc0f7088101660018057985606e4151874b018e00441dd85610aae2ed401040398d9a03b2001c0030aba229c01c807904b60164209805710de3ba444080df02260dec07d80fd8f9602f440b40fb84be13ac63040df84be22043a48c6109d6265a02bc25f00ad025607a80fa80b300e403c855d114e000c018825b087a052404a8059110203ec12f827101be18aa07dc9a3017a234206fc0f50cfe16844c440958aba10f40a4825f114e220404a87a3099a291204ac55d087a052402cc53309ed013e1388ed71c5d000e12980950aba229c209803104b6042c01c80790842158c12f81410882068409f80030a3e084c11083e7009e071402c8cdf01f60cd461e405981ce30fc19c8e891879000e12d803100f200e42ae88a7012a104c12980030282068409f844104be042c21080df009e31840e2813d00b203ec07381cd066e072207dc25b01c6337c6bb80fb192e2e4c66e8c05022a03f20e6c0e7187e1c0c32180fa839310841828b5f068e0fdc0d180e30cc6003c61285e3155901662ae88a700b212dc620819706a6126a09ec55d0882158c0b18059188204f42c18e8901cd07166b780ba809f15742b1849d038a02ec02787c502c7058c23a404f84be013a0e2c49d04be096c2b18cdf1aee35bc23e87c50412086c30886131d5618ac2d58ee903320fe206fc55d082615842ab801d078e195406f825f0826229c44089ab0f9213344cb40df87ce097c453888101be0c0c5af89b3132d037e22687490f96205c4d680de834307540a7c21310ed050601c8079012a157445384130062096c0a4813f84be20fc138862b0c5217546e78e3500b90256018825b0aba229c01c80790ac610e421e83e911da052412f883f04e218ac31685d50d6201747178f33029e1f1202ec8d11c721d82027c6f9009e184201cc55d114e00e202cc5610aae0f8419a805d090d00e612987df012a00e4209805880ff12a4666405980061574129807f00b104f612d83e718820f1c66f858280ff01fc17b40f98b86067a03fc4cd09ae23fc6ee8b5f12120fbc47a405992ba1f62026c51d1ab900e612b80950292094c03c84130072038407280f71102016452285510cfe097431986d104ea013428d851d1882123c341404d84ba094c03c825b0ac2155c0268371040e1ce46f38c0f0f71013612d82531102025433f86d10072104c12b807f009a08bc0cb8682809b07f4440867f0da2096c12982230d0a07ec0e481cd009a0ad461888810b0a19644858893190e1dd203fc13d1862081c4858893181e1dd202cc07f04ba096c12b809500720394070858704a6104c018810b027e050402c851b0a3a310415780b7045e123c07c819308ae0c0c5c889b304020d2a0a0c031012a096c12b813f0b0e158c09e851f07ce050434281a119aa13a40c084891889))) (q (q (ReplayFast.packedGroup 6 0x1fe03f8d3e81b31a2408987aa8153000c0f240a385d60b9c2708c44804b00f4012806480a31014450402580a207340124051804a038c0a0816503ea054201ac253048d0096054816503ee07bc01e818708b207d40f4805102820c1430d81830362138c0ea8a2b066e05445e7816301ca013447680a71c0e03642df8639004a00d42778d6d19fe353c6bd8143014601ac56440359b6231446dc803507a20a7416240259b8234646d78d81085200920eac3e71882145c28f81ce815307dc0f48d7f015228ac19b8dc509de36fa054c16503d207bc01e81870306138c00181e100a205040548c411d120762054c1f703ea07bc6df8d7f1b5a315c6b08db3071e02940a180a900d63aba0e9cdcd07b9073e1b8897e80a301440a0816503ea073c0718150839f01440b281f703ea07a40a0815101ca08c45e7851b07ba32bc64f8c691932321460f826d07a21f920a8c96d179d028662c83dc80a301442108165022a00f430d818708d602840918223033e107a050c11507d1014601e8165039a061c22c81f703ea07bc0f481150682050418281d3030606c402881d5004a073c050863d0bca054409d8c9880a332040288c7d18f2320c60b8c7318f63394051813b006a01ac14d83d10c6a0f8a0eac26d1931074e0fb8c8b01ca31a20e7cc19191e324c6468035053627320e6c11501c6048a0e2c55b0881067e2a6852102c30f2c0b0419d8ca60f146db416187920082028c05100aa31f20a6c7b703fe1fc20a0c03d0c3605940fa82b7030e11bc32d413f846203a2059c0b312b2061a09ec44b07f9010e0218186804b09b401241218a563b4a08ec4b50a95045619c848d013d0016189800482270fbc1f6884e81eb293443140df8ab61a3a06bca4115c902fe04084e51cb1025604a899309be21ea04ac4dd09b6217a049c8d510f6134c4e8405d89ae1afa018cec30a361b2a001c0bf04b6015c3a4800300ae00c405f811300ba025412980d7122a024c4d482090229024e04989b881af015c01880bf1042035c07a8057017e094c3ef40d780ba037c089814b00ae00c405f825301ae175c2e9868b1c4a2c1c4e0891281bf037c1dd811300ba14ac04a85610aae1d2c1ec80cf02c220dc12e813d1c950456067874b106e02e409040df8226052c02b8031017e017412989a301be242a049c0f501262702089c00304ae1fa4089803104ae1f9a089c25700ae044c05f8941077602544aa805d0a5604544a9849f0c4a355a08ac25700ae025408980bf1282255402e852b106e24a425283a5029a2c82089c55d114e0f3402b80030062096c12b81b110961e1407a846515c21fe4334405d817e0172085c527150902b62938d4880bb000c018825b00ae094c12b8563015a224c3b088d101ea228c46b814b00ba19e42178399074a0e8c45788bd05a2231c1db8481023a135403785df11b50176449876111a203d445188d702961754333805d15c202e43a588c6815b000c02b803111a2105c46b409580ae000c01880bf012a235c468841700ae02fc12980951126042c01888d101ea095c451800311ae052c05682b9158102b6449825f11450256001805704b600c405f810b04ae158c0d8852b012a212c4a480f5015a37844a083b708ca2b84334866d0d16196410e8b2907ae05dc23381d70d8e117c4a940ad84ae015c05f81b1012a212c0858031129203d4001894d015a135426b89531bba24d2056c52b0ace1afa04ac0950006015c01880bf0216094c3ef86f90c22184c755862b122e03d411b89b8812b000c02b825b006202fc0858253017202f4089814b194e02b404a85a082271d2c4d4410b84b6000c3a1825b0e6e042c12d80570e91042e2ae825304b61fbc2a384af0e72082439e874509aa216c7028ca70e7d033e1dd83d91bea30aa02bc11300ae042c43f84ad0226015c104810b0ac2155c0678115106e048609e8e04822b0eec09040cf8226042c02b81150df2185c2ed80cf0062096c0a08c4d027d05060858113019e096c71f873e827f38fc37c86130c5608dc3c94115819e044c02b82090216095c08a8e051c7e050409f84d51275050626a8922827f044c08580570df21844755803104ae096c1048e050ac2155c0dc874b05a206743bf894501ea071411e4121985605141ec82a3176a0c0a08ac03104ae096c067811300ae08240858e05022a0eec41b8ec309ae246a08ace3f0df218447558e250412381449b877b01ea0502067c0cf0006095c3f440cf8006015c01880cf03a603d440c40cf8226042c02b86f901271844755891680af000c02b82530fad015e12980570216044c04980cf07da1f4a067c25b04a636943b4814b0241024e02b82530226042c12b8e3f11c5015e129810b0226155c2b08257022a04fc69c805711d214d45a580930e96031c06785c311ce133c475414587761d2c6158c5905460f6209fc3bb07e21d2c1ec88df056a0b4441b82c711c2239c62c8665176a23a208ac3bb04a6096c089810b0ac2155c08a813f07e21d2c1ec8765056a0b4441b82c70ece1dbc62c8665176a1dc209fc3bb1a721d2c06380cf07b2178435786130436081c34f8c2b033e0aa418185c3027b0b4466a41158226042c0a581150243048413a8dc90c56140c32f41219a7213ac0a58d390a861adc33e813c822b1d2c12983f1018e0eec1ec814b0226) (ReplayFast.packedGroup 6 0x2134268885082d3134c26f895e82a30f0c34f41179d8a0ada084c2cf0c0503ee1668a6a81ef032c07540e783de105205dc4d705e502de01085c306e102d61e3898081670b3c1b540638a5e2ee4228896680af15cc160404d899a135c4ca4047808e0d442978837077600441ff8ec307b2113416788d910b20034048849d028a07e411e4047816a02cc1cd804d01760d442378451089e1454221851b02ee0ffc07b852f093a23b443b8413046210a40238117004a271411780b704d20974078816f09461f6a023c69d008e015c03140bb809a02cc1ff80f7016a0d44297849d177203ec26585550ab6158c271847301761954290892508520544073814902aa09fc084853b0d7a128c27b87da81cf03dc29280e7087a00940b4415181c603841a383e1087903ee05a83510a5e013405983ff01ee0e6c292849d08ea21dc02582c9046210a420d84cd01f6067c0a48155079a0544117825d1489067e20d84cd01ee149407386cd004a10ec0b4c22f082609741e9853b1d4503ee26681770a4a02e463a40bb8ac6156c1188159055207ac148404d86a2127405983ff01ee02d41cd804d09c625ac680805708fa21dc2218515188223b45c882310666104c214806301ce10d45a440638836133429280b9016205a470681991619013605983ff01ee02d41cd8351093a018c026855b033e02ec28d8c4108da21dc08b80e51bde110205dc55b0aaa14bc23c83710a4202ec06d80e501f60f84219834881f7156c07d83e8833f02cc1cd80b5009a158c03183510172067c47685c310ee104c05882310d7a05a4214419f817202cc1cd80b5009a156c2aa806301ee0d44297849d08f2073c32a8d6f06b20554214843d082605a40c98214809b018c07b893106a2127420d84cd08ee0f8c47685c30852104c0cf804d01e2128c40984811039067e05c816904d2093a031c0f707fe24c424e835105b6018c43b847908fa08c428d88ed0ac610a408b84130172032c5d186bd02d3128c4d587da816b02cc1cd83ff06a21274103851d0422084c05a8b91099611e40bb82190d1614942c24117869631241f240b3861a3ccc08b817701ee0d4429280b30996138c0b48231085a12b43d487f502421cf457b839901bd05a608b83510166138c49240b3822e0d44226852f093a11d402580b302d228bc70c82e7054615e4112822301220a020b4c49d06a2045c0b4896b089a11d4025852f059a1a14010819f0caa075470888dc82d312742268475009605a40c1815106a608f2059c11706a212742268475009603dc1b2896b01660b9c1518579004a101a059c04b06a20b3434280b300410d962268475009605a41e241c5838a311208bc30d022e08c41a8849d188a156c2268d011aea03dc202842d095a1ea41b281490175045e1a8849d188a13846ba80f7022e27542034117893a31142aa844d1aea14bc4da82c9022e2162216c4ad0fc1101662284e11aea10144d3440781da03ac0aa80aa8737128c3e340f781ee0ffc1a88407106e128c1cd88248853128c3f6442788de073a20dc4a3106110560f481dc8817217413f440781ee14cc25186b310610ffe2568cd081ef0d4407b849d077f0bfc5d540f781ee0d4424e844d1a020604271847512d614bc0ea830100421a141df80b3044a07e424a40f786a203dc1ff847303720ffc07b8351089a3ccc0bb84cb0a4a1274205849503f2101c117440b87fe03dc79981770ac6132c0f7840b124a088c112824716862112205cf3302ee132c21b4407840e2dea1b5c44d05c60daa1ffc49d06a235d41ff840585462eaa1ffc35101ee12746ba8555089a14bc32a83ff01461a1448e43ff86a212746ba853905c600fc02483ff03f2065c117822d041e08c40738149167a104c4b0853b08ce13dc42243ff86a212746ba8049007e0b8c22680f70ac6132c29c8525092a07bc1ff80e701d605241188225048e1544319827f1242119a1ffc22301d503de1a8849d188a113423a852f01ee391402582e711b20ff620f817c81ef0d44297849d089a11d4622804b059a1a141df83fd05ba097429c852507a614ec23385690da21b5c07b867e87fb1274622844d08ea012c3428231078b0f140c1424f8162093a1fcc0c501cd02ce115802501d60d5405943f7946a0fb442a43e3846221dc28e816908ed0f7e32180ea826f113c09b43cd8d0a00840e783c71cd202da1e2c15104550efe11486bb045d0e7605e85e887370fb4409439584b23a1201dc0e9007603b21c1c0e901da032c032436f8a6215341de852086d714c46e6885886d30efc6e68c5905be0f7a021c1dd00860782174c01105d206e21b2c4d917d10d6e109822a86b308c414c43518a7201fc606830d893a0bfc6208197092d0bde17f8c2a852707f414942d587462f5a149c25d05250b1e209817c8573096c157c08102610a4e2b9815705250aa62b98b648533055c306428b95e206ba127c24f045d09c612d8270850f1394538427189ca02040f1426d84ba08b2130c4d50a81090625d847682c31bbc2ff81ab02c108f60ca8494840314cc100423789a22cca110ce7b0b262ad210ec4e31a4d080626a84a9174907ee12d808109ca07920edc4db088a2a920ecc44509090736024893c82c712d416b85470ab6298a0a8c45102ca11da0a1c1ef03b500ee01d806482831e243e1411395f6)) (q (ReplayFast.packedGroup 6 0xc1e29486a885d714ac58685071c090b9e1a883c085b314bc23d85550a41076629a81d91a0908461088842816f14bc05b42cf8aa239b45d242cb841e02ce1198228811714bc2a780b3041e022a077c4cd01dd09e613c87ea832b147c0ca42c38c66186431183c4856f06040bf802085370c1c2d1863b1d220a6c2f882c308fe2eba156c55b0715001e0af8007031d0aa629584cd0da619fc35f86d11d5615b41fd8916853313846a5429789b206f41cf817716690a3e29789d2851b14ac63a4289802a0baa066c52701990a1610983b884fb011c53a427b896e316c4f5427983fe1ec2086c1ab021909de07d857f04cd05ee0bd83d884af0c9c12b426792d600840c082b684af138c228817f08f5090628d88d31b99056661582fd18b100e60ac8299007108f623a864508ed089e2708544843b136426687b4839f0b341708684819b14a429588c28073033401c81ce842321a405e874c8407097c3e741db8a4e076a0f6c25902a6032a0eacaf1104507460d58cc281b7036c17e8122834301f46a1419b82023832065c0cb10f1065e00f8d588327061405541758a4e13740bc81bc82d31abc35c86130c3a18cc1e24039807206e205ac01d0169043622a821081cf1534708810c81bb0b6461540d9899a0b2a05dc4b1077d00161c780048157011c022853319aa2e92026c4a90f6101160268461008a14bc22688d30b060b3c05584e306be1a146808349012204ac4f9861514020ab473a4045809a1134230858309c6075c0018281008a0aa417381dd054607b40cb849a815715341de8858809b066c05d825b09c603740cd80bb04b6138c05580e7009a064c29c8575079a036416d82c90d0a2e442e1817481b30f1c2b840bb809a20dc0c9804702d21052026c19b0c2a14e40c980ab008e066c2ba80d904b60f3405d85430d5e195c02640bb886e2c92026c4e3169e013429a80bb056a37b205dc0bb195a1acc26b898481b321745a7853901b224e4233419383360684230825b09c6064c06ec0e70b06147412d84e301b9064e0aa82db0326340462085c306660fe20c9c2db05921a142978469066207540c981748343011c19085888337066c41b80cf033502861dd80a0833714e4230800309c6011c0cd8b25017601340d0847b0a3a039c06ec0dd045d068602385350a7e1abc2d886570c26262427182b505b6385441180bd033210e42c7878e8337138c09b824082d314cc0b44195832a08ba064c51b01920f72055c267015505a61fb8ba4815702ac11881e9045902ae0558231051e08c470f8a3912da084c5c8847a819b08c40ac81a0815714e405580cd09c637b44ea8464819b0334055804710ba0964118815303d208b413e82ca8157033429c816909c637b415689d5015607440cd41a3899a2b6a0cdc3bb059e260207cc2e301f105a60cd8169034604dc750419b819a15cc1d7844103d209ec142822c82d3080c0b480cd03fa03be0238ada819b066c10e80ef08b603340a9823d141503be11880cd02a60e5465d80ee843b066c10e84a7034730ac1fe8dfd0f19066e0cd84e304ae07940d1807b00ca11920d1c19b09c6095c0f281a301560fa20cdc2030a7209dc113896501b205cc422846504620a340cd8cbb03e223c213bc5390406129c292821d12ca33dc06c88450462082409b823b04ba0a3c23b847b025602aa10ec23102b200ea031c68500c50746271825703c611342c1852f11a60b3c34281ef06de0d7c62e81d084070874101840a843b09dc226829704b2102c27181dd03ca160c03d870305520b3c0f7868506de003411383ab071a08741aa8bfa843b0a2413c809104390e3623f8bfb13de27944f989e113d227dc0368405071a3a62154c2e7054607bc0f9849a852f09dc226840b09c6095c0f282ad0b0508461088a7c84ef14e41548231097609640a9829704ed0aa629c840b09c610c46f64277820e11da113c25904620aa20e8c27703a2089a232c15308c902ae055823101d5119611880ec854f0a9c5d3445b89c60964297854f08b5118642e83c088bf0b6c164895a88b7116c16782e30c0606ac0ee82771e7d0426469810888b7160c0648aa0887702f45938d0d0a7910e626b8ba487370e6c3e44437899a135c4af83f1131910ce250859682eb069c0ba4431855a26920b4c16907de21521a8c4cd06a101c63a4880b00e21eda046ce030119076e15f81da885f27243d0814b12a50e7e26c839e885b133458644298a4e29ea20dc34f0de9105642e8b4e880f149c58c440582722772175c01d05d50ffe1d283a110090fa609b858287c7202c1a7882087c3066c58643d38a521b1434382bd08c2141457f43cd8a9a2d221d3c103004103560fd8bb7185e0e9c0b38b15070a03521e2c917107a1be21d4c3a91ba90f060238b2485bb1c0c0f241d394960b743ca818103a50da63ca83691d850e6e2668ba486d7138461e8cb086cb1334592435189aa20b21a5c4cd0cfd0d262268bfa861b11c461742f383f6079c13840d199461efa064c0d10192170a160cc2f119a0e9a15dc4cd0b0904de226813682230c1408842b781f617e2148c01d10cd03ee22780fa850307940f381e284ff13442e4424f802e0aea11ec3c10b5d04461958110844701b42c041518a9a054210ac55b0aba07720e7c5731db1067e03082a082df0edc597416982d2) (ReplayFast.packedGroup 6 0x1a6433683811801029e04080a701bb0374041872c81bb01a403685f30cd6193c48640cf814e02d6034806d00ce01ac2e6864d1d56020c38a823f0e3d029e034806d00d61c6439284c715521a6c3908623020a08fc38840a380ce01ac0df84d91bb502863108605037d026e0e08dd0812339a4513408d8c3e0dca044c23500f1021652f8620810701b4033806b0b9a19d426340798e1a14ac036806b0b3e1cd200dc53900dd005678181e480230084793824c8007000c0068011077630ac0be8015019e0c0400d85530a9a039c45c841f07b239d4174837f00f1006e6158301077614c47018ce1157e028200acc2b0c2a000c0068011077614c4168865305fa023407388b907b62b4473a4003801a00741dd81b90106194c62d801d0c2a00540558c2b03720a8c1dd80830ca61d2c2988011001a05644198333065e0cc415a8999000627f44f580dd17f605b411880e1003608bc2ad825d08820464203842f1489020e00a800d0b4e051200ac3bb05a213940dc83db05be000c00883bb07ce0a8c181801501ce1bac45c4015877614c45fd869f08a60052006c011001a2fec41b8136801b20dc28a88d30112153400883bb0e960f64006809101060f9c11280e71cea2b4408481a702fe3c92041c06506a9007600883bb0a62229c119822b0aa605b40a2401b88ae023400b81d4802306e4008811a802b007400d8c59010638641448085002a006c0e780890679020e1e38213002a006c1f28b3b065e0cc4041809b06b6338411c80e108e611bc1338bb91bf6107a04dc08316760ccc04d852f08de195411b83548137006c00a818701072cec1988ed10666006c00a819d0106053c0708063060a029c62d8c6f19e22ddc09c809a8107006c00e8c59078e084c00a8177029e038c1198231167602140ce833100c6020c11781f904f6316c5a68284810705dc00a81ef03d2020c0a1806e810b2cec1e38213003a005414480b50fee028c0428958839f14bc0e7842684ef381410487de840726b44d980531d81021610188dc8107020c04280030d4909c62a884290c320fca133c4750a5e1954153802084cb011c29f42518a562a245a1855103fa05dc311890503b908de2a68225139d089e2ad828081d308cc0744203855617ac36141bf89b206fa01dc2510fc200ec12e8227046608a410782028077089c11a803b046608dc0a48382846f1ef429587e1046e291201dc22704a20994119815b00750996432822684a308d411342458a4a0b3a11bc4cd0ff9089e3ff80470ffe38bc358852505761ff2110c2551e5506360148221031907b60238e2e83c7112c11b41c38a56136436341bd896a3b4202cc0590f9106b605e8306827b113c23d412d835a3a7a08cc957015a254a087c027152903ce12881a904ca092a01cc231007102ee2668ad6816f096c040810f04e1024e226823c80e3060405b406f80e201bc4568b2480e3011c037c7b7029a309c03780930f8a27f42a881bd16861fc431986090c3206643ef8ad31936070c10f820f04ba046412382550e9101be4178c270126118c3e540638d46011476889b3106a02ec4198837102e018c1f18a690d222952031c6a3008a3b440318837102e14a423c851d0a3620d405d88330896078c3db89b3171203c4037894f07c21f7a037c04500e21d2452887ca80c73b443518045017620cc0f187b710160ad416d82d70592205c294806f00c61d24305834d01e60b54414406f90160ad441a844b0f6e208411383e3076e04f413f806f00e229a420980f10d2a1a6c34c86590c6619441eb8697017220a409684830292326c3f841e39da21a8c022896b0006169468084e3056a0b6c16b8b910886113441981e300de07b44118291044f26cc41a880b07c60bbc26141ed80de26cc0cc88351016163c34c865106ea0ddc1a683e3074603cc41441e389c6000c6808045088626cc0f18199102e14a458688348137026c3d241cb8c7e16ea0d5c1bb086505c677c809882a3149c532412b9492291c2b2410f826606646ec407d80fa0b841c4410389c214b42a68c7f089a073c4bb40c584be0aa2058c44b0859022604480fb0a9a0d8446e408989c602240628471039607cc058838a818b022428c85150a2e0b6409581f306cd022628a8a610aae153402984e3018a078c04486a506fa04ac62e40c59d8a39cc0fb802506cd02c6744836680a714bc12d8081018a089c0628a9b04b60abc0588081020609c415b80531d3e043a081c553018a2a6c12d82af016202042978103056e0b340298a7718360914563410383ce07ea062c08104b6138c0818a1f185e0e1c16680c502660bcc0bf82b7020205c2062c103185e0b3406281aa820705440f6815104ce0544040825b09c603140998103050202fc16983df02aa020412d80e102660bcc15b8103017e0b4c1d941ed85e6020412d8471056e25a405f415182aa0544040825b0a5e007407d82cd089e014c2c18e8904ee274c0f6857484ef153c2e080e106a907b625a83b3061a0bca0d5c2b705e505460a9815082e30a7c02983a682a3054454d825b055e02c415b827708e229dc2978171075230e45dd417184b60abc54d80b1185e390c185415184ee14bc040825b09c609c40a98a9b055e02c40f685c308f60b4c16688cf00420a1c0d5817109760544087427782a609da190c34f0da5)))) (q (q (ReplayFast.packedGroup 6 0x2ad42c9864105f104860c88ab4823f148c56a81b10a5e14b429881df0f8a16542758ea5008e20bc40b82bf0242202c35387490102289208dc32d06462c7208ccb17064a2d12086c02b00522a3a084c49718b5040e28883e681f714bc287852d093a2e0403f40e79a6e0376297852d096e14b42978c5b09d22d32067c25f1489030e0ff8990817f0f5416186d6816f0ffc01d4019803239144ba80fb12e502260bc8088816b0c5c01d40a782fe0432051c3eb07a50286023824480030004576409b80020622009c001002502462778af8811b09040bd83da811313742314085933a1e6405e816a810726dc3cd8e51134101e621587ac80db02f4539406b89b2052c458406985560acc24d4067861e00ea028c3090075007e14c8044801302e405b400180020024135801f03da1abc30080b50e0e014400187268013000400482650a660002028c06d00d2199c1c0872d0c3a175403387c900a216a458586e8801301ac004405180a21f22035c01f00d6007c3e4406b8d5e129c30e805186e61c5200fc00100da01ac21f81ec801301b403580be8003000404486f280030004376800900f2019c03581bf0c0e176c212805110ca1f0a004c01f0dba007c04486e10a56000405186da8003020c004806900da02140008729011a203c04885d31c4a026a048c08300020024042808d101e01a4394806d0122026e2008cf31c9d02460418001010a01a40338009023e02e43e1852b011a203c3358e250d22024439785770e6102460e9805d0e450236394806900da019c1c0866f0bba16a43e14001801201a4036806b011a1a64336809b0002024426686f481230024036806b1a361caa000c009010a01e42b7808d0d3219b404d86510d36188c2ee8691003e0244044806900d6028438d823f00021c4c3908253051d0286004808d0d3219b404d867700d201b420184fd099a1afa046c00900da01ac04684c7013701a4036872d070210041638726811b01b40358e25011a131c0a88732811b19bc31180790ade14b4044806900d6138c2db871f047e16cc38a4085803e01b403580850cd61a4426386e8810b002400f86e700d201b41c080030dc9020e00f80850dd2007c00480830dcd0216004806900da021421285d30bba38942f9870b0a561544266872c810b0024044871b0e3e020e0368aa88017149c64a40098012007c036806b0016020c37480850119020e034806d00d6020c21285d90ba61a4475584c7047e1c52041c08900d201ac387871f099a0462005c0090106002a046c01f011201a403586df047e1b82041c06d00d6131c34d862301060224053408380da01ac263869b0c4601e4034823f10ca1f5a005c9310e61002603c801f0122094c04680cf0106002404d87308013007c036806b098e1a6c34c86910bba194405086d9000313340058009000201a4036806700d60dd452a85cb149e346c08f83a1058a072c06140a180f22194391408381ba133404180a10dc503763748725084a0cfc48640a180da01ac21285d90bba1a4405040cf811a022438f87190112020c498871c811b0224036806b011a02fe38f84cd098e1a445278708811b094c05f85370dee13fc27c8079003e02442728dd100da01ac6cf808c817f336c2098079003e024412984e51ba2007c036806b017e1a4c26340bf8dd21cc42128a790ba5023603c801f0dd21cc421281030bba325439940518a56028a00fc6fb0112219402881730de6007c378823300da01ac6a881f104be360a00fc05100d21bcc00f86ff0dfa16840468149017203a200fc0bf003e30e403481ff0466079c66540bf803e30e4034806b0466330205ac06700d606fc38f40a1899213ec2a8401f8142007c06e8127024a03a2050c01f00a214b4763829f08120a2a00fc051014206bc00f8ae881430144034806700d62efc66483b1198a331c211871d0fae1c14050823e80a301b405a806700a2304402880b500da019c03581f317e102d605f80b500a2033c14f8bbe819f02fc05a81f3053e0144034806717a502fe05a841f00a2033c12d80bf057204cc034806701c22f2a05fc051017e090c06e40bf83a2040402880b5019e096c2968bb1093202fc16081a1044d02fe0738379177602fa073c06d00ce01ac0d48bf0819f039c02880ce81cf02d41ae40dd80ce01ac1198bee819f019c036806b17e207cc60840b580a201a4033806b016a04140d48bc8816b185405a8053019a02d402980cf00d201ac399871504c21f22067c06d00d6167a05ac61500a201a4033806b023603740678bc903e22f3405a8142819f185408d80cf01bb01a403587230fae203c26b823f0a521b22053c70f06e61c22028c051010201a4036806b01ce01b406e872115521c92028c0a700a204dc03d808100d201ac084811b0272051466281f119ad0516034806d00d60e8c388823f0c421a4426387248273020409c83a30287097c388413980d201ac66281f319cd04de1d88b04823701a403587190e1e135c08cc5410e1104261488b6f00220f247494051814e01ec040872309ae042408c816116de014474941198e3a01a4036806b0231042638e806900da299c208840f07960f24209801106f61f5a053c06900da01ac053810502121c7408cc7310fae131c58d823e8213041404080ce814f01a4036806b014e039e3988729098e) (q (ReplayFast.packedGroup 6 0xec015831d06222bcc4088af480570f3c014c00100522bec19c81028053148c56a809100470004297850f0a5a00541a0833715f607dc08440158a5e14b425e852d0a5e044a002c31b0075000601580150a4614bc29680dd08fe001400089ed157a2a7c0198e9b1cf6164c78983050fe612f457540018a5a001406e847f00560054291852f0ac2157c000818500860574014803300462abc0c78e7b0b263c4c18287f3097a2cfa011c523006600b401d84ef0abe148c2b0852f030a010c0ae801703c2065c670847f1e26164c73d818f004500b6297852d060a12f40884029800a157c29185610a5e00040c2804302ba078429680dd08fe00ac00a8a0313ce13bc0c78a0d142217d425e84890c920c140244023860a2adc23f80231546272c2c986410be20bfc55340238a5e14c40168d691b222a9c55580810832034c3248a3d0b3a214a002c0291e0200540b382390096008c297818503620374015852d005e001450189d713f213bc04c836d141a284414d848913f500162af838b08fe14bc2988005155e2c4c09783050241001623f84ef009a2c745518b1f000a1224587404d88fe272c2c985950c823a942f88099146228cc2448a28805f148c57189ed14422b640b889ca805303740158523000200a407d8aea8053148c0008a8d00562a7c0af89ed002a00cc29680dd08fe14bc25e8305015e164c73d818e800314b401580dd08fe0054291852f0ac2157c01780291406279c2778963141a28442fa84bd00021224324830503ca01264fd82a10be236a2014c0dd0a5a00ac017847f002a148c29785610abe00cc0148aaf09de2adc55c84bd0002122418281e5154e02bc2c98641083217c45558d69154500a606e852d005e00a423f80150a5e258c2f68e7b1d4a164c55a83050fe6016c25e8b3f00ee272c6768b1c805f11fc015801513c62a1c549800509de2a4454b84891531000606e847f0a5e14b425e8305009200ac00a8523000227b4546802f153d000624e847f0002278c5438a99000a12245484001814a14bc2968c2714ea31941c881470136279c0148000809300ac00a852314062abc549802f806606d2015c5230a5e1584296855f031600ac25b8c5b03de00bc0248a9703ba309c3d981d90f610126291852f0ac2157c0b28138805f14bc0d881850a462bac54b81b3159d00ae0178049005e0134015801500a9016e00a852f0a5a0c1425e808e80ab14bc0c2847f00aa122c59f8b2b10c22a5a02ac52f030a11fc5a08a9900520694596404d805e12342488b4c805700bc0158049941a122c508402b805e00ac595848b165900ae024802f08fe005429185610abe00ac2458b3f011e00ec1a2804d03ca2a5c6b48029156a015459b402b809211fc00a852f0a1e14b424984bd060a016c5a08b1f005617c4324859d1569016e29185610abe01340f28d6900b62a4c5988029033e2ad202dca99167200a455a805580c21062024c523005e2bac2458aee805f148c01789ed002a2b8c195803b093a11fc577849115ba0d141958523009a2a345ee838f05f500be24e847f002a00bc2778b4109222c8c18c803b068a0124026c04b0c35012629180330a5e1584296855f152600a41418b311ad228b40f281bb009a309a017c01509de280a00ac055005e005424e834705fe0122017c01500aa0cbc017849d0a1e07dc2498d3480ab04cc00a40499a6a0052017c015093a14bc287852d0211005604b80150a5e14b40178b45152a015425b402f821a025c182802f002a012408d805b0676038404e81f100ea164c02f40758c8239ec03a8a871d362a2a03ac96300ea0be4551409d83ea00ba02dc3050a462bac54b834716560274014805b0b2619041508e09166d046e024810d012e0c1400a8523066a0cbc5758a9701c2027402d85931cf6258c55b81f71699012604b8305002a01240868335152e148c575811b005d01de54b852315d614bc2b0852d0abe07945188c2703260d8c03b411b83ea063455b4049821a025c18280150a4615842ac855f02362bac54b834716560274014802705ea04ac59b8049024d046e23f83ac821b14b42978a0d096e34dc04bc0150a5e14b425e8a0d152e2d1408d812480eb258c553402f805e34dc086405f860a017a02ac30508fe148c5a28a0715ce00a404e805b0b2639ec5a3848b12c62aca017c075002a14bc296803b023e00bc25e8b44805f00ec291852f0a6204944f689f513f6015418489f905ca0de41bf836313fe275c1c9802f012e06ec1cb813b028e277c6ff8a08824b00ec291852f0a620c8c18b8b0f15ba0b941bf8363035628a208fc9e315220c5c54a4075821a047c297852d00e9047e5068b4505fe046e2b085590abe00ec08d812500920466013812a821b14bc29684e9096e2d32070c10d13f200dc4f14015802a0384297852d18b6038408c82ff093a0d1a070c119023e15842ac855f026e0cd450681430256296c2978295156e03843558a828287046409b83351a7504de08c8137068d04e60218184826f14b429784b71a6e0466060803b0266283408d8118826714bc296807e824f14bc29882a506f20bb208fc11f002a2bca092c52f0a620cbc52e40158096148c29785610a62157c0c2819704720bb41bf8014823f05dc291852f0a5a061456a89f10056047c57d84bd096e0cd4182847f15ea) (ReplayFast.packedGroup 6 0x1eda018c0010f9500be00087f0805b000440b40098b0a1afc3458eab001100ae00082731dbe20ba013c0010405007e000883480370e140054019882e203a000c0010036011c71786b50b1a2eb400c8365102a0b44404401980020064023801b00760fc41d280bb0006205200dc00107da1784358852500362c442c2401b80020fb42f086af0036394402c401b85ce0064029800107da17843578525003d006610e83c080030b9c0008ddd0031000600081ed0d5e149400d801f86961d1a00dc01f015605dc00d8b110141007e00f81ed0d5e14941a58814803f006c01582e709c207b435786570c26011c05e843b043e38541f78177056a00ec498813d06c2112200dc1ed0d5e2624068400183da1ac410085390a4a000400d806f003e2764403401f83da1ab46e786b50b1a011c100882d06a213c4077801f1861006e10080010056011c12c857302ae0364416400180560d64000805300332c441e0400188c200ac0168b0b00021124107854f004e0d82000c02b005a083c12a854f000211344ac801b002a0554065802104d20652000cddd005a2c2c10784e10a7212ec00c80010b220dac127822080032c2c12a84e1067a00042c885c28003083c2a7800102ce091c12e827c805b14940f686b10b0a13642d6827c805707b435785250696209a014c40f0015002650286f902ee0022000c0010479009e0008c1a8047000402b401b8002195200ac00106e1003600085648017005411a87e70f820054654801510ca008c006801b09aa002c0fe81ff08c605dc40688190f5a028c0fd803b10063b44259802680170054011810b046618ac13a826f02920974005861901d202e410d82070451009e0ed881c804b097c1284023802a2194011881b004a2064013800d00a60eac1a180150466005401484af1ded00a62a58014804b09ac4358015001a08cc30a854b00f208145268d668047008c0124027837a0052012c0251da20052012c1b1093a0094013825f0fa9009e0b9800c804b13640ff83b48047219400ac81f000213340118015104200340298045030205fc12d81ed0d5a373c35785b10a6615a412e80250a9e083c78b895b1296207200ac0151041008e0118079104203bc40f4025904207b43578613001a014c02281770f8228143ea40239042080440d8821008e38bc35880230a4a3c542c240239042003402984e3008a05dc0238027088e009440180231031009e41080471c5e1ab46e786b50b1a14cc00687c911662eb40d1856905261f0a012c00104b215cc0ab805701b2241a011c821008e38bc35a858d1759007e0fe83990826035200dc615001b003441088650049003629281ed0d5e00341008028801b07b43578525001a0d2c3cd400d801a07b400d86af0a4a0d2c4d0401b808e1f040128e4d00da0fbc0bb803b0156007c224844f06c100360118003001a116400d40238046232c6ee85330046011c29f86b10a4a27644594023802a008c1b48023015605fc04640239bba02ac0bb804700460912012c00d0fce1f0440c80270e8200b40a5852b00d600ac0178025019d00be295806b1226211c72880031205009626b84cd04be05a441f802f0062013c4388025130d00c602389c2805f07b44de402b829600ac26584cd09ae2444104825f017e20fc2c580b9017a05dc017874b133900be5cf899f0062260a015c52b029600aa016c14b0a561354015c0cf0fa9009e3a0800d004e00ac3e0802d109200e412e89470a5600342668e490a06303c00187e4805b20643e0852b004e00ac016802f0066097401cc20f04a60fd2019c00109c6052c107854f01ae392c26689c3137e029c2578092805f21c4165825d1e2a392a016c7ad029614ac107881b09aa0544522867704ba00d40cc88ab0166270a015c00d005623443e1889b029601ac64d85270a5218bc46588bf0b1a058c01d8ca91e4500ae006852b0056136433f86a11da21f9c24e89ae8057252403589b880530d2c4dd4027804e0f044c481ed0d5e14941a580030105009e0f686af0a4a3c5433f400d846a2ecc41081ed0d62003401380390bce21aa013c235104200340f686af0c26000c01c87c30f2e203c4e084a70fad00362538027084208d44108533008e003401d83f1074a02ec70d841302fa020a006c235104207b4357804717660f041a5810b09b2135c006890f10da000c1048084801b00a400687ae805308d40418820804f08d44108533008e0e6a012c0b9017a074c4d1402389b2135c42b40158402206a007c0c9089e114417182208003039c297852d018201fc00a800101c6003c2b085590abe0462007cb470002003c012851306a5003e00780270052148c29785610a5a157c54a8c2703e60772007c00f0002144472d800f0052008c000852f0ac21564296855f0a22038c51d812b105e11743c38a42801f000429185610abe00ac16e800e8057190c000400f80021c0c000802301c600ac0148561026a00b4007810f005214bc2968c26801f148c51d8a3f0376003a016c03b000214bc29685310a2221ec4348211057a290c01f8a5d07cd00ae01180e5000100a6014802b0826009c4b040298046000429785610ab214b42af80290076038c25684bd025500a60238023005200042b085590abe144472d812a805714441f2402981c60002011c0010a5e14c40118af90052))) (q (q (ReplayFast.packedGroup 6 0x442ad87030006190c0544003801e002c5e18003030a00f400b81828007002c008800f17861c0c156849d0002001423f8003000d0016005800f178600342748004804f2754005802700530ecc0064027801e009c017809100520c545c7402f9b1e0c546ce402d83d608b200cc019001d00166ce80051b1100ae015800501222e12015cd87012a2e32013c06700762e3200bc01b002e0194006800309d2009a014c09100ce2e1a003c0cd025e02dc6048d711a7a001c69640279b3a02445c740098012262a011c00904f1000e7858002804300240ad401f823a000a00dc233000500662598002802b00243f64013896a000a008c5490005003e2a58002801b000c006820d1ded003600185490ab6157400787030c860a040018009001a3c2c00786431a521c0c4ed854b1b2e08140a08099011e000407a400f8006152c6cb8b8b016a36340498d85062a3662006cd97001a003c5c580931bea3612007c09f001b36346cb80b5171601444ea8d848017276c0014009846a000e0008031001200fc25380028013002c00a80088017002c05c800302a604fa005c00b00220032005c00b001a007c295801501721afc755800304b200cc01f8d2f01e23b6a006c01500c100260358b08800700bc00a8009005a00340188529003e1544311834b0da2000c29485510c3202f410f86c50d221774007825f008e303c0d6866104160bac283803709860a7411180131cf23c1c55d85030b5203fc50c400f8a5239242818c0e8007007c022825f122e0314369856d01e20d34001400d801e002a004c01f110200bc0068009002a00e402e8dcf1d5619dc00c825f177a3924190856d069a140c209809b11dd0066020803e801b00bc018852b002a008400c801b04aa003400f4021806200540ff8a8904be00fa006c20f0aa219fc362839f15ee18cc02986d10d2212741cc8c9b02ee3c5c0a481c500bd0026440800d002a008400480308043007c006802f00f200ca006c03f0056003200ec04302ca0852007c03100020044025801f005a0054295867f0da21afc33b820f04a6303c283800e802b133400f400b894e00540b9800b003a008400c800d0a52007c2708255004e1afc33b804f076e14a463580f1069e0c8475384c680430004016401d802a006400684e1003e0104000801d0fca01540ff820f0091007600a8019001a010429581730016007c270855b004e1b1c362866d0b1a055406f843d0732104c0b78ecd0099002e03f80830102002a00ac0310a56007c1a586a1094e00cc26c800100de016427a84f3093a01ac0e1865d09b20004702828d0a1205dc016804b073a0f5c0318004801f140c03b4003882600a2000c74b018e0eec000811707b1000600083bb01f20f62000c01d03720ad400f800100ea00040dc82f700be111415a800305a2015c02d400d80821364007802d0a52083c12a800d049209740088e61005e01646f4400d801a083c2a780150041003608080f1001e00b400680190886170c00f8027004620e41a6807c80430404078800f005a14a4006801904aa00d40138dbb069a01f40968020806b03c4011c0110a9e05cc011801f001a003c01683b70a52010412a8c6b009a00d4027400f80323a8428e800e80a707fc319860900d100660088173003200ac02940699076371a00cc54f00460062029c01100a6139c006405380a6013c0208011000206dc02984dd02f20a3404b80b907a21d2c02a4053803e0d3c56f80008057156c008802a8093135c12a8a8904ba092412380f10102066420d4041802200ca01ac20f0a5207fc569825d048e06640ba8001006a017c058801e806b07fc2268296801b0204006807f0119003600d854f04aa00340088035001610d40988041009238347938085010d012612a8701010a07c4797403584aa147c35e401b802205ca00cc06f002309a41078035033200440008841003d0046008801f00a6009c12a803109c600e41a7852b0b0a1b1c35f868b0cda19dc2618ddf0a0a141c0cc8dd7043203c40bb8eed0495004600c801f004e09542a7808100362d242098575086a01040d4806d1c1a092c008851f03f207d4046834d00d2012200cc019010203ca024cb5700bd006630a805300e6095c1ac80730032017c2a78a9d1cc2083c080807104aa014c00f84e30392022c03d804903c901ce00c805f09c6075c5bc817f04c6117a00cc359006214ac00f8053004e00e41a7807300322d5a00dc08104aa027400d800b0a360ac42718011056e073423d4049838e07f40cc84cd009213cc3508e8f0061027604080288093133424e8c45000222ac01c80490b620e8c4b7409b81e200a2035c06b009502665fe8d65037634a203ac0750159025e293827080770c4c01d4095863e00ea049c32300750246194803a811f0fac01d400b881a002a046c411001502161ab800a810710740054081820a002a03fc3c3001501f6270807c80db09540364073889614dc0f1834f076e1a5441c80731d2d01e6061825f09f2140c11d40779c42131203ac4ab0075016e02d842880db085c0cd4001800220ba035c00101f90186000827680bf0004419405b8002309a02cc0010299015e000809480ab00044be404f800222f2026c0011269012e000874880930004414404780021c5a022c0010ee900fe00087de8073000440540338002) (ReplayFast.packedGroup 2 0x7c1a8800500060064008855d0ab6000400a87c7128600943ed40018006007c29b8001019a09b472440058002000c00f80cd0032003c24e800b115a19fc34686a10da200146c584f3082600240118417088a01fc17840058f8e20ac04487b28007002c01380030009001e0058005805600a2001c027005a)) (q (ReplayFast.packedGroup 1 0x4a4001801d0026001a001c001001e04540018a1701d5000e000800f022a1234008855b020e000c094847b097203dc06d40038016008407640018006) (ReplayFast.packedGroup 0 0xd8123001e000424681ef022a00442ae855b03d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25015 : (runProg 6 (evenMask 217) (s25015,get4 s25015 0) p25015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h84 h87 h90 h91 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5138 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1203 u20 20) u23 23),Z6008,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7003,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3528⟩,⟨⟨Z293,(R Z5308 u117 117),Z293,Z293⟩,⟨Z1643,Z6340,Z1643,Z1643⟩,⟨Z2623,(R Z7243 u75 75),Z2623,Z2623⟩,Z3764⟩,⟨⟨Z631,Z5540,Z631,Z631⟩,⟨(R u107 Z1805 107),Z6576,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2940 57),(R Z7447 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4215⟩,⟨⟨Z909,Z5726,Z909,Z909⟩,⟨Z1966,Z6833,Z1966,Z1966⟩,⟨Z3323,(R Z7732 u55 55),Z3323,Z3323⟩,Z4986⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5170 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u91 Z1368 91),Z6058,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3594⟩,⟨⟨(R u7 Z342 7),(R (R Z5348 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z6416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z7272 u75 75),Z2668,Z2668⟩,Z3827⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5591,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1832,(R Z6628 u55 55),Z1832,Z1832⟩,⟨(R (R u121 Z2964 121) u123 123),Z7506,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4523⟩,⟨⟨(R Z1046 u23 23),(R Z5764 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u56 Z2042 56),(R Z6883 u55 55),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3373,(R Z7772 u108 108),Z3373,Z3373⟩,Z5045⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5204 u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6136,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7146,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3642⟩,⟨⟨(R Z462 u12 12),(R Z5375 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1734,Z6460,Z1734,Z1734⟩,⟨Z2729,(R Z7333 u28 28),Z2729,Z2729⟩,Z3874⟩,⟨⟨(R u7 Z720 7),Z5615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1863,(R Z6686 u55 55),Z1863,Z1863⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7619 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),Z5830,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6905 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7848 u55 55),Z3425,Z3425⟩,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5269,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1574 u23 23) u27 27),Z6248,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2581,(R Z7185 u75 75),Z2581,Z2581⟩,Z3725⟩,⟨⟨(R u76 Z584 76),Z5510,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1757,Z6512,Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z7383,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4071⟩,⟨⟨(R u1 Z817 1),Z5664,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6744 u108 108),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3206 126),(R (R Z7684 u55 55) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4950 u90 90)⟩,⟨⟨Z1126,Z5972,Z1126,Z1126⟩,⟨(R u107 Z2226 107),(R Z6955 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3470,(R (R Z5115 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1242 57),Z6018,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,Z7011,Z2339,Z2339⟩,Z3534⟩,⟨⟨(R Z298 u69 69),(R Z5330 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1651,Z6352,Z1651,Z1651⟩,⟨Z2645,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2645,Z2645⟩,Z3782⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5547 u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1820,(R Z6588 u108 108),Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5732,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),(R Z6842 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3331,(R (R Z7747 u28 28) u55 55),Z3331,Z3331⟩,Z5000⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5176 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z6074,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2472,(R Z7078 u108 108),Z2472,Z2472⟩,Z3614⟩,⟨⟨(R u1 Z389 1),(R Z5355 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),Z6424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),(R (R Z7282 u55 55) u75 75),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3837⟩,⟨⟨Z689,Z5596,Z689,Z689⟩,⟨Z1836,Z6644,Z1836,Z1836⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7526 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4623⟩,⟨⟨(R u87 Z1051 87),Z5772,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2067,Z6888,Z2067,Z2067⟩,⟨Z3382,(R Z7786 u55 55),Z3382,Z3382⟩,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1496,Z6164,Z1496,Z1496⟩,⟨(R u57 Z2515 57),Z7158,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨Z473,(R Z5390 u90 90),Z473,Z473⟩,⟨Z1741,Z6472,Z1741,Z1741⟩,⟨(R Z2744 u61 61),Z7340,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3878⟩,⟨⟨Z758,Z5630,Z758,Z758⟩,⟨(R Z1869 u108 108),(R (R Z6700 u55 55) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7633 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z1107,Z5841,Z1107,Z1107⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z6292 u55 55),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2589,(R (R Z7201 u55 55) u75 75),Z2589,Z2589⟩,Z3737⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),Z5516,(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨Z1761,Z6524,Z1761,Z1761⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7392 u108 108),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5680,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7696 u28 28) u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,Z4969⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5980,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6965,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3491,(R (R Z5120 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5151 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6026 u55 55),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2346 u110 110),(R Z7026 u55 55),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3563⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5335 u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1655,Z6374,Z1655,Z1655⟩,⟨Z2658,(R Z7259 u75 75),Z2658,Z2658⟩,Z3801⟩,⟨⟨Z652,(R Z5562 u117 117),Z652,Z652⟩,⟨Z1824,Z6604,Z1824,Z1824⟩,⟨(R u121 Z2952 121),Z7474,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4379⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R Z5739 u117 117),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u7 Z1986 7),Z6850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3341,(R Z7754 u28 28),Z3341,Z3341⟩,Z5010⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6094,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7112,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3618⟩,⟨⟨(R u65 Z418 65),(R Z5363 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),Z6432,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z7301,Z2695,Z2695⟩,Z3860⟩,⟨⟨(R Z702 u110 110),Z5602,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1847,Z6654,Z1847,Z1847⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7553 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4659 u117 117)⟩,⟨⟨Z1076,(R Z5784 u117 117),Z1076,Z1076⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6892,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3388,(R Z7811 u55 55),Z3388,Z3388⟩,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1530 126),(R Z6188 u75 75),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),(R Z7166 u55 55),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨Z484,(R Z5395 u90 90),Z484,Z484⟩,⟨Z1749,Z6488,Z1749,Z1749⟩,⟨(R u62 Z2780 62),(R Z7356 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩,⟨⟨(R Z783 u12 12),(R Z5639 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1885,Z6713,Z1885,Z1885⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7646 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4939 u90 90)⟩,⟨⟨Z1114,(R Z5858 u117 117),Z1114,Z1114⟩,⟨Z2151,(R Z6928 u108 108),Z2151,Z2151⟩,Z3447,(R (R Z5104 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,Z5290,Z267,Z267⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6316,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z7221 u75 75),Z2602,Z2602⟩,Z3753⟩,⟨⟨Z599,Z5525,Z599,Z599⟩,⟨Z1765,(R Z6532 u55 55),Z1765,Z1765⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z7409,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5689 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1945 u46 46),(R Z6789 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z3303 126),Z7707,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4974⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5990 u28 28),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2259,Z6976,Z2259,Z2259⟩,Z3503,(R (R Z5125 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5165 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6044,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2415 63),(R Z7044 u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3570⟩,⟨⟨(R u7 Z338 7),(R Z5342 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,(R Z6398 u55 55),Z1659,Z1659⟩,⟨(R Z2664 u123 123),(R (R Z7264 u55 55) u75 75),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3808⟩,⟨⟨Z663,(R Z5582 u117 117),Z663,Z663⟩,⟨Z1828,(R Z6616 u108 108),Z1828,Z1828⟩,⟨(R u121 Z2960 121),(R Z7488 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4427⟩,⟨⟨Z1023,(R Z5748 u117 117),Z1023,Z1023⟩,⟨Z2030,(R Z6862 u55 55),Z2030,Z2030⟩,⟨Z3355,(R (R Z7762 u28 28) u55 55),Z3355,Z3355⟩,Z5030⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5197 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1464,Z6112,Z1464,Z1464⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7131 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3633⟩,⟨⟨Z440,(R Z5368 u90 90),Z440,Z440⟩,⟨Z1723,(R Z6446 u55 55),Z1723,Z1723⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7316 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3864⟩,⟨⟨(R u7 Z710 7),Z5610,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1854,(R Z6670 u55 55),Z1854,Z1854⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z1086,Z5821,Z1086,Z1086⟩,⟨(R u57 Z2102 57),Z6896,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3417,(R Z7836 u55 55),Z3417,Z3417⟩,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5261,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u126 Z1542 126),(R Z6216 u75 75),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z7172 u55 55),Z2560,Z2560⟩,Z3710⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R (R Z5404 u90 90) u117 117),(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨Z1753,Z6502,Z1753,Z1753⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7366 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u76 Z803 76),Z5653,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6726,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z3200 126),Z7673,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4944 u90 90)⟩,⟨⟨Z1121,Z5956,Z1121,Z1121⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6942 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3455,(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨Z272,(R Z5299 u117 117),Z272,Z272⟩,⟨Z1638,Z6325,Z1638,Z1638⟩,⟨Z2610,(R Z7239 u75 75),Z2610,Z2610⟩,Z3759⟩,⟨⟨Z620,Z5532,Z620,Z620⟩,⟨(R Z1789 u43 43),(R Z6550 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2933 57),(R Z7430 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z882,Z5710,Z882,Z882⟩,⟨Z1951,Z6812,Z1951,Z1951⟩,⟨Z3318,(R Z7719 u108 108),Z3318,Z3318⟩,Z4980⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5998,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2295,(R Z6988 u108 108),Z2295,Z2295⟩,Z3519,(R (R Z5132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5140 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1210 87),Z6010,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7005 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5327 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1646,Z6342,Z1646,Z1646⟩,⟨(R Z2634 u55 55),(R (R Z7244 u75 75) u108 108),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3776⟩,⟨⟨Z632,Z5543,Z632,Z632⟩,⟨(R (R Z1814 u67 67) u103 103),Z6578,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2941 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4223⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5727,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),(R Z6835 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3324,(R Z7735 u28 28),Z3324,Z3324⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5172 u20 20) u84 84),Z35,Z35⟩,⟨(R u91 Z1369 91),Z6060,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2459,(R Z7064 u108 108),Z2459,Z2459⟩,Z3596⟩,⟨⟨(R u7 Z343 7),(R Z5350 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),(R Z7278 u75 75),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3828⟩,⟨⟨Z679,Z5592,Z679,Z679⟩,⟨Z1833,Z6634,Z1833,Z1833⟩,⟨Z2965,(R Z7508 u108 108),Z2965,Z2965⟩,Z4527⟩,⟨⟨(R Z1047 u23 23),Z5766,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u56 Z2044 56),(R Z6884 u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3375,Z7776,Z3375,Z3375⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5206 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1487,Z6138,Z1487,Z1487⟩,⟨Z2507,(R Z7148 u108 108),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R Z464 u12 12),(R Z5376 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1735,Z6464,Z1735,Z1735⟩,⟨(R (R Z2740 u55 55) u61 61),Z7337,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),Z5625,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1865 u108 108),(R Z6688 u55 55),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7622 u55 55),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z5833 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6911 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3427,(R (R Z7850 u55 55) u108 108),Z3427,Z3427⟩,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5270,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u91 Z1580 91),(R Z6256 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,(R (R Z7187 u55 55) u75 75),Z2582,Z2582⟩,Z3727⟩,⟨⟨(R u76 Z586 76),Z5511,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1758,Z6514,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z7384 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4079⟩,⟨⟨(R u1 Z823 1),Z5665,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z6749 u75 75),Z1924,Z1924⟩,⟨(R u126 Z3208 126),(R Z7691 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4966⟩,⟨⟨Z1127,Z5974,Z1127,Z1127⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6959,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3471,(R (R Z5116 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5146 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1244 57),Z6020,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2342 u110 110),(R Z7015 u55 55),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3545⟩,⟨⟨(R u7 Z302 7),(R Z5332 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1652,Z6354,Z1652,Z1652⟩,⟨Z2646,(R (R (R Z7256 u28 28) u55 55) u75 75),Z2646,Z2646⟩,Z3784⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5549,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1821,Z6592,Z1821,Z1821⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7464 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4283 u90 90)⟩,⟨⟨Z917,Z5733,Z917,Z917⟩,⟨(R Z1976 u110 110),(R Z6843 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3333,(R Z7748 u28 28),Z3333,Z3333⟩,Z5002⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5178 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z6076,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7089,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R Z5356 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),(R (R Z7287 u75 75) u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3854⟩,⟨⟨Z692,Z5598,Z692,Z692⟩,⟨Z1837,Z6646,Z1837,Z1837⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7535 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4627⟩,⟨⟨Z1054,(R Z5775 u117 117),Z1054,Z1054⟩,⟨(R (R Z2077 u103 103) u120 120),Z6889,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3384,(R Z7791 u108 108),Z3384,Z3384⟩,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5245,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1497,(R Z6168 u55 55),Z1497,Z1497⟩,⟨(R u57 Z2518 57),(R Z7159 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u76 Z477 76),(R Z5391 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1743,Z6476,Z1743,Z1743⟩,⟨Z2772,(R Z7343 u28 28),Z2772,Z2772⟩,Z3879⟩,⟨⟨Z774,(R Z5634 u117 117),Z774,Z774⟩,⟨(R Z1870 u108 108),(R Z6708 u55 55),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7637,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,Z4923⟩,⟨⟨Z1108,Z5845,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z6922 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5285,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1606,Z6294,Z1606,Z1606⟩,⟨Z2590,(R Z7209 u75 75),Z2590,Z2590⟩,Z3738⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z5517 u117 117),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨Z1762,Z6526,Z1762,Z1762⟩,⟨(R u56 Z2891 56),(R (R Z7394 u55 55) u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5685,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1934,(R Z6775 u108 108),Z1934,Z1934⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4971⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5984,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2253,(R Z6967 u108 108),Z2253,Z2253⟩,Z3498,(R (R Z5121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5152 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6028 u55 55),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2401,(R (R Z7033 u55 55) u108 108),Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u7 Z335 7),(R Z5338 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1656,Z6382,Z1656,Z1656⟩,⟨(R Z2660 u123 123),(R (R Z7261 u75 75) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3803⟩,⟨⟨Z653,Z5564,Z653,Z653⟩,⟨Z1825,Z6610,Z1825,Z1825⟩,⟨(R u121 Z2953 121),(R Z7475 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4391⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5741,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u7 Z1990 7),Z6854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,(R (R Z7755 u28 28) u108 108),Z3351,Z3351⟩,Z5013⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5185 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6098 u55 55),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2489,(R Z7114 u108 108),Z2489,Z2489⟩,Z3619⟩,⟨⟨(R u65 Z422 65),(R Z5365 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z6434 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R Z7303 u108 108),Z2700,Z2700⟩,Z3861⟩,⟨⟨(R Z703 u110 110),(R Z5604 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1848,Z6656,Z1848,Z1848⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7561 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4679 u117 117)⟩,⟨⟨Z1077,Z5817,Z1077,Z1077⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6893,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3412,(R (R Z7829 u55 55) u108 108),Z3412,Z3412⟩,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5256,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1535 126),(R Z6192 u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z7167 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R Z491 u90 90),(R Z5398 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1750,(R Z6492 u55 55),Z1750,Z1750⟩,⟨(R u62 Z2781 62),(R (R Z7358 u28 28) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩,⟨⟨(R u76 Z796 76),Z5641,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1888,(R Z6714 u75 75),Z1888,Z1888⟩,⟨(R u126 Z3195 126),Z7654,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4940 u90 90)⟩,⟨⟨Z1116,Z5926,Z1116,Z1116⟩,⟨(R Z2157 u46 46),(R Z6931 u55 55),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3451,(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,Z5292,Z268,Z268⟩,⟨(R (R Z1630 u30 30) u64 64),Z6318,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2605,(R Z7227 u75 75),Z2605,Z2605⟩,Z3754⟩,⟨⟨Z606,Z5526,Z606,Z606⟩,⟨Z1768,(R Z6538 u28 28),Z1768,Z1768⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z7417,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5691,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1948 u46 46),(R Z6792 u55 55),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z3306 126),(R Z7708 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4975 u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5992 u28 28),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6977,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3505,(R (R Z5127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5166 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6046,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),(R Z7047 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3589⟩,⟨⟨(R u7 Z339 7),(R Z5344 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1663 1),(R Z6400 u55 55),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u123 123),(R Z7266 u75 75),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3809⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5587,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1829,Z6620,Z1829,Z1829⟩,⟨(R u121 Z2961 121),Z7495,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4439⟩,⟨⟨Z1032,Z5761,Z1032,Z1032⟩,⟨(R u56 Z2036 56),(R Z6870 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3357,(R (R Z7763 u28 28) u108 108),Z3357,Z3357⟩,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5198 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6114,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7133 u28 28) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3635⟩,⟨⟨Z446,(R (R Z5369 u90 90) u117 117),Z446,Z446⟩,⟨Z1724,(R Z6448 u55 55),Z1724,Z1724⟩,⟨(R (R Z2717 u84 84) u120 120),Z7326,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3866⟩,⟨⟨(R u7 Z713 7),Z5611,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1856,(R Z6672 u55 55),Z1856,Z1856⟩,⟨Z3079,Z7599,Z3079,Z3079⟩,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z5824 u117 117),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6897 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3420,(R Z7838 u108 108),Z3420,Z3420⟩,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5262,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u126 Z1546 126),(R Z6226 u75 75),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2573,(R Z7179 u75 75),Z2573,Z2573⟩,Z3712⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R Z5406 u90 90),(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨Z1754,Z6504,Z1754,Z1754⟩,⟨(R u62 Z2789 62),Z7367,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4055⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5655,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6727 u108 108),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3201 126),(R Z7674 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4945 u90 90)⟩,⟨⟨Z1123,Z5960,Z1123,Z1123⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6945 u55 55),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3456,(R (R Z5110 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5301,Z290,Z290⟩,⟨Z1640,Z6328,Z1640,Z1640⟩,⟨Z2611,(R Z7240 u75 75),Z2611,Z2611⟩,Z3760⟩,⟨⟨Z621,Z5535,Z621,Z621⟩,⟨(R Z1790 u43 43),(R Z6562 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2935 57),Z7438,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5713 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1954,Z6823,Z1954,Z1954⟩,⟨Z3319,(R Z7722 u55 55),Z3319,Z3319⟩,Z4981⟩,⟨⟨(R u87 Z1177 87),Z6002,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2310,(R Z6995 u28 28),Z2310,Z2310⟩,Z3521,(R (R Z5133 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5141 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6012,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2332,Z7007,Z2332,Z2332⟩,Z3531⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5328 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1649,(R Z6348 u55 55),Z1649,Z1649⟩,⟨(R Z2635 u55 55),(R (R Z7247 u55 55) u75 75),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3778⟩,⟨⟨Z635,Z5544,Z635,Z635⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z7455,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4227⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5728 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1972 u110 110),(R Z6840 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3325,(R Z7743 u28 28),Z3325,Z3325⟩,Z4989⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5173 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1372 91),(R Z6062 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2461,Z7066,Z2461,Z2461⟩,Z3610⟩,⟨⟨(R u7 Z344 7),(R Z5352 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),Z6420,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),(R (R Z7279 u75 75) u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3829⟩,⟨⟨Z680,Z5593,Z680,Z680⟩,⟨Z1834,Z6636,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7518 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z1049 u23 23),Z5768,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u56 Z2047 56),Z6886,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1490,Z6148,Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u76 Z467 76),(R (R Z5378 u90 90) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1736,Z6468,Z1736,Z1736⟩,⟨(R (R Z2741 u55 55) u61 61),Z7338,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3876⟩,⟨⟨(R u7 Z723 7),Z5626,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1867,(R Z6694 u108 108),Z1867,Z1867⟩,⟨Z3115,(R Z7627 u108 108),Z3115,Z3115⟩,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1104,Z5838,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6913 u75 75) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3428,(R (R Z7851 u55 55) u108 108),Z3428,Z3428⟩,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5271,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 Z1581 87),Z6260,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2585,(R Z7196 u75 75),Z2585,Z2585⟩,Z3733⟩,⟨⟨(R u76 Z589 76),Z5513,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1759,Z6516,Z1759,Z1759⟩,⟨(R u126 Z2818 126),Z7386,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4083⟩,⟨⟨(R u65 Z840 65),(R Z5668 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1927,(R Z6758 u75 75),Z1927,Z1927⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7692 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4967⟩,⟨⟨Z1128,Z5976,Z1128,Z1128⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6960,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3472,(R (R Z5117 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5149 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1245 57),Z6022,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u110 110),(R Z7023 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3547⟩,⟨⟨(R u7 Z304 7),(R Z5333 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1653,Z6358,Z1653,Z1653⟩,⟨Z2649,(R Z7257 u75 75),Z2649,Z2649⟩,Z3786⟩,⟨⟨(R Z650 u69 69),Z5559,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1822,(R Z6600 u55 55),Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z7468,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z5734 u117 117),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R u7 Z1981 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3335,(R Z7749 u28 28),Z3335,Z3335⟩,Z5006⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z6082,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7091 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5359 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),Z6428,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),(R (R Z7288 u75 75) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3858⟩,⟨⟨(R Z700 u110 110),Z5600,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1838,(R Z6650 u55 55),Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7541,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4635 u117 117)⟩,⟨⟨(R u87 Z1060 87),Z5777,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6890,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3385,(R (R Z7793 u55 55) u108 108),Z3385,Z3385⟩,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z5247,Z87,Z87⟩,⟨Z1498,(R Z6178 u75 75),Z1498,Z1498⟩,⟨(R u121 Z2535 121),Z7161,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨(R u76 Z479 76),(R Z5392 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1744,Z6484,Z1744,Z1744⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7347,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3880⟩,⟨⟨(R Z779 u12 12),Z5636,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R Z6710 u55 55),Z1871,Z1871⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7639 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4935⟩,⟨⟨Z1110,(R Z5848 u117 117),Z1110,Z1110⟩,⟨Z2136,Z6923,Z2136,Z2136⟩,Z3445,(R (R Z5102 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1614,Z6304,Z1614,Z1614⟩,⟨Z2592,(R (R Z7211 u75 75) u108 108),Z2592,Z2592⟩,Z3739⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),Z5519,(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨Z1763,(R Z6529 u55 55),Z1763,Z1763⟩,⟨(R u56 Z2894 56),Z7405,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z6778 u55 55),Z1937,Z1937⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7704 u55 55),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,Z4972⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5986,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2254,Z6969,Z2254,Z2254⟩,Z3500,(R (R Z5122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),Z6032,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2403,(R Z7036 u55 55),Z2403,Z2403⟩,Z3566⟩,⟨⟨(R u7 Z336 7),(R Z5340 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1657,(R Z6386 u108 108),Z1657,Z1657⟩,⟨(R Z2661 u123 123),(R Z7262 u75 75),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3805⟩,⟨⟨Z654,Z5570,Z654,Z654⟩,⟨Z1826,Z6612,Z1826,Z1826⟩,⟨(R u121 Z2958 121),(R Z7478 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u91 Z958 91),(R Z5743 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),(R Z6855 u55 55),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,(R (R Z7758 u28 28) u55 55),Z3352,Z3352⟩,Z5019⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1439 76),(R Z6100 u55 55),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2490,Z7122,Z2490,Z2490⟩,Z3620⟩,⟨⟨(R u65 Z430 65),(R Z5366 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨Z2706,(R Z7306 u55 55),Z2706,Z2706⟩,Z3862⟩,⟨⟨(R Z704 u110 110),Z5606,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1850,Z6664,Z1850,Z1850⟩,⟨(R u57 Z3020 57),Z7572,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4715 u117 117)⟩,⟨⟨Z1079,Z5818,Z1079,Z1079⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,⟨Z3413,(R Z7833 u108 108),Z3413,Z3413⟩,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5258,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1536 126),(R Z6200 u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z7168 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5399 u90 90) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1751,(R Z6494 u28 28),Z1751,Z1751⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7364,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3885⟩,⟨⟨(R u76 Z797 76),Z5645,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1893,Z6718,Z1893,Z1893⟩,⟨(R u126 Z3197 126),(R Z7656 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4941 u90 90)⟩,⟨⟨Z1118,(R Z5950 u55 55),Z1118,Z1118⟩,⟨(R Z2159 u46 46),Z6934,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3452,(R (R Z5107 u20 20) u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5294 u117 117),Z269,Z269⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6320,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z7232 u75 75),Z2607,Z2607⟩,Z3756⟩,⟨⟨Z609,(R Z5528 u117 117),Z609,Z609⟩,⟨(R Z1787 u43 43),(R Z6542 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7419 u108 108),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z859,(R Z5703 u117 117),Z859,Z859⟩,⟨(R Z1949 u46 46),(R Z6802 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7712,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4977⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5994,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6978 u108 108),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z3506,(R (R Z5128 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5167 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1312 u28 28),Z6052,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2428 107),(R (R Z7049 u75 75) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3591⟩,⟨⟨(R u7 Z340 7),(R Z5345 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R (R Z7268 u75 75) u108 108),Z2666,Z2666⟩,Z3823⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5588,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1830,Z6622,Z1830,Z1830⟩,⟨(R u121 Z2962 121),(R Z7497 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4443⟩,⟨⟨Z1041,Z5762,Z1041,Z1041⟩,⟨(R u56 Z2038 56),(R Z6878 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3359,(R (R (R Z7765 u28 28) u55 55) u108 108),Z3359,Z3359⟩,Z5040⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5200 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6118,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7139,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3637⟩,⟨⟨Z459,(R Z5371 u90 90),Z459,Z459⟩,⟨Z1726,Z6450,Z1726,Z1726⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7328 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),Z5612,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,Z6680,Z1857,Z1857⟩,⟨(R Z3092 u64 64),Z7607,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z1098 u30 30),Z5826,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z6899,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R (R Z7839 u55 55) u108 108),Z3422,Z3422⟩,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5264 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1553,(R (R Z6232 u55 55) u75 75),Z1553,Z1553⟩,⟨Z2576,(R Z7182 u75 75),Z2576,Z2576⟩,Z3713⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5413 u90 90) u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1755,Z6506,Z1755,Z1755⟩,⟨(R u62 Z2790 62),Z7368,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4059 u90 90)⟩,⟨⟨Z811,Z5656,Z811,Z811⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6730 u55 55),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3203 126),(R Z7677 u55 55),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4946 u90 90)⟩,⟨⟨Z1124,(R Z5964 u75 75),Z1124,Z1124⟩,⟨(R Z2187 u110 110),Z6953,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3458,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5303 u117 117),Z291,Z291⟩,⟨Z1641,Z6332,Z1641,Z1641⟩,⟨Z2612,(R Z7241 u75 75),Z2612,Z2612⟩,Z3762⟩,⟨⟨Z623,Z5536,Z623,Z623⟩,⟨(R u107 Z1793 107),(R (R Z6568 u28 28) u55 55),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2936 57),(R Z7440 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z887 u20 20),Z5715,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,(R Z6825 u108 108),Z1957,Z1957⟩,⟨Z3321,(R Z7727 u108 108),Z3321,Z3321⟩,Z4983⟩,⟨⟨Z1182,Z6005,Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6996 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5142 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,(R Z6014 u108 108),Z1235,Z1235⟩,⟨Z2336,Z7010,Z2336,Z2336⟩,Z3533⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5329 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1650,Z6350,Z1650,Z1650⟩,⟨Z2642,(R (R Z7251 u28 28) u75 75),Z2642,Z2642⟩,Z3780⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5545,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,⟨(R u57 Z2946 57),(R Z7457 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5730,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R Z6841 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3326,(R (R Z7744 u28 28) u108 108),Z3326,Z3326⟩,Z4995⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6068,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2463,Z7076,Z2463,Z2463⟩,Z3613⟩,⟨⟨Z387,(R Z5353 u90 90),Z387,Z387⟩,⟨(R u65 Z1694 65),Z6422,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z7281 u75 75),Z2674,Z2674⟩,Z3830⟩,⟨⟨Z683,(R Z5594 u117 117),Z683,Z683⟩,⟨Z1835,(R Z6640 u108 108),Z1835,Z1835⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u87 Z1050 87),(R Z5770 u117 117),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2052,Z6887,Z2052,Z2052⟩,⟨Z3378,(R Z7783 u108 108),Z3378,Z3378⟩,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1495,Z6162,Z1495,Z1495⟩,⟨(R u57 Z2512 57),(R Z7154 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u76 Z470 76),(R Z5380 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1740,Z6470,Z1740,Z1740⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z7339 u108 108),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3877⟩,⟨⟨(R u7 Z725 7),(R Z5628 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u108 108),(R (R Z6698 u55 55) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7628 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z1106,(R Z5839 u117 117),Z1106,Z1106⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6916 u55 55) u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3430,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5273 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 (R u87 Z1584 87) 91),Z6269,(R u91 (R u87 Z1584 87) 91),(R u91 (R u87 Z1584 87) 91)⟩,⟨Z2586,(R (R Z7198 u75 75) u108 108),Z2586,Z2586⟩,Z3735⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),Z5515,(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨Z1760,(R Z6518 u108 108),Z1760,Z1760⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7391 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4091⟩,⟨⟨(R u65 Z843 65),Z5670,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z6760 u75 75) u108 108),Z1928,Z1928⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7693 u28 28) u108 108),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,Z4968⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5978,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6963,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3489,(R (R Z5119 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5150 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6024,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2345 u110 110),Z7025,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3548⟩,⟨⟨(R u7 Z311 7),(R Z5334 u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1654,Z6370,Z1654,Z1654⟩,⟨Z2655,(R Z7258 u75 75),Z2655,Z2655⟩,Z3789⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5560,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1823,Z6602,Z1823,Z1823⟩,⟨(R u121 Z2951 121),(R Z7470 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4371⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5736,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1984 7),(R (R Z6847 u28 28) u55 55),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3337,(R (R Z7750 u28 28) u108 108),Z3337,Z3337⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5181 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z6092,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7101,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3617⟩,⟨⟨(R u1 Z405 1),(R Z5361 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1701 65),Z6430,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,(R (R (R Z7289 u55 55) u75 75) u108 108),Z2694,Z2694⟩,Z3859⟩,⟨⟨(R Z701 u110 110),Z5601,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1845,(R Z6652 u55 55),Z1845,Z1845⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7552,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4651⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5779 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6891 u28 28),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3386,(R Z7796 u55 55),Z3386,Z3386⟩,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5251,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1499,(R Z6184 u75 75),Z1499,Z1499⟩,⟨(R u121 Z2541 121),(R Z7163 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨(R u76 Z481 76),(R (R Z5393 u90 90) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1746,Z6486,Z1746,Z1746⟩,⟨(R u62 Z2777 62),(R Z7349 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩,⟨⟨(R Z780 u12 12),Z5638,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,(R Z6712 u55 55),Z1879,Z1879⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7642 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4938 u90 90)⟩,⟨⟨Z1113,Z5855,Z1113,Z1113⟩,⟨Z2140,Z6926,Z2140,Z2140⟩,Z3446,(R (R Z5103 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5288 u117 117),Z247,Z247⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6308,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z7213 u75 75),Z2596,Z2596⟩,Z3741⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5522,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1764,(R Z6530 u55 55),Z1764,Z1764⟩,⟨(R u56 Z2897 56),(R Z7407 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1943,Z6787,Z1943,Z1943⟩,⟨(R u126 Z3302 126),Z7706,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4973⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5988,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2256,(R Z6972 u28 28),Z2256,Z2256⟩,Z3501,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5155 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),Z6040,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2404 63),(R Z7042 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3569⟩,⟨⟨(R u7 Z337 7),(R Z5341 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1658,Z6394,Z1658,Z1658⟩,⟨(R Z2663 u123 123),(R Z7263 u75 75),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3806⟩,⟨⟨Z657,Z5579,Z657,Z657⟩,⟨Z1827,(R Z6614 u108 108),Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R Z7484 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4413⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5745,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u7 Z1995 7),(R Z6859 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R (R Z7759 u28 28) u108 108),Z3353,Z3353⟩,Z5029⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5196 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1461,Z6108,Z1461,Z1461⟩,⟨Z2500,(R Z7124 u108 108),Z2500,Z2500⟩,Z3632⟩,⟨⟨(R Z436 u75 75),(R Z5367 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1718,Z6442,Z1718,Z1718⟩,⟨(R (R Z2714 u84 84) u120 120),Z7314,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3863⟩,⟨⟨(R u7 Z707 7),Z5609,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1851,Z6666,Z1851,Z1851⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7582,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z1082,(R Z5819 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7835,Z3415,Z3415⟩,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5260,Z141,Z141⟩,⟨(R u126 Z1541 126),(R Z6212 u75 75),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),(R (R Z7169 u55 55) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3708⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5401 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1752,Z6500,Z1752,Z1752⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7365,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3886⟩,⟨⟨Z800,(R Z5648 u117 117),Z800,Z800⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R u126 Z3199 126),Z7661,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4942 u90 90)⟩,⟨⟨Z1119,Z5954,Z1119,Z1119⟩,⟨(R Z2161 u46 46),Z6940,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3454,(R (R Z5108 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,Z5296,Z270,Z270⟩,⟨Z1634,Z6324,Z1634,Z1634⟩,⟨Z2608,(R (R Z7234 u75 75) u108 108),Z2608,Z2608⟩,Z3757⟩,⟨⟨Z615,Z5530,Z615,Z615⟩,⟨Z1788,(R Z6546 u28 28),Z1788,Z1788⟩,⟨(R (R u56 Z2904 56) u64 64),Z7428,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z864,Z5709,Z864,Z864⟩,⟨(R Z1950 u46 46),Z6804,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3317,(R Z7717 u55 55),Z3317,Z3317⟩,Z4979⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5996,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6986,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3517,(R (R Z5131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6056,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7052 u55 55) u75 75),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3593⟩,⟨⟨(R u7 Z341 7),(R Z5346 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1668 1),Z6406,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2667 56),(R (R Z7271 u55 55) u75 75),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3826⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5590,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,(R Z6626 u55 55),Z1831,Z1831⟩,⟨(R u121 Z2963 121),(R Z7502 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R Z1044 u23 23),Z5763,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2041,(R Z6879 u108 108),Z2041,Z2041⟩,⟨Z3372,Z7770,Z3372,Z3372⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5201 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6126,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),Z7143,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3641⟩,⟨⟨(R Z461 u12 12),(R Z5374 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1729,Z6452,Z1729,Z1729⟩,⟨Z2726,(R Z7331 u55 55),Z2726,Z2726⟩,Z3873⟩,⟨⟨(R u7 Z719 7),(R Z5613 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1860,Z6682,Z1860,Z1860⟩,⟨(R (R Z3093 u28 28) u64 64),Z7618,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R Z1100 u30 30),(R Z5828 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6900 u55 55),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R (R Z7845 u55 55) u108 108),Z3424,Z3424⟩,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5266,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u63 Z1557 63),Z6236,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2579,(R (R Z7184 u75 75) u108 108),Z2579,Z2579⟩,Z3715⟩,⟨⟨(R u76 Z583 76),Z5509,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1756,Z6508,Z1756,Z1756⟩,⟨(R u62 Z2792 62),Z7377,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4067⟩,⟨⟨(R u1 Z814 1),(R Z5659 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6742,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z3204 126),(R Z7682 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4947 u90 90)⟩,⟨⟨Z1125,Z5970,Z1125,Z1125⟩,⟨(R (R Z2188 u108 108) u110 110),Z6954,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3469,(R (R Z5113 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,Z5305,Z292,Z292⟩,⟨Z1642,(R Z6333 u108 108),Z1642,Z1642⟩,⟨Z2613,(R Z7242 u75 75),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z625,(R Z5538 u117 117),Z625,Z625⟩,⟨(R u107 Z1799 107),Z6572,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2939 57),(R Z7443 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4199⟩,⟨⟨Z897,Z5725,Z897,Z897⟩,⟨Z1963,(R Z6828 u55 55),Z1963,Z1963⟩,⟨Z3322,(R (R Z7729 u55 55) u108 108),Z3322,Z3322⟩,Z4985⟩,⟨⟨(R u56 Z1197 56),Z6006,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6997 u28 28) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524,(R (R Z5136 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25015 ok25015)
