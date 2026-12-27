import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s18677 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123151745450056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 66526963769429) (lf 3473749) (lf 1117015860944044056)) (node (node (lf 53328528777241) (lf 1026940568519524438) (lf 53328528777241) (lf 53328528777241)) (lf 13134604255219359170596) (lf 3416479) (lf 94563637559340)) (node (node (lf 16644571321) (lf 101166478606348) (lf 16644571321) (lf 16644571321)) (lf 2007251) (lf 105558753935371) (lf 105558888153140)) (node (node (lf 58829979607107) (lf 972862187813208090) (lf 58829979607107) (lf 58829979607107)) (lf 3244315) (lf 981879282806915096) (lf 1026922976333430842))) (node (node (node (lf 29139004497941) (lf 1026943867054456904) (lf 29139004497941) (lf 29139004497941)) (lf 12765696389844702937114) (lf 3375457) (lf 981870486713958428)) (node (node (lf 7046832165) (lf 9150593986731289870426) (lf 7046832165) (lf 7046832165)) (lf 7047274597) (lf 136347495104519) (lf 8412580083304722071596)) (node (node (lf 12685107357) (lf 127550328324116) (lf 12685107357) (lf 12685107357)) (lf 991351) (lf 112157300195339) (lf 1008918473160097844)) (node (node (lf 129757137707210) (lf 127550328700964) (lf 129757137707210) (lf 129757137707210)) (lf 3375405) (lf 102259413696536) (lf 9150620990736868098106))) (node (node (node (lf 50031738724379) (lf 112157300277324) (lf 50031738724379) (lf 50031738724379)) (lf 14832738461) (lf 3539303) (lf 85767678918684)) (node (node (lf 26941055082509) (lf 909811795379175450) (lf 26941055082509) (lf 26941055082509)) (lf 13355992209000575549514) (lf 918828887084204043) (lf 9150503889449974857772)) (node (node (lf 175926223028256) (lf 127550328455188) (lf 175926223028256) (lf 175926223028256)) (lf 1007723) (lf 1026940568519524363) (lf 136347495612468)) (node (node (lf 6510223433) (lf 118753161953318) (lf 6510223433) (lf 6510223433)) (lf 3506487) (lf 5637734424) (lf 981890277923520576))) (node (node (node (lf 1279039888305635340) (lf 7114244180) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1585320401457315872) (lf 3391859) (lf 1008892084881113116)) (node (node (lf 401453) (lf 111055640625164) (lf 401453) (lf 401453)) (lf 202317119488048) (lf 5771788299) (lf 8412724198492798189612)) (node (node (lf 98530627489893313900199942) (lf 5369020438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260675) (lf 774704900767711256) (lf 864793388808405050)) (node (node (lf 52232641372183) (lf 118753162035248) (lf 52232641372183) (lf 52232641372183)) (lf 3211591) (lf 119852807913496) (lf 9150566950839874437184)))) (node (node (node (node (lf 221195) (lf 136347495596104) (lf 221195) (lf 221195)) (lf 66526426865689) (lf 3408215) (lf 136347495776280)) (node (node (lf 10625756950164884652056) (lf 1026943867054456918) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 134155989721314) (lf 3539325) (lf 1116987273641361452)) (node (node (lf 1531963) (lf 111063023042572) (lf 1531963) (lf 1531963)) (lf 2023603) (lf 5637734407) (lf 1116998268757737524)) (node (node (lf 14631403723) (lf 1044919782924927002) (lf 14631403723) (lf 14631403723)) (lf 3440925) (lf 102258474123288) (lf 1026922976333447226))) (node (node (node (lf 10182836931263069331474) (lf 1035953265466703944) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 122610245066907) (lf 3514795) (lf 85769020932124)) (node (node (lf 58827831877675) (lf 1117012562409242714) (lf 58827831877675) (lf 58827831877675)) (lf 7047274569) (lf 837755296490422283) (lf 918828887084433452)) (node (node (lf 1564735) (lf 972862187813158932) (lf 1564735) (lf 1564735)) (lf 2040055) (lf 119852807913483) (lf 5772050484)) (node (node (lf 15839494349) (lf 118753162035236) (lf 15839494349) (lf 15839494349)) (lf 3506477) (lf 981886979388424216) (lf 105558888218688))) (node (node (node (lf 85232590831888008332066826) (lf 981896876067078220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 53332690034767) (lf 3457387) (lf 1116978477548503068)) (node (node (lf 1351104630041640972) (lf 12349038640) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15906676941) (lf 1008900880973791243) (lf 1026915279752036396)) (node (node (lf 12953567420) (lf 111063023042580) (lf 12953567420) (lf 12953567420)) (lf 1941725) (lf 1117012562409111563) (lf 119853881704500)) (node (node (lf 6107603027) (lf 909820588183650346) (lf 6107603027) (lf 6107603027)) (lf 3440955) (lf 125351037042712) (lf 105560230494272))) (node (node (node (lf 14765236378) (lf 1035947767908483156) (lf 14765236378) (lf 14765236378)) (lf 15101313244) (lf 3252619) (lf 8265123215508996046876)) (node (node (lf 434227) (lf 765696601867108364) (lf 434227) (lf 434227)) (lf 1007735) (lf 126450682724363) (lf 9150620983040286703660)) (node (node (lf 57729259987013) (lf 12348424214) (lf 57729259987013) (lf 57729259987013)) (lf 3514795) (lf 918820090991050776) (lf 102260219117626)) (node (node (lf 1777753) (lf 111063023091786) (lf 1777753) (lf 1777753)) (lf 3342667) (lf 7114227736) (lf 9150620994035402981440)))) (node (node (node (node (lf 1206988891270258698) (lf 126450683002952) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 66526426767385) (lf 3359067) (lf 8412490002516081475612)) (node (node (lf 3557138469) (lf 1035953265466703958) (lf 3557138469) (lf 3557138469)) (lf 108203214782563847118798918) (lf 102258473893895) (lf 837764095804915756)) (node (node (lf 11585104749883086422042) (lf 127550328700940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 958565) (lf 125351037042695) (lf 119852807815220)) (node (node (lf 44535388921869) (lf 999917870841004064) (lf 44535388921869) (lf 44535388921869)) (lf 3178785) (lf 5637570584) (lf 981886980462428218))) (node (node (node (lf 18143619768341) (lf 1117019159478976584) (lf 18143619768341) (lf 18143619768341)) (lf 999920078253801626) (lf 3424613) (lf 8412553052910864777244)) (node (node (lf 1409195) (lf 1117015860944126048) (lf 1409195) (lf 1409195)) (lf 8121032805) (lf 85767678558219) (lf 1008900880974020652)) (node (node (lf 4362592303) (lf 5368971284) (lf 4362592303) (lf 4362592303)) (lf 13872496543863466164312) (lf 136347495596039) (lf 126450682986548)) (node (node (lf 7449747535) (lf 12348588070) (lf 7449747535) (lf 7449747535)) (lf 3424565) (lf 102261695397912) (lf 105560230395968))) (node (node (node (lf 14631256219) (lf 9150593979034708475980) (lf 14631256219) (lf 14631256219)) (lf 15101321435) (lf 3375473) (lf 9150503880653881835548)) (node (node (lf 15839109290) (lf 118759604838488) (lf 15839109290) (lf 15839109290)) (lf 1957999) (lf 1116987273641295879) (lf 1008900880974135340)) (node (node (lf 55530505150531) (lf 5369266196) (lf 55530505150531) (lf 55530505150531)) (lf 16577716415) (lf 1117015860944044043) (lf 123152416636980)) (node (node (lf 6107586627) (lf 127555697705008) (lf 6107586627) (lf 6107586627)) (lf 3350935) (lf 112155823800344) (lf 1026926274868330560))) (node (node (node (lf 14765490333) (lf 1035951066443415636) (lf 14765490333) (lf 14765490333)) (lf 7181475939) (lf 3449251) (lf 9150593952646429409308)) (node (node (lf 1387172460461703204) (lf 84667764260876) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1007715) (lf 102259413696523) (lf 102260219002932)) (node (node (lf 57730333745221) (lf 118753161936918) (lf 57730333745221) (lf 57730333745221)) (lf 3195149) (lf 1026906483658555416) (lf 1035930175722291258)) (node (lf 48934106603545) (lf 3457357) (lf 125351037157400) (lf 981896874993221704)))) (node (node (node (node (lf 1812111379) (lf 1026940568519524424) (lf 1812111379) (lf 1812111379)) (lf 2031833) (lf 3490139) (lf 85766739230748)) (node (node (lf 319523) (lf 136347495776342) (lf 319523) (lf 319523)) (lf 135255501365474) (lf 5637341195) (lf 864785692092792876)) (node (node (lf 855787295844155546) (lf 2550317076) (lf 855787295844155546) (lf 855787295844155546)) (lf 2007269) (lf 136347495497739) (lf 7114129460)) (node (node (lf 12248998395249496195084) (lf 118753161773092) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3522857) (lf 125351036878872) (lf 1008908578226700346))) (node (node (node (lf 1261056275853262868) (lf 1026932871938080844) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 14832853197) (lf 3359079) (lf 864776896133988380)) (node (node (lf 1417261) (lf 134703731400778) (lf 1417261) (lf 1417261)) (lf 860233) (lf 1116978477548142603) (lf 1116987273641525292)) (node (node (lf 12886466746) (lf 118753161674772) (lf 12886466746) (lf 12886466746)) (lf 136904835801273) (lf 125351037157387) (lf 123151745466420)) (node (node (lf 7449862223) (lf 122058139484198) (lf 7449862223) (lf 7449862223)) (lf 3359031) (lf 981890277923356696) (lf 8486421113790339317824))) (node (node (node (lf 15944730714125) (lf 119852807929940) (lf 15944730714125) (lf 15944730714125)) (lf 53332690018337) (lf 3482023) (lf 1026906483659014172)) (node (node (lf 4228259887) (lf 2550300684) (lf 4228259887) (lf 4228259887)) (lf 7449747505) (lf 4832264199) (lf 8265123224305089069100)) (node (node (lf 55531042054213) (lf 2550398998) (lf 55531042054213) (lf 55531042054213)) (lf 16510599358) (lf 1117018059967332363) (lf 1117018059967332404)) (node (node (lf 12544308436063486623764) (lf 127550328700976) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3506497) (lf 1035940071326973976) (lf 8265123235300205346880))) (node (node (node (lf 2080595991) (lf 1117018059967332436) (lf 2080595991) (lf 2080595991)) (lf 1876069) (lf 3187075) (lf 1116978477548781596)) (node (node (lf 1396180759832051750) (lf 5368971276) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 811059) (lf 1026922976333217803) (lf 1116994970222805044)) (node (node (lf 50033081294923) (lf 999917870841004054) (lf 50033081294923) (lf 50033081294923)) (lf 3227927) (lf 94561490010136) (lf 9150503897146556252218)) (node (lf 66526426882121) (lf 3244369) (lf 1026940568519524376) (lf 112157300195400))))) (node (node (node (node (node (lf 188423) (lf 125351037141064) (lf 188423) (lf 188423)) (lf 53332287332377) (lf 3490133) (lf 125351439925272)) (node (node (lf 53330676293661) (lf 1035947767908483158) (lf 53330676293661) (lf 53330676293661)) (lf 13134604253569890156580) (lf 3441021) (lf 981879282806980652)) (node (node (lf 2031801) (lf 909820588183601164) (lf 2031801) (lf 2031801)) (lf 2007219) (lf 1026926274868150283) (lf 981890277923356724)) (node (node (lf 99739700883462732043010058) (lf 84665616875546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3277083) (lf 1026915279751708696) (lf 102261695610938))) (node (node (node (lf 46731190542357) (lf 1035951066443415624) (lf 46731190542357) (lf 46731190542357)) (lf 12765696388194831515674) (lf 3408225) (lf 1008892084880834588)) (node (node (lf 1333122667527847972) (lf 1026940568922259546) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 8121032807) (lf 136347495104523) (lf 8486367059599694495788)) (node (node (lf 12953559213) (lf 84666958954516) (lf 12953559213) (lf 12953559213)) (lf 7986798679) (lf 1117004865827602439) (lf 1026932871938015284)) (node (node (lf 14765629642) (lf 5369282596) (lf 14765629642) (lf 14765629642)) (lf 3391789) (lf 918836583665713176) (lf 1116994970223198266))) (node (node (node (lf 50031738740763) (lf 1117004865827684428) (lf 50031738740763) (lf 50031738740763)) (lf 1008927827197264028) (lf 3359083) (lf 981870486714122268)) (node (node (lf 11068262641749675245580) (lf 1103500666297057306) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 13355992209000575549482) (lf 94563637493771) (lf 94563772039212)) (node (node (lf 175926222913568) (lf 118753161773076) (lf 175926222913568) (lf 175926222913568)) (lf 1007707) (lf 1035947767908483083) (lf 1008926169741606964)) (node (node (lf 12396644407632502292552) (lf 127550328717350) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3522871) (lf 5771952152) (lf 1008911876090396736))) (node (node (node (lf 1279038238836817932) (lf 136347495612500) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1585320401457250336) (lf 3424627) (lf 1026906483659030556)) (node (node (lf 4362477613) (lf 5368872972) (lf 4362477613) (lf 4362477613)) (lf 958563) (lf 119852807651335) (lf 1008900881645305900)) (node (node (lf 98531217785703672605851654) (lf 118753161691158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3326211) (lf 85765396856856) (lf 8265006138411358617658)) (node (node (lf 103367511432038939215151174) (lf 127550328799280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227975) (lf 123151745450008) (lf 1008911876761583680)))) (node (node (node (node (lf 352267) (lf 119852807929928) (lf 352267) (lf 352267)) (lf 66526963769417) (lf 3424599) (lf 774704901304713244)) (node (node (lf 2885984291) (lf 1035951066443415638) (lf 2885984291) (lf 2885984291)) (lf 134156258156770) (lf 3383707) (lf 837764093523214380)) (node (node (lf 11585104751532957909034) (lf 12348686348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1728691) (lf 5637734411) (lf 112155286896692)) (node (node (lf 1786059) (lf 12348342304) (lf 1786059) (lf 1786059)) (lf 3473693) (lf 105557411659800) (lf 1035930175722405946))) (node (node (node (lf 5838675991) (lf 125351439925320) (lf 5838675991) (lf 5838675991)) (lf 122610245001371) (lf 3539297) (lf 1116978477548339228)) (node (node (lf 58827831894059) (lf 1026943867457142880) (lf 58827831894059) (lf 58827831894059)) (lf 8121032805) (lf 864776894657298443) (lf 94563637723180)) (node (node (lf 4362592315) (lf 12348293140) (lf 4362592315) (lf 4362592315)) (lf 16712130791) (lf 125351037141003) (lf 119852807913524)) (node (node (lf 5436465227) (lf 127550328799268) (lf 5436465227) (lf 5436465227)) (lf 3522861) (lf 1008908577555300376) (lf 981890277923422272))) (node (node (node (lf 120409073885339) (lf 9150566957436944203852) (lf 120409073885339) (lf 120409073885339)) (lf 53332690034719) (lf 3506539) (lf 918820091528314908)) (node (node (lf 1351106279510409228) (lf 8254963760) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 15906676909) (lf 1026915279751708683) (lf 94565114216492)) (node (node (lf 12953551032) (lf 12348686356) (lf 12953551032) (lf 12953551032)) (lf 1941693) (lf 1026943867054456843) (lf 1117012562409111604)) (node (node (lf 5704933443) (lf 111063023042608) (lf 5704933443) (lf 5704933443)) (lf 3473723) (lf 126450682888216) (lf 1116998268757901376))) (node (node (node (lf 120958896808090) (lf 119853881704532) (lf 120958896808090) (lf 120958896808090)) (lf 15101296856) (lf 3375481) (lf 981870487788011548)) (node (node (lf 3959857203) (lf 84666958954508) (lf 3959857203) (lf 3959857203)) (lf 974947) (lf 7113965579) (lf 1116987273641803820)) (node (node (lf 57729796874311) (lf 12348588054) (lf 57729796874311) (lf 57729796874311)) (lf 3547567) (lf 85767544340504) (lf 102260353335354)) (node (node (lf 53332287348821) (lf 118753161953348) (lf 53332287348821) (lf 53332287348821)) (lf 3375437) (lf 136347495596056) (lf 1116998268758081600)))) (node (node (node (node (lf 1207006483456303114) (lf 7114244168) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 16644833497) (lf 3391835) (lf 774704904928591900)) (node (node (lf 6778363941) (lf 1117018059967332438) (lf 6778363941) (lf 6778363941)) (lf 108203214782563847118798886) (lf 102258473893899) (lf 9150422824656682041388)) (node (node (lf 105015911211163) (lf 5369282572) (lf 105015911211163) (lf 105015911211163)) (lf 958549) (lf 125351037042699) (lf 123151745351732)) (node (node (lf 42336231399437) (lf 12348342308) (lf 42336231399437) (lf 42336231399437)) (lf 3277089) (lf 5771788312) (lf 9150566947541339553850))) (node (node (node (lf 48929945346069) (lf 136347495776328) (lf 48929945346069) (lf 48929945346069)) (lf 990912328639266970) (lf 3457381) (lf 9150422815860589019164)) (node (node (lf 12483657899) (lf 9150621013826612281444) (lf 12483657899) (lf 12483657899)) (lf 7047258185) (lf 981870486713761803) (lf 1026915279751938092)) (node (node (lf 4362592287) (lf 118753161642004) (lf 4362592287) (lf 4362592287)) (lf 1693419988264583272) (lf 136347495596043) (lf 7114227764)) (node (node (lf 6375989323) (lf 12348604454) (lf 6375989323) (lf 6375989323)) (lf 3473717) (lf 1116994970222805016) (lf 1116998268757803072))) (node (node (node (lf 1286173) (lf 9150611993433217990732) (lf 1286173) (lf 1286173)) (lf 15034212570) (lf 3408241) (lf 85767679016988)) (node (node (lf 129754989961386) (lf 134705745166440) (lf 129754989961386) (lf 129754989961386)) (lf 7449960551) (lf 1116987273641295883) (lf 1026915279752052780)) (node (node (lf 55531042021443) (lf 118753161936916) (lf 55531042021443) (lf 55531042021443)) (lf 16040845503) (lf 1035953265466703883) (lf 1117015860944044084)) (node (node (lf 6107586579) (lf 4698177584) (lf 6107586579) (lf 6107586579)) (lf 3375425) (lf 981896874993221656) (lf 1035933474257289280))) (node (node (node (lf 2214846491) (lf 123152416637012) (lf 2214846491) (lf 2214846491)) (lf 7181492323) (lf 3473785) (lf 1026906484061798428)) (node (node (lf 1387172460461703188) (lf 972862187813158924) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1007699) (lf 918836583665713163) (lf 1008908577555300404)) (node (node (lf 57730333810761) (lf 127550328700950) (lf 57730333810761) (lf 57730333810761)) (lf 3162383) (lf 1035913683047514136) (lf 102261695512634)) (node (lf 53332287348809) (lf 3490125) (lf 126450683002904) (lf 1008918473160097864)))) (node (node (node (node (lf 3422724115) (lf 1035947767908483144) (lf 3422724115) (lf 3422724115)) (lf 1794139) (lf 3539291) (lf 918820090991247388)) (node (node (lf 385063) (lf 8412724223781565628506) (lf 385063) (lf 385063)) (lf 1908841) (lf 119852807421963) (lf 864785692227010604)) (node (node (lf 846779546229620890) (lf 3221405716) (lf 846779546229620890) (lf 846779546229620890)) (lf 2023543) (lf 112155958018059) (lf 136347495497780)) (node (node (lf 1495239061920104460) (lf 127550328537124) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3195179) (lf 126450682724376) (lf 9150593969139103825978))) (node (node (node (lf 1261056276323049492) (lf 112157300260940) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 14832853149) (lf 3408231) (lf 8043645193033766928412)) (node (node (lf 26941055131685) (lf 16441966612) (lf 26941055131685) (lf 26941055131685)) (lf 136904835916005) (lf 94561490010123) (lf 8265060173910305767468)) (node (node (lf 1581121) (lf 4563714068) (lf 1581121) (lf 1581121)) (lf 1121531563521933528) (lf 126450683002891) (lf 125351037157428)) (node (node (lf 53331750395977) (lf 130854232637478) (lf 53331750395977) (lf 53331750395977)) (lf 3408183) (lf 105560230330392) (lf 918839884214009920))) (node (node (node (lf 18143888187405) (lf 123151745466452) (lf 18143888187405) (lf 18143888187405)) (lf 53332689952801) (lf 3506545) (lf 1035913683047972892)) (node (node (lf 7449485359) (lf 3221389324) (lf 7449485359) (lf 7449485359)) (lf 202317522337872) (lf 4832264203) (lf 8486484153190006341676)) (node (node (lf 55531042086981) (lf 118753161674774) (lf 55531042086981) (lf 55531042086981)) (lf 15973728446) (lf 126450951569419) (lf 1117019159478976564)) (node (node (lf 12544308434414017740820) (lf 5369282608) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522881) (lf 112157300195352) (lf 8412697187890150195264))) (node (node (node (lf 4228112411) (lf 1117019159478976596) (lf 4228112411) (lf 4228112411)) (lf 57731139264581) (lf 3219847) (lf 837764092583641132)) (node (node (lf 1396180759832051734) (lf 118753161641996) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 679987) (lf 1035930175722176523) (lf 105557948629044)) (node (node (lf 58829174317131) (lf 84666959003674) (lf 58829174317131) (lf 58829174317131)) (lf 3375385) (lf 837764092583575576) (lf 102260353433658)) (node (lf 48934106505241) (lf 3375445) (lf 1035947767908483096) (lf 1117004865827602504))))) (node (node (node (node (node (lf 581639) (lf 126450682986568) (lf 581639) (lf 581639)) (lf 66526426865737) (lf 3539285) (lf 1117018059967332376)) (node (node (lf 53330676293657) (lf 119853881704534) (lf 53330676293657) (lf 53330676293657)) (lf 13134604255219358924836) (lf 3473789) (lf 1008900880973856812)) (node (node (lf 16644571321) (lf 12348424204) (lf 16644571321) (lf 16644571321)) (lf 2023651) (lf 1035933474257109003) (lf 1008911876090232884)) (node (node (lf 14631403723) (lf 84667093270554) (lf 14631403723) (lf 14631403723)) (lf 3375389) (lf 94565113888792) (lf 1116994970223018042))) (node (node (node (lf 46732801155093) (lf 123152416637000) (lf 46732801155093) (lf 46732801155093)) (lf 122610379350219) (lf 3440993) (lf 1026906483658752028)) (node (node (lf 162734700625956) (lf 9150612001129799385178) (lf 162734700625956) (lf 162734700625956)) (lf 7047274569) (lf 774704900767711243) (lf 864785693569187884)) (node (node (lf 12953559197) (lf 84667093172244) (lf 12953559197) (lf 12953559197)) (lf 974951) (lf 1117004865827602443) (lf 112157300195380)) (node (node (lf 15839371466) (lf 118753161953316) (lf 15839371466) (lf 15839371466)) (lf 3440941) (lf 102260219002904) (lf 918839882200711232))) (node (node (node (lf 50031738707987) (lf 8265123241897275113548) (lf 50031738707987) (lf 50031738707987)) (lf 1826911) (lf 3391851) (lf 1026906483658915868)) (node (node (lf 1351106279510458404) (lf 93466340753450) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 13355992209000575352874) (lf 94563771711499) (lf 981879282807242796)) (node (node (lf 106115691421881) (lf 12348588052) (lf 106115691421881) (lf 106115691421881)) (lf 1007675) (lf 119853881704459) (lf 1026940568519524404)) (node (node (lf 1728595) (lf 118753162035238) (lf 1728595) (lf 1728595)) (lf 3359035) (lf 119852807815192) (lf 1026926274868314176))) (node (node (node (lf 1279039888305586188) (lf 1008926169741606996) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1585320401054597152) (lf 3473779) (lf 1035913683047989276)) (node (node (lf 532529) (lf 118753161543692) (lf 532529) (lf 532529)) (lf 958547) (lf 119852807651339) (lf 9150593961442522431532)) (node (node (lf 44535120453701) (lf 93461709930518) (lf 44535120453701) (lf 44535120453701)) (lf 3449251) (lf 837755296490422296) (lf 9150449853951027707962)) (node (node (lf 103367511432038939215151126) (lf 111063023042628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342663) (lf 125351037141016) (lf 9150593972437638709312)))) (node (node (node (node (lf 614411) (lf 123151745466440) (lf 614411) (lf 614411)) (lf 53332287234073) (lf 3473751) (lf 7527046286976412385308)) (node (node (lf 6644129827) (lf 123152416637014) (lf 6644129827) (lf 6644129827)) (lf 134156258181349) (lf 85763786211339) (lf 8264979109117012951084)) (node (node (lf 11585104751532957909018) (lf 4698177548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2007157) (lf 123151745351687) (lf 5637734452)) (node (node (lf 1679437) (lf 118753161936928) (lf 1679437) (lf 1679437)) (lf 3490077) (lf 4832264216) (lf 1116994970223034426))) (node (node (node (lf 5838659603) (lf 1117018059967332424) (lf 5838659603) (lf 5838659603)) (lf 999920078253867210) (lf 3375461) (lf 837755297430192156)) (node (node (lf 58827831861283) (lf 9150612004428334268512) (lf 58827831861283) (lf 58827831861283)) (lf 7047258185) (lf 918820090991050763) (lf 94563771940908)) (node (node (lf 35738356244527) (lf 4563664916) (lf 35738356244527) (lf 35738356244527)) (lf 2023655) (lf 126450682986507) (lf 123151745450036)) (node (node (lf 5436465223) (lf 12348424230) (lf 5436465223) (lf 5436465223)) (lf 3375413) (lf 1026922976333217816) (lf 1008911876090298432))) (node (node (node (lf 14631010459) (lf 8486511192379956658252) (lf 14631010459) (lf 14631010459)) (lf 53332690001999) (lf 3539307) (lf 8486421093999130017820)) (node (node (lf 12617883818) (lf 8255045680) (lf 12617883818) (lf 12617883818)) (lf 15906480301) (lf 1035922479140667403) (lf 1116987273641623596)) (node (node (lf 4765294659) (lf 118759604551700) (lf 4765294659) (lf 4765294659)) (lf 1810621) (lf 1035951066443415563) (lf 1026943867054456884)) (node (node (lf 5704933395) (lf 12348686384) (lf 5704933395) (lf 5704933395)) (lf 3506491) (lf 7114129432) (lf 981890277923536960))) (node (node (node (lf 120958896808090) (lf 1117012562409111636) (lf 120958896808090) (lf 120958896808090)) (lf 1859683) (lf 3408249) (lf 9150566931048665137180)) (node (node (lf 483379) (lf 84667093172236) (lf 483379) (lf 483379)) (lf 974931) (lf 136347495333895) (lf 102259413696564)) (node (node (lf 48933703852101) (lf 118759604551702) (lf 48933703852101) (lf 48933703852101)) (lf 3383707) (lf 85767678558232) (lf 981886979388538938)) (node (node (lf 48934106603593) (lf 118753162035268) (lf 48934106603593) (lf 48934106603593)) (lf 3391821) (lf 119852807929880) (lf 112155823800392)))) (node (node (node (node (lf 1207006484530044938) (lf 136347495612488) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 1835225) (lf 3440987) (lf 9150359765465805717532)) (node (node (lf 6778429477) (lf 126450951569494) (lf 6778429477) (lf 6778429477)) (lf 108203214782563847118569510) (lf 105557411430411) (lf 864785691287486508)) (node (node (lf 855787295844221098) (lf 127550328717324) (lf 855787295844221098) (lf 855787295844221098)) (lf 958517) (lf 7114129419) (lf 125351037042740)) (node (node (lf 44535388872717) (lf 101166478606372) (lf 44535388872717) (lf 44535388872717)) (lf 3408169) (lf 119852807651352) (lf 8412724206189379584058))) (node (node (node (lf 48930482233365) (lf 981896874993287244) (lf 48930482233365) (lf 48930482233365)) (lf 999919527894007962) (lf 3506533) (lf 864776895194464284)) (node (node (lf 12483657899) (lf 1117018059967381604) (lf 12483657899) (lf 12483657899)) (lf 8121032777) (lf 1008892084880637963) (lf 1035922479140896812)) (node (node (lf 4228341807) (lf 4563697684) (lf 4228341807) (lf 4228341807)) (lf 1693419988264583256) (lf 119852807929867) (lf 136347495596084)) (node (node (lf 7449731147) (lf 111063023042598) (lf 7449731147) (lf 7449731147)) (lf 3506485) (lf 105557948629016) (lf 918839882737614912))) (node (node (node (lf 18143888236565) (lf 9150621000632472748108) (lf 18143888236565) (lf 18143888236565)) (lf 1843297) (lf 3441009) (lf 981870486714220572)) (node (node (lf 15839232173) (lf 111058526797898) (lf 15839232173) (lf 15839232173)) (lf 1958118) (lf 102258474123275) (lf 1035922479141011500)) (node (node (lf 46734412161093) (lf 111056043720724) (lf 46734412161093) (lf 46734412161093)) (lf 16510730462) (lf 125351439925259) (lf 1035953265466703924)) (node (node (lf 48933972254741) (lf 111055641018416) (lf 48933972254741) (lf 48933972254741)) (lf 3408193) (lf 1008918473160097816) (lf 105560230510656))) (node (node (node (lf 4228128799) (lf 1117015860944044116) (lf 4228128799) (lf 4228128799)) (lf 7181459523) (lf 3506553) (lf 9150611967044938924060)) (node (node (lf 11363716796102272647188) (lf 4563664908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1007667) (lf 102260219002891) (lf 1026922976333217844)) (node (node (lf 99135754527527676485877828) (lf 118753161953302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3211535) (lf 85769020735512) (lf 1116994970222919738)) (node (lf 66526963769431) (lf 3178833) (lf 136347495612440) (lf 1026932871938015304)))) (node (node (node (node (lf 1812127763) (lf 119853881704520) (lf 1812127763) (lf 1812127763)) (lf 12765696389844703002698) (lf 3211615) (lf 85767544537116)) (node (node (lf 843815) (lf 8486511200076538052698) (lf 843815) (lf 843815)) (lf 7047274597) (lf 123151744958475) (lf 8043645201829859950636)) (node (node (lf 12953559227) (lf 5368889364) (lf 12953559227) (lf 12953559227)) (lf 8121147495) (lf 1026932871938015243) (lf 112155823800372)) (node (node (lf 1495237412451287052) (lf 4698177572) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244331) (lf 7113965592) (lf 1026922976736215098))) (node (node (node (lf 1269787) (lf 1117004865827668044) (lf 1269787) (lf 1269787)) (lf 15101305037) (lf 3424615) (lf 9150449837458353291292)) (node (node (lf 26941055131661) (lf 118755108257814) (lf 26941055131661) (lf 26941055131661)) (lf 16644907238) (lf 837764092583575563) (lf 8486421102795223040044)) (node (node (lf 35738356162593) (lf 5369020436) (lf 35738356162593) (lf 35738356162593)) (lf 1121531563521933496) (lf 7114244107) (lf 126450683002932)) (node (node (lf 5436448841) (lf 118753161936934) (lf 5436448841) (lf 5436448841)) (lf 3424567) (lf 1116998268757737496) (lf 9150503900445091135552))) (node (node (node (lf 10477894764999764770828) (lf 125351037157460) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 53332287299617) (lf 3539313) (lf 85769021194268)) (node (node (lf 7449600047) (lf 4563566604) (lf 7449600047) (lf 7449600047)) (lf 202317522337840) (lf 112155286732811) (lf 981879283881033772)) (node (node (lf 11953868503918762827842) (lf 4563714070) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 3195139) (lf 1117019159478976523) (lf 136347495776308)) (node (node (lf 12544308436063486509076) (lf 118753161953328) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3547567) (lf 1117004865827602456) (lf 8486484164185122619456))) (node (node (node (lf 6375596059) (lf 136347495776340) (lf 6375596059) (lf 6375596059)) (lf 55531981545509) (lf 3375485) (lf 94562832252972)) (node (node (lf 1396180759026647062) (lf 12348325900) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 111830139851395718072385586) (lf 1116994970222805003) (lf 918839882200645684)) (node (node (lf 58829979623499) (lf 84667093221402) (lf 58829979623499) (lf 58829979623499)) (lf 3408153) (lf 94562832187416) (lf 981886979388637242)) (node (lf 66526426882073) (lf 3391829) (lf 119853881704472) (lf 5772050504))))) (node (node (node (node (node (lf 106507) (lf 7114227784) (lf 106507) (lf 106507)) (lf 48933972287513) (lf 3359063) (lf 1117019159478976536)) (node (node (lf 10625612834976808796184) (lf 1117012562409111638) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1099008067021611234) (lf 3506557) (lf 94565113954348)) (node (node (lf 16644571321) (lf 12348588044) (lf 16644571321) (lf 16644571321)) (lf 2023635) (lf 1116998268757737483) (lf 105560230330420)) (node (node (lf 1671371) (lf 972862187813257242) (lf 1671371) (lf 1671371)) (lf 3391773) (lf 1116987273641295896) (lf 1008908577555529786))) (node (node (node (lf 46732801187861) (lf 1117015860944044104) (lf 46732801187861) (lf 46732801187861)) (lf 122610379350171) (lf 3490145) (lf 1035913683047710748)) (node (node (lf 1400875) (lf 9150621008329054142554) (lf 1400875) (lf 1400875)) (lf 860263) (lf 85765396856843) (lf 9150449846254446313516)) (node (node (lf 12684992669) (lf 84667764260884) (lf 12684992669) (lf 12684992669)) (lf 974935) (lf 5772050443) (lf 1117004865827602484)) (node (node (lf 129757137707210) (lf 127550328717348) (lf 129757137707210) (lf 129757137707210)) (lf 3457325) (lf 102260353220632) (lf 105558754000960))) (node (node (node (lf 85231410240267290920763402) (lf 8412697194487219961932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 53332690034775) (lf 3441003) (lf 85769021095964)) (node (node (lf 1351106279510458380) (lf 12348989488) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 13355992207350703931434) (lf 981879282806915083) (lf 1008900880974118956)) (node (node (lf 106115624304824) (lf 12348604436) (lf 106115624304824) (lf 106115624304824)) (lf 25502367860) (lf 1117012562409111559) (lf 1035947767908483124)) (node (node (lf 5839167571) (lf 101166478655530) (lf 5839167571) (lf 5839167571)) (lf 3391803) (lf 123151745351704) (lf 1035933474257272896))) (node (node (node (lf 12617752730) (lf 1026940568519524436) (lf 12617752730) (lf 12617752730)) (lf 123709958095064) (lf 3539315) (lf 1116978477548617756)) (node (node (lf 1466419) (lf 2550317068) (lf 1466419) (lf 1466419)) (lf 958515) (lf 125351036878859) (lf 9150611975841031946284)) (node (node (lf 48933166964805) (lf 972870983906312214) (lf 48933166964805) (lf 48933166964805)) (lf 3482023) (lf 85766739034136) (lf 918836583665827898)) (node (node (lf 103367511405016791359471638) (lf 12348686404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408201) (lf 126450682986520) (lf 9150611986836148224064)))) (node (node (node (node (lf 42334217805837) (lf 125351037157448) (lf 42334217805837) (lf 42334217805837)) (lf 66526963769369) (lf 3490135) (lf 774704903452196892)) (node (node (lf 29140078338083) (lf 1117015860944044118) (lf 29140078338083) (lf 29140078338083)) (lf 1892455) (lf 94560952975371) (lf 8412553061706957799468)) (node (node (lf 11585104751532957843482) (lf 5369266188) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 991349) (lf 123151745351691) (lf 5771952180)) (node (node (lf 44535388921925) (lf 122052099473440) (lf 44535388921925) (lf 44535388921925)) (lf 3522845) (lf 112155286732824) (lf 8412697184591615311930))) (node (node (node (lf 84023517438318590189256710) (lf 126450951569480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 999920078253867162) (lf 3391845) (lf 8264979100320919928860)) (node (node (lf 90068884478223274941366282) (lf 9150621011627589025888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 860261) (lf 85767544340491) (lf 981879282807144492)) (node (node (lf 35738356244511) (lf 4697882644) (lf 35738356244511) (lf 35738356244511)) (lf 2039929) (lf 7114227723) (lf 125351037141044)) (node (node (lf 6376005711) (lf 104465953177638) (lf 6376005711) (lf 6376005711)) (lf 3391797) (lf 1035930175722176536) (lf 1026926274868215872))) (node (node (node (lf 119859250954395) (lf 1008918473831350348) (lf 119859250954395) (lf 119859250954395)) (lf 12913148743045081579550) (lf 3285391) (lf 918820093004709916)) (node (node (lf 129754989961386) (lf 134704671424600) (lf 129754989961386) (lf 129754989961386)) (lf 130307430383788) (lf 94565113888779) (lf 981879282807259180)) (node (node (lf 46734412128323) (lf 111055641018388) (lf 46734412128323) (lf 46734412128323)) (lf 134156258083004) (lf 123152416636939) (lf 1035951066443415604)) (node (node (lf 6107619411) (lf 122058139484208) (lf 6107619411) (lf 6107619411)) (lf 3522875) (lf 136347495497752) (lf 1008911876090413120))) (node (node (node (lf 120958896808090) (lf 1026943867054456916) (lf 120958896808090) (lf 120958896808090)) (lf 6913040483) (lf 3424633) (lf 1008892085552283676)) (node (node (lf 417827) (lf 909811792090447884) (lf 417827) (lf 417827)) (lf 974899) (lf 136347495333899) (lf 918836583665713204)) (node (node (lf 57729796874309) (lf 122058139484182) (lf 57729796874309) (lf 57729796874309)) (lf 3178765) (lf 981870486713761816) (lf 1026922976333332538)) (node (node (lf 66526426882133) (lf 999917870841004100) (lf 66526426882133) (lf 66526426882133)) (lf 3440973) (lf 123151745466392) (lf 112155958018120)))) (node (node (node (node (lf 9961593105864873558022) (lf 1008926169741606984) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 16644833497) (lf 3473755) (lf 837755296490618908)) (node (node (lf 55528894341157) (lf 1117019159478976598) (lf 55528894341157) (lf 55528894341157)) (lf 1108016365787996386) (lf 112155286503435) (lf 7527136367765052981292)) (node (node (lf 855787295844221082) (lf 127550328799244) (lf 855787295844221082) (lf 855787295844221082)) (lf 2040053) (lf 136347495497735) (lf 126450682888244)) (node (node (lf 1495239061920104516) (lf 12348424228) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3457321) (lf 123151745187864) (lf 8486511182484352008250))) (node (node (node (lf 10330573015638421454868) (lf 1008918473160163404) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 15101305051) (lf 3539301) (lf 864776895999770652)) (node (node (lf 1523883) (lf 1117019159479009382) (lf 1523883) (lf 1523883)) (lf 991337) (lf 1035913683047514123) (lf 94565114118188)) (node (node (lf 12953575611) (lf 5369004052) (lf 12953575611) (lf 12953575611)) (lf 1693419988130267224) (lf 123151745466379) (lf 119852807929908)) (node (node (lf 6375989319) (lf 12348686374) (lf 6375989319) (lf 6375989319)) (lf 3522869) (lf 105558753935384) (lf 918839882871832640))) (node (node (node (lf 18143888236557) (lf 1117004865827848268) (lf 18143888236557) (lf 18143888236557)) (lf 53332690018385) (lf 3457393) (lf 1008892084881096732)) (node (node (lf 3288719403) (lf 2416082956) (lf 3288719403) (lf 3288719403)) (lf 7449944145) (lf 105557411659787) (lf 1116987273641639980)) (node (node (lf 55530505183301) (lf 999917870841004052) (lf 55530505183301) (lf 55530505183301)) (lf 16510730430) (lf 1117018059967332359) (lf 125351439925300)) (node (node (lf 12544308436063486623812) (lf 5369266224) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3440961) (lf 1026932871938015256) (lf 1116998268757917760))) (node (node (node (lf 6375612447) (lf 125351439925332) (lf 6375612447) (lf 6375612447)) (lf 15504023779) (lf 3539321) (lf 9150620974244193681436)) (node (node (lf 1387172460461588500) (lf 4697882636) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 811091) (lf 981886979388424203) (lf 102261695397940)) (node (node (lf 1663051) (lf 127550328717334) (lf 1663051) (lf 1663051)) (lf 3277077) (lf 1116978477548142616) (lf 8043699252721969889338)) (node (lf 53332287348761) (lf 3211601) (lf 1008926169741606936) (lf 1035940071326974024)))) (node (node (node (node (lf 46732801122323) (lf 1117012562409111624) (lf 46732801122323) (lf 46732801122323)) (lf 12765696389844703002650) (lf 3244383) (lf 85767678754844)) (node (node (lf 3288653861) (lf 1008926170412744794) (lf 3288653861) (lf 3288653861)) (lf 66527500755045) (lf 7113736199) (lf 8265006130714777223212)) (node (node (lf 12685107373) (lf 118753161560084) (lf 12685107373) (lf 12685107373)) (lf 8121147479) (lf 1035940071326973963) (lf 981896874993221684)) (node (node (lf 1495239061920055308) (lf 5369266212) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260715) (lf 136347495333912) (lf 9150611983537613340730))) (node (node (node (lf 32437539397651) (lf 1035940071327055948) (lf 32437539397651) (lf 32437539397651)) (lf 15101304989) (lf 3457383) (lf 85767544700956)) (node (node (lf 24741897609229) (lf 909811794976522266) (lf 24741897609229) (lf 24741897609229)) (lf 16644907236) (lf 864785690750451723) (lf 918828889097732140)) (node (node (lf 175926223028272) (lf 118753161691156) (lf 175926223028272) (lf 175926223028272)) (lf 1121531563521802424) (lf 1008926169741606923) (lf 7114244148)) (node (node (lf 6510223437) (lf 5369282598) (lf 6510223437) (lf 6510223437)) (lf 3473719) (lf 112155286896664) (lf 105558888316992))) (node (node (node (lf 1279039888305635348) (lf 126450683002964) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1585320401457315920) (lf 3359091) (lf 1116978477548601372)) (node (node (lf 4362477613) (lf 4697784332) (lf 4362477613) (lf 4362477613)) (lf 202317522141232) (lf 5637570571) (lf 9150566939844758159404)) (node (node (lf 56630687899719) (lf 4697931798) (lf 56630687899719) (lf 56630687899719)) (lf 3227907) (lf 136347495776267) (lf 864793388674187322)) (node (node (lf 52232775720983) (lf 127550328717360) (lf 52232775720983) (lf 52232775720983)) (lf 3195205) (lf 5772050456) (lf 981890278997311552))) (node (node (node (lf 35736342732825) (lf 1008926169741606998) (lf 35736342732825) (lf 35736342732825)) (lf 13134604255219359170628) (lf 3391869) (lf 918828887084269612)) (node (node (lf 1573049) (lf 12348342284) (lf 1573049) (lf 1573049)) (lf 2023669) (lf 918839882200645643) (lf 105558753935412)) (node (node (lf 58829979639883) (lf 84667764310042) (lf 58829979639883) (lf 58829979639883)) (lf 3490073) (lf 94563637493784) (lf 1008908577555513402)) (node (lf 53332287332425) (lf 3424597) (lf 1117012562409111576) (lf 119852807913544))))))
set_option maxRecDepth 524288 in
private def p18677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282c1c7811114ca13ec08e8504844f0d0c112844b00120034113851f890e14b2113c0090016106c20883cf07860b9c1868111069e048427d4225844a29e425b4225844a1414004800d14ca0e2c1c2838f07e2104453b85430686088c1728346844b122c004800d14ea13ec09b8359048a29f42a18239044e089428f88c1117e29fe1638a7094fb00240068343044229ee20c8a73090529e6004800d0476090429685430a3e121c53883f1082d29d61a2848b001200340058a75021e044409482e706b2119c1e1824507e21044110854314ef29c411c851e94eb0f3c1a38a73862614b2535c0eb0221112e2258a6b14e2147c164855b0912154a538c00d000e29ba535c00d00160fc42ad834105860b8c2334489801a002c244444b801a001c225844907e629c4164855b0aa60d041888466891714ec194855d03ea0c3c18d848b09f60d14522ca570669122e29d83290aba07d418d8a4509160e22522ca4506960d245358505026e29b2538c51f14df06fc0cd4a6d86960522535c53b065215740fa8309060e00344fd846d082627d42a18a65096e012c1178a6786a2045a532c009000e2992522c53b065215740fa82ff00120034003800b148a14144fd846d070e0f1c20989f713ea13ec2a18a69069e08ec5334a698012001c0908a67896e29960418060948b14ec194855d03ea0c6c1848009148a150c531ca5f09161052522c53b148a13ec08e8a23009612dc29681c7066a11b41fe81d9004e13a2522c009001603b408883c9091711bc19a448984e20b0a243c1c9044506861a5834d0341117e149843f08bd121611f8070834f0b340d34481948a04fa23fc0eb021511ee07883af07aa04fa23cc0ed021a0f9650583c286ef0ddc1b0416186c60eb2068c3e502c10336068834b01990fd61fa81c288e3104410e4469868e0f6c0a0446389061166213825e858f0fcc24142c586820b12161c341058d0b061a082c285070d0416042218686088210ec3430439058e1888282808f00240234015800e0052057c00b015d0126004804882c300140b14011800e0042017c00502c1000e001802e830700340c1444f837e065a07ac31501e903ce18a80f281ef0c5407b41dd862607720edc31303b5076618981d881e30c540784333861e0cca085c3450215088e1a18222843f0d0c10f4111868a0442087c345021d04361a2810c866f0c3c19b41d78626075a142c311050909fe188827e85030c44140443d88e2118a218c4710879102e238840a877b11c41de442988e210c21f6c48108fd0f7624083ec874712041d1438789020e1a1afc46906bd005e23c801687b70f741ed43cf87ba0f3a1dbc3dd076d0eae1ee83aa87330f741cc438f87ba0e3a213c429084d10662148418881f10a420744038852100a1f9c42907e50e36214838c88931164224443f88b210fa1f8c45907e110ce22c843286c7122c1b144438916110a21cc48b08710e4e227839287bf11ec1ef434789120d1a241c487068d11fe23f834688cf12141a3446589060d1a17ec46705f9117e23282fc86c7117c17e400186c600021b0c36100010d7e1af800094a70c545294a5f8686297a19dc31706750a1e18c8286851b0c64146428986320a22145c31905150cf618b833c867f0c5c19f43e985920d3a1d3c3b300d311641d3406780d20d3403343d187a20fa2530c1cf14210dde227837688c311741ee83db02850dce193847c802f0dcc00b43758902118417e435d8002005c1ba835c87cb0f441f24a5f839e091c10f4a5d81be050a1e3c481078d296e23783d68cbb19742ce8733004618a232eca5b0042009432e4a5b8bd2009c2ba4a598666295e1a3846d090211fa1cbc3b308b20e5a1b4c3690805104e240841294ab039409f446f88e211ba1fec48107f90f1618a80eb01e50db609f836d0789294e07580f094a3072423e439b815e005c1ba839a9417122c1e2437188f60dc223ec2fd068e282c22f43e380e6015c009c01700260dcc23c836e872311a41f1437988d20de21c1c44f07050dd623d8374810f021c00b847d07211116240844488fb11e41b9445785ba0d9e1b38456878711f41a3436b86d60f0a520ca410789293e0928a4d848201b21b4c36908e9292e04082609467010402f43d394660f121d7c481075d078e191815f03c50ec61a38263076211fa1b6c36d07a529260428140948f050407d8a4587a60ee624583b89487039450b43b18902108a1b2c3b102820d941eb4a4189160eb251fc0f314370d1c50d83b0866b0c3c19a4a3d805603ea51dc0e9013a03e2231c46305f928e61c483ff88e20ffa51bc32906ad0dfe1b4837e946b106421483cc8823122c2084a33891611aa518c3fb080f122c2034a2f81620462516c389145711c41d84a29864e07dc01581e4944f04941a74a25862607b40e381d6944704dc08b4a2182460d3a50fc311050a28761a38431143711c42414a19862e0ca419f4a17868e04fc23f848107a928561208127069d284e120834e94230d0c0be8a0f843a28361a384111417122c23e4a09868605f41624a07861e0ccc1408a0588da10be240842e94070314500c347074e116424249ff847a0d3a4fec34302fa088a4fdc30f06420cd24fcc0e305c127de1a280ed0256042a4fac343048e073c10e49f3813a028a198c30f066127c60de81c110a1) (ReplayFast.packedGroup 6 0xd041c582c515e60b0c168822505f20cb41ab844d09d72804063444d8252038c27f825d0899133e2678315000e002c28e82cd099615541a084eb018e038c281838b06820024006800b058a2bcc16182d1044a0be41e1832d14160d5c088813709f113ae1a08a00899f13cc26782cd09d61482279c00b000e025c06483a514560eac18a80f105ea0d1a267c4cf09d7122413884470852136a26ec0251571136e04a8ac2889b04dc2794199889a1f0c26d800d000e0b2c16684e709d6066426e48f3868229ca3e1c0e10975113627588f3088e10a422684bb05960b3427384dd04e20abc3e1827e91e7122427382cb089a12ea3e1c15b09bd113600680070016113427780c7074a0e842378443158e0bac1614625826e0d5a226c0070016189422683ab018d1896006800b058a2bcc24482c305a20894273826d05760cac14b42a18542024c544433785c22a4419b461182b6058a2a1c8f311f626021fcc7151006009c32243e185720adc41643df95e20b721c8c201131905760ae860b012a18420aec091012618920a6c14d0f8607bc3f2414d83d607d43e5402f82da06540d6814d0a8600bc1f0839107be0fe40ae82030385150e0b6819503e207dc0ae854303852d3e0f881f703fa21d25a6c0e908f9295e52b8336969707240eb4a8f951e0992479c05b00aa23ca5a4c42704c92d1e0a18265084e0f6200ac0c100292d161ed813e96870edc07b4b41863e0cd259fcad905092cf617780f292fb0cc41b1846a91ef09dc14343e380120f8a476c8ed12fa016447b48ed80b601544764b3b859a06a259cc46d166f0ebc0784b35812a294a1b2c36507892cce0908b1a9663071c0f14b2f85962882596c2cb069d2cae01281dc965303fc50c4b27838e075a23dc0e908f52c961ea8b2381ca050a0b0c16101e12c86544845b95b203c222cc45908b52c7e194833a963b049c5464b1b847629d258cc3af01e510862108a28962f28ac2124b15826e04740a44b1384760d3a588caaf07890a6613b8298948f2be445c4421880e1082518c1c7148e28c45144a47804a2a1a03cc07900f6291a0b3c23b00e100be0a68167005d284e0908a12961f049c2424b0d88ce11241414b0b8892105a584c03d02192c1e5838b090ae2009432c4b098042009c2f24b078b321894011872e960b04741a74b03865a0d52580c31d06612bfe0ac8afd84e209fa559c2ed05de2aca57dc23f04d12be60ff82ad02b229e257bc46707e2067a57ac2c7089d2bce16982730505034e09382cd01a52b4e18a8ad295e310a422a4aed862a2bb2577c32906792bb62328a2b01e12bae0118ab895d30c94139847c95cf0c6c0948356920303044804ae5813a117a571c26f062211f2570c1bf08c52b7e547826095bb100c0eb4adb81e60edc23b833495b310cc1d94ad781d200840794ad581d203ca568c09101d22b440784a8395060d1a569ca1b14a52b461db8477158d2b3e1908ac8959b11bc5634acb84e20a02564c30f14ae2b1e15b8332958b05f41414ac3855e0a02560c02501e62abc55e4abf82fa087255ec203157707240ec4a3d864e28f255cc1c703e2076255bc327005607c401181e51462076255ac17d05852ace0ec8ab181e62abe1db8404955b119c555c36705b52aa60548111058211241e5445788ae119a553c44905812a961c582c09547119c1b382de95430d141f6425d868a097254fc0eb147d0da61b481d891e3016c02a88f0953b0d9c233454d8a9a119254dca7b03ad263e1a6814a931b0c3c198846d085e0fb4178828091f7016447d425d81520f0c505810a836700340d9801684af263412b825d131d26364f7825b13192a660e4821e82c709c40b148dd8322063c46e4a9794ae27ea54ac0e3142d2a4e16e8a9186ce11ca19fc0ff067d2a3e213848287af28ac1eb4a8d848201c2545c2b7055e1d62544c26f05012a1e0e381eb03b12a16189846695070e3c031419982ae06621f5c429088d06660de848907d60662540c46706ce0b8253ec0e9076e03c253dc403090529e61fe842f04fe0bdc0eb4a77847229d6025806e94e70f0c22182c494d3119c22482c294b70f2451583c491870ffc1e4455d84761572460c38d09050fae22183ea9173108c12f455d809608ba2adc40308ea0cd22a9c009001a121c0e484150a9b0ffc0ec454387be0fda29dc46d066914b607282e08a3f0214132430d85d609fa112c225068629ec1864505800e002c07080c689f7047c1a7414194b6050225bc0e3018d0c3618682258a8614b4112854d04a212da274c02700c512de2ad82d506820c4c1aa831b065214ec2ae844b83de29121c5c44908cd0c36004800d0a3d0c0e0948140844f282c1c24225889609540048225044e150c18185050aa613ec1c5834f061a0c5c296855d040213a453284b70096085c46144e987120e3c23784cd868e0ba419a438b800e002c534811f071613342748069012203222a9ca73068a0024005855286070024005830309f60d1427483150915154e274848b878603ac50581108607112c11282270a86122c006811d026e0d3c1ac830d062e0c0c18c852d0aba288c2a9853b040208ac18f82ab117222fe52b8330844f08942258227096e0d0c004800d117e0d3c18683c30a5a104424348bf8686002400688bf14f6088a45fc00900160b9417d83c3068e)) (q (ReplayFast.packedGroup 6 0x27c412f824518261ef45f589f883370c541008c3d08da27ea0b9c34117f501f60aa832106c1006623b8c0f08ee0c541a383b7090610645fd820516ee1fcc40b86b10a1a143c0be80e9064207242438a3f01e2284423e8019011e01f413a817282e305c410588090d9a20f40dd886d062a21ac241883d10fa05f41f9819b068e0edc4c680bf09fe00f4033420b90d6156c1058bfd0ffd082e18a83ed08da0f0c2218bfb0416201c190817d06660a6c144827715e630e22adcbfd0fd905c64358315106e21d4400886510e60c840be8a4509060fb41f9846d02e20cca1b0c55b169505ce023838306c105c60b881729887283454c4c0f90a2209c4588155181d30f61fe83ed06860bcc1a08c3d03ad11de1a18341113d0bbe23b83b701e20bd41778a4498830bd40784c3f857a0a1a61ec84902aa207261cc805041621c2435c343068221aa61ac0e1150130a607080c4976722840e48874969f2d3c38d8c350ea52d3e614854b04161c32539cbb314e6307c2f58b4f10c52ece61e8bb3187130f642d887503f2200261dc201152d30e641381ed111d30de0df81c10e1530d60f9874098670ca41298c129173297c12388b8976f06fc5db4b9d807a2e72618c27305a60b02617c34306821d22616c1f70e1d30ae0f985929853165c0fe8738984f0ad438c4c25861e295a5cec2451739308e2668c2181d228fa60fc20f03ea082c2e14c1d983a07f4108880c983b171c0fc85ee981f303c4504a3f862a28fa5cecb9d1825306e09b8146983307044fc4c1781c61baa266c343068222a223bc4770999305609b8a2e982704dc1ac4c11878610444fe4c0f862a2144607882697c70d045f14bb7841a2eda607c46702fa0fc40de8196981b0244078417382e6065a605c03d04453026090807096cb2d941d24c078766301621984da9807025c515898c97372e6c56a4c01812226325ffc3190592284a5fec20b17f70c845cc4bc586862f125fcc3ed07aa050a5fbcbdf00c92fd616882dc97e728ac5f8c02715a92fbe1a186dd0fbe212407181bf11992fb60908a8c97d70a6c1444be9818203da5f3c40b08292f9615582b510552f8e18f8b98966f281c23682f9166d2f86177845a94fb025c53e4bdf862a0e241c78a2b068e0bd40794bdd839e08725edc09113e5111e5d386de853f111c237829e823702c408d4bd98376097a45fc30f117d133e0748021099e018a5ebc1cf10c52f564fa872897a7025423d4bd195ba2bf257fc15915fe2b7656e8434979f071c4434bcd86260fb25e5ca1d15f92f260ad81590ff12f1e01281d884f709ec23e4bc583922a6a5e1c0e906ea14ea5e0c09717292efe55881dc973f009c5cf8162852b027414a4bbd887211aa5ddc0e9064a0d8a5bfcb7f10dd2ee656c80f6976f02145474bb587b629725aecb5d150d2ece0f7820510192a6e1898a9a975f0c4c5d78482976300942b34b39967227ea5d7c40309b92eb655884dc9757020c03f859697530ca41aa429f863a0a7a5d3c097131b03a4078419d82b60c4c2418465131a0fcc214819d017e18425a1cb43068d2e960f78201111129f653e83469747080401383348ca707d43294b9f886a10dc1db8403173e03d219acab306692e860f58842973f0bec0ed4b9d8612140a14fc29f06652e6e1da83b708060d1c17981da96b7009c5ad4b99862a29125cbca7b03b92df65be88ac8cc307bc3304b95868209c45c9ca1d05012ce60748b38961b0d041388b0c9723009c2a94b8f85560ab44194b8d82462d8a5c5c30f06221d620a0c12b02811f0e18f87c29173104c45c4b89807a29aa5c3c03d00d92e160e3843c9707070415c82da970300940794b7f83ea21725bec1eb11252dee520847e96f30d1454fc315153d29a6201843489ff13fc17182e505862c2c11144ff878629a420884fe96ef08040f7888c96030a8c5804b75856a0cc219ac33516e711b41d783fd14012dc609b8a8896df0aac52b4b3d87da11942368a2b167a0cca5b6c2bb11ed2dae0e08a8e96d3114c16d4b6784e2136a5b2ca2b01ed288e1018a2296c70c5c1a74b6194d62904529429182be0a425afc15914492d762028b5b876e2b520a0c14113f52d6618783130e692d5e2328a2b15a92d5604a82af143d29a61a08a6896a703945404b5188da0cc2590c1dd155e03da578c31113192b0e1568afe956f07fc0f5870e952302142b14a8986b60d6419682d49507009c041893294ef0ca41ac4a7383fe08040f58814944707fc0f585c2931b0d044c64a0183b20bec079448b868a122a4c6c27114d126061898027150523ee1a283410ded1f0e0fa8a448a970804101859e8a83020c547453d853a2c8228ec1c7156d14560908a7689f308ec27c4503823a288a27fc2f7044513e6025823089e700240058a6a899f28b407944c9837e097a263c4870a5d113618a834508cd031e063819887df025c06440c7818e11342978515001a001c0de815503360fbc1ff8a250a7913061518332818f11340638315001a002c2608489058a2bcc16182d1044a0bdc58184c7048a0d042338a1107e2150453882510a95131e581824506820b2c2338a1107e2131c538825109910a5e15d829689830d0418a838a818f0d0418a800d001629cc00680070016280406382d908ce0fc40cd444d862a0034003800b099e0b2c16485210982) (q (ReplayFast.packedGroup 6 0x1d4c1578bc0823721cc43a86c70e5a311c42d4119829a0c4408c82011666046c177809717a22dba08dc14d02322ccc1008311102e00646178a8b14ad04660a68311102e048408c84cd023611945158429033a07ac44c86d7012e058c0ea80f6833b0c4440b84cd0242046c2328a2b088e06745e2827d1319067618884cd08ca28ac22381c9131a2ed404b86d682370c4434487410e961d741ca8247033a106454c8727007a293208cc391029a205c090804b02361a943758c1701d2025c23d811901e11a9640b814d02360c441a0827108ca28ac4c68097170a1b5a08dc3110e821d7419381c7068209c423e80e702350e460a68c3904020c4452283910d361a9418f81c7068209c407482ab12f90e4604b82ab06420e42522c70706420d045224c39829a0c4440b87d70fd61c240e3834110c309c45f5414d902e053461c8b3310c1311e04b827105560c7c503486190d60c4462281f50e52218436182ab178131161888b6e8237012c08d4c398622048443186cd10fa1cd41a08097187a038c61c4c3d807a012c5bb886c987311ec4c6811982520ecc08c8069014e03120a6c7cb0f7e1bfc34c87c9029a0c7c04b8a0585560cc45028aca948b0c445224c33864e00ac6194b1b864e2c6a619c24713e5303e3dc83ac963700ac4f947f382b61fca4f9cb1b043d1fce0ac87f2873310dc1cc89f288e311c4216419d868206721efc2af01ca0f7c5654c07886e10bc1ed8453027e27e416e4161812e03a40b04bfd980e03c25fac363085a2b2a5f7c25314ed2fae5da846497cf00ac0fd815f12e92f6e20481e4970303a45c04bb581d20c9c21e4b8581d20c9c5c24a4783fe291a0cec17d03392a3e0df8a8e88bb2ed422e4b6584e20b02064c09716ca032256cc09515b12f2e1a08bca97ab038c27548178242205c19f4ad9931a2b64565418182fe06041ae4bd186860d0436e4bad88b62b2a230c46105c12e760718a9507da04a42298bf5146d2da61a183411145291e0e08a46969302145a44af995f22da2553c46704e22a9a19fc329042a0cfa5c1c3af06f92dde5068a5e969709cc19282d316430274149411b8242046a58dcbe703c92b06585828283b7076c5348afc8db71b6c54c4ab182fa065a46ac02518411eee04a80e90a791c7e12382608dfb0c445ca46bd94d20a12308c34106262874308468382b62f4233fc025156117be0128b208a3f03a456041f383e61ff40fb85c08a1b17bc40681f10b8d00665998018846308ec025818704610e561a08482839706fc28f401997fe0e5400c8c2f03961d443a187210e5a07241898c330a19143e10387128a1b1a1438280e30d79072e6198c2f03961c9434387330e0e06fc071831307da2a043dd842305360b4458f8ba903d2143a0e5c189185e072c395871d02fa06fc46a850c83970ca4617831303961c7c3418703037e1eec16882d30e8e0a5e13b829683970c4c61781cb0dfa19fc427858e8397072418981bf03961bec33e87bb14222af6168824517510cde15b80e5066d1af61f68a1107aa091435e813e952f038c54b44218842097a551c32d06ad2a5e3dd8a1713f30b440948a36919b2f9c4fa484f810a21265da83469047038416e47f781c6115a3ddc0e315451ee6208821e8bdf07b410385ee83e707cc10685de872b04845ff83950096046c11d804b0616061c1194395803230cc1ca46db882a0ffc5a5454786860d044244395966600645ff8547072a1a8a35fc2450d7b04a453b46a381fe2bba34bc1cf048e28a21cac29b05760c5435f834107da114c1ca86970fba208c3d546978d7a06fc16d89f905a61b6a1cac31506820f0c22183ed072a1eec34b817d037e2bcc54080e10d451a5e34b87b9012203844f947bb86820fb4229884f0d7b1eec35488230d791eee07189f905ba070416987f68d7f2fbc18a86bf0f761a940df8c348d7f0fb422986bf109f06fc5a946bf8d7e30643fc484d82aa2a6a411c2d31705151e00c81210a8e205e60a804b1865151e00c85470fc7085458f46bb804a2eb22adc31502e1151e5ff831505360aec2ad834107da0e5435d854706820fb42298a8105ba06f416988228d771aec40b8bdb1099156e371884f0fc62094071855b037a2332228c43908a1205e07086ba8ab71b8c42780e10ab51a7e06f82dc8ab70a6c54081bd1049151e07080e50d3d14661a08a968033048458d80188a2f0554512450f848a097a286c71d02fa120c20c8bd486ef0b441aa402981de0ddc01444ff804a2af2144c2770511107e18f844a880309141ac43f383220b7a1b0c24506a9082e1a18bfa82e311945158c0080fb02140a1401997fe00645a7807d04161c9c38d87350e961d740e4817d02e1092e10e8b9d0445082e00c8b4f185e2d6454b407d969e1c8438987530e5a01f43a1401997fe00620e6c2450439072e0e4817d033707fc0b8c1550376075c0cb804787e2100200cc10900a605c400c8315033613341f68483068e108c1f98403076e011c40f88a90a8e152436f884b03fe05540dd8a9b144a2a3c12f81970396073403b817b049e0d8420f4047862a0d1c1db84830832100c029820b14e6072418a810903b22f1400f8155029e146428b86b9106628444fe824b008e0e041b0c35f011e2632105c1c9062a0fb422984230d82215c3fd81ff01d22ba442a832d04ee) (ReplayFast.packedGroup 6 0x8723c8c343068a1e4246ec8dd12a1233e46789550326238a467c195031e238232dc217119d189e0f7880e8ae715cc32d80250c4d112e18f844a93ef06fc13248e5804e28fa0ecc1c9004607621e9c9fb07a627da2a1c54311c92f8611f834e958305f44e4421d82fa2b0410e4b0d86222c32476c2cd14290db6054836c91bf23b446f42b18562046a5ebc12702912f460ad8afc979f2f3c39a475585560a8c3aa4bcf82b61c9a5e1c75901261a22370c09501221b825e0c2f901e111061b5844097670a1421b83b71882287a5cbc31710121c6c0138648972b19c401388749717167c04b86048bbf197c012862a8adb164c2b680270bbd2e1607580a902212c861928b2081470e5c0514b7793ee2d9605380ce852f0d04138829696b30d1450b4b5181262b2a5a6ca7916a1046e04a811a967f0d0c2324a63837a0b824bdc09d14c50a461528290925f08dc11f804c8d1f1a3c04a867a88e30724138815b04fe05f4238492d86422b1a494c313062a1642492c325013a295a1b6c9f702560db247ac2ab179523ae475805900aa23d2475c8eb00b625ea46fc92511bd2396472892900ae24ca491c92300ae24b2492c92f00ae249258dc2b716352cde04880930eb12c6e15782a711652c660078586821b03b408648e9801600244744b0b85960a1a0d8c1b90362097a553c23704a208ba51ac025163128b65168a32823728d4175811a946b2cdc19940ef862a03ba10fca35043d113e1888aa6808f07ac2278047164d2be60df83b095d3070457c43e787fa0f9a56dc3c5155e2a1a200c129080114f604a853c94cf012c18581168abb0c24183804b0aba04845334a8181da2c2253ec04b0242045a068c0eb02190006068800094c703b407c4363868a03ac1b1436986d20cc252bc0ed025603e2119c23b0465294618a8b8a852f0c545a6407986822ba2039c07300f106961958296834706941a481a282870fb423283d514562fa40a14a4586262e5a4cac237132919fe26e80eb0cfd290e1898a42945f009c1e24a0d9466281651683c493e7008456d49c78392008c0ec8a3914652656128826892fb047460d483781060982242c1250909083e1078836818b02a40624973814e11fa163c1bb0336065c17982c69203271c4808994911b02a40854885813a21c23e1c7c30d1121fe18a8b5890cb1c2404886a6901b05845e7886c83c30784406486181222d8240bc0eb04b9202e60f8c1c8147024405147f18122294a3e1c6f901521d72245c315091507ce51181f28f7308fc5b146e381fe0cf20d3c241034d1b6e11d822c8da306f4540444b861e112a22bc0e508ad13b6072870889c713b4271820703e22052102c2050422177a361c6c3040a07bc40546c390b207e43ff46a582b22f2a29dc1ed040e164a28cc23f04d513b643185eb03f62022271c5cf03da17d223dc86d110e07c42ff445b967e03c2119c04b0465111e156871a885309c4141441f865e05c6090817087a3006411f8c08872b07240e387cc86e709c41b9439184a21572148c2d305210dde04983de85df024c340427d8f720f0a105c2710622025c0748bf4833b1c3c46a85c28307073c58d417382b605ca0c0c96b067225ca0b9c1590fe105c609b81478206051a0b1c137029105860e48bd682a72c2c4fe414d861e1f0a099c3411821046e5f082808233116c0b1401b848a0dda00cc01b0032046c08c886f11560d04187841f1111046e08c80190036046c5998b69061e30ea098c30f0a31046e397830f10ee0d040b886c88233006c40b8019024222b443c88b506260d0408c8c15007a012c4528a0d14be224a08cc019102e1d6437388b506262ccc452811906821194515848308321f9c2ac855701d2263451f808f003e2a540988133023600f40c084868237048451741198fce0d040948a94805b104454c402986220fb41e18b9508a6110c16e80bb16c9006e014812102323054025801b08ee0c4401683210236223439c887f04e203a4528411b8232006c0908c15009600a401681ef023611dc5fd411b805204640908c150096006c01681ef06421d443428093140900b623b8311102e22c4447875317662182014c12102323054025801b08ee0c4440b887310ea1b1c42d886504e20c840e781610e59006e08c8121182a012c08d80290402006c016817304162212077c321178500b61008121182a012c01e831f14c60c445f186dd012e0bba00dc20102423054025803d026e0c44617832100361cfc39b8271039214ec209844506ea087c0738245022a0d6c05382d10581006e617820114c61d2413881c7040204dc188812109c613944fd846d07fa11141ba8a8703ae039c077801b02b6054c08a8001014e0f4416082c3036a060a014c11b0232048460a804b007a0c4440b8053099a00a40168a7d0dad00b60e384cd06222fac1388b77115100a626683110e821d2c27784ed0eba152c0e3824714be09c41938c330db627cc20a8153005a0ffc21e8029150d046e08c8121182a012c01e83110236053443583110f860c4453e86c2829b1cac39481f514be105423789fa8237048460a804b10d6205c61e88628233046440b811b029a06741c8834104f90e46371888d012e07bc59c427d8622119420f8a2b174e1b420cec119102e046c0a683110ea21ce41a0841e829b0c4440b88b10dca)))) (q (q (ReplayFast.packedGroup 6 0x2a0609382cb0f7109ee13d8a9a92d300ac4b442db85a60b6a525c26f0622136c5dd842c949310b421b8a0b07560edc5fa4a45864e2052516c82b04ba1aca498cb4b08a20b721f5cafd07d610a247cca8d04820d2c0d4405791f2016402b893091f306cc02a88f894532f945c788b491a70f844694a15875603121f0c2af07c1284e033801900a123f605d88fc91df001c00688ee81b3096c06c4633839e1f021fac1bf05c20b7c14d82d1163e2ea40f482450991087613982d3043906ae18a8027168503660d580d907e9116e09b811d02290e5e04b8ad2814b0e5c05243e7824e199c193845a82eb07b451283e702e9116e093865f0cce19240f681c7023e18cc1a2845b1536049c324865f02b21ccc33a445b824e197c33381c70c56047c31980eb068a0c541a5867715c619d461f826d08f9096604a82af08b5017e1578c42805b010402f8a2f04b200b41d64a05955e2aea4e3c0810406271a287c925140a143c39649258b1a30ac2cb4481825612044924a05841a30b24aacad514821a1a474c2ad15d122f6106803a8ebb03945e94757837e0b823a8c30f16791d26136828a89830c74260426188460f54042826114911cce13b828a84c3100413045418382150202fc041004e017a392c041181e0f1210fc21f02191c6660885e1004e1652383c3c500fe28b237bcb111575177e37b85df0046008439a46f78bd615dc013859e8d0f04ac08644478556111a0ddcbcd08460c4c0aa81bb03fe2914132805b15ed18a607580951759083e0138a9e84130824107405f940a017a2e1c23d187109a611e82688b3b001c47442c786260b1a014c3410051138e18a8bb486d307e4271435b823a3052129c30f062a1d2a115c22b04a50cde0ad8201169906860cd875d0b861d44399820103421c1c19b85c30dee1d42183c19b0eba314417985c30ea21ccc10082e906d223ec1988475084e30bc18389f70e4a314c31480230b390c1e0d087070b861d440418b330c5108160418b468337170c3a883070e4a06fc38c835b060e1c94399819b02aa081454d419b82aa170c3a881a10e0e0bcc61788fb0336075c0bb83fd08462f641328245010613e431443078e661a1c3ab871902b2170c18b83070e7e23ec188835b08ce2a6c21982f7056609fa39fc71f00310a5615482948d0f1c641838bff11f60b2418b85c30ea2068438381c1142a1a1c3998313152d0c1e1ad83070b8606842ce87070ea218a40418733004624ca38fc2cd142510960728bf8860f170c10a41a18e7e170c3a881a10eba0c5c194835b060e0bcc61788fb182609142ce871f14521c942058239084a2c1452589550c511c7e2ce85c30ea206fc1ad825f084a102c39f8a29038e1cca1adc73f0b861d440fb859c860f1cfc2e187510b3a07dc183824506b6108c12f86f783821c621adc3ed06261cca183c73f0b861d442ce81f700560c1c1f6821511790c1e0d0875d0652304c37b8a7707763132114c3ed0382108c556801b04bd068639f85c30ea207d418f8c4b034208a447d8c27117d08a61858307182608a428141a195561cfc18f85c30ea207d418781a10e4a06fc15b833108da11d4213825f048a0d6c09b8aa10ded068639f831f0b861d440fa8c27189e11b423a8413084e1ccc0e3836915021d2438f89f514be05dc01e8055034229343144a818472170c3a8873f03ea0c7c627846d15561ccc0e3846b080e0f1c540824514521672540c35b025204dc1178a810ded2aae39f831f0b861d440fa82d10e32309c0e08b75155611ca626c73f0252313262ac30f07d9314e58e8018989f2dd438c45c38e7e313c31485c3048a167428e8732852b0c9c0af829498a30ae438c4c4f80ce170c1288749048a00f446d8732989b03b451e427d808209f2625c73f063e30bc5644a9395260cca596c2cd09f5247618c8b2c8b8709a411f823d0e4a170c0de87188b8718a4399859d00462474015873e8a1b11bc4964205838e1cfa0eec02703b9017e013805e83fb0c44189880283f307f40fc820483fb14340fe82090ff914362e081ef0b8507ce0f9850d1002178c0fd885a8737002c1cd4037805600da5a5c2a716952ee604a8bb909b5054e0be815305053126189854c95bf015456f4c47864229661878a5888c3020c2304c43812a0a02620c34501da0dd25e0c45508622c82140c31508ce0d1c21983b717820a0261ec0250d912d060fa8b408e6307ac5f142fd84de0c8c17e445b81d6116a05ec0bd120115ce2b987310046009c2cd47318bce00843984c3b865a0d625c1c13906b128ce0548c3092f71194178827e83b7056c0ed444192f6110459048c1918228ca01bc021006e2e0c56a4c3985fe235a619c1bf05b5307e18a8a16983b056c13f4a0785e2281a60dc2ed05d21532035c12700d5305e01180250c453046608865500421caa608c023004a18825fdc5d10baa08042ee4bf581d6025c5c280a907de016407a49f381d227ca5f5c0c3074e03c2145c2cb05152fa604a86f2968b03945a24be3838e056c0eb4955859a006246dc3430626310a46cc1250291235e1668a208367236c46b88d881b301dc0d9401780ea036400b48d7813e235a4a8ca5b01a1238e09380708f230d043c8460f8f9618f401387088aff15fc471860f004a182a471c02100461a022bfc57f0ac2009c2bc48e1839e) (ReplayFast.packedGroup 6 0x27b44f789eb04ae078201fc46907d5000610f832907d6010c0fe8b3d04a209d41ac81e9025209ec285850910061fb43fe85c100562bec31f82ed064e03b4015825112de25ac51e815107760f041b583c7081e099c086810b03ce310417e803f011a06dc00042ed8c7e170419c870d055e0084490427b84ea07a4234827b04ff1fbc2df867f0e1509ee0ad827b04b21c3a13dc15b065209441ac812917c60fec1dc80ed04b228f42c642698fe62f2c4124267838a0bec5848aa6849303941fa422f967a203c2e48baf0e29087e1f5804303fa2cf410f82490472099c404822f04d20914128882714e620540e383ed0a9a108c12f883304f61ae4054844f05ae03b41f0427b91ae2c745cb426984d203b44048239167a09fc46b86b914e620540e3832704f60f84419427f84720c0417f822d06aa09fc419422f967a1ecc176882707da108c117824514e620dc47c8648845f2cf41e18a0b047203b4343803d045e20540e2837310650bb64048239066e19241768abb072e07a460d4397804e1c6a19bc8090f6604ac19b86b910660e5c0e38814872f09c405483c8866f094447682ff17050bb63d98b3d08ca0f0c5058b3d01da1a1c01e8aa7038a20cc138843c84cf087c1338a7305d909fe168827e84cf010c124825104720cdc0f48266866f087c176cb3d188909fe0bb8b0c84eb08dc55d4249843e092410f827f03fa2cf423283ff04ea1fec4138731102909d60fe8a7304e909fe10f827f008608dc0fe8b3d0ff611941ff8abb03d22f8c40a427f967a0aac623421f808a200a107c2cd171907560ad8a790846114c2648abd186503d60ad833705d60bb456e827e805b00b437b40d9824e069c03781771815035e1228a0e8087010c0fe81d501ae03643b488030b821c343ff8b3d01ea0e5c35540f5862e2cf409182cd11da27fc31f88010042020446040d981b2083c234821f0e221abc2e280eb004a025c07a83b308662d9c40e421f83fa010c0ea80d701b2083c234821f0a2215f42c685670a261732288c5110cfe1ab432088130a2729245b345118c3219f40d0870f00460abc0498acb14d22ae210fc1c9167a087c07684d909060d1c20183b709c613fc5d3857c89c72cf433e81a1055e0f8226cc713104a11c61578ad8843f04941208b630392087c53644698e2a172433f880e83b301040ec88c30219083e3b786ed0ee6168413880251771036606b81d5062e010c59e8123059a23b44ff846908e2083c18b88ed03fa072406c8b3d0c32190423284e304e2191a238c8190c8a20844e385c881b32cf406c4469862e23b459e862d0dda10a607488e481af035c13ec8030e1a2cf402f40d783aa010c06b827d055e0c5c0fe881908e223b459e87af0d6604ac54a427d855e1dba06bc1d5008607f41f580d704fa10a459e86950df6025c1404429967a0d1c1db8429166a19f2214cb3d173909f659e87af0d661c543fb80eb05a228dc0948a2c81af0c5c59e88ed01ae083e388820f0c85036602083c304fa282c21440d7862e23b4238818d03fa144402081c9167a119c1e1827d06ce10445058245090e2ea453b82d102522ab416e80d1021e035c37d84d901b211a2288c31711da11f659e805f0c3111c63d783f90e2a191402089548337066c56544298d7e04321f5cb3d0ede017c376421f82522bec122821f007a293a1e4c0ed167a042c1e48a4508790f86138802904ba11f41688ae683ab0754401824990120ac438641d583aa0fac40c41d587c207f41248045085220cc59e8bcb01da1c6c23881d5147d11c659e848308061c6c0e48bc70b9d10a60fe8045167a0c345b781ef0e1d0c36233843308520c3452c44298ea207545b7404587c22cf44168045184909260fe82490edd0fae40f82ab05f30c8459e86c3117d09d659e8b6e84932cf43ba8aaf16dd066e50a8436832f0b44586417382fa0faa022c6271059010e02187f90fea0abc37e80950e15010e0fe8043008a1ffc0b9881d02670abc5e540458086065c0fe8045053e05f459e83c3161a10441688429175101160218197167a201c5e481c9153607a458f829b143e02540cd4043832e11c40fe8803105620640be81c90a26144459e83c30266284450584430082010c022824515e619145d4882905a20be457d8283015a02ac410827504920d72238c7730ede1da43b6829f855e056c0be8471157a0faa0cbc1970ff61fb43fa82ab168e0c7c3f7419783fa2cf40cb87ff100e200c404817d053e201419683c3161a10441688355085309145ee87fc853f0a7c579419783fa2e3c5d6815b032e207c47a881c832f07f45c78bad02b62cf41e1846708ca110c21983f108de2bf4514817d08520b5c0cb4afd82b62bf460e883305d62b1a5d6c82b10320724099803d0082019c3224b8f8ee61dbc3b6877503920aac557868296eb16fc46a870a969b017c3854b47967a22fc0f787ee94cf04845338232967b0d040d08341100e0bd440986bb0b992c46128835495ef30745348be295d32f046194abb84a2099a557c76b03de1da217cc32d18760d5409482d102160be41604a0f8686283a148c273052104d60e38c4881f3132400d8c32813703b404d813501f126fe0af89be952707c4593469f85a61a7a151c2a315252aae07486ba95270c745494a9f85a60682549c2d315252a5e0748343147d)) (q (ReplayFast.packedGroup 6 0x11b41d780e9181a2fc423a842708e60d9c23782b70a2219bc309820105160c1407c4643856e0c841838a588c7b2a8437844d989b2068231ac1bd186e1c4a319c34d01a9075e0eb83ec8c4f17fc0be85dc8baf03942eb460381da2b922f4c851174220f22edc17d00c9175e07086a682a709cc020815280cb2bcc0328b4a8bab071c0f5868288c3039423045c996fa21e22e3c325064e225a217c8ad0cea020c3f3439d86662964236834305e20d141ce842f0efa30743bb45bf8ce2197c0f586668b770d0c1a285a88b6b28e457545a185a6113a2c2c41117b9060601581808acf05542eb454d91d6248c0d9452d82561a4a21cc34506821e8a1bcc12b0b6508be117837887a710e41e142eb85d60f4a0fac1f503de08043c34447888e14b404286708a5b16f4223863c893f20cc3fd817d103d11f61a383cf16ed11ae54a85bc87af0f5c2bb421f8b82087c2e4445986fa00e21c1c9f10705111e040807f0fc90f5e30080830b790f4e1888b92873f0d0c1a28792873b0d0c1a2878e87370d142324395816e03321c9c8cf11ba253a1c1c7fb037e209a1bcc5bf037e171a117c1c1037a17520fcc9c1137a05944e241cb88b20b820d8c3110d4905e60ac86bd16bd006e474801b148d05060de814082eb0a940de815502e905060aa815f02e904c611d891c81df2ef419940db88da11bc2178446810f06fc61989f709920b840d880db00ee021a057c12b14a9026e1ca83d681330d0452c408982b605ca001c1f9000501ce1a08c46803b0b2c5f0400382620adc190833108da0ebc0e580030a9a1612001c131039616ec0018575056e0c84198846d075e17a45f881a0800702e424f82b706420cc423583b908da104c1e3805301de16c4076812b0d0e050452b83d3013603ec0398099014e02bc00e839d073e034c1cd837907060e4c2ed8003009202240bc89f481df06842f482b706420cc423683af0a2608bc59985fd068607243a480ee83970adc190833108da0ebc09881cb0342197456a41cb83960adc190833108da0ebc09881a1180211f20e5c1310342049c29682b706420cc423a842708da0ebc0988b1d1702159c18c82cb17c2072a2b3c2b706420cc423683af170204c428988768a9b30040d0452d82620adc190833108da0ebc0d08b810f91144e04a898c8a230d04285c30f08c91426070869a89c70d0456744d9868230920e5c5e91076072c439447d8b0a2e04365446983820b6a117c8771702180a022c22f008a18621fccbab07f10d8e18a836281eb080407a41b7848206da036c12300d90ba61748a06860f0d041834463801223ba0a1c3150285113e1a08aa4888f0c444bd4441864a1102163c155058d082e1a0820a887b0c844f94425862a2eea207c34515a50a46191829087f32a4431142d585aa080432943eb85920a1a1f0c15902ae17421ebc6330f7d0f2609b8250878304dc61d439981da2aa21cbcba516fd0dce43b88ab174619ca1b5c1c9157d0d961ad81d500990cde18c82c913fd075e17981d6861b0d141a086908603049c48e42fd82460522176c23f144d07d63bd81f50efd0b5633086568543009c624427f846e0d3a13dc34504f5059e092816684fb23445cc427b86821e7213ac12911b109a611e826a84cf049c52640d98482036212ccaa108d9095e1cc82a0806f02040fb803684a30b541ab424980fe1092118c77502561eca0c7c231049206440c78906849327940ca89088463242c4f4819313cd07f61eb8a5c808b08bc5d8400180022c5402241d584a22dc20cec31f14b10436015897080cb111421d404584fa07f459e8065033a1eb40868065033a1ebc022831700022cf439f87a502b62d5437d419d80ca1ebc022800103aa16d40fe8b3d14f606720eac317047e06dc3d287b1053e1eac1288230833b18d40118ab90f5101960ce806503fa075423e84d901062cf421241d5833a01940fe8b3d10420fe423283ff150e203a099c083164501960ce8045062e00040fe81d5026608f45968b3d0906100c1c6824900ca017c2c64065967a01fc011806515721c3c0a186ac84932cf42b38641175e1862099c13303a908be01380230b1904ce0fe8b3d0906100c12b815b0266204c54985cc83ab1c541fc81fd167a2d5a0cec045062e00040ce873f045e07f459e8b4d167a0abc0ea805f156e1c4a0eac1d504d108be18b80010e7e07f459e88210fea120c1f6842708a609220cec04500020c5c11f822f036e07f40ce8257967a2dd20cecb3d0906100c0ce81e91651067659e8be30339087e0ad85be83c30a6c296415181062a3a022c1fd008a054459e81e100be1c6a0f0c31f03de2cf45cc8447117d054659e8150836f2cb41e84151902a0aac186870e811b009c56d4001800209f2021c07f00420d92000c21f0086000411c808d041e0fac0fe8b3d02a2119451581b703c22e9c38741e1838e03b45d384e2836f08e410786b7055e2b6433e415187d607f459e86b3105602a41a383ab1852024438a410d8906100c31a86fb004e2a1c3d4408d821a0fac0fe8b3d011a18d41a383b7145e1bea086c8f9000102360fe83eb007f04ac0728b58800309f4000821f07d600fc122810d03e6023413f410d83fa2cf43fa8821101e06fc0f58462811b056c157825903aa1c4a01fc03f00020fac0f98215011a056c13f408d92e2) (q (ReplayFast.packedGroup 6 0x6460c88073032906b62c180910b3106562df8195020e0afc4e84195856e06462eb866f0202265a0c3c281043d005e3f288b10dca1e6c0628752802b000c2eb4005830e26cc47f89b1136e26b416c8005136e06b40ca8353131626b4003801706de00520c3c9b71372061c12d898a830f26e447f89b7035e26b40c883f706e226dc0c38014832317044db81c3030f06340c8818713690b6616c89ba8b8326dc4d981651361005600a899286a70d4c4d745a186220f0a28fc3170e7d095e070809304ad066e0708093055e066a23ec06f014e2e22228c33913b90e46195833a808b01142e0863f00421c3214bc2d3052d0d8e13985a086170c64476429780061fac09587a2834f090418c88d68087010c3ad845106c630820a1c07f02862fda021c0430d5622dc1a0851f08c9010e02187a118a61d6c0d3830b114e225c0e7823f0b8e0a5c02183d10f410a5e18088b7052e22ca185c12900861e8453e830b0721069e11f80430f4204840d38a75114d069e1a181a70fd2039460f40438c26010c09381a70fd21d6c18a83450c0e0d2423e4607834e1fa43ad8613008604ac09383b1862a0d141e18a0b03a9010e33b81a70fd204ac3ad80430c0d04f6094835906ae091416883b1027a0b7a309c6e90cae1d6a216c3131735069e1b1875b034e19dc07486a086c70d0445b41a7834e10b41b187a10d4a094417f855d0e3e229c44b81cf0496105428fc3ff0c25069e21683630f421a940bb8a67116e229c0be81a710a910b61b181370f410d8e3ad83630cee03b41a286a086c71d6c352836305960c640918be1026221ec45788a70a3e181a1b1c8b3116e21ec3ad86ad0b8e09c41b1842d16cd1ab60e388968d570c543ad4477980202441d9806908ed1a9637488b70682156c3ad46a191ca21ea348c72701221b02341c2bf11a519fe0158977067225d233dc1f103d6165a23ac31108e90b3e167875884cb0204132441f883e1a22337c66f166e1b9a337c0951785089e11384e887d3049418c83e888af2dec1e2433d86560cf2220c32905962db41e440a3813a300406f80a284c30094101826107d70ebc1fe866e85fb1c3c17e867b0d590bf61f58811102609cc33f82fd02521dac16982a708810bf622b82fd0f5119fe22b8b150f5119ee1f588110ce70a9c070809d01463002337c0f305f62f1a062c0df0189115e40983eb10220b4c18a8b3d054e115a1f5cb3d07d6203c02f870e8cc30c54550464181c203121f5c3eb0d5a2cf42ad870e87d70fac15d8815125a11b41d780f90e1e1ff45f88b1d0c810fae13b8b0a874b300c1d243a787d603e2062c091018a0e9c3f845bf81ca038435042d585aa16fa32ec6c901221cba32dc1c703da213232bc091081d194e15c8a628c9f0c545a1464d8b0e02a42d9450981ca1422323c09d00562462322cb8b0b0d190e4a5894502ca251a2a6c315102d0cf615d833c80af153446f816500ae25fc02b88f1124d18f616580d48c6308e41074617862e23b20bac15f02e90d860f683c30fee101c16883611661184e418889710f6145c42a460b8686091c570454787da2f6a227c273089d096615282588a232a7441143e984820fa223ac313062a1cba239c765018a1faa234c679004e21f2228c87b004e19da20fc6cd004e1852177c09505dd0e7604980950af10dce020874a866717ac43a80810cbd0c3e1a283410b610b3e14e875a8557071c0f68afe84b311a42288290843f1bf40d04209826e2f5a0f7c32f04122fea0eacb8701a1021e23a842708e60d9c23683dd14e2021a039c2ab00e5058e30b80a90c1501ce03982b10341052e1f0821e8237048c0a540f580a61c6206dc0db026e0e5407a40db865e0adc20f80da81eb03e415b80db01ea058c0ea40f5823603e415b80db065e0b3c19881d506a62bec07a41d5824a0cbc0a3411b81f20adc06d832f0236107c0b1c137056e0c841ce411b81f20adc06d832f059e0cc417f8b1101eb040c539865a81b709640ea816302360dcc12c81d502c60c84187833308da18f4187846d03de03d4390815b01b50dce12c82e9826e0bf20b1c0f90246058c039837282c70c3c496846d1542058c37a41d583aa0ac42a388fb188d07be55086ee83ab03e40ea854706420ccc236830f154207ba0eac30f0e4624b4236841315421bd40ea873b0e8a073c125817d0341096630985470a22096404982e88c270ac42884259861e19ec12c892c8a8f0cbc271451181f209ee19784e304f62b3a271c10312f907be31887810f1207bc28842eb82b62e7a174c2e905d6296223bc0e10195107e0928146866304945894131824e04c20ebc3fd03ad0c360e3836285170af458540f989c6000c18682cb06320bb4405830d0596138c001841f06420adc18c833108e611d41b3842705da0a2c1828ac908ee03e42a3441f861a0b2c271831904762884001430d8c860c84568841f061a2b3a20fc4e3083e000a288c02715662dcc19844e380060adc1878321066611b4237851109c61194550834110d607543c144e38c860adc190833308da0ebc5f880030a2211bc0748319061e3034271861302460b2c13f8b3f0cd5144615b8321066611b4001830f0a222a8452c8341162a1e0a288c643056e0c84199846d075e2fc4239843f01d214443278c0d16961834399864c8a23190c15b83210666) (ReplayFast.packedGroup 6 0x7bc2d682bf068215ec1108367150a1692110c251033907be1a0808703de0c4411085a30c2e15ec50e8b5084a307040f780e105c108860f785d50b4907d62d38259033907be15c819c820f03943ab40878b66169c043831f159a26542dd850a810f16cc0fa81a703de16b42d3831f0556169410b8087020e09f2043cb41056e2e8c2b2849102760fa404385a283df01cc2d941d986820fb20ebc2d304e60d041e98292832b0a9c0ca419d833a17320e9c315068e0f3c4b980ce833b06740e9857c833b0aac0008315033a2cf415f85cb07a62d2a0e9cb3d0ab60aaa0cec5cf02af0adc59e819c82972c1c0ab81590296192c010871c83a308fc18041b985420aaa0daca0515a906c64ca805083270c4c0eb4119854e2ba208ac1ef0bd1037601381c900821c94200895081b31ecc07186b8815b048408a40ab84e62b1203dc1a1068201ec567875280f702b4055874d05962db43a780d901561d34056807b0e420264032809d054e05f43a181310556305c4a040d980f61c8404c80d90e2610ec0aa83fd144a1ce203dc099062601ec055874d068202b431887430392037414d82bb01b21d3c21d827305a60c94301844506ea069c61880e7014e116a06ec099015a01ec3188743039202ac3a6831305960d045b682870e9e09b41698325054e180c22081a681b302ac3a682bb01b902ae0398753055e1ce405587210e7202640e3832700f602b43188743055619ec01580d908120794122861706520d643118c13025207640d340d9813202b41fe80d915d6188a055c09904e219ec57b407b82321d3c19681b501561d340da81a103261c8438280e5055e301c03d40d9882603620c9c19303721d340d0809903621c4a0dcc0ad059a04643a7800316da1d4a0dac0030ea5046614783070e0a000c3a9832904a202640948a42815b06e438281d105561ce4015868501c2068405683c10166069c0548964815b04643a980ad03a20cac14d833b0e7202640e38313055600ac19381e903420d041228546815b06d434280e103420d0405641d18e9e0a9c0da81a10d0a2d2c2188455104506e60da8685034206e43a78273054e2f0434f41b983421a140da83770e9a04643a982bb065604ec37141b5834204643a9868505a20b4c3a7832d034a0d5c3a6812903360abc0d38b51026e10dc5a2870482330adc0d08341023103be04f80ee83270ae4389411994b20c7c39c40dd96961d3a056c2dd08a62f3404c40ab85761b8a03dcbd1013101d60be8041141a25441e2807507660eb42248411141627f41108a6b05ee07440e980ab015a0a0c0dc835c80b30e9404b80e301960c5450d80f700b62122009c09704e203ac0548a5316c204641d983ad00d2112450583ef05820b0c23f8059032603740da807b002502960708091014a30320d3c6f301d2136207ec0fd0f2a0ac41ef879a81fb1bcc0d3879b090203f2179cb8111aa0ed41798403178d0ac615886f281fb1e5c07e85aa8567055c159809517650f7e1ef847c834f000c19785ab0f3624b423683af18021a3456b862f034e03e207ec09d064a03a43c3802b01fa0eec51a809889b31e1c04c86bb0b550f7e24087950ec60f7c1688a37025213621efc4810f2a1d8c3cc8be907bd13663ae86f289030aec351447d8f2e1eec379446f875e144a225c52d0d4d0e6e2c38689004a1b321b0c7f90ece1aa4320870a856b233434b42ab85561664102c2050b2214ec2c64205840a0a642cf82b509b108160dd817505920c64494859b040a167c580846f06c208e4582839b0b110d862cd82050b3e2c042378929167e1652102c205037605d41f48563063203842bc88d70c6216541b08589009e0104225898e840b166c4948a9f037608142cd82a702ea0d842c4834508fa1444318857888fb06ec0ba83e90ac608141b085890b2a0104027859b013a260a225c59b054e02744c3833913110d8619483c9037508162cf859b054606820ddc1bb0896167a0ddc58d0b1605d407283610b2e06ec28781c1040a147c2b143618b16163407284db0b361644494847d0b26057c240858911960d82240c0e509010d860ba8593047a0ca418b8b2d06c215e226dc2ab0532166223ec2b90b1905d60ba82ab0b3105d62c7847d02ea166a23ec44b0532167a0bac5910b1a05d42c9444b8b220c1c225859287230aec1c843f9838e2b8a1fbc23d16590ad615a858c877f057c33f439d95722cac0aa82fc86df189c304419d833a0bf21a9c5dd163215da0d6c39d03590c762ef81b285b30c6459742cf85920c64185801905da000a163c09d00090aae2c881a10b1a0ab415585928377162c0dd858885330ca415d82988377165c4948591068a0fb42118925058e163c0dd858c858f16342c88597068a24a41f6846d059e114c1638597042a185c58f857905363062163c597068a24a41fc8b6a837706ec1638562859f152c4fd859e858f055442682c717b22f140e28177048a1b6c2ca40d983920362069c241024e11f406940ef863a03bc14942818eaa0b3a10fc23d16c5070e157821e81331cb443985e310b6026443880e9064a221401580fd077e10fc5a5409990e602640e186c7050221bc15fc2cb16d90a06396880104b70ae456c421f81ca017c60382f109b5026643a832110e60adc04c41c390e61cb40d7c3410ab5065616980e51261))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0d640c9800e002c25b406382420324031802502ce13c4103811080c7048403141118222135c25d84d503670d141898187800e002c5ea4111819200942a98167132a13da064c00700161254247849309e60f2c040c069096d018e004800b0986218427a406180c202040d980610102018c01781e9019204440cc82ab094e12ec5c68023046e154c272411180c600bc0f48111024608340f681868223002400384a5091e044426241ed862e031c13f81ed091a2e4424d41ed8012001c0128553073a12cc202838f09d1061e0048007095a125c28d81118b6a13a2064c009000e137c064849880c70024003806309be12640d980c9899e12ba031c02f03d20c5c03180c903320bb425340c9805e07a403180c903661232064c02f03d2018c003800b004a03240888186836704940d6c0c70f71061e01781e9004a154c18b839d157214d429c84b10a360b24198406380c60e2451583ff030e009c500418785562bac27040638012001c274828700c5020604084b90abe14cc27783410012001c4c0417989d213ba040c4ef00c2002400689950a92020427e84f3079a10640aec4870a65020600384770412134a030c06101020574251808100c205742a484ef0a660094101855282bb05740bc849902f2003415a852683070854017417982f20aac00682b509c105e60068009090e106c1e7841707e210541ff802f03d2154c18b800709fe009c2798493091a1cfc537849682bb057429a416794b613ca0aec49b09ca2aac2944111880a0edc5c0408180c2154429f8537039e00bc0f48009001a088c03d841b079e13cc0d38329182609140c1849c80c30024003815d00c213bc58a84fd09e60f341c68081097213a4299408189de2c5427e84f30796112404085590912157a040c1250632052a030c167062e066419884a70012001c00582ab010201841c2838d141605e426a811105ce09620bcc31703320cc425383291826091426f851d09c1059e06383170662059c257848d02f212a45c08a4109e505e61948c13048a28c425841678012001c0b38bdf00c5059e01080270931057600480070aa201ec0ae84b5099e12720aec317024a052e0638b12828b03dc20785b3004a1e12086c23911ad02d615583c50371027e610807a80e30dcc37c406f8bbe24aa019c44707ad00c62eb8031142e2192018c5d708ce285c03484730d4d00be05a802f024a059c0388a12805f00bc019832b06760a6c05a81f3072200c40a2809f02ba01bc160409f819a2c5405b402f806602d404f820f056200bc13e409f816a00c40f9819d03f208bc4d4809f13c102d628c8031006602d4195839106760a6c0a28179008a052c0fd810c82f300cc01880b507220cac19d829b028a00040c38032828b0aac0ce814502f207b44a983e10acd05e62e882b30bc905161558b07012a05e415985d0816b00c401980b50ae605140b1818783f609f20b1c717155620120a2c573055606742ec85e701d205540f68bbe816b02d4019802f0c8d02d6155819d04d60d241a6814901aa24bc09b8057037215843208574805f15cc04e802b12c6257c4ae88e7005e2582037c02b028a06cc13e891b03e20304340403184d200c40378033035a0aac03d81f704ca068c1158543005606841ad80b502c6259a037c031024a0904037822b034505162bf8093160d00c601881ad00f6087c0a28b71030d051650c814514ed061e1328239006606b415581f716c623ec164827d0afe2c1c04982af030d00c6018821f824a2a32018c033035a0aac03d81f70062091c1948c130c42013c2a1403192ae25e40188990841b0b34091821e835b09a4132820d006607cc0ae81ad127215cc022815f134906b6048857f1286027c49f415d87220b040ae81ad006e1b82160c939133203842bf4265859a0dda107c1f103ee0262106cb1d07d200cc18b873f041a083c1328293881e06e2132c3e900660c5c39f820d041e009404c81f70056256a107c091012a30f40d6420d841a07cc49c420d81220254370868f15b61b220b6c0371556026201ac20d03820992019c03502da0254019832b06760bf414d82b1041e0a4c180857e841f0b04107803306560cec14d803502da0bf456c82b310810b0609182c082db00d4019832b06760bf415d829b056217c4331802115ae03a41da80a506fe1b4c18f812311120b041354035806a00cc195833b05fa0aec39d87290a7605644a940358562187c15580230e5100ce187809d006605b417e403380660ac42b6403385fa0c3c1e0809d03f200d4019895887830c3c17e809d02db24f449f816d12750e96165837782460352187c2b1061d0c7e04088bc861f1cf42f9866515ae0ed4201837f00420bf442f8207036a00ec1ce8883010220fc11c826b11150c0607480a485631464161812505620c5c1988a1285870494038c07105830d2406a42b1869201c214ac43116960682149c935127205b449b428780460aaa13ec02b123d09661a2848284a305642f74221804a10b20fac0d100aa0f120f1c1f7084106e6494819d0372069c4ca85bb0b4a11941ff840b0862078c2d185170b4d078e0dc81a7132a16a40e480870652169c0f68b5f0b5a0b245b685af03c609141aa82d1052907be02f82aa8373169c2d2830f03de15940f581c7037107be2d881ef03ea16ba0f7c5a7010e) (ReplayFast.packedGroup 6 0x46e3c88ace822f0adc17c411181ce207a087c2a710450416163874681cf039c3888001167a041440d82bb11ee156c16586ae820b065440e40e780020a6440d87ab005e171407383390e221ffc01282a701ef02744a040e780020cf4163881a81bf0384072869c81ab04843dc407d838201f45a483d8819700941f540c985e20bd404a8bfc817f020c42440bd920202f405f8996818f068404a88b4811f048c04740c5865a0ca40218101058d0076194832d0039030e3398614816b19cc36b40ad8ce61b7a050c343062a120c20c8a5f007a045c049c6730d2500b6194839f065a010c406802d1496019433a402d865220341cf832d008600b4525806510f100b604980270f1a00b44434093804e2a1c5ad8404811b21443288843107a02343bc408f8652051a043c2d30103068433986ea80df0b1c441406586520cb4182828a80c71cac030c867055e144c62183b305e2301202ec995115901462078661155a114c05082de8013014400485bd00b7040c08d40518b0e0aac04882ab05261824155801306820c5400c85df1685004e009805b00a20d4c18e4051800e26542ff80130bba016c2bb8609055612842f585df00ba181403a808717e6014202ec5eb00b6004c2ee85770c120aac04a82ea80b7002424285bc8027001c30482ab0942016c58e858700c2181402e83d10025018600485bd07d2016a02ec2ab001216f402d8b1d0c1219141e880f7037219341d680eb141609d4085405b847a00242de82ab0bbe0174043811d066e1814030805b16590186304805d010e00242de811d066e0aac2bb83410c8a06ac2f5405d8bbe2de4155405b812a22ea009c0130371014600485bd02460c64165827f0bfe105419b836f0bd60724125401d8ce6010a004c009003a1812004c0090bfe0d0c155831500a2016c2328a2b00ba02d402882cb01a9017618585de80b700242ff834305560c542ee83ed08a6039432985ce80a31824155858700a219040dc40518b0e038c00485ff06860aac09d831500ba0d1c235864f14060f6c1d583b70252029c52e80cb01e2016c028405d81220aaa028c5770093039c056401d801217fc1a181ee801317ac4ca8601055629cc10b805100122ccc04340098556265430085eb00122b6c2fa40098012181415585eb0bbe007c013801d0616161c0628608803b0d1408480090c0a0aac2ee8609003a161c165812706f2074a00ec007068a0aac4ca831508ca0ffc1a383cf081e17ac075821b09422e1412e808f025e01242fa8a7307022c9c0a7835e801309e400e80090555007600e860880a32a0c2bb401d84f20aac18a8341068e0edc1e7801d0a2a06e40a280d30c8900764ca813b020a00cc037400d86260d1a005c4eb150a23cc1b383f28013177430286090bd6025430840078016001c56383210015001e236801d001601cc028805d0aaa0b6420983dd001a001c0048545132a08e403040098012003426340618a9e29bc290405d8682315400540518012002c039846d078e0e1c0038051099603e425d84c309e613a425e82cf0949014623683a30a090076001800b8016018426b8063097e001c23b400b80c6002c25d800b003a018c0048007091e01fc010805d071a0f64591400b80a2002c0488093001a06642738b6d044a01940d0400b8102007406f80070016030c1d4838d14ca0e842088009001a01ec4ca84e5090e137a040c31501c6001c00580c6803b018c00e8061000e002c25284ab095e0c4c25380810122031e5f582f5030d020600e80610956018c06f84a480c70024006808107120e145158411018e018c00e84b309ca2fc4294408180c600740048007010212cc27284e90a510206004800d0102031e2438223039e149a040c051018e002c20a8a2b0102137c18a85130a562db4297836304490206208834306260f0a031c06300a200740308995094e135c03d8a6501060e3426f83d906060442031c0610012001c06480630a0213a40138bde80c7032403180c7010229941c48a2b17e213d406ac11f01a9018e4ca80c90012001c08783b5071a018a087c99517e20262064c061003a12ac4ca84b500a20ca425782610919020600e83450102129c18a83e509e502060408009000e265403d80c90131020604080510012002c5328385141613cc087812909be0446532838f085629dc12284e103d620da040c01d00c2002400380810955032611384f28103135c27983cd071a13a4280406389d20262028c55f00a20184283801d09720d040318483071a29944ca855080c70c5427740518a9214cc00e84b90012001c0bc8009001a0e14208815c803b01440068009003a0e84208806302ba1522031c99500c50076028801d09a601840648506803b018c4ca80510a92020420b84490abe014402983e700c612242ac8319003902060288009001a0572031c05109de01442a8806309a6014418a800d0016157c1a08af10ab20c2c53f852480c701440308507000e002c600808107650146030806300a20064088805101661672088c111045604e453b411180a20034003800b0166240a028c1110296014408886170309014602884628297147c0888189000e0444006800b1206118c0898bee8223049c18b814a80c704440314167932a0622088c1270359018e030806309ae066425d87b9024213540d984de80c7)) (q (ReplayFast.packedGroup 6 0xb44ca874b011a0a7416980710b86095c344408d81020312038cbcf02e61c9a00ec02d132a0ca4266832d00860074038808d011e1a242e181950e11023e0168329132a2034196804304e621fc18d810e811b0ca437585c3018901c600e802d132a0ca4266808700e2068437580e903a2239433c4071865200b44ca880d065a010c43f831b00e21d2c2ed872680e309cc4ca84cd021d0076016899506521334196804310fe00743a58a9f034201c4046872680e309cc4ca8337032a1c241f4811d0c5601c41cc86f8811b0e2c055408786520cb4043808100861cd433986cc810f02040168087132a0cb4194804310da03140a5883d0bb621f2043c329065a020402187350f7621e2016c02d010301cc001406584de09cc45a40318686091c46d8adf026900b6194832d008600b415380310d1203840328455010e0b72032c295008500c6194802d06360cb402187410e6a00c404080650eb1020637c80ed068a0fe2018c329065a010c0d08195011e1c22016c0c7005a0ca419680430ce60194372402d81f20ca4196804301b621fc018802d016a071c15080c3011a024c1e180fd04e60202046c329065a010c05a83090212157409080ad048e023408085d701420d444e7408d82120ca41968043016a0c2409b80a0805b00c401680f906520cb402180db0262046c04681bf150a0d9c153815d05b611a2098c0c7006200b407c8329065a010c06d887f063605d409882d304e604644218779054e071c301413182620ca442b8329065a010c15388990c16050408b4175806200b4194832d0086036c43f831b0612157440681751132215c45482a7037e091c45c81cb007a039428187ea82eb09cc087c0e906ea10ec5a5403181f20ca41a08031021e1574266410f865210e2018c89908d22d72016c0f9018e0ca41968043005a00c405a8b5d004e030c1f481010bae2322018c329023610e2016c0f9018e0ca4196804301b621fc01680b5038e0a84061801907d200c41f6844b052e114c087402d818e0bfc18580c5021a046c01640f986520cb4021887f06360bfc04c82a701d2027433986cd10fa0d041698273032a046422f804f107a043440640c7865221fc07c80c706520cb402186730dce046e062808f826e023a063c329065a010c18d879f013a0a9c0eb80c7081d03e6194832d0f76010a06dc32914e502f648080bd11fa2412039c073074a03e408d807301b60fa407c804d06b503e607c807380e609ea011c1750c36008c38e40f981f208e416481a881fb0c8c18640ef80f6294c07e40af83fe21b203ac0af00ea1992057c0af107e217c39e802705fa0554216407581de061c44882cb051a03bc09380750fa61cf418a80af107e061c44882cb06320a6c17e8b1301ca220c1a186d0815f1cf40c3889101de0c2c332885f004e01d43e98319033206ac445823d165a1e2c1e283af07aa02ba0d5c1ff05f906660c3889101de0c2c332885f004e066411c81b5110506660c3889101de0c2c332885f004e0c645968b790f15061e03a87d30e7a01cc0e1804280eb061c021807500e6224203ac04300ea1b540cc888b029603e20ccc73d0086217c0cc889100ea1b545d18665061603e20ccc0730085061e17e8187112200bc0f4873d0be6217c04a8250830f00bc0f4873d05fa061c4458995110617cc42f802505721bdc07480a50f16110436a418784aa0bf4194802f03d21cf418a87e305360ce44be878b068a08a20c0c1fd180101d619780430e7a0c542868075132a2cfc441407580861cf4048888b00ea2ce2077c6d5112a06bc39e404f81de1f2c02787c5030e06043e3404f8f4e013c3da81bd030e1f1c04e81870f8e1e9c4df87be809f061c3e3804f0d3219cc37f404f861618dc16480ef0f960c5c0c387c70f4e05b404c899513fe02743e0811f0f7e1d7c027815f00822612077c6ff01d2061c3e3832f01dd061e0c380030f95061e24087c50f921bfc12d87a683031bfc0c087a681df14f43e287a705520a3c3e582bd098211b41d780f1074e09b43e482d301de0a8a0c0c26f05520c9423783bb087628ec4fc8b2082f30c9c01583b9080e28f435f81e482db095431b86ff0b6e05b43df415d947e0bec6244159838e21320a5c23d05b101d6100885e800f001c03a4147800e0d720a2c3110491014618a81bf00a1041607284530ca503de18a82b9038230d2037c01b000a01bc3ed80e511020ca437180f7067225a42fc40f780de045c002801b0e8a1f6c07282b9062a2da4135823d0da2211a037c00500dd028e22889de80df0ca459486e301fe0aec03782c70bf501be037811703d2028c08240058036045c01781e9000a1d14102873705321d1c031c2b902be19fc1634005805e045c00d80630bf217b414c85fb0572057c2fd809d0009018e00d80f710ce009400d8881005e07a4074802b00c503de017829901ed00160028339138503de08b81e90146216403788830572009419c80f6814703a401580a3004a018a051c869013a057c4af4063946a1162030c2a90145006e13c80630036070c00d80e50036045c15681a1180e2b0a00dc117055a006c155872b0e06056401781810e6d006e13c811700c202540a2811702b20ab404a8285086a100c01781e903ba0ca400d85ef0bee12142b741458b72081c1284139805e2ca208bc1170221) (q (ReplayFast.packedGroup 6 0x1f745f387cc80570004002801300c21f7419285b903d21f3404d802b02be079c206843f05221f7a030c003000a120400dc0050026006c3ed4005800a000a009c0130006006c3a2813b090201840098737000204ec0dd800300c61d1a030c0030026006c3a280010e6e04ec0dd81fb00560e444b68747054a0efa00dc01b0005004e0368061000601c409d807f165207a400980e900de2a043628b81038e0232037c00302760cfa036c06100fe01c4042806d0d9e000c19480130c2e01cc422406d80de0d0408b8071062a06345db806c810b000c0098a810d9d01fe001801b00e201bc1a0807f110101be001801b11460184001813b1652004c36e81d10429018605c800300de0182031c1e900c501c609d800300e2160408b8b2901c617f40f48003003617e42c0801306820db40dc8bff0ba617b40ac85e080e3000c00981170036185c2fc81d10ba617dc03885e080c3045c03080990bee081c1794061800604ec00d80850bf201843514085810a0602030c00302760aec00080df01fe27340e086d900c2227203fcbaf10cd01ce130883480e307fc0aa8193020901b604c88450bee0554110400380e2000c036407180e601b6266811700da212c436865b110d01b64068887007201b43c9801311da1b7c3a58117064e01c43f083e9114a22a4156820a80e3038c1b688a880db00e40db8012807706f40004013807601b4043806f002501b603680028077045c047803b01021d2a01dc07101ea023c03680930fc211ec436807f0075024e108843d00e3023c310866d042201c419a8654811f01bc043408d82f20eb201dc0cb06fa00ea043c08d010e023c00d889a811f01b43ec807b011e300436c82bf113e065444e408f80da1f6407283b3075e0d9c1ea8a55025228dc07382d105720b72043c08700da023c381816d004e2d743e6408f810e045c0e082b908c102360368253010e000c26687e11142045c0578540810f01b431d8621062a19a4335811703b2114c0e080e505720b8203ec03907ed01c601080250ca901b600280730e9619b44368027184500e601c8319062e1a0a025c0b9032101261cb85c880730c5c081400f81020022006c1df01f50006007804b001a00e45b68000808b035400c400f801e03fc163400f8072003418b802f054e003c1768045013a0b1c19c8940801f060c01c400d80fa068403e834b069200e4000891d0592003416882d3034a1c5a006c07d001e1bec33e80e30e1601b401c800d025229dc12280710032012403d861905be020c22e407180720cbc4ca811105fa073c47082e31421003603e800f0df62cf409f83db001a1c32036c06d000200e4164800f00fa0cbc05986fb0dda19f40d0870b0152038c0388167132a2b04088407d801e01f4000834b0692247434a8b3d0ab501f659e855b06920d2c01c8001123a003c35b819509021ad2007c00f00db0b2c000400f801e01b400086b70ce620bc14c803880db0684007c00f02120d2401c800105b202cc164836100da19f405480e100e2265414c81170bb61c5a038c039167a01ec31a88c500e101b601c800100da190403e82990d6901f613981190bb61ac44ca811680db000401c82d105a6069435a86410e2d0146157862880970bf40b1819c801f0d2c1a48001123a0b240258b150dda1a2c3b3862d001e11da025c34b0692247459e804b00321bb42ad868a80970b2401c8329132a0bf414c811707922bec0e787670ee2091410e4049986e01ea01cc1570e36000401c864900a22cf402481270596012c3ba823103a5012e18a80390c922cf402887b308ce0d9c22480490596049c18c806d0ff620cc025849f15e6010c13b807d17c2209a03ec10705362c2a025c0390c92012411d804b00d5012602880d90d72024401c864900a21ecc18a8b3d068e103c54a8a03076e1dd409480a7009203c2036c0390c9201b45f6877480db00e43248001061601f2028c71b062a2cf41a383b70e3601443248bf1101101460288b150ee9014603688270e362cf403e883300020c2c3fd805105a61ccc021407d8cae1ae2036c83302e21dd411f871b00020b6432086b880cb012c11d806c807300e4013880880731c6c59e8c20806b00d45778039012a03940324039806a265400d83430556039401c823f11c60bbc4cb4039828a187201ac001007200d44ca808110f20ae436480e10cba11d403e899b00cb0ce44cb4039800200d40408879003a00e4371829b009e03944ca847500ca01f643383430da209ac11e883880cb020443c833910ba25a42f240398e5e03a401a899510ce020443c802f03d2179442e802b039e05e41bd8039161e2c1a01ac72f013203a403280010572179407f8035014a196416186c880e3120c233842706ce0fd2032c001010221e42f28099143207a4032878112fa013c072807c80cb026400081e90e5e0d1403280f70d9101962f2872f068a07040408879062e01941228ba905a200d432c88ed00a220e201acad7162e00d2032c72f068a020443c847504be2b842118839075e185c58383c4805b01ec23f81a6803b0cb41948081003a2c6c043802d132a01c4046832901020cb4021801d00ca203418d80090126009444c8893011e076c2e188428127265404084cd0012137421283fa811f2264449820b0dad01c61948081034200743ac832d0086) (ReplayFast.packedGroup 6 0xec00f8ab08093028412282d504bd00b611f8083068621fc1a383db08ce0d9c00e8071005a013c0298098805b020c1a1804910fe0f0c208802d022101c611f8083068621fc1e18411005a012408881bf0131012611f8083068621fc2338367069201c4120834d015e021c05580a7003a038c073804881c70904057834900e2021c07c840e8177007c093402d848a00741ac812910fe08fc0418343069201c41a6802d0176091c0d381d300f502ee0418343069201c41a680c303a6031a016c343068e0edc1e18a0b01c6091c05e802d01de023405d8a1681c7030c022806b01c6307a099ca11001104c605880af0c82021a090c11d07a1006608e801880e304740908071003104760048039023a04be2388012824f288c5e2411d824218f208dc01d013e01fc24280a3016a2c5406e808682330b4c004409f890a21fc04f411784320da44a6411186d60022087c01f15350436242802301b502460498091011d041e049855b011d02fe04f8067017e041c54a81291511041e1a1807e817f0c1c04f806700ca02fc03d409f805600e404a834508ca0ffc086404180fe01ec122809e805700e404a834500ca0f0c208802b00da0014049801d00822a6412283590252011a015c039012a00ac0328aa107aa01ec099809a805700e404a834500ca01fc01580410136041c1a340f18436090a044c21b0311000e11a8002810708ec0014073846e000a037c2e906c9011e1a284788073047c183804700de01ec03980390136024c044806501062f345924089808e1454039c003012621fc08f804700de01ec0618b4f00622c740324047821e030c044807b00e6004c057809301e2011a087c0af011201ec0df807314a20c1c004817702fa000c5a78b1501360544032823309f2071412280c303c6003a066c08315f102260398013015e00244ca8003019a010c14082d30112024a066c0af00122654001817d00e6004c0cb800900e602bc4ca800314a22c0c061824514c101ce0398043021e0b4405780cd07fa042a066c32d0c4a033422980018ca60002087c0af0012043c03d899505d2000c0c480cd02fa04044e5410f962a02bc0df80cd05be114c1fe810d815e042e06180930a2e0002039c0af00120b4c13982cb023e176c08c800300e601ea083c3cf0d0d002e04a83450012002c16882d300860cb41ab812901da2234505887f0785002e05c80f7001202541a2887f012603840cd800b002602bc1648511089e0a6c47b8042813f2d3c2644081813e020403d4105862a0fb41ea813301b101be166806e810302045ca40138102004a07ec081073500ce0408032802f020400b40fb8102107a021c081008503e6040869081ef02043e140f581020cca078c081179d039e040838281bf020421c40db8102177a06cc0810c1d03560408160819b020427640cb81021342064c08110c5031e040878c818b020444740c381021d02060c0810ec902f604087e4816b020441e40b181021b02057c0810e4d02b60408842815702043de40a781022142052c0810a45028e040865081430204338409d8102185204dc0810e11025604086f88127020439a408f81021b32046c0810dc9022e04086a6810f02043bc408581021a4a03ac0810f0901ae04086d680cf02043444065810218aa031c0810ccd017e040865e80bb02042984057804a2de2029c13d14a9002604081a101d2226443e86bb001101360bb804b845a000a010c2b90001007e0aa8000802700243ac801f0cea00840098995152e000a00fc01f00060d0c004875911aa21e2024c349027a074a00fcb330f3e012c3f3804d025e01744ca889300a621e4024801e809b1d64599879f00961f9c528823b01d60d145ac840f00ae282c08581d50176049c373404b809600243ac8879004a01940264057862a0f0a026cb790f3d012e3ac86e7035e22d200fc75915b6007c0e3823b0fce03ac1a28a510aae012c37383e7163a01ac429803d15c20ec45768a9b09160934096808b029e051a01aca51029a10bc547402b859a08f401540238272008c01a8339009a02c405e404d827200d419c80010046190c031857e806b04e402f800103d2008c4ca8aef009a00d40c2806700ae15fc1c9860c809b01d4026816f02ca24544d380c101450136042804d02d6244406089a080eb01d4043816913ae267c060890e810f278c4d580c1122d01d648989db0182268a031c03500cd017e4ca818b034501364ce80c1121900d64ca892f0362302402640238272017c066802300c602da011c99500be2cec0c2800111c6013402b800305960e5403a8b1501fe190c01a818f004a008a01ac035009d02164ec816b13a501d62ba85710ad60a7c2b4405f869218ca022c701008a1f440648701008a017c3e840458faa1c0418a80450f6e02143e781bf010e0a6c153828900e9021602780450f6e1c0404287d50682059c4ca8429000618e4000817d1502055428489d4810f02141a08aad05a20b4c0d28074808b1c0402286390faa0d04043404585921f54042830b008a1a6c3208760810f10a4027408581021f5a03fc995000500e601c810c80e700e413f407180722f82037c03913fd01b601c88d680c700e427d406180722c12015c0391441006e01c834e80271d644568893006e19d2002c239000700ac0018013000a16e400d80010722)))) (q (q (ReplayFast.packedGroup 5 0x1214031803b9556003a01cc0a70132039c00f821314e627b201ac017006a002401c801314a2000401d807f02fa0d141e18b0d08220b4404b403b8002014405740398002074401c80af004e2de201cc1d1001200e43998042807301fc0be8001068a0b4c5798449089a119c03282e502a500d603d8001017a11341b38035014d005e00081090072005c000804b007603f45bc403b809601fc004800101521134330848b0a9a01a422483d5025200ec50482c5014a02ac0bf812d096e0f8c52e404b813601fc00480af02fa000408480f700ce0d1443f88f3152a04a401d40398012000401c807b0c82023201dc2d105a6020c1ab4039801200e4070807f001200ec057817d000202a408480b30112272201dc0010152043403f8109078a115c1d98129089228cc0218aa305a228240984039821a01fc00080670162032c05083c502fa0ecc1d680070892104404e8283024a08fc17b8b870445006e04f807a802b014c0574001803600e400a8001015e156c058401586820022000c4e3002a040446488c708ce0d9c0004015962a005201cc01b01be02142ad8094803700241a0801b010e025418a805b0182119c1b3803581ca000200dcb15023a00e418a80090682006c03f8347076e028c040803502ee2b5408e8039062a0d040828af5003e017a01ac341023a01fc0408039062a0d1c1db8483084e007401d8105037e012401a804b017e000a01ac03901d2047402f8341062a120c20181c500f2018c16a80430e621ccc01a40bf823e0d241ac8113019d00ee56a80388037002400d811d007203c408f803b123a004a01dc279025d006e08e8039062a00241a0801b0596004c051817d0075028e0138c208077065c00e835501aa035a00dc11f0076006a04bc01d06aa03540e6403b847a00ea013c0b5004e028a005c0970015028603f82d10142043408c804316062a8c1228129001205f4075845701e602a41d6858500d5028603f818d05a20c54084800902fa0b4c0218aa301660224094801516b22724054808a81070cb4021407380ce0424005407190fe11941ff810a80b3024c5a7810e80a7026c03280bf048a033201dc87f005a01cc01d80af013602fc06a8245026500ee039802d00a6004c01d8009015603640be808902022522029c0e900e60d0c016805300b22394051405980a6056c039834310fe119c21983f1001205f45e88ab105ae2c32029c0e900e60d0c43f802d069a0d2402f804f016a0f0c02c8a3f088603ec004827116ca2ad201dc343005a21fc1a383b715aa119c1b383c308860d240048053016a05f4579804311ee00ec0f040538686119c1f880270146) (q (ReplayFast.packedGroup 4 0x40c08b400384d2000600a800116f2001c12a8001068a000c00b801f037e21fc1f68423001a0914131801b00be0f0c505801100aa034409481490246041a006c021002e006c02f800700020d1412a8003003e03ac43f8465077a00741ac8129064e011c5bc8055001a2be2010c0170036017c0038001068a0954001801f10fe0f0c5058465145600745708a8f048a0d6409481f48037001c000834504aa000c00b801f037e03ac43f83ed084611941ff801d03d6071c39882a1002601241ac81290012006c12e809c803f02d408a80270269005e43f8001068a11941de8011024a000c00b800e800721fc00380010192030c05681bf0006002200dc2cb002200040918109016e033a00bc011000203b451e812902910056000834500e202ba008c001068a001c12a887f0906109c00880af002a024c02c802d0176007c0e28041009a2bd2008c00110fe001c12a80e70012005c0018a73068a013c43f815100be00b400888e3011d00461a2887f08ca28ac52980b90121000e1a283c3141611941ff846707e202ec511801f151e2b840ee8af5033e2c9c54d8077048a05dc0bd824f038a10740018371007a2e140084017868a21fc055802116a5001e0048017006a006c01c811b003a1214086807f0002010c02f805d000d010e03f800101ba) (ReplayFast.packedGroup 3 0x1bc03f8003003a031c00a80c8801f003406d800b00fe0d0c001800f0002004403e8063008a050c0354011801a036c005807f0006003c00e8011018e01fc00ac0dd00c5004603a804f0e0e017a006c003001e03240008b1d07a20042005c003001e002c00680190023015c063400d80060314007800b004a080c00684e30066085c499400d8006031c007805700170324001c00f062a0004001800b00760264006801906160fa403a808f009e0d14427400d800600ec04c800f006e017a005c00f00262aac001821706d2002c06d80f51265002e000801900ea0d1420785a10016282c069808e80070864001400781b6))) (q (ReplayFast.packedGroup 2 0xa2005c003000e0004036887f048200aa003c0070242002c000800d068a0c541e18a0b001e0044069808a8023003432b800a801f002c18a803f001b002c006808501be156a006cb1d0001002e00581210129002e04d812b10fe011c01e800b04ce0002005c09b10fe0d140958a9500cd000e006800b001e) (q (ReplayFast.packedGroup 1 0x2001c001005e008c10a40018016000c049806710fe001c000801d00e60254312812105a2030c032806f00f62d3c018800500c20b2400480131516) (ReplayFast.packedGroup 0 0x3000a28640004003800603fa002c2150046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18677 : (runProg 6 (evenMask 217) (s18677,get4 s18677 0) p18677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s18677 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5665 u100 100) u106 106),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2254,Z3712,(R Z4887 u76 76)⟩,⟨⟨Z771,(R Z5790 u107 107),Z771,Z771⟩,(R Z2582 u54 54),Z3875,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z6972 u28 28) u70 70),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u121 Z2952 121),(R Z4431 u106 106),(R (R Z5343 u90 90) u107 107)⟩,⟨⟨Z1888,(R Z7303 u80 80),Z1888,Z1888⟩,Z3445,(R Z4776 u76 76),(R Z5545 u106 106)⟩⟩,⟨⟨⟨Z452,(R Z5687 u100 100),Z452,Z452⟩,(R Z2319 u46 46),Z3758,(R Z4944 u90 90)⟩,⟨⟨(R u20 Z983 20),Z5821,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u20 Z2670 20),(R Z4041 u76 76),Z5241⟩,⟨⟨(R u126 Z1536 126),(R (R Z7051 u74 74) u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 (R u27 Z3022 27) 57),(R Z4539 u117 117),(R Z5366 u90 90)⟩,⟨⟨(R (R Z1971 u98 98) u104 104),(R (R Z7544 u82 82) u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z3527,(R (R Z4814 u76 76) u100 100),Z5579⟩⟩,⟨⟨⟨Z609,(R (R Z5721 u107 107) u117 117),Z609,Z609⟩,(R u126 Z2394 126),Z3792,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨Z1088,Z6271,Z1088,Z1088⟩,(R Z2740 u54 54),Z4211,Z5266⟩,⟨⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7105 u74 74) u83 83),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3129 57) 62),Z4627,(R (R Z5388 u90 90) u107 107)⟩,⟨⟨(R u56 Z2047 56),(R (R Z7614 u83 83) u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3578,(R (R (R Z4839 u76 76) u100 100) u106 106),(R Z5609 u106 106)⟩⟩,⟨⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R Z2477 u46 46) u64 64),Z3835,(R Z5022 u107 107)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R (R Z6895 u70 70) u74 74),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4279 u90 90) u107 107),Z5292⟩,⟨⟨Z1787,(R (R (R Z7222 u75 75) u83 83) u104 104),Z1787,Z1787⟩,Z3323,(R Z4734 u76 76),(R Z5512 u107 107)⟩,⟨⟨Z2207,(R (R Z7723 u88 88) u104 104),Z2207,Z2207⟩,Z3644,(R (R Z4860 u76 76) u106 106),Z5630⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5670 u100 100) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2258,Z3718,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R Z780 u8 8),(R Z5796 u107 107),(R Z780 u8 8),(R Z780 u8 8)⟩,(R (R Z2610 u82 82) u98 98),Z3879,(R Z5206 u90 90)⟩,⟨⟨Z1447,(R (R Z6995 u28 28) u70 70),Z1447,Z1447⟩,(R u121 Z2957 121),(R (R Z4473 u100 100) u106 106),(R Z5350 u90 90)⟩,⟨⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z7330 u83 83),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3454,(R (R Z4785 u76 76) u90 90),(R Z5553 u107 107)⟩⟩,⟨⟨⟨(R Z461 u2 2),(R Z5693 u100 100),(R Z461 u2 2),(R Z461 u2 2)⟩,Z2334,Z3763,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1032,(R Z5833 u117 117),Z1032,Z1032⟩,(R u20 Z2676 20),Z4067,(R Z5247 u100 100)⟩,⟨⟨Z1553,(R Z7064 u74 74),Z1553,Z1553⟩,(R u127 (R u121 Z3045 121) 127),(R Z4559 u106 106),(R (R (R Z5373 u90 90) u106 106) u107 107)⟩,⟨⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R Z7557 u82 82) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,Z3533,(R Z4818 u76 76),(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨Z621,(R Z5728 u117 117),Z621,Z621⟩,Z2403,Z3806,(R Z5000 u100 100)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6495 u28 28) u88 88),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u126 Z2815 126),Z4227,(R Z5271 u106 106)⟩,⟨⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z7131 u28 28) u74 74),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u126 Z3207 126),Z4643,(R (R Z5393 u90 90) u117 117)⟩,⟨⟨(R u57 Z2089 57),(R Z7637 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3593,(R (R Z4843 u76 76) u100 100),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z700 u70 70) u74 74) u80 80),(R Z5763 u106 106),(R (R (R Z700 u70 70) u74 74) u80 80),(R (R (R Z700 u70 70) u74 74) u80 80)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3854,Z5029⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z6920 u70 70),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u57 Z2938 57),(R Z4295 u90 90),Z5305⟩,⟨⟨Z1821,(R (R (R Z7238 u28 28) u75 75) u88 88),Z1821,Z1821⟩,Z3337,(R Z4740 u76 76),(R (R Z5522 u100 100) u106 106)⟩,⟨⟨Z2242,(R (R Z7754 u28 28) u104 104),Z2242,Z2242⟩,Z3670,(R (R (R Z4864 u76 76) u106 106) u117 117),Z5645⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z5675 u100 100) u107 107),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,Z2262,Z3733,Z4931⟩,⟨⟨(R u20 Z875 20),(R Z5802 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,Z2634,(R Z3993 u76 76),(R Z5231 u117 117)⟩,⟨⟨(R Z1472 u30 30),(R (R Z7014 u70 70) u98 98),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4489 u100 100),(R (R Z5355 u90 90) u100 100)⟩,⟨⟨Z1928,(R Z7483 u80 80),Z1928,Z1928⟩,Z3469,(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z5562 u117 117)⟩⟩,⟨⟨⟨Z547,(R Z5700 u100 100),Z547,Z547⟩,(R Z2345 u125 125),Z3778,Z4973⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R Z5848 u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,(R u20 Z2681 20),(R Z4087 u107 107),(R Z5251 u100 100)⟩,⟨⟨(R u27 Z1558 27),(R (R (R Z7077 u74 74) u80 80) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z3092 u64 64),(R Z4581 u106 106),(R (R Z5377 u90 90) u106 106)⟩,⟨⟨(R u7 Z1987 7),(R (R (R Z7589 u28 28) u83 83) u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3566,(R (R Z4822 u76 76) u117 117),(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z5736,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R u127 Z2430 127),Z3826,Z5010⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z6555 u28 28),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,Z2825,Z4245,(R Z5278 u107 107)⟩,⟨⟨Z1718,(R (R (R Z7147 u74 74) u98 98) u104 104),Z1718,Z1718⟩,(R u127 Z3256 127),Z4667,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨(R u57 Z2100 57),(R (R Z7695 u28 28) u88 88),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3613,(R (R Z4849 u76 76) u106 106),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z704 u70 70) u74 74) u80 80),(R Z5769 u106 106),(R (R (R Z704 u70 70) u74 74) u80 80),(R (R (R Z704 u70 70) u74 74) u80 80)⟩,(R u57 Z2512 57),Z3861,Z5040⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z6927 u70 70) u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2942 57),(R Z4375 u100 100),(R (R Z5330 u90 90) u106 106)⟩,⟨⟨Z1832,(R (R Z7268 u75 75) u98 98),Z1832,Z1832⟩,Z3373,(R Z4745 u76 76),(R Z5527 u100 100)⟩,⟨Z2246,Z3675,(R (R Z4870 u76 76) u107 107),(R Z5655 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z392 1),(R Z5681 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),Z3739,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R Z5812 u107 107) u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R (R Z2663 u83 83) u99 99),(R (R Z4011 u76 76) u106 106),(R Z5237 u106 106)⟩,⟨⟨(R Z1497 u125 125),(R (R (R Z7040 u74 74) u75 75) u83 83),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4507 u100 100),(R (R (R Z5359 u90 90) u100 100) u117 117)⟩,⟨⟨(R Z1947 u54 54),(R (R Z7518 u82 82) u88 88),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3515,(R (R Z4793 u76 76) u90 90),(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R (R Z570 u4 4) u28 28),(R Z5711 u106 106),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,(R u126 Z2382 126),Z3784,(R Z4982 u107 107)⟩,⟨⟨Z1076,Z5931,Z1076,Z1076⟩,(R u56 (R u20 Z2685 20) 56),Z4115,(R Z5256 u100 100)⟩,⟨⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z7091 u74 74) u82 82),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,Z3117,(R Z4599 u107 107),(R (R Z5383 u90 90) u107 107)⟩,⟨⟨(R u7 Z1997 7),(R (R Z7594 u28 28) u83 83),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3572,(R Z4830 u76 76),Z5603⟩⟩,⟨⟨⟨Z657,(R (R Z5753 u106 106) u107 107),Z657,Z657⟩,Z2461,Z3830,(R Z5015 u106 106)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z6888 u70 70) u74 74) u83 83),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u56 Z2888 56),(R (R Z4265 u90 90) u100 100),Z5285⟩,⟨⟨Z1726,(R (R (R Z7189 u75 75) u80 80) u83 83),Z1726,Z1726⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4687,(R Z5406 u90 90)⟩,⟨⟨(R Z2159 u46 46),(R (R Z7710 u88 88) u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3618,(R Z4854 u76 76),Z5625⟩⟩,⟨⟨⟨(R u7 Z716 7),(R Z5777 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2560,Z3866,(R Z5052 u117 117)⟩,⟨⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z6941 u70 70) u80 80) u104 104),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,(R u57 Z2946 57),Z4399,(R Z5338 u90 90)⟩,⟨⟨Z1873,(R Z7287 u75 75),Z1873,Z1873⟩,Z3425,(R (R Z4768 u76 76) u90 90),Z5540⟩,⟨Z2250,Z3691,(R Z4877 u76 76),(R (R Z5659 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5666 u100 100) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2255,Z3713,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z774,(R Z5791 u107 107),Z774,Z774⟩,(R Z2585 u54 54),Z3876,(R Z5200 u90 90)⟩,⟨⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6976 u70 70),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 Z2953 121),Z4447,(R Z5344 u90 90)⟩,⟨⟨Z1893,(R (R Z7321 u83 83) u88 88),Z1893,Z1893⟩,Z3446,(R Z4778 u76 76),(R (R Z5547 u106 106) u117 117)⟩⟩,⟨⟨⟨Z453,(R Z5688 u100 100),Z453,Z453⟩,(R Z2320 u46 46),Z3759,(R Z4945 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5824 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u56 Z2671 56),(R Z4043 u76 76),Z5242⟩,⟨⟨(R u126 Z1541 126),(R (R Z7060 u74 74) u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z3032 57),Z4545,(R Z5367 u90 90)⟩,⟨⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z7547 u82 82) u99 99) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,Z3528,(R Z4815 u76 76),(R Z5582 u117 117)⟩⟩,⟨⟨⟨Z615,(R Z5723 u107 107),Z615,Z615⟩,(R Z2396 u106 106),Z3801,(R Z4994 u100 100)⟩,⟨⟨(R Z1097 u30 30),Z6278,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2741 u54 54),(R Z4215 u106 106),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7124 u74 74) u88 88),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3130 57) 62),Z4631,(R Z5390 u90 90)⟩,⟨⟨(R Z2052 u8 8),(R (R Z7616 u83 83) u99 99),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3579,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5759 u106 106) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z2478 u46 46) u64 64),Z3837,(R Z5023 u107 107)⟩,⟨⟨(R u56 Z1197 56),(R (R (R Z6896 u70 70) u74 74) u104 104),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u57 Z2935 57),(R Z4281 u90 90),(R Z5294 u117 117)⟩,⟨⟨Z1788,(R (R Z7223 u75 75) u83 83),Z1788,Z1788⟩,Z3327,(R (R Z4735 u76 76) u90 90),Z5514⟩,⟨⟨Z2210,(R (R Z7725 u88 88) u104 104),Z2210,Z2210⟩,Z3645,(R (R Z4861 u76 76) u106 106),(R Z5634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5672 u100 100) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2259,Z3719,(R Z4921 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5797 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2611 u82 82) u98 98),Z3881,(R Z5223 u100 100)⟩,⟨⟨(R Z1469 u30 30),(R (R (R Z6996 u28 28) u70 70) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2963 121),(R (R Z4475 u100 100) u106 106),(R (R Z5352 u90 90) u100 100)⟩,⟨⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R Z7413 u28 28) u80 80) u83 83),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,Z3455,(R (R Z4786 u76 76) u90 90),(R Z5554 u107 107)⟩⟩,⟨⟨⟨(R u27 Z503 27),(R (R Z5694 u100 100) u117 117),(R u27 Z503 27),(R u27 Z503 27)⟩,Z2336,Z3764,(R Z4950 u90 90)⟩,⟨⟨Z1038,(R Z5839 u117 117),Z1038,Z1038⟩,(R u56 Z2677 56),Z4071,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R u27 Z1554 27),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z3046 121),(R Z4567 u106 106),(R (R Z5374 u90 90) u106 106)⟩,⟨⟨(R u7 Z1981 7),(R (R Z7559 u82 82) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3534,(R Z4819 u76 76),(R Z5590 u100 100)⟩⟩,⟨⟨⟨Z635,Z5730,Z635,Z635⟩,Z2405,Z3808,(R Z5002 u106 106)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z6507 u88 88) u99 99),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u126 Z2816 126),Z4231,(R (R Z5273 u106 106) u117 117)⟩,⟨⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z7132 u28 28) u74 74) u104 104),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u126 Z3208 126),Z4651,(R Z5395 u90 90)⟩,⟨⟨(R u57 Z2091 57),(R (R Z7691 u28 28) u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3594,(R (R Z4844 u76 76) u100 100),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R (R Z701 u74 74) u80 80),(R (R Z5764 u106 106) u117 117),(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3858,(R Z5032 u117 117)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6924 u70 70) u98 98),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2939 57),(R (R Z4299 u90 90) u117 117),(R Z5308 u117 117)⟩,⟨⟨Z1824,(R (R (R Z7249 u28 28) u75 75) u98 98),Z1824,Z1824⟩,Z3339,(R (R Z4741 u76 76) u106 106),(R (R Z5523 u100 100) u107 107)⟩,⟨⟨Z2243,(R (R Z7799 u98 98) u99 99),Z2243,Z2243⟩,Z3671,(R (R Z4866 u76 76) u106 106),(R Z5648 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R (R (R Z2289 u100 100) u106 106) u107 107),Z3735,(R Z4933 u117 117)⟩,⟨⟨(R u20 Z877 20),(R Z5805 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2635,(R Z3995 u76 76),Z5233⟩,⟨⟨Z1487,(R (R (R Z7017 u70 70) u99 99) u104 104),Z1487,Z1487⟩,(R u62 (R u57 Z2971 57) 62),(R Z4491 u100 100),(R (R Z5356 u90 90) u100 100)⟩,⟨⟨Z1931,(R (R (R Z7491 u28 28) u82 82) u83 83),Z1931,Z1931⟩,Z3472,(R (R (R Z4790 u76 76) u90 90) u107 107),Z5564⟩⟩,⟨⟨⟨Z550,(R (R Z5703 u100 100) u117 117),Z550,Z550⟩,(R Z2346 u125 125),Z3780,Z4977⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5855,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u20 Z2682 20),Z4091,(R Z5252 u100 100)⟩,⟨⟨(R u27 Z1559 27),(R (R Z7078 u74 74) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z3093 u28 28) u64 64),(R Z4583 u106 106),(R (R (R Z5378 u90 90) u106 106) u117 117)⟩,⟨⟨(R u7 Z1992 7),(R (R (R Z7590 u28 28) u83 83) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3568,(R Z4824 u76 76),(R Z5596 u100 100)⟩⟩,⟨⟨⟨Z652,Z5741,Z652,Z652⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3827,(R (R Z5012 u106 106) u107 107)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R Z6562 u28 28),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u56 Z2826 56),Z4247,(R Z5279 u107 107)⟩,⟨⟨Z1720,(R (R Z7148 u74 74) u98 98),Z1720,Z1720⟩,(R u127 Z3257 127),Z4675,(R Z5401 u90 90)⟩,⟨⟨(R u57 Z2102 57),(R (R (R Z7705 u88 88) u98 98) u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3614,(R Z4851 u76 76),(R Z5620 u107 107)⟩⟩,⟨⟨⟨(R u7 Z707 7),(R (R Z5770 u106 106) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2518 57),Z3862,(R Z5043 u117 117)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6928 u70 70),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2943 57),Z4379,(R Z5333 u90 90)⟩,⟨⟨Z1835,(R (R Z7270 u75 75) u98 98),Z1835,Z1835⟩,Z3382,(R Z4746 u76 76),(R (R Z5528 u100 100) u117 117)⟩,⟨Z2247,Z3677,(R (R Z4871 u76 76) u107 107),(R Z5656 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z395 1),(R Z5682 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,Z2295,Z3741,(R Z4941 u90 90)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z5817,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,Z2666,(R Z4019 u76 76),(R Z5238 u107 107)⟩,⟨⟨(R Z1498 u125 125),(R (R (R Z7042 u74 74) u75 75) u88 88),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z3018,(R Z4519 u107 107),(R (R Z5361 u90 90) u100 100)⟩,⟨⟨(R (R Z1948 u46 46) u54 54),(R (R Z7520 u82 82) u88 88),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3519,(R (R Z4794 u76 76) u90 90),Z5570⟩⟩,⟨⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z5713 u106 106) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,(R u126 Z2384 126),Z3786,Z4983⟩,⟨⟨Z1077,(R (R Z6114 u74 74) u82 82),Z1077,Z1077⟩,Z2694,(R Z4191 u90 90),Z5261⟩,⟨⟨Z1606,(R (R (R Z7099 u74 74) u83 83) u98 98),Z1606,Z1606⟩,(R Z3118 u128 128),(R Z4603 u107 107),(R (R Z5384 u90 90) u107 107)⟩,⟨⟨Z2041,(R (R Z7596 u28 28) u83 83),Z2041,Z2041⟩,Z3574,(R (R Z4834 u76 76) u117 117),(R Z5604 u117 117)⟩⟩,⟨⟨⟨Z663,(R (R Z5754 u106 106) u107 107),Z663,Z663⟩,Z2463,Z3831,(R Z5016 u106 106)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z6890 u70 70) u74 74) u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z4267 u90 90) u100 100),Z5287⟩,⟨⟨Z1729,(R (R Z7211 u75 75) u82 82),Z1729,Z1729⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4695 u117 117),(R Z5410 u90 90)⟩,⟨⟨(R Z2161 u46 46),(R (R (R Z7713 u88 88) u99 99) u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3619,(R (R Z4855 u76 76) u117 117),Z5626⟩⟩,⟨⟨⟨(R u7 Z719 7),(R Z5781 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2563,Z3868,(R Z5194 u90 90)⟩,⟨⟨(R (R u27 Z1364 27) u28 28),(R (R Z6942 u70 70) u80 80),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,(R u57 Z2947 57),Z4403,(R (R Z5340 u90 90) u100 100)⟩,⟨⟨Z1874,(R (R Z7299 u80 80) u98 98),Z1874,Z1874⟩,Z3432,(R Z4770 u76 76),(R (R Z5542 u106 106) u107 107)⟩,⟨Z2251,Z3707,(R Z4878 u76 76),(R Z5661 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5667 u100 100) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z2256,Z3715,(R Z4892 u76 76)⟩,⟨⟨Z777,(R (R Z5792 u107 107) u117 117),Z777,Z777⟩,(R Z2586 u54 54),Z3877,(R Z5201 u90 90)⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z6982 u28 28) u70 70) u88 88),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u121 Z2955 121),Z4451,(R Z5345 u90 90)⟩,⟨⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R Z7325 u83 83) u99 99),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,Z3451,(R (R Z4780 u76 76) u117 117),(R Z5549 u106 106)⟩⟩,⟨⟨⟨Z456,(R (R Z5689 u100 100) u117 117),Z456,Z456⟩,Z2323,Z3760,(R Z4946 u90 90)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5826,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,(R u56 Z2672 56),Z4055,(R Z5243 u117 117)⟩,⟨⟨(R u126 Z1542 126),(R (R Z7061 u74 74) u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 (R u27 Z3033 27) 57),Z4547,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R Z7548 u82 82) u99 99),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,Z3530,(R (R Z4816 u76 76) u106 106),(R Z5587 u100 100)⟩⟩,⟨⟨⟨Z618,Z5725,Z618,Z618⟩,Z2401,Z3803,(R Z4996 u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6473 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2743 u54 54),(R Z4219 u107 107),(R Z5269 u106 106)⟩,⟨⟨Z1633,(R (R (R Z7129 u28 28) u74 74) u98 98),Z1633,Z1633⟩,(R u62 (R u57 Z3131 57) 62),(R Z4635 u117 117),(R Z5391 u90 90)⟩,⟨⟨Z2083,(R (R Z7623 u83 83) u104 104),Z2083,Z2083⟩,Z3589,(R (R Z4841 u76 76) u100 100),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R (R Z678 u30 30) u46 46),(R Z5761 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z2480 u46 46) u64 64),Z3839,(R Z5024 u107 107)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R (R Z6897 u70 70) u74 74),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u57 Z2936 57),(R Z4283 u90 90),Z5296⟩,⟨⟨Z1819,(R (R Z7227 u75 75) u88 88),Z1819,Z1819⟩,Z3333,(R Z4737 u76 76),Z5519⟩,⟨⟨Z2212,(R (R Z7742 u28 28) u98 98),Z2212,Z2212⟩,Z3651,(R (R Z4862 u76 76) u106 106),Z5636⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5673 u100 100) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z2260,Z3721,Z4926⟩,⟨⟨(R u1 Z830 1),(R (R Z5798 u107 107) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R Z2612 u82 82) u98 98),(R Z3975 u76 76),Z5228⟩,⟨⟨(R Z1470 u30 30),(R (R (R Z7009 u70 70) u98 98) u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2965,(R Z4485 u100 100),(R (R (R Z5353 u90 90) u100 100) u106 106)⟩,⟨⟨Z1924,(R (R Z7464 u80 80) u98 98),Z1924,Z1924⟩,Z3456,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z5557 u107 107)⟩⟩,⟨⟨⟨(R u27 Z509 27),(R Z5696 u100 100),(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z2342 u125 125),Z3775,(R Z4967 u100 100)⟩,⟨⟨Z1041,Z5841,Z1041,Z1041⟩,(R u56 Z2678 56),Z4079,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z1555,(R (R (R Z7074 u74 74) u80 80) u98 98),Z1555,Z1555⟩,(R u127 (R u121 Z3055 121) 127),(R Z4571 u106 106),(R (R Z5375 u90 90) u106 106)⟩,⟨⟨(R u7 Z1984 7),(R (R (R Z7578 u28 28) u83 83) u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3563,(R Z4820 u76 76),(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z5733,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z2406,Z3809,Z5007⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z6515 u88 88) u104 104),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u126 Z2818 126),Z4235,(R Z5275 u106 106)⟩,⟨⟨(R u1 Z1663 1),(R (R Z7133 u28 28) u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z3209 126),Z4655,(R Z5397 u90 90)⟩,⟨⟨(R u57 Z2093 57),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3595,(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R (R Z702 u70 70) u80 80),(R Z5766 u106 106),(R (R Z702 u70 70) u80 80),(R (R Z702 u70 70) u80 80)⟩,Z2507,Z3859,Z5034⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R (R Z6925 u70 70) u99 99),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u57 Z2940 57),(R Z4305 u90 90),(R (R Z5328 u90 90) u100 100)⟩,⟨⟨Z1829,(R (R Z7253 u28 28) u75 75),Z1829,Z1829⟩,Z3341,(R (R Z4742 u76 76) u107 107),(R Z5524 u100 100)⟩,⟨⟨Z2244,(R (R Z7808 u98 98) u104 104),Z2244,Z2244⟩,Z3672,(R (R Z4868 u76 76) u107 107),(R (R Z5653 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z5678 u100 100) u107 107),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),Z3737,Z4935⟩,⟨⟨(R u20 Z879 20),(R (R Z5807 u107 107) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,Z2638,(R Z3999 u76 76),(R Z5235 u100 100)⟩,⟨⟨(R Z1495 u125 125),(R (R Z7020 u70 70) u99 99),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4499 u100 100) u117 117),(R (R Z5357 u90 90) u100 100)⟩,⟨⟨Z1937,(R (R Z7502 u28 28) u82 82),Z1937,Z1937⟩,Z3509,(R (R Z4791 u76 76) u90 90),Z5566⟩⟩,⟨⟨⟨Z559,(R Z5709 u106 106),Z559,Z559⟩,(R Z2347 u125 125),Z3782,(R Z4979 u100 100)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R Z5858 u117 117),(R (R (R Z1074 u69 69) u81 81) u117 117),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,(R u56 Z2683 56),Z4095,(R Z5253 u100 100)⟩,⟨⟨(R u27 Z1564 27),(R (R (R Z7087 u74 74) u82 82) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z3094 u28 28) u64 64),(R Z4591 u107 107),(R (R Z5380 u90 90) u106 106)⟩,⟨⟨(R u7 Z1993 7),(R (R Z7591 u28 28) u83 83),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3569,(R (R Z4826 u76 76) u100 100),(R Z5598 u106 106)⟩⟩,⟨⟨⟨Z653,Z5745,Z653,Z653⟩,Z2454,Z3828,(R Z5013 u106 106)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z6653 u104 104),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R Z4259 u90 90),(R Z5280 u107 107)⟩,⟨⟨Z1723,(R (R Z7158 u74 74) u104 104),Z1723,Z1723⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4679 u117 117),(R Z5403 u90 90)⟩,⟨⟨Z2151,(R (R Z7706 u88 88) u98 98),Z2151,Z2151⟩,Z3615,(R Z4852 u76 76),(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 Z713 7),(R Z5772 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z2524 57),Z3863,Z5045⟩,⟨⟨(R Z1312 u28 28),(R (R (R Z6938 u70 70) u80 80) u98 98),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u57 Z2944 57),(R Z4383 u106 106),(R Z5334 u90 90)⟩,⟨⟨Z1839,(R (R Z7274 u75 75) u99 99),Z1839,Z1839⟩,Z3384,(R (R Z4747 u76 76) u117 117),(R Z5530 u100 100)⟩,⟨Z2248,Z3689,(R (R Z4874 u76 76) u107 107),(R Z5657 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z398 1),(R (R Z5683 u100 100) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2316 u46 46),Z3752,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z5818,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u56 Z2667 56),(R Z4023 u76 76),Z5239⟩,⟨⟨(R u126 Z1530 126),(R (R (R Z7048 u74 74) u75 75) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z3020 57),Z4531,(R (R Z5363 u90 90) u106 106)⟩,⟨⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z7539 u82 82) u98 98) u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3521,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z5573 u117 117)⟩⟩,⟨⟨⟨Z599,(R Z5715 u106 106),Z599,Z599⟩,(R u126 Z2388 126),Z3787,Z4989⟩,⟨⟨Z1079,(R Z6217 u75 75),Z1079,Z1079⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z4199,Z5263⟩,⟨⟨Z1614,(R (R (R Z7102 u74 74) u83 83) u104 104),Z1614,Z1614⟩,(R Z3119 u128 128),(R (R Z4607 u107 107) u117 117),(R (R Z5385 u90 90) u107 107)⟩,⟨⟨(R u56 Z2042 56),(R (R Z7608 u83 83) u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3575,(R Z4836 u76 76),Z5606⟩⟩,⟨⟨⟨(R Z673 u30 30),(R (R Z5755 u106 106) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,Z2472,Z3832,(R (R Z5017 u106 106) u117 117)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6893 u70 70) u74 74) u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z4271 u90 90),(R Z5288 u117 117)⟩,⟨⟨(R Z1734 u2 2),(R (R (R Z7219 u75 75) u83 83) u98 98),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z3319,Z4703,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R Z2162 u46 46),(R (R Z7714 u88 88) u99 99),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3620,(R Z4857 u76 76),Z5627⟩⟩,⟨⟨⟨(R u7 Z720 7),(R (R Z5784 u106 106) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2570,Z3873,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R (R u27 Z1365 27) u28 28),(R (R (R Z6949 u28 28) u70 70) u82 82),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,(R u57 Z2948 57),Z4415,(R Z5341 u90 90)⟩,⟨⟨Z1879,(R (R Z7300 u80 80) u99 99),Z1879,Z1879⟩,Z3433,(R (R Z4772 u76 76) u100 100),(R Z5543 u106 106)⟩,⟨Z2252,Z3708,(R (R Z4879 u76 76) u117 117),(R (R (R Z5663 u100 100) u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2257,Z3716,(R Z4896 u76 76)⟩,⟨⟨(R Z779 u8 8),(R Z5794 u107 107),(R Z779 u8 8),(R Z779 u8 8)⟩,(R Z2607 u98 98),Z3878,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z6993 u28 28) u70 70) u98 98),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2956 121),Z4463,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R Z7328 u83 83),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,Z3452,(R Z4782 u76 76),(R Z5552 u107 107)⟩⟩,⟨⟨⟨Z459,(R Z5691 u100 100),Z459,Z459⟩,Z2325,Z3762,(R Z4947 u90 90)⟩,⟨⟨Z1023,Z5830,Z1023,Z1023⟩,(R u56 (R u20 Z2673 20) 56),(R Z4059 u90 90),Z5245⟩,⟨⟨(R u126 Z1546 126),(R (R Z7063 u74 74) u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4555 u106 106) u107 107),(R Z5371 u90 90)⟩,⟨⟨(R (R Z1975 u70 70) u98 98),(R (R Z7550 u82 82) u99 99),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3531,(R (R Z4817 u76 76) u107 107),(R (R Z5588 u100 100) u106 106)⟩⟩,⟨⟨⟨Z620,Z5726,Z620,Z620⟩,Z2402,Z3805,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z6493 u28 28) u88 88),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2744 u54 54),Z4223,(R Z5270 u106 106)⟩,⟨⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z7130 u28 28) u74 74) u99 99),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z4641,(R Z5392 u90 90)⟩,⟨⟨(R u57 Z2086 57),(R (R Z7633 u28 28) u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591,(R (R Z4842 u76 76) u100 100),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z699 u70 70) u74 74) u80 80),(R Z5762 u106 106),(R (R (R Z699 u70 70) u74 74) u80 80),(R (R (R Z699 u70 70) u74 74) u80 80)⟩,(R (R Z2503 u80 80) u128 128),Z3841,(R Z5027 u107 107)⟩,⟨⟨Z1235,(R (R (R Z6904 u70 70) u75 75) u83 83),Z1235,Z1235⟩,(R u57 Z2937 57),(R Z4291 u90 90),Z5301⟩,⟨⟨Z1820,(R Z7234 u75 75),Z1820,Z1820⟩,Z3335,(R (R Z4739 u76 76) u100 100),(R Z5521 u100 100)⟩,⟨⟨Z2213,(R (R (R Z7743 u28 28) u98 98) u104 104),Z2213,Z2213⟩,Z3653,(R (R Z4863 u76 76) u106 106),Z5641⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z5674 u100 100) u107 107),Z267,Z267⟩,Z2261,Z3722,(R Z4927 u106 106)⟩,⟨⟨Z869,(R Z5800 u107 107),Z869,Z869⟩,Z2613,(R Z3983 u76 76),Z5229⟩,⟨⟨(R Z1471 u30 30),(R (R (R Z7011 u70 70) u98 98) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4487 u100 100),(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨⟨Z1925,(R (R Z7465 u80 80) u98 98),Z1925,Z1925⟩,Z3458,(R (R Z4788 u76 76) u90 90),Z5560⟩⟩,⟨⟨⟨Z515,(R (R Z5698 u100 100) u117 117),Z515,Z515⟩,(R Z2344 u125 125),Z3776,Z4972⟩,⟨⟨Z1046,Z5845,Z1046,Z1046⟩,(R u56 (R u20 Z2679 20) 56),(R Z4083 u106 106),(R Z5250 u100 100)⟩,⟨⟨Z1556,(R (R (R Z7075 u74 74) u80 80) u99 99),Z1556,Z1556⟩,Z3071,(R (R Z4575 u106 106) u117 117),(R (R Z5376 u90 90) u106 106)⟩,⟨⟨(R u7 Z1986 7),(R (R Z7588 u28 28) u83 83),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3564,(R Z4821 u76 76),(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R (R Z649 u69 69) u79 79),(R Z5734 u117 117),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R Z2427 u63 63),Z3823,(R Z5008 u117 117)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z6554 u28 28),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R (R Z2821 u117 117) u120 120),(R Z4239 u117 117),(R Z5277 u107 107)⟩,⟨⟨Z1717,(R (R Z7146 u74 74) u98 98),Z1717,Z1717⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4659 u117 117),(R Z5398 u90 90)⟩,⟨⟨(R u57 Z2095 57),(R (R Z7694 u28 28) u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3596,(R (R Z4847 u76 76) u100 100),(R Z5618 u107 107)⟩⟩,⟨⟨⟨(R (R Z703 u70 70) u74 74),(R Z5768 u106 106),(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,(R u57 Z2509 57),Z3860,(R Z5038 u117 117)⟩,⟨⟨(R u57 (R u27 Z1250 27) 57),(R Z6926 u70 70),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u57 Z2941 57),(R Z4307 u90 90),(R Z5329 u90 90)⟩,⟨⟨Z1830,(R (R Z7254 u28 28) u75 75),Z1830,Z1830⟩,Z3372,(R Z4743 u76 76),(R Z5526 u100 100)⟩,⟨⟨Z2245,(R Z7812 u98 98),Z2245,Z2245⟩,Z3674,(R (R Z4869 u76 76) u107 107),(R (R Z5654 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5680 u100 100),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3738,(R Z4938 u90 90)⟩,⟨⟨Z882,(R Z5809 u107 107),Z882,Z882⟩,(R Z2661 u83 83),(R Z4007 u76 76),Z5236⟩,⟨⟨(R Z1496 u125 125),(R (R Z7029 u70 70) u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4505 u100 100),(R (R Z5358 u90 90) u100 100)⟩,⟨⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z7512 u28 28) u82 82) u88 88),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3512,(R (R Z4792 u76 76) u90 90),Z5567⟩⟩,⟨⟨⟨(R Z569 u28 28),(R Z5710 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u126 Z2377 126),Z3783,(R Z4981 u106 106)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R Z5864 u117 117),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117)⟩,(R u56 (R u20 Z2684 20) 56),Z4103,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u127 Z1583 127),(R (R (R Z7090 u74 74) u82 82) u104 104),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z3097 u28 28) u64 64),(R Z4595 u107 107),(R (R Z5382 u90 90) u107 107)⟩,⟨⟨(R u7 Z1995 7),(R (R (R Z7592 u28 28) u83 83) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3570,(R (R Z4828 u76 76) u106 106),(R Z5599 u107 107)⟩⟩,⟨⟨⟨Z654,(R Z5748 u117 117),Z654,Z654⟩,Z2459,Z3829,(R Z5014 u106 106)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z6887 u70 70) u74 74) u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u56 Z2884 56),(R Z4263 u90 90),(R Z5283 u107 107)⟩,⟨⟨Z1724,(R Z7167 u74 74),Z1724,Z1724⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4685,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨(R Z2157 u46 46),(R (R (R Z7707 u88 88) u98 98) u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3616,(R Z4853 u76 76),(R Z5623 u107 107)⟩⟩,⟨⟨⟨(R u7 Z714 7),(R (R Z5775 u106 106) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2535 121),Z3864,Z5049⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z6939 u70 70) u80 80) u99 99),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2945 57),Z4391,(R (R Z5336 u90 90) u117 117)⟩,⟨⟨Z1871,(R (R Z7276 u75 75) u99 99),Z1871,Z1871⟩,Z3417,(R Z4749 u76 76),Z5534⟩,⟨Z2249,Z3690,(R Z4876 u76 76),(R Z5658 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z450,(R Z5685 u100 100),Z450,Z450⟩,(R Z2318 u46 46),Z3753,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u20 Z971 20),(R Z5819 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2668,(R (R Z4033 u76 76) u117 117),Z5240⟩,⟨⟨(R u126 Z1535 126),(R (R Z7049 u74 74) u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z3021 57),Z4535,(R Z5365 u90 90)⟩,⟨⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z7541 u82 82) u98 98) u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3522,(R (R Z4797 u76 76) u90 90),Z5575⟩⟩,⟨⟨⟨Z605,(R Z5720 u107 107),Z605,Z605⟩,(R u126 Z2390 126),Z3789,(R (R Z4992 u100 100) u106 106)⟩,⟨⟨Z1082,Z6269,Z1082,Z1082⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z4203,(R Z5264 u117 117)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7103 u74 74) u83 83),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z3120 u128 128),Z4623,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨⟨(R u56 Z2044 56),(R (R (R Z7613 u83 83) u99 99) u104 104),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3577,(R (R Z4838 u76 76) u100 100),(R (R Z5608 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5756 u106 106) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2475 u46 46) u64 64),Z3833,(R Z5019 u106 106)⟩,⟨⟨(R u20 Z1193 20),(R (R (R Z6894 u70 70) u74 74) u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4275 u90 90) u106 106),Z5290⟩,⟨⟨Z1773,(R (R (R Z7220 u75 75) u83 83) u99 99),Z1773,Z1773⟩,Z3321,(R Z4715 u117 117),(R Z5511 u106 106)⟩,⟨⟨Z2196,(R (R Z7716 u88 88) u99 99),Z2196,Z2196⟩,Z3633,(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z5628 u117 117)⟩⟩,⟨⟨⟨Z770,(R Z5789 u107 107),Z770,Z770⟩,(R Z2581 u54 54),Z3874,(R Z5197 u90 90)⟩,⟨⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z6961 u28 28) u70 70) u83 83),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 Z2949 121),Z4427,(R (R Z5342 u90 90) u106 106)⟩,⟨⟨Z1885,(R (R Z7302 u80 80) u104 104),Z1885,Z1885⟩,Z3437,(R (R Z4774 u76 76) u106 106),(R Z5544 u106 106)⟩,⟨Z2253,Z3710,(R Z4881 u76 76),(R (R Z5664 u100 100) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18677 ok18677)
