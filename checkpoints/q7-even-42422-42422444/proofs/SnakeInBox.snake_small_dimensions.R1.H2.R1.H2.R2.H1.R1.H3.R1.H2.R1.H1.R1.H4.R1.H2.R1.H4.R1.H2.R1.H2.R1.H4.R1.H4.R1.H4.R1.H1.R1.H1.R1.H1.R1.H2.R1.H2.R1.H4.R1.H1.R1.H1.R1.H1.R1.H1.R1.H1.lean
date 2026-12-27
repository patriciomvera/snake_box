import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 1071964470836232200) (lf 90117)) (node (lf 30239724199971) (lf 8043735265026314502172) (lf 8560289163674697580624) (lf 30239724199971)) (node (lf 114912724082885) (lf 981884782781349942) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522141232) (lf 1103509461987557396) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81000834017446539126980612) (lf 116557561364538) (lf 828747003763834900) (lf 81000834017446539126980612)) (node (lf 4362477585) (lf 14630469690) (lf 4362477585) (lf 4362477585)) (node (lf 46734814781461) (lf 918839884214009920) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 1103475378334548006) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 10201415704) (lf 855785094336987158) (lf 1220629)) (node (lf 12684992669) (lf 1116987273641361452) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 981896877409255500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309861) (lf 1130525565414785092) (lf 3309861) (lf 3309861))) (node (node (lf 1946378261) (lf 6715389547731715719196) (lf 7231916400593078714404) (lf 1946378261)) (node (lf 125907840311491) (lf 954873077803057204) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 134701314785288) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342685) (lf 909811792090447880) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 666609712812425228) (lf 1138823)) (node (lf 58827831894059) (lf 1026906484061798428) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 1116998268757737530) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130525562327777302) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 981901276328181844) (lf 999880487445200916) (lf 647185)) (node (lf 169328347856932) (lf 112163608428616) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040021) (lf 1008911876761583680) (lf 2040021) (lf 2040021)) (node (lf 3449251) (lf 1103509463195516966) (lf 3449251) (lf 3449251))) (node (node (lf 954848893111279762) (lf 819738703521300504) (lf 747682203089240090) (lf 954848893111279762)) (node (lf 12886466742) (lf 1116987273641410604) (lf 12886466742) (lf 12886466742)) (node (lf 6510223393) (lf 9150566961834990714964) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 1130534361910591562) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 819740897981153308) (lf 1071957877524906022) (lf 12819095703)) (node (lf 56629748359235) (lf 116556688949300) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274569) (lf 134705073340424) (lf 7047274569) (lf 7047274569)) (node (lf 3391851) (lf 765702099425329160) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 15301927012) (lf 7674521151578461880332) (lf 2483134469)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1117004865827602490) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 1130534358689366042) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 1117015862219309152) (lf 855785094202769428) (lf 2214731789)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867118911640) (lf 954873079279550536) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3326221) (lf 1130507971886301232) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 8412616101106624823320) (lf 936833390257684506) (lf 1253401)) (node (lf 869299194305118384) (lf 9150539918246993887276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 1008926170412744794) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 882782497342062600) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 1008892084880883740) (lf 936845484885590064) (lf 2617548835)) (node (lf 57729259970569) (lf 981884780365168694) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098570) (lf 138001058463756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 792726996127137800) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188989885118226436) (lf 1116987274916986924) (lf 8560081960708442816524) (lf 1188989885118226436)) (node (lf 8707709974640019669132) (lf 16643981364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 125351439925306) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105595) (lf 1130494776941264932) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 8264843990133075312664) (lf 8560226080294565445652) (lf 5570207763)) (node (lf 136901614297241) (lf 15033417824) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331803290) (lf 1035937872572366920) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424537) (lf 134704134553680) (lf 3424537) (lf 3424537))) (node (node (lf 10404224881745549475850) (lf 1116976278928293912) (lf 122058139484192) (lf 10404224881745549475850)) (node (lf 15235375299) (lf 981884780365135924) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1117018059967381604) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 936830091722391560) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 7527172387765978988572) (lf 1071984267011932264) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 9150485880549023481910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735087) (lf 1103473178103300116) (lf 8523735087) (lf 8523735087)) (node (lf 126452897726475) (lf 107764488110088) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 155659) (lf 85765799510027) (lf 127550328717320) (lf 155659)) (node (lf 1324114368627269666) (lf 9150539909450900865052) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 112713566560397) (lf 1008906380545622070) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 137998775877654) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 136347495383051) (lf 8191048004439824875540) (lf 112710479126669)) (node (lf 12886352044) (lf 868410) (lf 12886352044) (lf 12886352044)) (node (lf 14295916693) (lf 8265096213702441074752) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 134702523793446) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 774702702684110872) (lf 1044936278686892054) (lf 46732801155093)) (node (lf 35738356244527) (lf 7822239236948668891180) (lf 35738356244527) (lf 35738356244527)) (node (lf 1576329145188302926) (lf 1008918475173527628) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260711) (lf 138002265882694) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 774704904928591900) (lf 1044936279626416164) (lf 86322065875085)) (node (lf 125908377215173) (lf 1117002666804314164) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 138000520839176) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 93461307195400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 12214255627) (lf 6493920523659648335884) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1035913684658733084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 981894675969933370) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130493676758532122) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 116557561544788) (lf 7674584206371291693076) (lf 1187979)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 105561572851776) (lf 1843353) (lf 1843353)) (node (lf 3383707) (lf 1130500274902138922) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 954846689523875864) (lf 84667093221402) (lf 1237015)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 9150593983432754987092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1130534362313244752) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 7822239228152575868956) (lf 1044926379994955814) (lf 35736342732825)) (node (lf 1468229558448218178) (lf 1026943867054456884) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 66527500738633) (lf 134706147213320) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375473) (lf 936838887815544840) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 1106026) (lf 7010456379322219577356) (lf 4630814725)) (node (lf 95119232770189) (lf 11543756844) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 1026937269984591930) (lf 6510223433) (lf 6510223433)) (node (lf 2023607) (lf 138000520839200) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 136347495776267) (lf 855765297758978068) (lf 3288473609)) (node (lf 100617327796375) (lf 14227947604) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586635) (lf 8412697192288196706376) (lf 6107586635) (lf 6107586635)) (node (lf 3260687) (lf 138000521019440) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 8265096191712208519192) (lf 101166210138144) (lf 18143619751945)) (node (lf 1153027620231119024) (lf 8412724198492798189612) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603338648727339076) (lf 1035947769519194202) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 999876089398525960) (lf 3309887) (lf 3309887))) (node (node (lf 3422871587) (lf 1116978477548388380) (lf 107764488126532) (lf 3422871587)) (node (lf 128107132035269) (lf 1116992771199549494) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 137998105100300) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 909820588183601160) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 126452897726516) (lf 5682272796012252938260) (lf 106507)) (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (node (lf 12470404363979179180050) (lf 136347495776314) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2105581) (lf 138001058660388) (lf 2105581) (lf 2105581))) (node (node (lf 3422773267) (lf 94568200896536) (lf 693636810684973078) (lf 3422773267)) (node (lf 1116998273120780440) (lf 15301853284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 745549) (lf 109959619362888) (lf 745549) (lf 745549)) (node (lf 3244315) (lf 138004682702958) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 10469457948) (lf 107756837699616) (lf 120407194837147)) (node (lf 46734143692867) (lf 109955995090996) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 1117019159881777254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 82465519747080) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 8412616103305648078876) (lf 8560226103384309628990) (lf 55528894341157)) (node (lf 981897982156300482) (lf 8265060179407863906358) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438291535) (lf 1130500273425743892) (lf 69826438291535) (lf 69826438291535)) (node (lf 83571943833624) (lf 122058139484168) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 1044946171204288520) (lf 548883)) (node (lf 127005875298467) (lf 981870487788011548) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 100064014712886) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 1130500273559961622) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 954873081225707592) (lf 765693303332274196) (lf 112711552835717)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 9150539929242110165056) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 1130511269750145062) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 981868287690702872) (lf 8191237156723686408214) (lf 117108257235091)) (node (lf 69823216705591) (lf 819749698637578284) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321375) (lf 1035940071595622476) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 134705744511046) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 864776894657495068) (lf 828759099599880230) (lf 86321998758028)) (node (lf 125907840311429) (lf 1026932871938015284) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108013067185963174) (lf 134703328296968) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490145) (lf 107756703186952) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 13422911560) (lf 666609715362562060) (lf 1597603)) (node (lf 11476942986) (lf 11543150636) (lf 11476942986) (lf 11476942986)) (node (lf 14027448523) (lf 109958276907066) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 138001058578458) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 1035947770391609434) (lf 7674593213570546450452) (lf 1302667)) (node (lf 11437512784544503578662) (lf 13422805064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101239497) (lf 8265060189303468556360) (lf 15101239497) (lf 15101239497)) (node (lf 3260681) (lf 138000118366250) (lf 3260681) (lf 3260681))) (node (node (lf 152835740336151) (lf 83569997725720) (lf 828755800259641370) (lf 152835740336151)) (node (lf 175926222913568) (lf 8043699245025388494892) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1026937271729553492) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 1130534363923857512) (lf 3522869) (lf 3522869))) (node (node (lf 53328528744465) (lf 819740901202378780) (lf 909828291207708714) (lf 53328528744465)) (node (lf 44535120453701) (lf 125352782102580) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 1130485979237498892) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359091) (lf 101166210138120) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 16643981323) (lf 855760899175350284) (lf 11074183301)) (node (lf 103915728511117) (lf 13422362676) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 1008926169741606970) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924214) (lf 16442245152) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 136348771008632) (lf 909808493555925012) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 8412724213885960978504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 1130525564072607792) (lf 3195157) (lf 3195157))) (node (node (lf 12416393367) (lf 8265123213309972791320) (lf 93463186325536) (lf 12416393367)) (node (lf 5033730115) (lf 1026915281496997932) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132963) (lf 1035951066711900256) (lf 130307766132963) (lf 130307766132963)) (node (lf 3440961) (lf 738671705165299720) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 7822284264148849655836) (lf 1071964475802632260) (lf 11476967587)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130525561656688652) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 855780690384781320) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 828744804740546580) (lf 1155211)) (node (lf 7449468971) (lf 125356540198966) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8412616123096857378880) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 137999715713060) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 105563317338136) (lf 1044917583901622294) (lf 12013707411)) (node (lf 34638576115755) (lf 16643981418) (lf 34638576115755) (lf 34638576115755)) (node (lf 794653) (lf 8486457149184428113996) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 1130517868430622782) (lf 3178785) (lf 3178785))) (node (node (lf 981871590655615114) (lf 116558702215196) (lf 111055641034784) (lf 981871590655615114)) (node (lf 55531042054213) (lf 126450682773556) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 134700106678280) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 936831191234035720) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 7822338307344378200092) (lf 8560199085085080240196) (lf 125905692565637)) (node (lf 981896882577490058) (lf 8265096208204882935862) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958094) (lf 1103489670777962516) (lf 1958094) (lf 1958094)) (node (lf 954846692946640920) (lf 104458302767112) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1138821) (lf 85771235967004) (lf 1044957166320730120) (lf 1138821)) (node (lf 126456052375686) (lf 8486511165991677591580) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062963875027648652) (lf 954868679756480570) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 1130511268676403222) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 981896878281670732) (lf 882786895388737556) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 125357211287616) (lf 3959873587) (lf 3959873587)) (node (lf 2023575) (lf 981890278997311552) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 1130514568285077542) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 819738698957897752) (lf 1044917583901933590) (lf 117108257235077)) (node (lf 11732696719620923899950) (lf 954857684640153644) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1843297) (lf 1117004866230616140) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 1130517869235929162) (lf 3391789) (lf 3391789))) (node (node (lf 103364630315148) (lf 1008892084880834588) (lf 909828290939273254) (lf 103364630315148)) (node (lf 8412634141899923931268) (lf 981901273039798324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 134703730999304) (lf 7047274597) (lf 7047274597)) (node (lf 3457381) (lf 122052099178504) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 8559955859918876213260) (lf 1409359877)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 981896874993221690) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 137999044624410) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 119856096591962) (lf 792714902975676436) (lf 1695903)) (node (lf 101717107957911) (lf 125358016593996) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295834777) (lf 918844283602698312) (lf 14295834777) (lf 14295834777)) (node (lf 3195149) (lf 1103509463463952426) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 8412580072309605793816) (lf 936849887898239002) (lf 100615985488019)) (node (lf 141300197744825) (lf 918828890439909420) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 116556689129556) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 747674506507681800) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164750401552) (lf 900805692213379100) (lf 882806693846089776) (lf 10625756950164750401552)) (node (lf 44535120453641) (lf 136347898544180) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 1130494775330652172) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408249) (lf 909818389160312840) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1368199) (lf 819749699509993516) (lf 828753600296828940) (lf 1368199)) (node (lf 6936768500368374268044) (lf 15033172020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 1026943867054456890) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018041) (lf 138003608223776) (lf 17249018041) (lf 17249018041))) (node (node (lf 114361021636748) (lf 7084252369413516525592) (lf 7674755343157132083220) (lf 114361021636748)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 138001461477438) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 1026904285038542872) (lf 104465953177632) (lf 32437539397651)) (node (lf 6644359235) (lf 94566456573996) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 1117015861346893920) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 855765297221763080) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 8486367050803601473564) (lf 127555697705030) (lf 12013854883)) (node (lf 58829979607107) (lf 7822320307239519846454) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 1130485979774369812) (lf 7449960495) (lf 7449960495)) (node (lf 1105931) (lf 936845484885409800) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1155085) (lf 100064887128118) (lf 8191029990041315360788) (lf 1155085)) (node (lf 1450033) (lf 12885426234) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7822338327135587500096) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 1130525563267301412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 119856968712216) (lf 7674593214670058078230) (lf 14161207443)) (node (lf 1414164371814563866) (lf 94561892728876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12839366270349736509468) (lf 8265123241897275113548) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326241) (lf 134703328313412) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 126454307012636) (lf 1044949469739221024) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1008911876090232884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427854647335) (lf 16441933832) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 747682203089190920) (lf 3342673) (lf 3342673))) (node (node (lf 125355399856260) (lf 8486421093999130017820) (lf 1044946171204288582) (lf 125355399856260)) (node (lf 5436448843) (lf 954863185017077814) (lf 5436448843) (lf 5436448843)) (node (lf 7449747505) (lf 1130514567077117972) (lf 7449747505) (lf 7449747505)) (node (lf 1035911486239457304) (lf 909834881834975240) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 155653) (lf 85770967089180) (lf 111055641034760) (lf 155653)) (node (lf 56628540137507) (lf 8265096193911231774748) (lf 8781695128555888640080) (lf 56628540137507)) (node (lf 130306155323595) (lf 8412724203990356328502) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317119488048) (lf 1130531059751780372) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 81000834017453136398098442) (lf 119855827861562) (lf 7010456383720266088468) (lf 81000834017453136398098442)) (node (lf 11215908654132681342992) (lf 15033172026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704818709) (lf 9150503900445091135552) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 1130496976098770982) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 136349643374616) (lf 882806692101259286) (lf 29139004465171)) (node (lf 105565801250972) (lf 94566456131628) (lf 105565801250972) (lf 105565801250972)) (node (lf 1576312652513886286) (lf 8486511192379956658252) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162407) (lf 1103509465208782916) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 7527046286976412385308) (lf 8560081973902582349860) (lf 18143888187405)) (node (lf 125908377182403) (lf 981894675969933364) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 137999849668616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162463) (lf 936833390257324040) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 6051198665889813790732) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1026906485403975708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 105561572507706) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1103509462121775126) (lf 2056403) (lf 2056403))) (node (node (lf 647179) (lf 1008922874092453972) (lf 1044916484389994516) (lf 647179)) (node (lf 169328347856916) (lf 116561655005256) (lf 169328347856916) (lf 169328347856916)) (node (lf 1745049) (lf 9150593972437638709312) (lf 1745049) (lf 1745049)) (node (lf 3482023) (lf 1103512761730449446) (lf 3482023) (lf 3482023))) (node (node (lf 954846693886673028) (lf 864774695634288664) (lf 765696601867157530) (lf 954846693886673028)) (node (lf 12886466718) (lf 94566456180780) (lf 12886466718) (lf 12886466718)) (node (lf 1585320401457250336) (lf 981901275455766612) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 1130525566220091472) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 7084369465202851627036) (lf 882796791127900198) (lf 14966579351)) (node (lf 56630151028807) (lf 1008926169741606964) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 138003608223752) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 792723697592205320) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 15301959780) (lf 6125012663782550487052) (lf 4630618117)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465225) (lf 112158642372666) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 137999715434528) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 123154363039840) (lf 101165002440724) (lf 3288473613)) (node (lf 135802102669463) (lf 123159530176596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 9150539933640156676168) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1103489672657010736) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 900803496814116888) (lf 90164651393056) (lf 18143619768341)) (node (lf 9445602264933595545776) (lf 954857687458938924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 9150593986731289870426) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 76970511663112) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 1026906483658801180) (lf 882809992917844030) (lf 2885984291)) (node (lf 57729796874249) (lf 1008906378532044854) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098538) (lf 1130507969470382092) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 101166478606344) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188989885655097348) (lf 109960223064116) (lf 101164465569804) (lf 1188989885655097348)) (node (lf 8707709976289488437388) (lf 1032244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 125352782102586) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 1130496975964553252) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 8412417942723020161048) (lf 8560289130689348747284) (lf 1812127763)) (node (lf 136902151184537) (lf 126459138850916) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020317460381850) (lf 9150620998433449492552) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 138002669437008) (lf 3490073) (lf 3490073))) (node (node (lf 10404368996933625331722) (lf 94568469331996) (lf 127555697704992) (lf 10404368996933625331722)) (node (lf 1017928978064244931) (lf 1008906378532012084) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003074085041039229124) (lf 125352782151780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 999880487445102600) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 7822320292945868685340) (lf 882809985267433534) (lf 1351717)) (node (lf 120410416455883) (lf 900819989488533558) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 1130494775867523092) (lf 69826438324327) (lf 69826438324327)) (node (lf 702645113813434392) (lf 12348604424) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 286731) (lf 85771235573788) (lf 130849266253832) (lf 286731)) (node (lf 1324114369164140578) (lf 954848891365916700) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130306155323589) (lf 1026920777712959542) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 1130493676490096662) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 900825487650652224) (lf 8559982885914686996500) (lf 112711552868493)) (node (lf 11879678096) (lf 16643981370) (lf 11879678096) (lf 11879678096)) (node (lf 117112149942421) (lf 8412670166292385923136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 138001058676774) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 8412490000317058220056) (lf 1071957876451164182) (lf 46732801187861)) (node (lf 69823350956091) (lf 8264961094718503436332) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1026932872340865100) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 134704133701702) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186389) (lf 9150359765465805717532) (lf 8191291207615796346916) (lf 103914386186389)) (node (lf 125907571875973) (lf 109959619084340) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996386) (lf 16443179016) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342687) (lf 96760244731912) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 828743704692031500) (lf 1335435)) (node (lf 94569476931722) (lf 1116978477548781596) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1008916274136809530) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1130494776270176282) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1117009265149542484) (lf 8191093040436098662420) (lf 1187975)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 1116998269160849472) (lf 2040009) (lf 2040009)) (node (lf 3178761) (lf 138001058709546) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 981868287690752024) (lf 738675005982015514) (lf 30238247673875)) (node (lf 35738356162593) (lf 7527172396562072010796) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821457) (lf 1008922873220038740) (lf 17248821457) (lf 17248821457)) (node (lf 3424565) (lf 1103509466953613406) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777241) (lf 8043600157037493141532) (lf 8560226090190170095654) (lf 53328528777241)) (node (lf 1468229558850879559) (lf 1035951066443415604) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8121032777) (lf 138004682096648) (lf 8121032777) (lf 8121032777)) (node (lf 3408241) (lf 1044925280483049480) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 868363) (lf 693631313126834188) (lf 10000375941)) (node (lf 103915460059277) (lf 12214255668) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750363153) (lf 116555346772026) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 16845832224) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 136348770959466) (lf 882786895523250196) (lf 5435957257)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586587) (lf 981894677043822664) (lf 6107586587) (lf 6107586587)) (node (lf 3293455) (lf 1130514568956166192) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527668744) (lf 8412670144302153367576) (lf 882796790993436704) (lf 1261025489527668744)) (node (lf 1153027620096901296) (lf 1008900881645305900) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1603338648727339044) (lf 119855224012890) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 675621309442588680) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 85770363158556) (lf 936856486981271620) (lf 6644097059)) (node (lf 15638012101) (lf 7379562420672666271798) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 1130514566540247052) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 999892582073188360) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 136347495333899) (lf 6051207677487115059220) (lf 221195)) (node (lf 7449485359) (lf 112162400469046) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 8456585274) (lf 1745107) (lf 1745107)) (node (lf 2105533) (lf 1130507971080994852) (lf 2105533) (lf 2105533))) (node (node (lf 5570256915) (lf 10200973336) (lf 101165136347158) (lf 5570256915)) (node (lf 136351858475160) (lf 15435907174) (lf 136351858475160) (lf 136351858475160)) (node (lf 745501) (lf 1117002667207360584) (lf 745501) (lf 745501)) (node (lf 3277083) (lf 1130511271360757822) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 936856480001851424) (lf 120407060603027)) (node (lf 55530236715075) (lf 116553870164020) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074085041038983332) (lf 136347898544234) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408201) (lf 101165136265224) (lf 3408201) (lf 3408201))) (node (node (lf 55528894275589) (lf 900805694495195164) (lf 936856480001867844) (lf 55528894275589)) (node (lf 8043708269824413548682) (lf 918834386655871030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902862) (lf 134702523645972) (lf 16040902862) (lf 16040902862)) (node (lf 83571943882776) (lf 127555697704968) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 999913472794427400) (lf 548899)) (node (lf 100066766635142) (lf 9150566931048665137180) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062963875027697860) (lf 1116992771602710582) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 138001058545686) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 1008916276754251848) (lf 792714901499150356) (lf 112711552966797)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 1728663) (lf 954868682575216704) (lf 1728663) (lf 1728663)) (node (lf 3260675) (lf 134701315047462) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 1026904284635496472) (lf 8560172038198548529174) (lf 117108525670547)) (node (lf 69823216705583) (lf 864785690750566444) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070927) (lf 1035940072937799756) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 134706147213382) (lf 3244331) (lf 3244331))) (node (node (lf 103364630364308) (lf 918820090991247388) (lf 855785095410728998) (lf 103364630364308)) (node (lf 125908377182341) (lf 1035940071326974004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 138001863180296) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3514795) (lf 4697882632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 1417261) (lf 11543199788) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1117002666804314170) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 1130507970409906202) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 119856096428122) (lf 8191102047635353419796) (lf 1695883)) (node (lf 11437512784544503578646) (lf 116561923440716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950549) (lf 8412634141893413404744) (lf 16711950549) (lf 16711950549)) (node (lf 3293449) (lf 1130514568553513002) (lf 3293449) (lf 3293449))) (node (node (lf 152835740327954) (lf 83571339903000) (lf 765696603746287642) (lf 152835740327954)) (node (lf 106115691421881) (lf 8265060173910305767468) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 1035944469642133588) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 666609712007053320) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293657) (lf 9150404801462079504412) (lf 8781505956480817807402) (lf 53330676293657)) (node (lf 57729259987013) (lf 126450951569460) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 1130488178260787212) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 855775192826560520) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 76970511826956) (lf 13221666949)) (node (lf 130304007577741) (lf 13690830900) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 1035947767908483130) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924200) (lf 16844898336) (lf 25233924200) (lf 25233924200))) (node (node (lf 11879456909) (lf 85772107743256) (lf 936830091722801172) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 14630600794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1008916274808094792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 1103509463866605616) (lf 3293461) (lf 3293461))) (node (node (lf 12416393365) (lf 8412724187497681911832) (lf 882802288551657504) (lf 12416393365)) (node (lf 5570601027) (lf 1035922479409578028) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 1035951068054077536) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 747678904554258440) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 8043645193033766928412) (lf 111063023042630) (lf 12013838499)) (node (lf 50032947060803) (lf 864791191127326774) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 1103509461450686476) (lf 7449960551) (lf 7449960551)) (node (lf 3539327) (lf 882802288551657480) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1269899) (lf 1008906378532012043) (lf 7231799298206673846292) (lf 1269899)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 8486403099391829803072) (lf 1794259) (lf 1794259)) (node (lf 1153058959936815292) (lf 1130514568150859812) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14161191059) (lf 109961363914776) (lf 7674584207470803320854) (lf 14161191059)) (node (lf 34638576050203) (lf 1032298) (lf 34638576050203) (lf 34638576050203)) (node (lf 696397) (lf 954875278302806092) (lf 696397) (lf 696397)) (node (lf 3211553) (lf 1130525565012131902) (lf 3211553) (lf 3211553))) (node (node (lf 981870491076804746) (lf 119857237147676) (lf 114354578571296) (lf 981870491076804746)) (node (lf 55531042086981) (lf 8456192052) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 137998641561608) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 999881586956746760) (lf 3178833) (lf 3178833))) (node (node (lf 94569074278532) (lf 8043699236229295472668) (lf 8191291225207982391364) (lf 94569074278532)) (node (lf 981897982089117834) (lf 8412670160794827784246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 1130511268542185492) (lf 16040902862) (lf 16040902862)) (node (lf 981868290710913048) (lf 909831583300042760) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 1071984262045827080) (lf 1204357)) (node (lf 1400875) (lf 1008892085552283676) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 981890277923356730) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 137998776188950) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 1008918473160097803) (lf 81368558338068) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 12885770304) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104726) (lf 981890280339488832) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326211) (lf 1103496269055787046) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 7084369463003828371480) (lf 7674755344256643710998) (lf 117108525670533)) (node (lf 11732696719070832541742) (lf 1008900880973905964) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510338129) (lf 8265123246295321624660) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 1130525565817438282) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 1026906483658752028) (lf 936849888703545382) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1008922871206674484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 138002265882632) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 127550328406024) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 8781316788803793485836) (lf 2483101701)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1008918473160097850) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130514567479771162) (lf 8121147447) (lf 8121147447))) (node (node (lf 927828394321723526) (lf 1035951068658057312) (lf 7453277320681902964756) (lf 927828394321723526)) (node (lf 105015777091751) (lf 13691076684) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711852185) (lf 8043735289215570313288) (lf 16711852185) (lf 16711852185)) (node (lf 3244301) (lf 1130531061228175402) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 864774699795087384) (lf 999900282681540634) (lf 12282159251)) (node (lf 141300197744817) (lf 8043735273822407524396) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 1117009264277127252) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 765688905285599240) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516209168) (lf 918820090991296540) (lf 101166881488944) (lf 10625756967207516209168)) (node (lf 57729259986953) (lf 900819985864540214) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080077512) (lf 1130496974353940492) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424633) (lf 936839987327189000) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852209157) (lf 954857688331354156) (lf 8560054939110678544396) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 15301640244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 123152416636986) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712016057) (lf 134705744511008) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 7379400274593406222360) (lf 8191264177221939052564) (lf 1204243)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1026930673317609544) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 134703329247300) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 1026904286380720152) (lf 107764488110112) (lf 50029725442067)) (node (lf 13624713411) (lf 900819985864507444) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1035953265735155812) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195205) (lf 882786895388639240) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 864776897476165660) (lf 130854232637510) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8043681236124437119030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735143) (lf 1130488178797658132) (lf 8523735143) (lf 8523735143)) (node (lf 112159246352395) (lf 999895880608120840) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 42334217805837) (lf 100064014286859) (lf 8559964871516177481748) (lf 42334217805837)) (node (lf 4362477615) (lf 13422362682) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 8043699256020504772672) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 1103509463061299236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 123155503644696) (lf 828759098526138390) (lf 12013756563)) (node (lf 1414162721943142426) (lf 918828887084269612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 8412697194487219961932) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 138001863196740) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 10469851164) (lf 828753601907441700) (lf 18143888236557)) (node (lf 117111478853827) (lf 1026926274868150324) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 16844587016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277139) (lf 101165404733448) (lf 3277139) (lf 3277139))) (node (node (lf 1026915284114751620) (lf 918820093004709916) (lf 1044949469739221062) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 1103496267847827476) (lf 7047094321) (lf 7047094321)) (node (lf 1116976279532273688) (lf 936856480001851400) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 286725) (lf 85765396856843) (lf 114354578571272) (lf 286725)) (node (lf 56628540203047) (lf 8412670146501176623132) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1008906379203444790) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1130534358286712852) (lf 974947) (lf 974947))) (node (node (lf 86321394720901) (lf 119856096297018) (lf 693635711173345300) (lf 86321394720901)) (node (lf 106114751766673) (lf 15301640250) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 918839885556187200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303889002688) (lf 1103478676869480486) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004497941) (lf 10201579544) (lf 101165136658454) (lf 29139004497941)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 1008918473831350348) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211559) (lf 1103512763743715396) (lf 3211559) (lf 3211559))) (node (node (lf 2214830101) (lf 7822194192156302082076) (lf 101166076182564) (lf 2214830101)) (node (lf 117111747322053) (lf 1008916274136809524) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 138000118136840) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211615) (lf 90162369658888) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335431) (lf 11543863340) (lf 6124985642184786214924) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1035913683316555804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 918844280247222330) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 1026937272333533268) (lf 6493992585651732906004) (lf 647215)) (node (lf 1387137825643986964) (lf 119860189937736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843401) (lf 1008911878103760960) (lf 1843401) (lf 1843401)) (node (lf 3514795) (lf 1130534359494672422) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 900803493190123544) (lf 101165404782618) (lf 954848892909928580)) (node (lf 105565935550622) (lf 7822284272944942678060) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321425) (lf 8412724220483030745172) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 1103509466014089296) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 7379517370382741323804) (lf 7674728331454972461094) (lf 14966841503)) (node (lf 1468216364308684866) (lf 1117012562409111604) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8121032805) (lf 134705744510984) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 882795691481792520) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 6272586616372495335436) (lf 2483200005)) (node (lf 97318390292621) (lf 11543593004) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 981901273039798330) (lf 5436448841) (lf 5436448841)) (node (lf 2023655) (lf 137999849668640) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 909828289731313684) (lf 5435957261)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087627) (lf 954873080621727816) (lf 6376087627) (lf 6376087627)) (node (lf 3211535) (lf 1130511270421233712) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 8265060162915189489688) (lf 936838887815544864) (lf 13745439023113)) (node (lf 1153027620231151800) (lf 8265123224305089069100) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1008926171754922074) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 909804095508938760) (lf 3244351) (lf 3244351))) (node (node (lf 3422855203) (lf 1035913683047759900) (lf 104465953243198) (lf 3422855203)) (node (lf 12101532530700077006856) (lf 1026920777309962294) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630363545428901930) (lf 1130511268005314572) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3187075) (lf 882798990016725000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655154697) (lf 116557292929076) (lf 999900281742016524) (lf 1188989885655154697)) (node (lf 3288719403) (lf 12214288438) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 126450951569466) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 1103478676735262756) (lf 2056381) (lf 2056381))) (node (node (lf 3422740499) (lf 9150287705672744402968) (lf 693636808134836246) (lf 3422740499)) (node (lf 105565532897432) (lf 15301689444) (lf 105565532897432) (lf 105565532897432)) (node (lf 794715) (lf 1035937873914544200) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 138003608961118) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426366930954) (lf 10469408796) (lf 130854232637472) (lf 10404369013426366930954)) (node (lf 1613893) (lf 100064014286900) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1117019159479009382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 1044916484389896200) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 8043681221830785957916) (lf 7674728344649111994430) (lf 55528894275619)) (node (lf 120410282221763) (lf 7822338321638029361206) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 1130496974890811412) (lf 61030076833871) (lf 61030076833871)) (node (lf 10201653272) (lf 111063023042568) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 936859778536783880) (lf 548875)) (node (lf 1324114369164197927) (lf 8265123215508996046876) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 114912724033677) (lf 1026920779055136822) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1130494776001740822) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 105561572507659) (lf 738671705165398036) (lf 95118293049477)) (node (lf 105564995944592) (lf 1032250) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295802005) (lf 8486457142587358347328) (lf 14295802005) (lf 14295802005)) (node (lf 3219847) (lf 1130507971215212582) (lf 3219847) (lf 3219847))) (node (node (lf 83418980732527781374738436) (lf 83566776451096) (lf 882787995034877974) (lf 83418980732527781374738436)) (node (lf 69823350956087) (lf 8412535047308448284716) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 9150611993433217990732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 138002668585030) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 819740897712701468) (lf 8560226089090658467876) (lf 103914386186381)) (node (lf 125908377247941) (lf 981896874993221684) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 16845832200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 12348293128) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 1138746) (lf 7010429357724455305228) (lf 1335443)) (node (lf 11544125578) (lf 85770363551772) (lf 11544125578) (lf 11544125578)) (node (lf 7449731143) (lf 1026930672914726970) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 116557561708628) (lf 828753600833699860) (lf 1302673)) (node (lf 34638307581975) (lf 13422641224) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 7822338331533634011208) (lf 1646745) (lf 1646745)) (node (lf 3211529) (lf 1130507971483648042) (lf 3211529) (lf 3211529))) (node (node (lf 1252030384833749010) (lf 1008889885857628184) (lf 828753601236353050) (lf 1252030384833749010)) (node (lf 175926223028272) (lf 8412616112101741101100) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 1026937270387376212) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 1130534363252768862) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 8264961085922410414108) (lf 8560081977201117233194) (lf 53330676293661)) (node (lf 1468229558850871362) (lf 1117015860944044084) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108608659657) (lf 1103463281961631756) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 765703198936973320) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 1138794) (lf 765688905285763084) (lf 11074117765)) (node (lf 97318390243469) (lf 475188) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 1117009263874179130) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161192) (lf 138001460477984) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 9329164394) (lf 7674728321559367811092) (lf 3288604689)) (node (lf 135802505322647) (lf 14228111444) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107521051) (lf 9150566955237920948296) (lf 6107521051) (lf 6107521051)) (node (lf 3326223) (lf 1103496269726875696) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462613) (lf 9150539907251877609496) (lf 91264163037216) (lf 101715094462613)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 9150612004428334268512) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 693635708220506120) (lf 3375425) (lf 3375425))) (node (node (lf 3422904355) (lf 7379562406379015110684) (lf 999906881764573252) (lf 3422904355)) (node (lf 15638077641) (lf 7822284278442500816950) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1103496267310956556) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 1044928579017981960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 900819990092513334) (lf 6124994653782087483412) (lf 352267)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 136347898544186) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 1103489671851704356) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 100065759117336) (lf 82468069965846) (lf 10134659219)) (node (lf 1116998273120780440) (lf 136354877866086) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794709) (lf 8043735291414593568844) (lf 794709) (lf 794709)) (node (lf 3293467) (lf 138001460543550) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 109961632350236) (lf 999906875724562464) (lf 711654513434574986)) (node (lf 46734412161093) (lf 119852807700532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 134699569741832) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 882787994900283400) (lf 3457353) (lf 3457353))) (node (node (lf 10773348923200854310916) (lf 9150485866255372320796) (lf 999906875724578884) (lf 10773348923200854310916)) (node (lf 927853687049044106) (lf 918834387998048310) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958118) (lf 138001058529300) (lf 1958118) (lf 1958118)) (node (lf 900803497418096664) (lf 130854232637448) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 9518817198302440800260) (lf 981870490002604060) (lf 1044949469739221000) (lf 9518817198302440800260)) (node (lf 126455045701766) (lf 981870489130188828) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062963875027697804) (lf 900825483422728250) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 1130507970141470742) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 1026930675263766600) (lf 101165002129428) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 2023647) (lf 8265123235300205346880) (lf 2023647) (lf 2023647)) (node (lf 3285391) (lf 137999849930790) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 1116976278525083672) (lf 936831191234428950) (lf 86321931657349)) (node (lf 11732417495893935570990) (lf 900814488306401324) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14967070879) (lf 1117004865827848268) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 138004682096710) (lf 3260715) (lf 3260715))) (node (node (lf 103364630364300) (lf 954848888547082268) (lf 882806693175001126) (lf 103364630364300)) (node (lf 8412670172896167502018) (lf 1117004865827602484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 16442245128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 111055640723464) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 13690830859) (lf 7674512144379207122956) (lf 1089541)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 109959619084346) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 1130511268944838682) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 8560036929110215540756) (lf 1302663)) (node (lf 105015777091763) (lf 119860458373196) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101239449) (lf 918844282260521032) (lf 15101239449) (lf 15101239449)) (node (lf 3326217) (lf 1130517867088445482) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 7822284261949826400280) (lf 792718201510559770) (lf 100615582834835)) (node (lf 106115691421873) (lf 8486421102795223040044) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 1035944470984310868) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 693631310173929480) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 819740902544556060) (lf 8560172049193664806954) (lf 53330676293649)) (node (lf 40136939708425) (lf 126452293746740) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 137998104789004) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 882796790993436680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1032203) (lf 936825693675978764) (lf 13221798021)) (node (lf 103915460010125) (lf 14227767348) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 119853881704506) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 138002265882656) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 702645108243398680) (lf 999880487445512212) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 136354072559706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 9150593976835685220424) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162391) (lf 1130531061630828592) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640532) (lf 9150593950447406153752) (lf 96761721258016) (lf 101165338640532)) (node (lf 5033746499) (lf 1035922480751755308) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1117015860944126048) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 792714901499052040) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 8265006121918684200988) (lf 114361557975110) (lf 15235063971)) (node (lf 58829979623499) (lf 9150449851752004452406) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735147) (lf 1130534357749841932) (lf 8523735147) (lf 8523735147)) (node (lf 83571943604235) (lf 96761721257992) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1400971) (lf 1008906381418037302) (lf 675621312663830548) (lf 1400971)) (node (lf 7449468967) (lf 12214681654) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 1103496268921569316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 112160387203096) (lf 8560027923010472411158) (lf 10403111059)) (node (lf 1414164371814629418) (lf 16644030584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 696349) (lf 9150539935839179931724) (lf 696349) (lf 696349)) (node (lf 3244321) (lf 1130531062570352702) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 123155772080156) (lf 127550328717344) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 918839882200645684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 137998775795720) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 1044917583901540360) (lf 3211601) (lf 3211601))) (node (node (lf 125355869642914) (lf 8265060165114212745244) (lf 8560226106682844512324) (lf 125355869642914)) (node (lf 1679437) (lf 954863183674900534) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 134700107087892) (lf 16040902862) (lf 16040902862)) (node (lf 1008889888475185176) (lf 936853181466918920) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 5534689831825006821388) (lf 1335429)) (node (lf 58827026571307) (lf 9150593952646429409308) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 1008911876090232890) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130514567211335702) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 1008918476045942860) (lf 909808493555613716) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 1843413) (lf 8412724209487914467392) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 1130517866820010022) (lf 3350935) (lf 3350935))) (node (node (lf 702645114753925252) (lf 7379517368183718068248) (lf 8560226081394077073430) (lf 702645114753925252)) (node (lf 106115691372703) (lf 1026915279751823404) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338081) (lf 8486484175180238897236) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 1103509465611436106) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 1116978477548339228) (lf 999900283486847014) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1026937269984591924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 134704133701640) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 130849265942536) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 14630871130) (lf 5682272791614206427148) (lf 4630585349)) (node (lf 1351106279510458404) (lf 119858310889516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1071978771065200842) (lf 1035940071326974010) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800679) (lf 1130517866014703642) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 1035951068926492768) (lf 7674638249566820237332) (lf 1187857)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101141145) (lf 8265096218100487585864) (lf 15101141145) (lf 15101141145)) (node (lf 3260685) (lf 1130534359763107882) (lf 3260685) (lf 3260685))) (node (node (lf 12282224791) (lf 7527172385566955733016) (lf 882790194058133530) (lf 12282224791)) (node (lf 106115557171377) (lf 8486457131592242069548) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 8412724223781565628506) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 792710503452475400) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516176400) (lf 954848888547131420) (lf 936849889374634032) (lf 10625756967207516176400)) (node (lf 57729796874309) (lf 918834384642457654) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801067) (lf 1103478675124649996) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 999890383049900040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188963496839159812) (lf 981879286095626284) (lf 828759097855049740) (lf 1188963496839159812)) (node (lf 8707655931444491223180) (lf 15435874356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 1117015860944044090) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 138004682096672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 7822122132363240767512) (lf 8560199058696801173524) (lf 1543675923)) (node (lf 106115288719513) (lf 15033253984) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331868874) (lf 9150611991234194735176) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 16845832262) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1116976278525526040) (lf 12348604448) (lf 50031738724379)) (node (lf 14161584323) (lf 918834384642424884) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 9150621013826612281444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 81368558239752) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 9150449837458353291292) (lf 999913478834339920) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 8265042165009354391606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 137998641659924) (lf 7449927759) (lf 7449927759)) (node (lf 116557292929035) (lf 1044931877552914440) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 80999653353768227677749252) (lf 109960223064122) (lf 6125012668180596998164) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 13690830906) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 1103512761596231716) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161240211) (lf 125354526933016) (lf 7674638250666331865110) (lf 14161240211)) (node (lf 12953559213) (lf 1008900880973856812) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 8486484170782192386124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 1103496271069052996) (lf 3195173) (lf 3195173))) (node (node (lf 2214830107) (lf 136349911810076) (lf 8560054952304818077732) (lf 2214830107)) (node (lf 125907571876035) (lf 105561572507700) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777123) (lf 134701180551176) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 882790193923571720) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642884) (lf 9150503880653881835548) (lf 1071984262045827142) (lf 125355869642884)) (node (lf 5436448837) (lf 8412697182392592056374) (lf 5436448837) (lf 5436448837)) (node (lf 202317522337872) (lf 1130517865612050452) (lf 202317522337872) (lf 202317522337872)) (node (lf 83571944439832) (lf 999906875724562440) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 122052099489800) (lf 548869)) (node (lf 1324087980348203042) (lf 954848890023739420) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 1130488178931875862) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 7114014731) (lf 7674539170375017906196) (lf 95118293082253)) (node (lf 105564995944592) (lf 15435874362) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916741) (lf 8043735284817523802176) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 1130500274633703462) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 774702702281457688) (lf 936849887629803542) (lf 46731190542357)) (node (lf 35738356244535) (lf 7527091331768779194412) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576329145255452750) (lf 9150593979034708475980) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3227943) (lf 1130534361507938372) (lf 3227943) (lf 3227943))) (node (node (lf 1946329101) (lf 8043555121041219354652) (lf 936849888569327652) (lf 1946329101)) (node (lf 125907840344261) (lf 1026930672914726964) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 134701985955848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 91262015504392) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 1105972) (lf 6272559594774731063308) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 9150620974244193681436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 954873077803057210) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 137999044313114) (lf 1859795) (lf 1859795))) (node (node (lf 1216014783430656010) (lf 1035944471588290644) (lf 738671707447132180) (lf 1216014783430656010)) (node (lf 169328347742228) (lf 123158724870216) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040033) (lf 1035933474525855808) (lf 2040033) (lf 2040033)) (node (lf 3547567) (lf 1103478677137915946) (lf 3547567) (lf 3547567))) (node (node (lf 954848893111279748) (lf 918817891968040984) (lf 855768595756744730) (lf 954848893111279748)) (node (lf 12819284126) (lf 8043645201829859950636) (lf 12819284126) (lf 12819284126)) (node (lf 17248821471) (lf 1008922871877861460) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 1103512764549021776) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459926) (lf 7527091322972686172188) (lf 936839987327451174) (lf 999903581552459926)) (node (lf 12027736546106405347394) (lf 119855223881780) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7047258185) (lf 138004279394312) (lf 7047258185) (lf 7047258185)) (node (lf 3285391) (lf 909817289648668680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 15435874315) (lf 828747003226963980) (lf 4630683653)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 1008922871206674490) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 138000118136864) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 126452293746699) (lf 936849887495585812) (lf 2214731785)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087579) (lf 8265123239698251857992) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 134701986136112) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 8043735262827291246616) (lf 1044925280483049504) (lf 18143619768329)) (node (lf 1153027620231151792) (lf 981879283881033772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139018789) (lf 1035947768177016922) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 936825693675814920) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 85769020981276) (lf 1071961177267748926) (lf 2886000675)) (node (lf 14027399365) (lf 100062672142390) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 134699570216972) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 93463186325512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 119856096297012) (lf 1044936278015803404) (lf 1138699)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 126452293746746) (lf 5704933395) (lf 5704933395)) (node (lf 2105589) (lf 1130500274499485732) (lf 2105589) (lf 2105589))) (node (node (lf 5570224147) (lf 702645113209454616) (lf 828747003898052630) (lf 5570224147)) (node (lf 136352328261814) (lf 136354743648356) (lf 136352328261814) (lf 136352328261814)) (node (lf 745557) (lf 1117002666804592712) (lf 745557) (lf 745557)) (node (lf 3195163) (lf 134705745166440) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426299748362) (lf 100066027552796) (lf 104458302767136) (lf 10404369013426299748362)) (node (lf 42336097181763) (lf 105557411708980) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003056068993060733092) (lf 126452293779558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 1071938082556772360) (lf 3293511) (lf 3293511))) (node (node (lf 29140078338053) (lf 8265042150715703230492) (lf 936853181466984510) (lf 29140078338053)) (node (lf 120410416439491) (lf 8043699250522946633782) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324303) (lf 1103478675661520916) (lf 69826438324303) (lf 69826438324303)) (node (lf 10200743947) (lf 114361557975048) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 286739) (lf 918820094950866972) (lf 999910174259494920) (lf 286739)) (node (lf 10847144912193109418018) (lf 8412697168098940895260) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323533) (lf 1035927978309894198) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 1130496975025029142) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479093893) (lf 918844284206678088) (lf 747678904554356756) (lf 112710479093893)) (node (lf 12886352016) (lf 109964048269376) (lf 12886352016) (lf 12886352016)) (node (lf 1098995421161226388) (lf 954868681233039424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 1103489671985922086) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657363) (lf 954846689523826712) (lf 7674728322658879438870) (lf 86321931657363)) (node (lf 34638576148527) (lf 819749697295401004) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 1026932873683042380) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 138003608223814) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 85765799706652) (lf 828755801064947750) (lf 103914386137229)) (node (lf 117111747289221) (lf 1008918473160097844) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 138001460477960) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440993) (lf 104457765650440) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 13422878792) (lf 7231790286609372577804) (lf 1597587)) (node (lf 94569476931722) (lf 1116978477951549468) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1035937872303685690) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1130500273828397082) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 747678906701889556) (lf 1695889)) (node (lf 65424633159703) (lf 136352864600136) (lf 65424633159703) (lf 65424633159703)) (node (lf 2039961) (lf 8043699260418551283784) (lf 2039961) (lf 2039961)) (node (lf 3227913) (lf 1130511270018580522) (lf 3227913) (lf 3227913))) (node (node (lf 152833727062034) (lf 1026904284635545624) (lf 747682205236772890) (lf 152833727062034)) (node (lf 175926223028256) (lf 900814491930394668) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 9150611997831264501844) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 1103512766159634536) (lf 3506485) (lf 3506485))) (node (node (lf 35736342700049) (lf 8412535038512355262492) (lf 101166478835754) (lf 35736342700049)) (node (lf 1646665) (lf 123153758814260) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1130484879725854732) (lf 136904835899593) (lf 136904835899593)) (node (lf 3482023) (lf 792724797103849480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 101164465258508) (lf 13221601413)) (node (lf 130304007577765) (lf 12885426228) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 116556688949306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 138001863180320) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436088337) (lf 136347898544139) (lf 8191237155624174780436) (lf 5436088337)) (node (lf 135801968320663) (lf 123159932829786) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 981894678385999944) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 1130517867491098672) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 954846692342661144) (lf 936839987327189024) (lf 10268893333)) (node (lf 4765294659) (lf 1008900882987483180) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 1026943868799320160) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408193) (lf 81366008102920) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 7527136358968959959068) (lf 1044942878038360132) (lf 11208532131)) (node (lf 127557309112516) (lf 8043645207327418089526) (lf 127557309112516) (lf 127557309112516)) (node (lf 130307430383788) (lf 1130517865075179532) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408255) (lf 101166881308680) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 954863185889493046) (lf 6493929535256949604372) (lf 614411)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 7527172407557188288576) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 134701180829732) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 10201022488) (lf 936831191234117654) (lf 10403094675)) (node (lf 136352328261784) (lf 15436071014) (lf 136352328261784) (lf 136352328261784)) (node (lf 794701) (lf 8265096220299510841420) (lf 794701) (lf 794701)) (node (lf 3326235) (lf 1130514569895690302) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 112160655638556) (lf 1044942872669356064) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 123151745237044) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 137998104625160) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 82468069883912) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565667) (lf 900805695837372444) (lf 1044942872669372484) (lf 125905692565667)) (node (lf 981897982156300426) (lf 8043735279319965663286) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1130507970007253012) (lf 16040902862) (lf 16040902862)) (node (lf 918817895927611416) (lf 882809985133166600) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1106053) (lf 1035913685262712860) (lf 1071971067906097160) (lf 1106053)) (node (lf 1035927981061849222) (lf 8412724189696705167388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062962225558880396) (lf 918839882200645690) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 1103489670912180246) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 954875280248963148) (lf 855765297221861396) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 1826967) (lf 8412697187890150195264) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 1103492970520854566) (lf 3293443) (lf 3293443))) (node (node (lf 117108525703317) (lf 83571339853848) (lf 999881586957139990) (lf 117108525703317)) (node (lf 11732696719620923932718) (lf 918828887084318764) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1008928926708908190) (lf 112158642618444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1103496271471706186) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 981870486713958428) (lf 101166210400294) (lf 846763051944411276)) (node (lf 7822338331541218279556) (lf 112158642372660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 16844898312) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 114354578259976) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 13691347020) (lf 8191020978444014092300) (lf 872488965)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 954875276826345530) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 134700509741082) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 119855828156506) (lf 828759098391920660) (lf 1695879)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852233) (lf 9150503904843137646664) (lf 16711852233) (lf 16711852233)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 12282175639) (lf 8265006119719660945432) (lf 101165405093914) (lf 12282175639)) (node (lf 106115691389105) (lf 9150503889449974857772) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1117009263874359380) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 76967961526280) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976674545680) (lf 864776894657544220) (lf 1044928579018211370) (lf 10625612834976674545680)) (node (lf 57729796874311) (lf 8456585268) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 1130493675819008012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375481) (lf 91264163037192) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1237127) (lf 1138814) (lf 8560027917512914272268) (lf 1237127)) (node (lf 130303739076749) (lf 14630469684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 119855223881786) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018089) (lf 138002668584992) (lf 17249018089) (lf 17249018089))) (node (node (lf 14027202705) (lf 702645108646051864) (lf 1044916484390305812) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 14630764634) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1008916276150272072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 1130534360165761072) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1008889887871205400) (lf 936845484885409824) (lf 1269787)) (node (lf 5570617411) (lf 1116987273641803820) (lf 5570617411) (lf 5570617411)) (node (lf 130307497681093) (lf 123153758896224) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 101165002031112) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 8412580074508629049372) (lf 122058139484230) (lf 11476983971)) (node (lf 58829979639883) (lf 7527172402059630149686) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 1103464382010146836) (lf 7449960527) (lf 7449960527)) (node (lf 85770966892555) (lf 909823886718533640) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1663115) (lf 100062672109579) (lf 7674521155976508391444) (lf 1663115)) (node (lf 7449600047) (lf 12214845494) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 900825487046672448) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 1130517866685792292) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 116558433779736) (lf 828753600967917590) (lf 12013723795)) (node (lf 1414164371814629402) (lf 819749693805723692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 630813) (lf 954875279644983372) (lf 630813) (lf 630813)) (node (lf 3277089) (lf 1130534361105285182) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 125354795368476) (lf 936859778536783904) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 954868679756480564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 137999044263944) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 84664543035400) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 8781695121958818873412) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944113) (lf 137998641971220) (lf 7449944113) (lf 7449944113)) (node (lf 1026904286984699928) (lf 107756837699592) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1597573) (lf 85771236130844) (lf 5682263784414951669772) (lf 1597573)) (node (lf 58827831877675) (lf 1008892086894460956) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 105560230330426) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1130517865746268182) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 1026932874287022156) (lf 936830091722489876) (lf 385041)) (node (lf 100067571941522) (lf 12885934144) (lf 100067571941522) (lf 100067571941522)) (node (lf 1745097) (lf 8486511185782886891584) (lf 1745097) (lf 1745097)) (node (lf 3416479) (lf 1130525563401519142) (lf 3416479) (lf 3416479))) (node (node (lf 7822122132367603810436) (lf 8412535036313332006936) (lf 8560289131788860375062) (lf 7822122132367603810436)) (node (lf 105565935550622) (lf 94565114003500) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 981901274113589332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 1103512764146368586) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 85770363109404) (lf 1044936279760633894) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1117009263874179124) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032807) (lf 138002668584968) (lf 8121032807) (lf 8121032807)) (node (lf 3359083) (lf 747687700647411720) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 828744804203675660) (lf 1409392645)) (node (lf 1351106279510458380) (lf 123156845821996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 112157300195386) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1130525562596212762) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 8560081965106489327636) (lf 1140957193)) (node (lf 135802505339063) (lf 13691240524) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950489) (lf 8412670170690432434248) (lf 16711950489) (lf 16711950489)) (node (lf 3293453) (lf 138001058758704) (lf 3293453) (lf 3293453))) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 909811792090808346) (lf 6715326495144419672198)) (node (lf 141300197695665) (lf 954857686116761644) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 8486511200076538052698) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 101164465094664) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 981870486714007580) (lf 1044936280431722544) (lf 1335331)) (node (lf 44535120437257) (lf 954863182198292534) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1130500272888872972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 1044926379994693640) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205143287027277828) (lf 1026915279751708683) (lf 7231916387398939181068) (lf 9740205143287027277828)) (node (lf 8707709976289488486540) (lf 868404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 123153758814266) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056411) (lf 1103473179177041956) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 8043483061248158040088) (lf 8191291198819703324692) (lf 1812111379)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331868826) (lf 1026930674659786824) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 138002266783818) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707987) (lf 83571340296216) (lf 114361557975072) (lf 50031738707987)) (node (lf 15235326147) (lf 954863182198259764) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1035953267077333092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 909808493555515400) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 864776898818342940) (lf 1044949475108126800) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 8412616117599299239990) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523735119) (lf 1130493676355878932) (lf 8523735119) (lf 8523735119)) (node (lf 123154362793995) (lf 104465953177608) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 81000833945388945089052676) (lf 109955995090955) (lf 6272586620770541846548) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 14227767354) (lf 3288702993) (lf 3288702993)) (node (lf 5704933445) (lf 8486421113790339317824) (lf 5704933445) (lf 5704933445)) (node (lf 17249018081) (lf 1130534359360454692) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 8560081966206000955414) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 1035922479140732972) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 981896876067078220) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 1130517868833275972) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 10470015004) (lf 828759099465662500) (lf 15944730714125)) (node (lf 117111747289283) (lf 918844280247222324) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 137999715434504) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 84667093172232) (lf 3539291) (lf 3539291))) (node (node (lf 1368103) (lf 918820094346887196) (lf 8560226109981379395658) (lf 1368103)) (node (lf 44535388872717) (lf 981884781439172662) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 1130525562193559572) (lf 202317522337840) (lf 202317522337840)) (node (lf 10470121500) (lf 1044942872669356040) (lf 10470121500) (lf 10470121500)))))))
set_option maxRecDepth 524288 in
private def p39600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x334135806b01c610bc96646958cca198c34a92c900e2496c94292bd04b64b460eb8230a57b4a14774928d866e0aec1905285a4b639fc75281c1259201c495e8695250a3b5c1228ebd00da09b4968928d064e0c8c1548337040e1c1c3da926d0d8e02ec20d80a6a51b1a5496482451d7a09b403681a51e5a49bc05386c70d221c1c93f82a925194b4672e80c71b554a369468320a50b496c73f8ea503824b24038869504661994331827904b608c4016929f1c8201ac968928524e94b4696480710462009495e841b24de02ec0d28f2ca4eb099c05392790d8e0ca434883210e0e0aa4103525ba5921a541198249049a3af476b806d04ca49d40d28f2d1cba49bc06680a70d8e1a44383925b1d4a49e493f929d86520aa41905275a5921a5412686650cc249d493ec32706460aec1a552759cba4b2434a824d1dae36ac06482491d7a3a940e3929d02ee4a5c720804d257a01c404b826500da08cc93e832106520a0c93a871d1e521a2420684050d0e1c3c7838f21044600f41a8815900294a3e9478702a4b701640e7925b04254a7694e8e5ca5371a2436a812ea4fb4b2434a824d1dae092475e81c704ca0aa494d927ca4730a0c91c8206a59f1f14381529da5921a541268ed704923af4332866106460d2c94e8daaa5934b2405892d0a593375472e80c100d219949648ebd259e4b4405a81a5034206747968e251c8206540bd92d3028e36aa969c0e324de4a8c053826d1d4a084c154812d0daa1b5c344868d0de21b9c0dc816302c213f41108a2ca5a31a5496892c4a59f1a5496292cf25a34a3419152cf9baa1a5472e802d253e39040bd92c91d7a19943318261039e3a941368031018201a432f80b9034a06841f98f2d1c4a3c8493780e3259b134c95752cb8f8e1b9a964cdd50d2a4b1472e80c100d208cc32f8241046239fc016803100824a7c720817b00fa1adc34486e525920c8c05c81a503420fcc7968e251e42038c2698162a5931a5494692c4a58f05040db52c58cca198c961c25f04c64afe03a92bea57b1a543328663015202b41918285257a097c960c263257f074411852bd8d2a02b419182851dae0ca493580af015208cc33286610cbe022c06a83ef1e520d2c79082bb00de3a941339274a57710242028f151e0e3ca41a783b1256d4ae63e2875ea56f107c95ac0a70d8e4ace348876307494ac63e386c4a55f058c373868d255b1b1405346958d2a3ba2955c6f103714a8e07192a2a5530c8c05d8329083606dc05392770de14a5e32f817180e605c2939d27302f601c46ea526d8c4a186402b805905ae49b234ac6951dae0cdc19180ad050d1a569458ebd0d2a08d473f82371baa013403882650cbe39746d5929d02ee0254056926b02e20aa415e82bb1c82389475280e3038e4a5a94ec0cd04ca01b494e81a5034206747968e251c8249bc0a392a781c64a9605392a38d8e4a8634886d9025d4a76132806d064e0c8c15e82bb065238947528147038e4a7294fc19d24bd4a7606681b70de21bd434486910d861c0c35780a7041201941d18f14a537081c38186890d56032494b81472533000c02e5297828e04b410392958db61e9c3845293825a0174948c6d5251f1f1435546d18f8e1b42946c3371dd14a2e03a822ca51310141f7522d80ee48b239cc6990e151a5631186190e721a54943c1a509351a5634a8322a50b03246d548218f9e1e863e487a08d2b3ba41948a45146620941168ebd0442208c32f8a3d066e397476b9275019a3ca493c841b24de0f5c34a8f2d1e42145c22a83ee8e7328cc41288210cbe28f43328661034207f4720815d12c606540c980ed0e724a0c1a582bd029a04fa941c0d3051549ee38580a70d321b2a39cc739064107f632f927a83eb07d400e81fca50301cc93d527f838e081a93ec7391c4949ee07a8174a4f30a0c053871d24ef1f14361527581a20a0c38e86890d86029c20f8f148d2b197c06682830e3a1c8c34486950d861bdc053926f1e5a145c28c81bb02ee49cc0b88e40a4e705dc0bc817b1c0a3754938c04b012949be2158f14a4db02d4193526b815a0c9a934c1cf04251eb624681228d471a8c3d6526786960c8a932d2130c99498e00f803103e5498621f8412a4bf197c92ec07302e9485e31b9216a4b70aec7744739857a3ba2353c6a70e714916922873a83b307640ed862ca4b34924354c6a90f95495e31b867aa487490c39d52558f72494e3e487288d431eec350875106591aa635487b70ca1494608082a2a49f18dc328524da45e00ca925c6a90e99492631f867aa48f06cc19747338f9a1cca395c72b065e1a843a852458f9a1c9a371c29305451a9635286e2a4871f343db52418d421cdc159523f8f7a1caa3d4c5c9071a104a230c6770bfa1f2c3e687a888af115c0578460a47b006c0178396a47703c408e52398e061f1438e523785fa19ca91ac76524671e9c36d5231816602dc019522f83a60754316522d886e0fca915c43b01751e0e3e287828a5314a433952299b36134c6d1522780ee0d6c200843107d548961808672a4470bfc339422b83ae08aa910c64f0a96487e3dc87958f921e5290ec5cd0ce5486e079921981fa064a90bc64f242b19e4909c7b724231f343e5520f8c761942906c46f08e200ca905c5d70bb2029a904c27d0c05481e14c830705e9481622284491a0d) (ReplayFast.packedGroup 6 0x208e94593850c321894193882327160b5c0fe92d927020c8c194865f147a17c420d8439086a10ec93c80d11e463c642698e3ca7174e1419382cb27131864311849b270f10ec2f853858c32188c0d09286a70710d405d538184ca099c741537f86aa00529bed2ed064d4dee2158e949047208c13c930126f6197c51e8a490cc202e421a843b064e14b415d8a3f09fa3a7a9bdc82304f24de62f89300a6ef03bc94f5375839e07ca938c0ad016249c29b8d37126ea36bc0bc8db2a6eb060c0bd8ddaa6e33774713817f1b690b8617182e106414d5e19382dd064549d602b81a124e9208e3f3882325db02e42f848238fce4cf413383230652208c93c92cd883617c293ac2bd027d17a697686c90e12029c2f4820e8fcf29249ab86948e1f089405392b10e211a463e2870e8d13149428b45e5a6e21a5498093510bca1a242168d968d131a54980935126e2179406686891b0a01b495e468980ea08b41188233005a06fc94f927500d635da2f2c0cd0bca01d41168231258a00940168031253e1a249b6806b0fce051c70346898cbe106c2118429085e0fcc78c8f1b01aa069405d45e5819a4b34348841b084610a42168eb10bca1a2435593731c3a051c48285e712014dce99f8e1b006e051c02e52cd80da1f9c0a38e0e8d23033413580a70d861b1c34486910d561c1c95e8e0f028e01744828901000a178c10452bd84d6029c36386910e0e071c98592750ada4af49665371a6021a5434686210c321654729936f8aee2bac2ea8aeea6db01d41168231046606fc93a536b8cbe0fbc99f83f526d300dc03f5367838e15dc1075365a4fe08342bb8eb0a6c7029c9b0d2f324fd4d7e3da8706a6bb038c975535b9c1e37946c29359828a04b29abc5d514894d5637a93538f6a1aba2f2c26b0d861c0c053930b0bca17a45795301a6024d460d0934d857a0c9a980c68d00ce4d449a6406780ce01ac0368e2b1d06067498053518192360a9a6c68d1c1a1a549a3826b014e1b1c34886d9269a39129a7c2a925d54d369a681471b054d369a1812ea69716fc74c5349828e06da9a3c42d1d294d0e06d80e326854d163e6873aa6874a7c715534181720c9a99fc65f00ee0fbc6e484051e194cf606680c91af54cee2ed8ca8a6734954327533780720172394c72905414cd674c85771e111ae63e386b8a6670aa493f53319c564cbe2bb8e38a65b176c995c5d31a954ca606a9327809a0252992c06d038e4c2c112870526471f1c38852f3a5e61c1a990c17b014e01fc98fc6c30f8a1ada514c5d514514c7663385d518c94c6e01b869900c2082435580130d121d7c1d34b558baa2d52944c43125114b96214842d1e111a763b480a70d3a1b3234cc7030e161a2434c86ab0ece4b9298cc6c7014d4c5e2fc8eb4a62b029c36186c70d121a44355876325cb4b940305313814e0e9c36393118f6a1d8a987c26b0bf23a74786930b085a1c2c34c876707554c360df8230a617071c10453098aee4c12944c0710cbe4a22983c6650cc2189430c82d706960c82982c35507594c0e2bb83a6a603497c97fc02d04614bc6103927f037e08c47544ebf885a3b2234fc5bf06aa134c1f041fd80e607f2346c69f258a4a2c34a868d1d7e3aaa96dc6d902593afe34a869f0d1a1994330806d1d7e0d2c190832305520b2c0d2819d25b54b5607192eea5930174001812c8e3f1f1c38f4ebf8d2a1a7c3468ebea4cf01dc21880ba8d1b4b1494580590cca197c15d8321064e084c19480b1017206940ce8031037e073c0ca83f30d1a39247178dbf1cce3aa47688ecb02f6134c11c89868d1b499c964868d046a08dc6db52678cca065432f8dbb1cc638b47238eb31d6e08ec0bd84d3130d1a7e02c869f039e4b5434a86650cc2499c0d281a1033a0d2c19082a925e14bf697a80a6a5df4bbc05352fb8f6a1b62978c07125a24bc475f52f99536175454f52f78baa241297ac6d925e71ed436352f1a5b24b6e7098d8d04d603247258e3125b6051c07192ef8d924bb6919812ca4cf19943309266a5d7029c36386910db204ca974c5f91b3d1c9634c8724a5cf17e471e52e5800e0e9a971c5bf15a54b66035806d1c5949f602681f28d3f1994330869f24f94b4e3e286d48d3f1a7c03892d10d2a06940d0819d25a601b413892d91cce382c7148e431cf2033421792a7028e35fa96cc69500e24b4434f92d304e201b40d081a525b239247088ed1085e3624970c03b018e051c96fc05d25bb029c93bd2770d554b6634a807125a21a7c96981c3033a069405c86650cc6096c02c823525aa4b6296dcee5085e029a96cc0710cbe17e4771868d25123b7a96bc05925ab0aec10952d380b2084c15d8eaaa4b71e9c375468d84e201b432f84290b7e2d1c11287110d1a1b1405380cd1c4e134c72c469f8cca198c03892d104b61a5434f82bb0422496c96992bd1d554b4e57592cd8bb62bca95ec21f151a178c543525b948a29242f18a428d3f00b494f8031003a1994331807125a2096c0ff865f060a0c8493583270652025405c81a5034205dc1f9869f1c22383c7048e211c1609ac03692bc8d3f1994331825b24b64b242df869f14e94b26138806d1d9639cc72a8f1b257b08d4066842f24f11a7e32f85bf148a2a245698af3053218fc15887350d3e1cf417b84d31cf208d4768525b9c8e3aa47168eb71d66)) (q (ReplayFast.packedGroup 6 0x5dca1a9277037150d63329419032a0aa419082ad1c66038c0a380b9015a146409786d50f8a1aaca1a83af1dda0ed41dc8eeb1de2103422c5435828e50ce0638064a83b0ca49a382a90642051ca0c8e2b1d1a01ac0718307061a3a2c499941d02ee50be0b086e9a5421ba2a0ed4191c56272c0bc81531bc54d1e1948147018e5064a0e94211c5601ac9e786d50db61f143d386ab0d924d1c053942f1cc250c601d805ca85f031c05680b100ba00d401b8db9264e02547438249270150a601b9428a8435064056942b28420a3c7175421a85650840a380c7279e1b543e286ab276e36fca16c03700b950ae0a380c704ce4a4aa14c17b00f9509e75e93d71cfd509605c8e67038e09b4053820f1d7e15b4a11c5f51dad5076a0e866528320654a10c14728424f3c36a87c50d561b6c3d38709028e031c05c929300ba099c1368275000a00ec733820b27c615b42fa8ebca843051c06394192526099c1368e2f27c638b2a0ec665283206540bb8147018e04a405c80b10cbe38ac03580e3279e1b5436d86d90f8a1e9c3da86ab0d921ba40b08163283a3a641f7928908123a5474e8e910772507e01e805ea83b01ac312861909a63a7c0d282db1d1a4e8418483d7014d506e13782651d8150660cf941783fa505630c86230935504e01b80391b724e546f1541184ee3af2934c0b524d1503e1da83a6a81b15b410a4319815a19d418c940b86520a3aa04c0b9280f160c2fa5405816249fc103930d1c8d4a4e96487890e16081c007800525254b2635986dd2591500e217926ea5e74bcc10654018cbe30041858bc0a7ff051c09853fd8f4e1d1a9fdc5f11cb94fe61948233050d4fde9f18db0a7eb10ac70d53f39d820ab470853f1a5f61ba2958c015014e4ac434547178f121c5a733ce67257e3aa29f7d3ef1c814f5e0e893d6a7df0bcc75e53ed87e63b2a3aec7b50eb94fae0e8825ea7d303b493a53e78e961da29f2c337051d4f8e038824504594d1e20d934727c317c4752531fa63e029a9efc04d049207440f953dd9d520bcc76053db80ea4b429ecc17702f64c9c6e053d780ea090411753d5a6aa06da96bc1cf25ad4dd60289374a7a70bcc0b04ddf806e00e46ef8daf264e37a29e8d3530d754f3e071812ca79b0bcc11153cb80b249a29e4c19d06454f1e03682228e531f2439453c5a4be03bc0cc53c386160cb29e0c3310eaa194c3ab87c2a77f07f4312861902aa4ddc16a53bd8f9e1cf63e4873ca777031c0db812d25f61bd29dcc7a70e294e4692f80ef03fa4e446ec81491c114ede056828ea76b1de49d9c74b0d814ec638b87890d7d4c9e03880d3049a4c9a9d7c6070ea14eb61da8e34a7571f0c3bf538f8e2e00543c48696a60306dc93bd2a10de9492e053927700bd212e32d82ea909317c471247bb866e0c823bfc6370c9d1df695087128e6b4c0474346078f7a1eea280c6cb014d0b8e71981fd1c29020e5448af30cca1984041830506160c4454d8a75068a0b7c16e8af114be18dc14a860705c619f44808665020204140a4897b032607f46ba42e385ba240452f850124aa0b8a303ca8915e6020c1888a750cca1984182830b15360d1452f829505be2bc431b82dd1c4e07f470486070cfb0a8c170c7310eae1f0c32840839512020c1708e2703fa4ddc7048ddd0cfa181e48081451af50b8617086068cfb1dfc33e42e182820b8404188490efa212c0a48735057a35d239aca8915e629d414c863f05661cd43e4873d05ed212e42581a103fa0af409f80ed1bb5212e70393771bb11df6709867b83fa38c2170c65f15a60b8433d890103661df456e477f8f9e1f2439e938e8efb12742738ac88e771f243be467b81060b8419483230cbe2b4c579819d034a19ec71f42e181062a6c170873b0c0f240433e87cf0f921cf4303473b828638c49bb8dec8cfb197c5698af3095e2bc492b867b89fa12a456e42e382860a8a170ca890c0e1cec17187cd15e21c9c170890114be050c26ac29505450b8e33e8a5e81072a2433286611c6639340fe8e15010609e426a8a9b068a19ec1718a5f15e219f439bc29505ed19f65798a890c42186439d873f0e861f343de87570f6e1cdc3e9850114ea0a6431f82b103fe4e3433c85970ae217442c68aea8cf724040a38d8e8a030b7c9278af089ab2a24925938e810739343328661068e3b0454d827d1d82033471981fd1c2a197c5698af3109619943318a4509aa3ab412f8265272a37bc06e86070e86020c3ab87d30a01181e9c78a888a0319e433e863f0a024baa26ace3303fa2a24579884d0c4a186410d82f90e861d5c3e980830cf218fc96882db14e9020e3a187570fa61dfc32f8ad315e6020c21784290cf6181c26a408384d6291432f8ad31096029c36187c50d6e13ac274897b1576020c0498dc2a7530fcc77753a384623ab29d0c32927464e8463553a7a746307a9d2c3371c614e8e9d18307062232a29d1cc1106162f4a925c32d24961cea9d0c30d178d4e7e98585eb8ada17aa9cec29505414e6e039822ca733067419341fd833607f29cac0730cbe4e529cbc0730cbe00dc01c8dc31bde4e56077818902e54e4e14c831105ed4e460a381451bb94e3e17b829514bd208e21a85f08f971f343e592568fcf208c3f3538d852a0bdc39d87cd0f6e193a9c5ce2d0b7e38ea914d2291aed4e1622383d51e31) (q (ReplayFast.packedGroup 6 0x3b147584c67885e1eec03580a70d8e1ed438387630d8a1f1c3b786e70d861f1435b8067034202e4058865f0c42186470383ef07e616541fa834d18ce0d6c21f928924164c0c93d8dc902f64daa981c06b1d2236e401e817b00fd49ee2bb930aa41739147298e4f1d8b15dca074c67816202e432f8067034210bc03580a70d8a1f1c373876f1c0e0fcc1a686c70f6a1d8c6338e451cae394c1dc930298cf1afc03386610a5a02c432f80b9034210bc03580a70d8a1f1c373876f0d921e9c3a38e0707de0fd436187c50ee61adc762867505e60c5c6338c5f035a147c9b585771d393b167788eed0a3e0ee42274e0780d610bc3658e071dde134c2df920a9c0f197c33a82f3098e315a365c65f0d9639323ddc06703421afca0c865f018e032405f80cb1c4e393472c8e5d1c9236d472b93e32512391c365ce5505e616fc2698c5480cf1afc03394191c0e3834710806b0f764fd43658e0f25da389413a8ec51092032405f93f71c21212693d82088d97019c05c884900ce383413686bf1c424fd4a0c8e0700d61b2c70e84d30b7e382406380a70d8a1f1c373876f24170f84008817d02c51b2ea0c8e0700d602e4058865f07e6386c1a6835b0aee38641da83a70ec61ed436380a7018e382235fc067034638340d28e151c12189430c82db01721afc9d086af10921eeca0c8e0700d609cc06380b924161c2c3c486cb0d66029c1eb8423085a4dcc70e520b84e6081c183830d15191afe03381a31c1a1eec0d28e1504e602e435f82090ada17d47128ec58aee386a3ddc0b1037e071c1188e0e8d7f019c0d181a51c2a50647038e09018e01ac312861905b602e433286610e161e2436586bf068e4e9c90588488d7f068c0338e09018e5064703806b1c1a069470a82730e161e2436580a70e0e1ed43a287130d7e02e43dd8e0f038e0bcc18b82290bce21223ddd4190346381c0358e09018e02c411693e3046650a46d8430f885a394a033c067061e3b1413982ad0f7650647134ec59d8a019c726533b8b7e3ab295ec2750192029c36387b50e0e08242e9933a9d8b019c9838e59061e50647138ec52832389c03580b91c960cdc72480c927f63924217936d257a391a983c1a51c991ece3e487b30c1d3b16187806701720c8415487bb04ea4fea734c30b14c9376e0e382f3179f08cc11147bb81c604cc36d87a70e125012357c65f28020c1c1868c568bbb197c5e78c9b0622306a187ce4500cf4d1c18785dd0d5e019c15487bb1d15019e3579347061e17740d28e9f26f64d0c03394191c56051c06380b9279e4eec36d817b0f4e36e436493e3014e3a0c13893e08d5f0c3c9a385dd025202e47439379260d17760a380c70bba1bd43da86af0db201740a38003025d177673481a5028e031c0de81b702ee376c36a86db0f8a1e9c355871d0d921c2402e80350002001401b803d0bba3b4428f8ec48bbb02e405680b104ce0a0c05382090466177404a85f11ba93b1605680b11b7e3b14a1b8ece9bb7031c0a381b702ee4fcc330936905520c843328e69069650649ec8e29025e036c06e8ddb00a2054c08e53f39cd2051c0639419016250c435586af0f8a1ed436a872127b238bc1338283046608d41168e2ca7b3038c09752a3846649c2734d369055206940a380c728321eec7188ee501c64a8c734929ba53650c2951d4191c6201ac0a380c7017202c49eb93d91d5606dc951826d0dee029c3d38421084e10ac35e936b1dbd4da6a0c942b26d238bc718833728414da6a158147018e01ac07193cf27761b5436d817702f61f143d394210d561b243849431284a0cdc6e093271cd10c3e9a38147018e506418793f3285650bc7198ec101c64f3c9dd86d502ee05ec3e293691b861aac02f9327007639aaa17d3f3028e0c3c063827325254fce1879419268e051c0638e2b1d1a038c9e7942f27761b646dc817702f21ed46f1874524e250d47418c2384de1df61798314861f04a4a0c86250c320b6c9a38147018e4fcc7158e8d00d6038ca178db9061e05dc0bc8de324e208cca1a8e8304de0bcc61193271cc2070c3be8222984750647158e8d1d060bcc3328661068e4e9c61192ed0baa3a92a1ac23327c609247438e6104d21c8e01d828300ba4d4c390430fa85e36e4a0c8e2b268e051c06380b1036e507437b830f05e61e9c7418723045a4f8c11982831d0d50bea0c8e2b00d64d1c0a380c7016205ec0db941d0dee0bcc3d38e830d7a08b4119803700f95076071806b285d4fcea0c8147018e0ab471980e327e64c060bb9300a7e750641568e3300d6031c09480ad01624da4a1c8ef1287600d401b803b007a370c7358eeb012a025c993823308124fcc7778267083a49e29a3c147018e04a4a0c80ad01620ca49a382a9064250741568e3300d650d49b494391de250ec01a8037007600f46e18e6b1dd6025c993840927e63bbc133841d25ba0192a1dd4191c66038c0a380c7287550e69b494191c66038c0a380c7287250ee02f929ba5361aaaa1cc0ad016200d401b803d1b8650dc77553a3816206fc0e393a2a6d30ebca1c8ef126d23bac1da8eeca8730ee47765369a83238cc071806b028e031c05c80ad025e1b543e286b70de250e40dc851908b20fd420693691b8550e605680b102f205ec6f78dc3009650de2068096a86b50641548321055a38cc0718147018e) (ReplayFast.packedGroup 6 0x1c44179940f044608cca00540fa5da4de49f682f32832019c9ed92d9268e4dec05386c90f4e1d1c18780ad016a06fc9ed937b280b084c154940b0629500618793fb815a0a2a9fcd41900ce4f6c96c934725da4dec05386c90f4e1d1c36387b50ec60c3c05680b5074e15b49fbc219050e0aa41948314a7eb029c36487a70e8e1b1c3da87630d8a1f1c38883b5069e0e9c2b68215043206fc154822327f20c529f9c329050d4fb603393db28324f86041938b1c814eb62df83e0a75302b40589436a747506403393db274638b29d3c06727b6391ca0c8e2d0cca36ec0ca817b27423adc9d1c1a31c1e051c9e7941d060e06da9d0c65f0cea134c50a520ba4163ada9bdc26f28214de69a392ed2832019c9ed92d9017202d4058865f07de0fcc200928907ea4de475e8eaf04ee4dac0535379a68e506403393db25b202d413780a726d638d46e280372642393a9b9c4fb28294dae36387b50ec60d3401883b5281a0e9a9b4c2a904254d1e976806727b65064216842b083e3cc47208ebd0d2a3cb479492891dee068c6ea82f31cba38940bd9343828e5072981c3f31d654b969468ee49dab4a347094dbfa6a61dda187c067283202e41878e2f1b7e3b040d081a50d1a39247088ed10bea50240a380e30ada3b5476483bb085604bc91a83aa9b7f0c3c05c8dbf1d7e17c476b526982f626e26dfc30f1b7e3b22654c5bf19510f6613782f30022004c0b383d9045136fea0c806727b64b641878ea904de029c36387b50ec602e4058865f1b7e3b541dd9269074e0d341aa93eca4d302e42b6856f284536fe36487a70e8e1b1c3da86d928320c3c717806727b63aa417980b9016a02c4332866328123b5c72492e51da2068c708814701c604b4a0e82a902ee05e40bd8de91b7e49a412d9270a5cb4f6c754826f05e6197c33a8c570636134c1548ecb07e600c4109430f817217c41874ee987764c523a2c69d07550c3e3a28e5d2832019c3a2868d27b6319c72692d9017202c432f8ee91c8e16fc18780a70d8e1ed43b1930325ca38ec1f98e39265f0d341ad93ad07494c0e18780b90162197c2f18e5507e6394c1a6835b074e0ed472752e585e61d14a0c806727b64b6405386c90f4e1d1c18d82a925c94be62758160a5cb4f6c332866324d2390c12d823516453ba60418ee91c8d4b569ae8e0e9dd30bcc5444ca9899a3152589c06727b63ab4a0c92d9017202c432f803b03860054112834d0b7e4ea23a2c06727b602e405886650cbe198433185f10d1a0d1c63392e50e8a0cac77b8ead1db22c4c01881cf07e6096c77785bf14892c4e03394191c664f6c96c80b504260aa41608eed1c2a10b40a392d48e8b019c05c85f10d1a1984332834725ca4f6c63394190cc64be46548e411d7a2c4c12d81cf00ce4f6ca0c93ef1c8202d41098ee905520b0418a8e250e8a051c07192db8f6a4b6a654d41900ce4f6c96c8ca8a5f3506403393db25b23bdc654d2790bae177c65452e5817217c413e92e525f23bda972c27d14f209f405c85f12832019c9ed92f927dd4af60a393baa4df051c9e74f31a5ca3c542128f209c0f3bcc0d18e1499371b0c0534b1386560bcc5894c67a83609a47564067817217c4033488d85e6147c60e484ba5b238b43ddc1c7109116761798c5080cf019c0d0859d0d7f1afc13a82771d191afe75282731ded16763dd806703421afca0c80b1111a3a947208e5d1dee3cb4937806b014e1b0c36387c50f6a1aac37d870718ce3af4118822d037e07441198e7f007650c4424820700c207b40a082a90b3a3ba44258f3098cf5064720806b24de029c36287c70e221b9c05c80ad0162197c17981c7044608cc939816102ca004400184d31e420fbc1f98f1507ea0d6c9908f071baa0ed494492b71e5122363dd806703421afca0c888d1d3e3bcc71f8c671d6e0bcc64d842d1e1d326e6338eb7038e506471f806b017202c432f80a70d8a1b1c3e387b50e221d8c11485bf1e360fcc787834d06b615dca078f0098cf506471f806b017202c432f8231006206fc1f98f1b085221242bb8f0e911b1eec03381a10cca197c330842f26060d1c633888d00d6029c36387b50ec6381c95e8e451d1a3a64743867519354af695e86610cca06841a380b10cbe06fc0e093a30462399c33a8e471d66326e19584d319354af6217806b014e1b243d387870d8e1ed438386610cca06841a38849040e0aa49a18675265e4af472a84d30d5d4d0e2178eef09a6176c284532f8cea4af4195932f0d5d4af6035842f0cbe326c95e932f89a63b2a446c6610cca019c0d08347085e50640588e2b1c66389c7178e2d0cea0cac118888d037e4af2633c6610cca019c0d09303068e10bca0c806d18ce38ac7198e271c5e071c19592bca60710bc3dd9419017202c432f9303010638ac99792d92716029c1f986c7266238e41a6835b0f6a38d43b1940ea65f5064058823127c606fc6d98069265e2122981c42f0f76019c0d0806b014e1b1c36487b50f4e1d8c3c38c671c0e4c0c726920b1ca94c0e21787bb00d6029c36387b50ec6319c70386c90f4e1e1c36187c50d6e019c0d080b1260619d428484d31d6608b49f182332852372a981c06b01623ab411693e3046650a46e1520b8cea134c2844ec58cbe3ab4759867509a63522703c0b90162197c1f98031069a0d6c1188eaf1d06)))) (q (q (ReplayFast.packedGroup 6 0x395c9448e5500ce4f6c72392ed1cba16fc32f8e4d034e0bcc1a88c551c9e0f4c2068c3e834f056406380bf1b6a032c72b92891caa019c9ed8e4725da39742df80c91c92027ca0c92d91c9a1b2c1798e590346382407181a71c86073c126927c834f00ec0e1938f04510566a0c8159034e38e2374ce251dee038c187c2f302cd069e0d386e925da056405c830f1e2a394c798842302f64cfa6efd28d1d5537669ed8eaa979f397477b927305e608cc0b3800f04451b3636680a6962738842698e1c8dd3068c0d281592832019c9ed92d91ca6386c58980e3028e1ba2589ce1b1d623bb407193d2861f069c0d181a5061d1a7e9bd8eae861f05dc0ac830f2832019c9ed92d91ca6386c7588eed02f609bc6e4932725c239c20d3c69f061e019ca0c81a7251a056476e469f80ce056458993db1d62506496c81a11dda0bcc13780a70d3e1b143e386e70e224bb40b0800f044608cc787941900ce4f6c96c80a70d921e9c3a38159061e02b478a867527e60c5a589c0b90be2500c787469f80ce4f6c0ac8eb103423bb4137941925b2029c36487a70e8e4bb47878eed04de0bcc78a8675062e394c0bc81a9126605440a78dec82b3506403393db25b24bb49a381591c8238b46ec8271014d05665e792ed00ce4f6c32f81591626315434f81a51d5a3bdc6ff85bf1ddd1a7e34f94149627056434f8bcf1626377c0d29307268638526efc69f268e4bb4a0c806727b64b640d386951bbe029c1388e6301c6383a6efce1916271a7c9a392ed02b62c4c0d28e631bbd05660ac869f179e4d1c976941900ce4f6c96c8e071daa029c77594149dab1a7c5e7830f2832019c9ed92d90d8a1f1c373816301c63b5470a4e0782b21a7c5e7934725da506403393db25b2057c70380a71cc63bae0d28eaf9d5a09c477b4e6380ce4f6ca0c80b90162197c0d3869504e2391c7078eb709a64ea475986db07e61e9c1a6835b0eca0e941da8eae9c0f2f3c36387b50db2386427d81a5260e4ea47034e198d8e1ed436c86c30f8a1bc434f830f00ce50640d3928d1c9638640a381b7253a4f3a70cc69f268e019c05c80b50162197c71084d31c3a0fcc9b5835b1c311a7e5e7934725da506403393db25b204a40d08e071d5a3bdc13880a70d8a1f1c3b78dff0d3e3bba6ffd41900ce4f6c96c9347179e4bb477b8ead04e2029c05c80b50162197c6f9c3f326d60d6c775415982b22c4c0d28b13034250526efcb1303420c3c033928d268e50649ed92d9014e1b1c3da86d91c964ea47094b1382ee2f3c9a392ed061e506403393db25b23ab477b8e4d04e205e40bd80a71bde370c362932724e21f1c73582330d161c4458945098cea14225e7c06725da50649ed92d9268e4dec0538bcf1bb34d1c9768067283202e405a80b10cbe4fb41f9936b06b638d25e7d20b2832019c9ed92d9268e4bb49bd80a70d921e9c3c386c70f6a1b6436187c50de22f3c6ef8ebd1d6a391c6ec93a31d6e19d428f85049bbf2f3ca0c806727b64b649a392ed26f6029c36287c70e221b9c18780ad05e6058400782231bbb08cc1454dd9979e482ca0c806727b64b649a392ed26f6029c36387b50db21b0c3e287730de202e4058865f1d6a391c1dc93a31d6e134c28f8eb3089e37161fa83ee979f506403393db25b24d1c976937b014e1b143e387110dce0c3c05680b5016205dc5e78dc526e2376417993f502ce003c06f82231be608cc02780949bb3391c0bc8de49b8b2f3c0bb920b2832019c9ed92d9268e4bb49bd80a70d921e9c3a386c50f8e1c44373830f015a02c46ec82f326f2059c9d38011001e37141118233012a4fe41dc8dce9bb305dc905941900ce4f6c96c934725da4dec05386c30f8a1dcc355830f015a02c475a8e47077205ec6dd93270096025c73183f50076113c0d5805e979f05dca0c806727b64b649a392ed26f6029c36487a70e8e1b143e38711061e09e40ae9379274e2f3c002803b1bbe398c6db92a304452f3e905941900ce4f6c96c934725da4dec05386c30f8a1aac3308dff0a5a068c5e78dd91cae38246ee83b9028a017a6ecc15b2832019c9ed92d9268e4bb49bd80a70d8e1ed436c8dd8979f482c3308dff0a5a068c03393db28324b64976937b268e029c36287c70e22057418786c70f6a1b243d3874726f24e9c0ad81770db22f3a6ffc06727b6506496c92ed26f64d1c05386c50f8e1c440ae830f0d8e1ed436487a70e8e4de49d3815b02ee1b646ff81a3179e37647048ddd280305140974dd982f24ea46ec4bcfa832019c9ed92d928024ea46da8e47179e390aa00ce0f1b62382c5e7d27103862f3a9d4c147025d4e9e0bd8e471c86070c11c82229bff4bb4a0c920b02ba05dc18281a7274e05e40bd93a91bfa38146ff851f0cea317a9d4c0ed029e04746e2c06727b64bb49bd9347061e506496c80ad016a014c0258dbb27ea37129d3c06727b64bb49bd8305268e0c3ca0c92d9017202b405a80b10cbe39747238e5927ea1b2c727835b07e54de603393db26f602b405a81cf2809482ea0c806727b64b649a392ed26f6029c36487a70f0e1b1c3da86d90d861f14378937927da500475e8eb31c8e4e9c9d493a324154ea636187c50d560c3c03393db02ee05e49938de51cc6012c01d93a91d5e503e1da8060a8034bb49bc93ed2832019c9ed92d9268e4dec05386c50f8e) (q (ReplayFast.packedGroup 6 0x4e1c798940f04ee008403580a70d8e1ed43b1941127b63acc7589421a7b60d54a10942380ce197c28b83a507723c02a10c4331d6a50661dc83a4a823503ca089419283b1334784541984ee01ac05386c70f6a1c1c3b18e731d324cd49d1c2091d23004c1d64e7380d6029c1aa83d31b6d39c62928e9c9b6f01d436287c70d161b0c3e286ab00d608c400e802d037e0744730803b002a017403080df02820ed46f187ad1d210f4e1aa80a70d8e1ed43b193a282b701d403580a727ae4f8c1168231046606fc0ad8f090d8a1f1c34586c30f8a1adc0358e711b9200ec1e9415b80d6029c36287c70d161b0c3e286b71b6e00ec6e88e991b720d540ad4db78d8a1f1c34586c30f8a1adc0358e731b6e0d5401b815b82b601f2a08c27700d6029c36387b50ec63acc74193091d61503e01093871e423cc475e807525a20c1435f806b014e1b1c3da87631e2a5036033865f06aa0e941dc8f29280b10cc34453f98d8e1ed438386c30f8a1aac75e807525a23a9418286bf00ce509c0e094310462081c0a08025005a0aa4156813f1c494fce1569292a7db4fb4784841d10463c329f6c425083e208c78c53a784d209cc74352e59d2a3ac403a8231037e0822780c5251d6938664118e188637038c0d3c2ad25d5008601084c7274e3c3c0d3831b062e3bcc6ffcf2d25ca09c4216806b038e37462bb8848862f0c6c03582f3062d0c6e05f80cb1bfd0c5e79682710cbe3c3c2168077014e1b0c3e286b7062e3b442fc8f23251210c46e28dd0862f3c047968f0f085a09c405386c70f6a1d8c9f680590d921e9c3a386c50f8e1c4403393071e460c5c589856d042a08640df82a90452178c18d431784e201dc32f834d00260fcc11480af0baa0c5a9f6cf2d1e1e10b474f93d38aee0eaa0d3c021098e3cb49d38f0f085a01dc0358eb725a23a7c13a857727a6069c9d353d39e024c547874f018cbe3c3c1da83b91e02489c7914c658aee31929d3c4c7099a3c6a972ce9f25ca1a3272cc0671cb20c8a9d1c57707590f4e939807d07a6056e0ad80149b8b08dc6e2538f8ba64a726e2cdc524e54dfe9838e568e6b1cd474553799dda4dc619183371db94ade0338e8d256e0c8a9b5c2a9064d4c1e03b865f260d4d1e1ad934381a61062983c43101ae49f693e83f2a6070c9c165849aa56f0cdc7454ef78d2a3bda951cf151e0e00f4a074317a7b64deca058316834f01dc03380bd019202fc06581a70462009405d84311d9e4f8c6e75273806e0202938c0c71ca93b9636487a70e8e3c8413882f30cea0c5c1948ed51d960cac72a4ed5815e0a3a757c5f91d9500867758823004139e606484251dd1008601085f09c4310741aa8b1387720e9a010c0211e363c8c0598f0f06aa0ee47108ef31cf23adc03383270772008478d8355083a2c4c7574e59866e3b92589c2a91e361074065806b0ec61d943da87a70d8e1b6c053826d1d3e0b2c72c926f162539e6033832705523c8c065806b25a208c474f81bf03a239e401d80610d561f14343801502b649ca710c0211e1e0ee41aa80b3083a032c0358e211d6e09bc05386c70f6a1d8c757c3a71c8715b42f64e21a5a208c474f81d104e6385473c4e07819210ac2b98ee882c3381c05340218be2008426986190c4610e476a849a8043208c010407b80ea08c40128eae80433bac710826f24e2134c010806b16263c6407180cb0842029c36186c50d8e1f143e387b50ee61b9c388876302c24a8c78c8421019602cc05b80af1e120ee427e807b04453886269806b0cbe388472180770872009c1f95271904649c2757c6650cc601d4116823101760744757527180ae0084721826f1dd6134c0358f190196108405386c70f6a1d8c93892a38bea15b47848421253b0ee41d5527180d6134c78c80cb0842029c36387b50ec61b143e387110dce1b0c3e2877300ae02cc0578f09077213f4111807b02c2482e00883a489fb06fc00981c7074e503474c407b82ee198c119807b012a026c027841280f73c642108663082a372c03d8c4309fa113a721c4d300d638847318e431d61388678c84211c323c22010c15d02be482c0108e2100ce49c4779832706460aa419492bd1cb149f601380ba80433bac0104e4f846a1f9a010c02109a6482c0af815d00ce2c4c777832706460aa419492bd1ca90086269865f05e6393c0128021004e02dc1189302a417057c90592711de64d4477252739e4601ac20e92731d6e09b49b152739e4610741e8806b02ae1994331936d1da24f8c6e88415032a0fec4b7527180d60bcc75b807525a2398c1188e9f1e3606fc0e882731cf200ec93888231e4549c6065841d014e1b143e3868b26fe3c3a905c0571c9e134c76a8eeb887217c276aceef26a23b7a727c4d305e6393c7588e631e113abe06a82629cc701d411880310cbe10e41f94e4f85e6390e411842b09a601ac033865f0cc6386403b843907de0fcc018834d06b6106403c8e431c9e08c40d34e4f80d6032c1dc92b69c8709a405d823101a63aa270cce551d663c64063807525a208c41dc8e9903a209cc7398e15814e00ec703c6c702b34d4c0304067817250640ac80bf0196019c6d98e3d251217c49f64dff9ba24a2479146cb9baa4a2479441a79d6e36ec75a84d325123aca033c1590192031c0338e49034e4a3472541a782b2031c05f8db50196) (ReplayFast.packedGroup 6 0xd34003801107e2017c0b3816307ea0bcc22793f9035615dc7224227887202cc1dc841f00d6057c053826f04e63864741835527c608b41d28db904661da41fd93b324e5057e36286c70f8e1ed43738763074a056e010806b00220d540b382f31c310086033802109fa056c05e80c7019202fc0658e4d1c9236d419180711cae0cdc2198e7082b7089c0af865f0042019c0ad8eaf8a2e149478642298be23bda113c4fd02b6019c0af82290be23bdc21193db00d6089c19382a905963ac470d827126b908a60af802100ce13f47578ef7044e08a41f4c6250c320c8c1938337092e0b5a113c15f09fa3bb20afc0210cbe019c0ad851709fa057c1138eff0be21a341f4542780be4de600383a49dff089c0af815b09fa00840358eaf1dee10b43898ddf0d393abe0ad85f087d31494778422782be056c27e83e90be2089c77b43e98772107c0af865f0042019c0ad85170a3213f403585f11dee377c053944107d1057e32f802100ce056c28b84fd00d6057c9a18eaf0be23bdc7988f0104e2029ca1385bf1dfd4dbe16583269dff0d5402c80670d8a1b1c3e387b50ede1d8c1ee83a5075a0fd41d783b50ada085400e802b006250dc06b8eff093a0e5a780d3db0cbe3c0428b4eaf82be019c0ad934327b613f4035841f0be23bdc7578eef1d660c9c13882a905964d7470e4eaf89fa056c010865f00ce145c28c815f077217c477b841f00d60d541d2875f0ec61f143da87730d8e113c1fd83d5014e4f6c13885e11b762334069943682bf056c27e802100d6019c2f88ef7085a057c757869d0e2710b432f80670a2e1c4c1a68355261e4cd4a1483aaa61f197c95bc07707e53abe13882750d7e0c8c7418e9d066e01d406b8e71a4da02ea389c42d0cbe019c28b83ad0aee39c20afc15b0042197c03385170a3213f42f88ef707721c4c1f4842d00d6057a1f4c42d0cbe1b0c36387c50f6a1dcc3b1844f074a0eac1fa834d07d24cd2389c3b909fa056c2f88ef7085a01ac1aa83a50ec61ed4363815f814e09d495b415b89fa008421d8ef702b650bc0af82298bf23b220afc06709fa4de40adc4fd004210ec77b84330c4218640ad8ef102be1a3474e859526dd057e03384fd004210cc0ad8ef106460cdc771415b89fa008421d8ef702be056c113c68d0bf23b020adc021087610cc0af84fd1dee056c13883b9086e106c03594431d964cd4987415f89fa008421b8eaf02be3bbc9468ede82bf057c75784fd004210ec77b815b04e20ee420d80af016e01ac1aa85bf044e08540df822925661c4a113c56d1c421d8414587c704661c44113415f9d5e008421b84fd00ce05740af94451dde0c9c19182a905960ca4a23ce55257a3872a22c41b00d613f4010843b1dee056c1389443814e510636387b50ec650fe1dc931786aa0e92757c4fd004210ec77b815b04e210dc20d806b00ce029c36387b50ec61c1c95b81c70aee3884107936b1ddd056e010843b09fa056c75793db0d1a3ab2757c021087610cc0ad84fd1dee10dc20d86cb1ce7377c7398eae9bbf09ac13a8e868d974c5c754415b89fa056c9ed8ddf1d59056e27e802108763bdc21b8433083601ac31086190b2a1b2c98e943f02b64f8c741827507a550fe331807907f61054a0ccc3f1886178c61e46cb89fa106c035806702ba5064365815b27c63ab419183371d55056e27e802108763bdc21b841b1b76056c6dc541989fa008421d8ef7086e106c7598e9902b709d40ad46cb806e0d541fd807f0d761ed43b1941889fb13f406386cb1ca550e615685bf178d50be2198f0c8d9713f406380bf019636d403880c91c92503c17980bd00ce1b2ca1b942f2512395aa1bc05901751b2e01084370d9550be31086190be2165472a8e5d1c8a16fc632540f9c8e4f8c6da52bb9b9e4f8c75a46cb89fa032c0108433099a3c6227ec02100ce1994331940f04360bcc27e8437286e1b2c9a18ec924d24cfc2f8942f00f208dc78a85e704be2c8a934c42328711b2ea1b802109fa10dca0782f304de10b420f85f100ee197c010843707e60d6c033851707de01ac0ab86651e0e4aec3658f29076a114c72e819524d150de32f802100ce13f421b85170a3201dc1f9835b069a0fbc1fa940f04de01ac05386c30d8e1f143da86b70ee61d8ca1b8efb007a4d0c764943d267e08dc040543d877e113a9a1c0770cbe0fcc1ad802707de198c9839343017550ee18d84971c3550dea0c83a5076a149477f44fda86e13f2a1cc5f11e2950de20d94358be23cc2a17c3050cca19847648e53068e50761958c1e89fb13f4a0e431b80d60c6a97cc43b1e2913f6a07826f00d6029c36387b50ec61b143e382f30042019c32f84cd09fa145ca1492f9074950a61dc94278a4a3c6297cc6e700d6004497c44fda81e09bc03580a70d8a1f1c3889427099a50a402c86c70f6a1d8c179802108663c641dc84fd044608cc75780af051550a6a1385d1281e0bcc31086190b2a133498ed3352639509e0109427270e3c82a13d40f04de01ac05386c70f6a1d8c36287c70e221b9c01083d928325096033865f2822145c1d6856d0bea508e2928f28a82310cc21d8f28a81f0084035865f281e01dc21b83f3006250441188eb1085a3bac75e54118cbe10dc03b83f3006208c432f843700ee0fcc1a68eb128461d8c3da86c7014e3bac9bd540f8042))) (q (ReplayFast.packedGroup 6 0x4f6c010865f0b3a19d462b850505e6147c7234dd98be20c4e1138313251a376476e4e4b9c3649bc7294e1380d63aac13880a70d8e1ed436c8e13279e051c7254dd98626089c033832705960aa49ed806b0772396434a93731bfe10dc6ec8271014e1b1c3da87630db23b6277dc35527593b661d2801106aa04cc70e4dd9844e4a346ec4dff9bfe3ada72cc6230626089c0338327059618641c2c43b09350c4e1c28eed044e4f6c18983850042197c78a8eb105e6393662a85d518ad0e1611393db06261a7c010806b014e0e1436287c70ede39347798ef7086e3bbc1aa8efa9c9b089c9ed83130d3e01ac05386c90f4e1d1c36387b50ec61b143e387110dce0e1405780590042391417981670022003c58982230ada08cc9fb4e45a7b63adc21b83df8d8e1ed43b193db28423aca1c2c3b90626089c03580a70d8e1ed43b1838526e60f7c76c438580d6029c36287c70dce1b0c3e286ab087e13ec21e83b9015e02cc11380590042197c1f482f318ae4fd4614816502ce19d4783817701b6000c06f835b00be38141f8814100a60e1408f43e98d921e9c3c380210a124fe21efc059058208642b683aa8627089c9ed802100d610e41898eed1d623c24179826f014e1b143e386e70e221dbca224313887210ec11393db00d60c4c0ad80a71c9a09bc7234313887e089c9ed802100d61984296815b014e0c4c28f8ef304de3ada189c65f18a235146a0822106263ab20adce430d8e1ed43b186c50f8e1b9c7108b1302b63bba113c067044e0f7c20d83e90be21a542168f0d260e3cc21f4c41f07d24cd21efc22700ce0c8c19b926d0042197c1ef8e451cb23a7406b93070be202ec74c869500ea22cc2df8e829cb3089c0338323066e3b7472283df044e019c191833724da008432f86210c3217c434a85950aee3b8c45880d7017539161ef822700ce0fa41828e4504510f7e1ef822700ce4dc2722cedf087e19842968e451cb13b7e0338323066e392a722c0210cbe147c72243df87be089c34a806706460cdc7458067044e0c9c154806b04ea15dc6e043df80ce089c1918337086a0f7c7714dc1a5e6029a1efc22700ce0c8c19b8edd044e019c191833707be3a2a5e7c26d24fd0f7e113843900ce0c8c19b806b07be09b47218edf06aa38840338323066e008403587610f8e1dbc1ed83fb1d564f8c6e043df80ce0c9c15480a70d8e1ed43b187071c862c4c009820e844f0f7c01082270be22f3c7764eaf8cbe01d499d88b2979f3bdca1d8e8c844f089c1ef8ef11d1a008432f86210c3210d47768595116f351c77b43df844e00841ef841b116e17c45e78e718cbe106c0338eae979f197c20d80670a2e10b4a1148b7a59a500c796842d26550f7e1ef8227116e01ac03385f10d7e029c36387b50ec62f3c389865f1d5d2f3e32f80672846145a45bc0210cbe188430c843308765044a1793b31d390f7e113802100ce197c1ef85f1179e3a7c74e8ea50cea035c45b88b901752f3e03583df0be21afc5e780a69c3305ec9d04bcf8d7e089c010865f0c4218642ca932b179e351e2bb8d46979f1b143e387110dce00840358f2927f2035c1798bcf02c90f7e11383df0d7e386403580a70d921e9c3c380210c4218642ca8e7100d6029c36387b50e0e02cc010865f289615dc6298d4905e60c4433a8eb7261a083aa25c06b014e1b143e3876f0e221b9c0108f2d1e524fe42188ee528930bcca22c3d9287f059497cc4f707b50f7e113806b087210d478c8e9d1e1a0d5413980a70d8e1ed43b18e430759089e6da83df1d1a089c01092f90be23bdc776943b8cbe188430c93b38aee16546a3cd490baa351a97cc02100d610ec21b8eed1dee3bbc2bb83551c423bec934c7611bb71f1c3b743df87be36d620d841f24d10f7e11383df0be21afc6da4dc980ea02ea6dac5f100d6029c36387b50ec613f4a1d8e948e8b01dc1f744fd877213f21efc22700d610ec21b86bf014e1b1c3da876307be3a54a1f8e9887bf01ac05386c50f8e1dbc38886c30f8a1adc21b80b300421d141dc92f91e1236d41ef83db0b7e001c6e4474580d6029c36287c70ede1c4436187c50d5610ec21b80211bb63c246da874507b5376e03580a70d8e1ed43b186c50f8e1b9c0108ddb05e6482c0b34ddb80d6029c9fc85772629089e1138ddb1dd94cd62108f0e9bb7376c11380210be24cae32f86210c323c3c78a85950cea4cac6a44eff814e1b0c3e286ab00c200144244ddb844e376c7764efba75a0f6c75683fb27c6370a6edc2270042376c70c4e719d3e14247524e459a8a17546a04e198042197c7878f150cea2b5a6edc41b016601ac21c8f091d2a09cc05386c30d8a1f143e386b70dce1c443b78db507b6001c1ec8dc99d624f8c1168dc9046602026dac273015e02cc03583f507ee0fec77d8dc927c6013c7588ddb01311d160038060844f089c2f886bf0772107c03580a70d8e1ed43b184fc8b3b10fc330852d0042197c7968e5d27f2147c2ce44fd874a0eac1a68355261e4cd479042278772107c03582271d1a13f477b86bf0aee1d1227ec41f004201ac21c8eef06aa13f43b4ce431c4113f63b087630f8e1ed43b786c707b6029c1fd826d1b864f8c7564227883e10fc03582270d7e10f405386c70f6a1d8c36287c70dce1b0c3e287730d5602cc1dc841f004201ac32f83a50756) (q (ReplayFast.packedGroup 6 0x3af418b85771d8910f630c86210b2a197c74e8d471e510fe61fc843d044e506c187802100d6197c05386c50f8e1b9c388875f1d1a0bcc442816702ca003c0bb8223046608dc11a8db9265239823afc6c70f6a1c1c21a939e887b056c010865f1b763bc21fcc823061e056c74e8eb51de209cc03a83d9846208b40df823308790c3e1138021061e0f641fc8ec889fb18dc99c43f98d1a3a1ca1d8ed687b30c3c182815b044e3b3c2e8843504510c3e1138ec9044e3b04035830f1dae09dc05386c70f6a1d8c36287c70ede056c767802100ce197c1ec93db1d521d7ca02831687b33b5c7678dd908661c4a187c22702b6208c767415b9b6a0c3c0ad83f907b110f603580a70d8e1ed4383802124f2081c15486ae87f317e478a43d9844e056c764430f82b6019c187832707b20aec76e43d9844e3b240338327055201ac74a826726da029c9b08eb0861f056c113802100d60c3c21e93db0be2319c21c8f091dda3ac405386c50f8e1b9c388876f07b20fe41ed443d82b601ac74a8eed04e6029c36387b50e0e390c74a930b25c90c3e1138ec882b7089c010865f0c42186421e815b0d1a4a142ca85f91a8e3a1a0adc43d02b64f6c0108227061d056e21e815b00d61afc05386c70f6a1d8c27e4dd98c3218842ca865f1d823a1c76b8ed10e6b19d42bb8d48887b056c2f8415f814e1b0c36387c50f6a1aac3b1937900c1056e010822702be4f6c0ad868d061f10f434f83b900d6029c36186c50f8a1f1c35586e7061e1cd417985f91ded1cd6010806b02ce000c030443d8cbe4f747268ed6861f3aa42fc8ebc82b710ec0af80670c32188c9818439044e01ac0ad843902be4f6c1dc830e82bf089c0af86cb00d6019c053843d0d8e1ed43838dd9064e4a1415493670e693766113815f0d9610f410d806b014e186431085950772377c6ec8e9f1d1a3a9421b82f328824c726efc21b044e1b2c0108dd91d1a0fa47524dd980d6029c36287c70dce1b0c3e286ab0042055c77f80610aee000c77b93ef02cd1d7e76083e91dad1b2e35f8ddf250910f63318665044e02cc21f815f0d9608b411881d104c600c403580a70d861b1c3e287b50d561d8c3af8dd9087a39cca068f209bb3197c1f884090bf24a8a365c6cb1d791d7e7438e671dae07046e8415f844e1d7c10d815f0ed34e041368e8682bf1d7c033815f064e0aa421c806b014e1b1c3da87070ed249fc74c476980d6510a3afc15f087202cc1dc822700d6376411881d11be638541338e991cc200ec03086ab0f8a1d7c3b44e15844e3b2c73383550076384e0308dff8d561f143af83a49be702cc1dc806706460ca46ec822d0466029c36387b50e0e49e40338327055202cc9788e869bb33aa474182671c863bfa6ddc2f31501057e21c80b30772089c0358dd91b7608c40e8815f1d1a3b0473582671c29057e1dc822700d64e9c0af4dd98872089c035815ba836056c0534dbb88720c3e113806b1d523ab4134815f82be029a113c067044e106c1878dbb0be2500c6e5ce711e1d36ee187841b084a0c4c983943486274d0c78c430f8836107c20e93431e11089e189822727b60164010806b02ae019c332865f061e3764191832706520aa41658dff0be21a546dd8271014e1b1c3da86d91be6035c98380bb00e222cc0ca85bf102a39540bd8dca9b77019c75a8e471c1e035c0a380e301764eec038817b1b7537fe0358eb1070a09c405386c70f6a1b647254df39cae49bc70f4dd9861e0c4c11393db00b2008403385050be237647788ef701ae4c1c6f980ba8a0b50bc75883851dda3c3c1f4c65f05e619d462b43859e2a10d4786430f8626089c9ed806b00ce0c3c19382a905960e142f886950a0a038c9b98dff1e0209c49754385861e089c033832705960c4c9ed802100d60e1434a93731bfe10cc21b8eb51e3209c41f443df87be029a282c30f044e019c19382cb06264f6c010806b1c3e383c98382711c3a0fa60538efb07bf376c36243858c32188c1c2430f8626089c9ed802100d6019c32f85050be21a7c05386c50d8e1f1c3da876f0ec6394c1f4830f062e145c9a183df28520d5477d942487d301ac11393db062614142f8869f014e016401080670cbe0fa41798c57110a19d405d80d71e511416189822727b601ac2828e130d3e029c7228ef108663bca722c6c50f8e1dbc1898e13044e4f6c010806b1c8a0c5c219843728223bec78c4e13887610d479145058626089c9ed802100d6019c282869f014e1b143e3876f1c26394e7568ef11dee4c1c77d8eee9c2701ac05386c50f8e1dbc37380af0626089c02c80210cbe0fa41798c5727ea059c0b286751e0e0044794922725f23b92282c06b087210d478c8ef11d6a0d5413782f3014e1b143e386e70ede50fa189c505044e019c19382cb05524a34182831327b6384c11445058626089c28285f11bb23bb26f9ceaf1ddd37669ed802100ce197c78a93431d620bcc62a859d8b7e3c22282c313044e4f6c010806b00ce0ee428285f10d3e029c36287c70ede0c3c7568ef71df64d0c777430f8d8e1ed43b186c50f8e1dbc373822727b600840358067062e4d0c1d283df00220c3a18bc02100d63cb475b83171df63c6a282c313044e4f6c02c802100d6197c6ec869f014e1b143e3876f0a0a3ab477b8efb1dde01dc6f945058d921e9c3c384fb044e) (ReplayFast.packedGroup 6 0x197c2f481fd02ea00b406d80ef04623ac474a8e1b1bee01b4156814525dd0c4e20d802101060c4c03680a70d8e1ed436c88c70b7e3a6470e88b71bf1231e7128e05116e3a92189c41b01660c4c7418e0f00de0ab405392f526b517a60108e388bbb02dc05981a700ce197c2ee81fd02ea00b4077823126f617a410a856d118e10dc1dc80cb083602cc03d83131c3a37e40368039028a492a463c1a7282e17722f4c0b30cbe019c0ba802d046203bc06d81fd0c4a186416d9417086e17a2374c5bf1c1d17a69bd80cb0836008404185e9110601b405386c70f6a1b6437485771c4a381445bc2ad26b117a630c86210b2a032c20d80b300f63c8474c83131c3a37e40e3806d055a05142f48c0e91073af42bb8e828e273af47418e0f0cea0ab460745dd8196106c01080831c8209dc2ee93db25b2029c36387b50ec64e3a2eec0211c8209dc1dc80cb0836020c71585770bba4e2c21b859c8bbb00849f1931b1b6516760108e411c5615dc30c86210b2a09dc065841b1c7e19d446383f9814e1b1c3da87632539069e01080670cca197c411871d034e38cc7788073252e05d401180ef0bba00841718e330cbe01cc033817501de37bc0a29397083610e47778eed06aa16720d3c5f11046008430c862308760fe40d38223844638f21fcc021083602dc05988230e3a019c32f83f91c7201b413781fd02ea029c70d80db01de1b1c6fb87b5028a1b640968713055a3a520d3c021087610e430c8623034e38ec111c1fd0935069e0d393db083602dc05988230e3a019c32f822303fa05d401680db01de08542b68e2100f61d9413787a71c1e379436d94008447069c9ed80210836208c38e8e2d04de088a0d3c0210872106c05988230e3a019c32f88831d320c4c71d827300da069a441c41b0166019c32f888302ea00b411888b704de314e1398e82916f0d5403783b910461c7495a48838042106c411871d1c5609cc111475f80e64a5c0ba802301de17762ee80ba8e3b031c0658e568e270084033865f1c7207f40ba8e1b005a036c0778df7028a4da409641a783fa05d470e80db034d177606981988b3b0ee4282cdff00bd10f695c86aa861f0084033865f1c663ab4039830e87f30084033865f1c720c3c75843138042019c32f8e3b1d660c3e97f81748447390c03dc06f0d3a3882010c07b018e0324724802100f6031c76f40218626019c010807b019202fc0658223061e197c1fc8dc31dee4a249718eee87f3197c0108dbb062701ec06480c71c9201ec05f80c7281d0c3e32f8ecf1de23ca495d82f307d2315479185bf1e3210dc1894223904601ec06580bf0192008432f8ecf1de236ec95d407b804201ec111830e844f0cac60d415b8d5e177203dc07b02b6089c010822328060c5c1ec842d1b950f66332865f0cc23bdc1a38e5d06562a5218bcebf1dad088e966807b804201ec111830f8d2a197c56b85d515a5088e03d815b00ce0c9c187822304ca0c5c41182a900d63a74165935d1c3d0c5e187822304ca019c03d8327055201ac9b14223861e056c03d882300ce0c9c154832306523ad403a92d1251608c474e8233037e099c91c407b861e056c113802100d601ec9ed8c67014e1b143e386e70e220f641fc87131dda1414633806b0cbe0bcc62a888502ce059421e800f01be05dc1118233046e08d499f859d062d1c4e1fc83d902b601ac187822700f64f6c63380a70d8a1f1c3b786c30f8a1adc010865f0e263bc477b8efb1dde01dc94484311b8a370a389c3f907b2056c035830f044e01ec9ed8c67014e1b1c3da87630d8a1f1c38886e70042197c1798c5518ae22140b381650022003c06f8177044608cc11b8235087a0c5c2f183ac862f38146ea8e7f00a20c5a21ec65f18ae31542ea8f2887f301ec9ed8eab00f64f6c756830f044e319c01086650cc20fe435783470bb90fe69ed806b05520b0496a43d982b601ac187822700f64f6c63380a70d8a1f1c38886e707b20fe477884350bea15b42c18eed1dd23bd21fcc15b004201ac32f82f3110a059c0b2800f01be05dc1118233046e08d44118dfd1b9e39dc2f88051015e02521ecd3db1d6a10d42fa856d0b063ac47748eba80f70c3c03583f90d7e029c36186c50d8e1f143e387b50d561b9c388870700f60f64776802102b6086c28286bf00d6197c1798c5502ce003c1118237267e10f4374d34b1d4910f6035802105e6059c00180db0cbe220c62b806724fe4c2c02e82a90bb6050409f86e887b301ec776807b1d2a01ec03583f90d7e0c3c010865f087a0f649968f14887b01ec75843d980ea029c36187c50e3a370442482a9037e1abc1178233050501ee0ad806b07f21afc05386c70f6a1c1c36287c70e221b9c36187c50d560c3c010843d00f60f641798e8d24f63bda1ecc6190c421654010806b0cbe315462b888502ce0594629800f01be05dc2f182231c0a4a8c119823700a6375418bc0d5012901ee30c83f90c421654010865f00f622dc746407b8042056c1fc843d00d61afc05386c90f4e1e1c36387b50ec601ec7528e83062e1c4c2848e9e862f10c46db83551d3101ee010822702b60fe421e86190c42165403586bf014e1b1c3da870700ce0c5c03d865f1d7a4d942bb8c530622352218bc02102b60fe421e86190c42165403586bf014e1b143e3876f061e02cc219843107b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8740d3820d07b20082106c067018e032c9bf83ee8043087403b80670cbe08340108175005e0fcc20d84390d960b8a010c21d041a069c01086210c3238ac71c8e2f04ce0c3c34a8595085a15dc425884726d908760d380210106019c32f822927b60c8c193832905520b2c10e871d24e20c4c039929702ea05dc06d88230e2616fc34a421d834e08a4033832705960aec19193db0cca19842ce834b0cbe1774039806702ea036c94b8177034e4ddc19382a906460ca401080830cca19843af9391277e1c4c0cc82710442087434a892b1212208c21d80930a5a249c9c2892c8bbb4e242ee459d834e08a4033832705760c8c33286610b3a0d2c2f4c65f00e6019c0ba80db005a4a5c0bb81a7064e0b2c154832306524f6c02c875f27221c4c057841b00da4aa40538c571c1116760d3822900ce0f6619382bb004238c2114c1a70c4a1864114831303fa0fbc9e49399066e0b5a189c0c70042389a114c1a700ce197c312861904520c8c193832905520c4c03981fd252e05d416b8177005a036c19b82310ed21c4a189c1a700ce0c8c0108e2b04ce4e9471742298452069c01080830626175c34a4313a59a08a611482e38cbe01cc033817501b600b494b817703fa069c191832704620ca415493910e2601b405386c30d8e1f143da86f10db206dc0968e08845308340d38305004238bc71d8e2b05c6106c214822885c7008471d806f034e019c053936d0d8e38b43da870726660c9a106c1a70042019c312861906460c9c19b867b05ad069e0d3820d00420b8c719865f00e6019c0ba80ef1bde05141f793370d561f1436a80db025d08360d3820d06264f6c1c28eeb0cbe01dc01080670c32188c1ec859d1c710f6632f807700ce1864311869907b200842f44699804207f42f4ce2f25b23904064842d014e1b1c3da87630bd24cbc98745e980423904717843125cd0c4e0d393a70cbe083403b802100ce0c4c7648e391d2a03240fe817501de1c2a189c1a7041a197c03b80670c32188c189859d83fa0f660ba802f07e610dc24d4313a74e0c3c0108e411c5e38ac998842d01920c4c987835b1c6a0ed41e9ceff0d320c5e00582088627008421884370b3a38f2187c02100ce10e4731930f005e0d6c92f8e351c5e38e47158e2d007a0ed406480610d561f14381939e841b0c4c784830f041a4f6c2ee865f00e6019c0ba80ef01b6069c1f781fd26f601bc18b8f31014d0c5e010808327b61ba2106c1a7061e0c4c35f85e90cbe01cc033817501de0fbc0fe8883061e1afc0d383130bd207f4312861905b6008404183d3041a0c5c21483d707b108369cd806f0cbe01cc033817501de036c1f781fd014e1b0c36387c50f6a1aac36c88c70db60834a098e0d1bc6051402e420d80de029c36387b50e0e1b0c3e286b70466008404192790ba61abc424820d07aa00140e082ad0102382c1248db08db738446f488b71d0d0f4e36d8f1486270c3c0d3831327b60fbc9bd85dd0cbe01cc033817501de036c0fe8f310042020c1e9806f014e1ba636387b50db21ba462a85bf2802381262ad4011bc91ba63748e2487a73acc70e8df900da05149524313834e0c3c35f8c670cbe01cc033817501de036c01686250c3207f416d83ef1e620c4c6a38517094a1494254939118aa0ee4a148f291d3a01bc1e94d47861e069c35f941718cd0c4e118831298cf3cc40108e411c7638ac03780211c5e03241e9470b9c361c2c6fb48839d3238746fc870b855a051494943ef818e0324724430f861e17c21c2d41b18ce3aa2187c1a70876505c01084350e3a106c7178e3b1c7a38e4134806f2885088e1aa92b4834f008404180670cbe069c1118e3305c63bdc0398175272e00bc0778def028a0c3c03682710b7e3bbc1f98eed083610c438e8ef10772492a187c30f0447069c033865f0cc6088c38593db0ebe0e142ee843f00ee0fbc1f99347286d1c2e385822300ce1d7c2f446db8cbe01cc033817501de036c0fe8021010601bc21485bf1d0637947078145055a04b436d87a70d92029c0638e468e17069c35f82230042019c32f888300ee0fcc018802f069a497c7208e2b266210b41d687670f121c2c1188021261638b2441c22300ce069c35f875f1105315648e894306222492441cf31004239047158e3b0bba15dc1aa93d7075a38a43b381c10f121c2c104475f8cca197c3af45dd80424f82111c1a70bba088c9ed937b016e069c9ed838503fa197c059806702ea00b406d929702ee106c10982a911064c1c38e8e1f1d6a01b49754883815e0084041828f06521c4c44185bf288d220e71292bd1cb91c4e70792bd1c8d0e16010808300ce38f472093072715088e01085dd0e2602cc04180670cbe088c1c28e3902ea00b41188eb10b7e3c249838f0c8e2702cc010808300ce197c2199411086e38f478c81750b7e00b41188eb4844718642ee802100ce188c389930704451c4e01081a70d7e02cc04180670cbe189430c8c5503fa05d416d802d01b603bc1188313018e1c4c72e85bf1ca91c4e30c86210b2a3adc441871298ab106c0598021010639047158e3b271601bc9f182311b6606fc05f8dd08bbb106c05b80b3034e019c32f80cb0bba31549ed937b0bd207f40ba802d01b603bc7588e1b1bee01b40a280a718af084c36382a925b531562ee81a70d7e032c20d80b300ce) (q (ReplayFast.packedGroup 6 0x9cc18d477b884e4c122f2c2790bc91de620f8b128ee301a4939476f84da4c92040c06901010896036822482c701ac0b1416780d6059a03ec06900f90f7603783dc82cb01ac0b243db80de0f6a03fc06900fd0f8603783e08dc31ef4370476d8f7a1e5a38cc7c90e311a3e3da868e8dff1ed437f47578f8a326a343c7c50d0d1d563ab87548e871d5c3a147318eae1cc23b4c7930f211d8e3d787a48ebf1ebc3ce475b8f5e1db23a5c7af0f31183e3e6860e8e931f343cf44f98e9613e23a3c74b0f151cd63a587788e031e2438044698f4e11a238fc7a70f0d1bde3d386f68d171f1c34546fd8f8e1d6a34dc7c70df9183e3d8860e89f31e0427c44698ef611a200ac69b00291a5e34b80148d271a4c00a468f8d1e0052345c68b00291a1e34380148d8f031c363471d80a248ea1f5c07707d50276038809c813301c404c45658c621592109c05904250fb603b83ec87e301dc1f8421780b2085a10ac0590429086602c8218845701d4115422f80ea08ba26fc65f09bd138632f84e089c7197c27144dd8cbe137209fc057027d025e0388096812b01c404a409b80e2026a2b1c6310ac515ae318856a8acf18c42b345698c6215a2247c633091d1976317865c82df01cc0b7416d80e605b20b9c07302e51c6e1e88174846301d41184713829a4fa2388c0211b451c2e0108d9e8e0f00846cb47038042364a375c0211b051ba60108d7e8dcf00846bd46e5804235d236dc0211ae51b660108d6e8dab00846d346c98b9219ca363d3d500b91b16206845a8d871cb435fc7af0e351abe06493368d33173412d468984d2033419582828cf71c7c38846758d060bf490e459d8b3a147c36187c50de209f40de43d78a2e11cc2714349a7721baa1a0c7890e910b961a4866b068107f63a5877082eb17740338337276e0c8a0adc7c50dc9019e03385dc814f01a4061823b008201f2033c0211b1e00846cd8175014e4f6c1c286610cca0d1c033806f03fa00846c4933d1aea35ec195815b1ae603740a182e5033e368c21392a485cb00840fe8d7526024a5a0adc0211b0a3624332865f0cc64e540778d6f04be497c11b8b27033e13146d140a78042363c0108d9b00ce07f4312861905b619843328175068e056c0ab808307ae01bc9d381fd00e6008432f8d831b124cf46ba8d7b055a0cac05386c30d8e1f143da86f10db20b8c6b980ef02e60b940bb92c685c703740a1812c82eb0fbc033815701060b8c9ed80670042366c6c281750b7e36aa113c073033e0f620bac06f27b60164039865f1046089c33d856d0bea085405c802d02e917760108d8c85c70fbc03381fd0c4a186416d8157010607f403980210cbe360c6cd8d7b1aea09cc03782ad05c636ac21485bf1b0a4e6c9eb93e3046208cc6bf8d6f005a0304020822924be0f540cf8c010cea368a171c06f0042208c6cf820d083a029c36387b50e0e390c10781bf038e08c46c2406780ce17a2113c5830bd9019e0108d8f0042366c03382e30cc219941a3822687d3073c0fc4227a7b600846c48227270e1772171c3ef043a019c1f493db0042197c6d582e31b090fa69c383e88cf700846c2820d1b3e365c6d3826f083a0d541db931287d300841f48d8e87e7029c36487a70f0e140a1f4c0211b360fa403393db104600846c282f307e5019e03385e9804235da033c06707dd0886187802125d1019e0108d9b00ce0884010830f1af64e9c0108d83062601ac0668429014e1b1c3da876300424c246cb422d80ea199433192c1045917760108dab1b0a35ec2df82f328390886033822100ea08b411992cd274e01ac18780211af64cf4195927884434bb401082211b3516760688421014d0c3e0108d888443088421a865f0d120c3a225c6c9014d0c3e330866500ce0d1c113c0210cbe36146c48d7b24520bcc113422180ce4e9c03580211b06367c6c28d8901a2107405386c90f4e1d1c17980211af60fcc195877d055a125c6ba4067804235dc0108d8f0042366c18786bf0cca189430c806705b608849eb93e3032a01ac010865f1b0635d46d58d7b1afe35bc1568429008205ec06089b126420f544d542218c4a186403382db061e0882033c30f00ce068c1f4c0210cca36ac9148da31af60fa46c293e3032a38646b743f38cc214b4010865f2452368c6cf8d7b0a3e31421f7c0211b1d0c4e0108daa85c70bcc654422180423614179822080cf00846bb80211b1e01ac1878f3100ce01d41188025045a08cc9f193d706260b8c1ecc0d7086602ea189c30f0c3218842ca80210cbe360c6d58d9724521cd46d1430f804235dc0108d8f00d6208c0338075045a08cc9f193d727da0b8e0108d9b0042360c6cf8d7f1ade09cc02083fb018a08a698f8080844300846c18d75287236aa033c1a700ce4f8401086210c32360c6c78d9b1b560bcc2df859518ca365a033c5f1004235dc21d8021043a019c6d1421d8042366a033c41b034e019c96c82210f8e1b143b08785014e134c20d88230042367c6cb8355043a140a110c41b0ede1c4437384d3004251246c7421d88960e92106c0211af6033c6cf41a780423612033c06704de09b4746406798a63ab2010c1a7043a083401080671dd61a32033c1a7043a08340108067064e0b2c154832306524f6c03b865f04424a5c0ba85e90ebe05dc06d84390e2609c434a422180ce) (ReplayFast.packedGroup 6 0x39da170c2e109a92176278904510b63cc442e84e510292176798807100e60bfc0cb810109ca219c416920e90b713b42728f09114120b63dc925309a91ffe93b81bc8253412409488cd0ffe20b2409c1090cf91ffe3ff88019e02200427a885b1e6213ac42e47ff8ffe3c0440384f509d621bc79888708fff425c0158213066e3c8478090e50b9a1ffc4098f0f1e6213dc2758898a1cb0bf400cc071003201d401581f904c13c8684b833f05fa207631885cb0ce5204e790881305e6207284bc2fd212301c403a825f04b2172c77850838a9641fe3a5872ca0fb0a4c08282a2919b2334416487590ea4116276904510dd41a61889216903b01c4039881d102541463dc92532739233678087ff1e0213ac4668f0f1e6220f2826c5330a952336790821f01620c9c46688129e4301d4790904d02f605fc848504d9e4201c403a902702f24132824c0b100ee0c9c033504780e200a400c80730246065a822cf3109ca21c2798c07700e63cc2821c4f510dd40f66e288709e6311b42714f0185fe3c02796c019005607ca40ec81d055a41a4872818320793c8e14782589df715f4316481d80e201cc890907d0306410a094c0b1005204fc0948f091e463bec275881c9e531d8c3a0481d895e2072791c4af11693c86038807500e64114891818320fd233643c831111993c6612f80a9051d37e62128df89de714e43164ef1803200ac0fc48b98a6616942a5481380e201cc7788ef2825320b40588029027e04a40a8814f09463bec78c881282533c24416812910e20a6445c8f158c763c52778cef1212e05fc828481389ce204a78dd2410fa13bce77991268d4f1a9c1594f1982ba01c40399125208e060c8404f1585661944353c6a70f853c3e014801902493c3622f84149e1301dc0398f0788e6138a45cc31111713bee01480b11df604fa780c07100e6065277dc07100e6053c0c84ef581520a2a779d08303064122778c17902f640b2777c1d704293bb6948812c9dcb013c04c4edf958a2acc1b78aa29dbb199c3308ed983ba077c3164ed780da09942804ed1839e0852767ce550602025a1f0c42506aa0eb493483e08d0f07043434ecb88524c22764c06f084e1d5a762c0c3019a3cda760c19d02d93afe31e86788f971f2c3db489f8b4a153c44ad21f0c9d1536299854c911f22544478371113d22561b9836d11293af62ff8ebb8d461efa75bc41f07723ad66f983aa9d67134c1ed4eb180a2048a1eec5bf07b93abe9e8807c9d5b0374071901e9d5703ec92e4ea98d161ab2752c05500653a7e29f86470c593a7614282fd0b9a022c12f467b84ca0a0c33d93c6813b15a42e485cb01393a6613281c3046a089274ad2fd02613a360ce831e9d0f181433b4e83893a12941cb4e7f84a639e606980988ea348fc3a84e77843e17548d94e7386224962738c093033139ae5308e678b4a296a730c5310a9539763408672824f03bc0b64121824e006c0904e598baa19e23b6c7631c5d0e7e2a4876d0f450e561ca801f073d395e35186029cab035404c4e53809e10241ad83969c9b11b42474e4b86160be2724c06900da08fa723c46d1c8b0e342474e43826e38fe324849a85ab192416a4e3d871a15a271ac50b09bd38ce324813705a938c627d84de9c5f17542e24e298a7a00ca713c7b90ca1389631886c89c3f046c2474e1d8a7a14ec0194e1b88e6137a70cd3af065d08fe13e823e9c2b0a5417d4e1180de01b47054e0f8c0e1e8a706c6070ca1382e29985c6862f1d9c9888739062e4c62704c06f08521d5a703c01b03e535ce0db8d7300f9381602780969bfb01440fc4df986aa0eec6fbc3a71be710f40304def8ef648d40994de9830601f26f2c63103f1378e01e80c9078201826efc03d076a0e9c21e805e8a27144c6ecc47309b937560cd80f502d937462e684169b9f02bc2f84dcb855a04b26e2c4730a1613726e1c0c500860ffc0404dc182da05c407e84dc9b770f343cb4db981ae0a2a6dbc093032936d601d80609b67150c3164db184a219ca6d5d28f0411369e19b8d969b470d7c1cb47c984a61f226cfc3350519366e0e09431251e081a6cbc0d7051d364e21087569b1f015c0d080ba9b1b0cf43394d89806e0efc1ff805f1b0b4f4403f414d80a203b40a6811c9b070cec3394d7f834a48aa6bdc34f074935de0d08057270535d60dc807f1ae71ae43794d6f887617ca166c2cd058e18b26a4d3550371056e0ad81628f4b08e43d24d4789de06e2654c29505e9326e3d7805c98cf4e7492282f498cb0ffc03f4c578542494c3a7832c98ab196c2dd4c5384ae0954339433986720bba600c65b164f15b42dc4b13867219ca3d7c7af0d5524ae0188398924f1d5c95549098a4a117a463c177024922de09793f102c5220e01281f2909708cc04c47cd869e0e9a3e4c40f01311f1e0d0825d81da04fa12cc25d0ce209623e2c773089d1ef601681fa8f6b157c1cd47b1a5a64f3a3d7d2d327511e9e06a840d01311e9602081c300fa4ec4112479fa5421aea1afc35f06ba18b23cec05d25224f3a3ccc709246604ca3cbc65b0b710b6632482da85a30b4430f82d88e2b038c09943158e2a4ff418a459d81a216723c9c06f255d08a603482288f2318ec9c6478b81824c823c4c06f1cf11e1e1338e0680f7109403d478180da4f323bec0cb2879142621785088637))) (q (ReplayFast.packedGroup 6 0x49a22c7c5930c36163a419c449075e02dc055883324d3117c869483388920ebc1da9043219a49a441982d10b7520ce1c684ef1065222e22483af016e02ac445845f218d222e1d782d100ae222c0a09127076a13042469103028e456a445c449075e0b4405b80ab11161304246845f25534754770c3b52395222e22483af1116015c0138023002e009425192a9076a0eec9578ee123ba441c8af91cb23be125424880c707361ed42a991870c5a50c435592d302620aa414f52af875e410a3dac027002e1ed2955c18f01294aa605b80ab08be4752951c023002e062c09250458abe411294bc03700fe1aec825d35300b905fe825912902fe414a825c18302f2412a946d2d302594a160a39168a4ff015c8768145213549ee29992739102194a722c46b1c89425e3229096850f18dc33b425184a20a1a74ac2ad04e63a52938c5cd0126106234ec69d0759495e0a9848d098148de1859256a2b30d541ed50e5816a008c92e5095816a3f96199832491230bfc08b82e8911702dc05a865f0a2e1c4243ec7290f71218e25182ee905b20b432947ed855a4bba32ec65d1e6e05fc7bb465d830605e479a45af83d2153a25bc06900de1f6c79f84091fc90b4687288910cb60b4425b84a1075e009c00b865d1fc616bc8d8465d875e009c00b83b907623f842d7c5af073512de32d8023002e12bc3fa8827224e0ee41d887ad1fc112ae8d88fe285a31fb4448865b0cba016402b8023002e0504413810109560b440918305096e21f4445923710c621b639584d4895712ac05a865d0282224432d805900ae48dc436914921d60ab419291589123439444884ab094242528d9cfe3076e3faa84ac1410046005c091882f212a224c8d9814324db3d941db8f5c9bef004c0028df6a367015c7ba83b71edd425602b83c3077244640a3917491273e6c1db8f929123439444887ed895e12ac3f6465d895e197487284ab24da1fb2448c4af24d9210642083b9077e432a420cf5d07623d6a413c05721291976250865d112212ac013801721ca209c1cd865b105e20e442083711fc12246872865d104e196c013801709560e6c8d8889309da2242095c12b256146c61dc83bf2391209e2d7883e9017009c00b855b07351976255865c8c87190c16f880a8cbb050434090e50046005c417865d23620ee41db88270942048c8d98838a36346c40a08023002e209c2508123107204247ae51b18282015c1e191b122311976320865ca4db11243fa45af8b5e11244174205a8621aac102875698af0a4c62b4ddf869e377a934c4ed1071496683f82a0a38f209c0848838a12b41c484a8f5700ae445e0a18f6aa12b015c7c69071a12a051c0a49070a12b42540a290eaa1cb439425591c7222d1e663cc820ea43b008c00b8122a38f128424a81410046005c82191c7243a048c863521d80ae3f9c0a29106a38f050432d91c7243a20ba88bc4a10956445c82191dca22f12ac872865b0282008c00b81231ee6445c88fc145028e42827b9c0571ee649647cc511780ae447c88b83bb105d49660a18f62a1cb12bc3fa84a121c9492e2ed8676a4830ca4898523b865a1d543e94e71860239c291cd253054548de44987ed0366222a915c0dd254948a60a3814920ed487641387e50046005c41c81230212434c1dd90e0a38f20bc02c8027002e401480a8fbb076615cc7fd84a1108a425c1cd51b382123d928d8c7e50cb6008c00b8147028a128409190a2a26302ac14748658fd24e743f5480390062192893c057220a3f8c0a3915ca2473a44424512180ae441c7f3814722bd439627687f0a12f0164824c5390b21411600b802503f1410e05b80ab08bd40f635887650772509a790c26710913c3e313862b03c139de0e08dab84ea08220acc44f02b21dda4cdc40906b60faa489c26b01864c6226bc4d724b923460ec8212919b134c0b348cb88ea0d8431648c184da083a45bc189024d144e1f18512916b038c0bc8143116d22b670c865291570c040ca819901de4972451c43906c20fb2450c15707a213823a4c7490e4d221644288a111c6042450248a1820a042c4a548859226266c0838b9c90cb1f8c3f8810b0fd1200e432880302122042432c107020a2192015c059042a00ac05d48818f721e542a4487988d621d6324862c90e31a0c91b486f86e2219e299854890bb11cc24d485b86de16a42a4481f8a72207a42cc6690a5610621cfc5d50a660e7c2e048578ba614dc2e0484d86021734049825e90570df41c58032900f3ec48ca83b5232d04a6403812901620c9c059882b10ae0c4442685f10baa471a405c6810cb9200640088079e02202c27584f5100d20666d58060900f22047988884900320642538807100202cc058807510c20c9c46885f110ce232a40cc801103221644608f3109ca22d242cc8011032230427688aa903f16b42b1481989423c2440c88a309ce22ba40cc4a110b5205622285fc900f21d409488151e02201c0ae881910b1205603b903c900304a44008f01102a201c8218f3110e2057440cc07500e644c410f8878902b2004780881f102a13ac42e881f1e62127445748159e622054094807700ea01cc40c821f226213348d8481f90023c0440f80b110de13d419388ad062222b405980750be239da437c8a910023c0427a881f903202cc0588075064e207c2f888678622) (q (ReplayFast.packedGroup 6 0x28c157888b0316404c7f483b102a6090e7d48ffc83170abc24a80a311163fec1d780ab00b2015c29388970762062c0a08153096a17747d88f6b1b163f847c690870ce64a8c7bd80e30aba09b413982671f863f7c7e782431b3d15761d88fe1075e009c00b839707ea12dc06780571ed6107c952418b8aba062c7d48fe08abb01647d48fb48317008c00b818b0aba1eb444848a59c9e069a448cdb10046005c3818fff0ce6196c966455d8156005c4488fff0cb616ec2e485cb0aba02647d280411e81062e0c588911ffe3e44067865b083e22947e2806d04da1d5c35b85bb016e02ac01380170b92172c2ae809907da3e947a08ff904720fec04048a5804a08bc2e585ba91231234843418b804a224436a82310cb6062c0d348919b622244339865b031622926d8c023002e427a452c023002e009490e811d091a0c041178fc491233ea47ff418b883e224445290792142062c06280cf1e6e35e46d84891838e01b420f80b700ae009c068818b0dca4c3c10e835501c9062e136806d00ae008c00b8123023a18cc24686731eda062c4488f7d05524d72850c0ab0515427e3198122a0f302dc013930f02e922967d48fd2912f028c157849506b23f9a447c88f112e0dbc4524ffb876e0ecc7fd8f591fcd222e0518495055e3f8c1acc1532111028e24a82af014612741ac481b816e02ac201845a86b30ed41df836506b214947a691d686b3008c00b8b272551028e0108495055e028c1d78057004e005c40d888b0a4a149c83c80c7213e054c25a90a10736421c31886732546231c8ea910722720eec07191df0f6a0d648c348c7802e0ebc063802307720f0c8ec87b5230a50c435886f7118e06e2850d1b12395427e15784952113127490e5087804e005c1cd85c9072d41e67b18f5920cb457c1dc915c9ec745a41dc916a9117222c8b68f631f53123490e4f6382a645827acc48d1e99222e0118017111647b48eb8f55891a2c9e0a981229117206c1d783b90776222c295849d164e47347a6c15324393bee22d85c90b752c9e0638021004e005c1cd83970c6217241fa840d243a19cc0a992a32276164c832488b818e008c00b91f323ba480424681530f6a047c8c581771a9250c240dc023002e05043d6805710360ee4942910c9037206c887814722d5206e2929111028e45b240bc3af0b71202e74a921711851f8e1d785ba8faf1ee492986e2892b028c41f42af814620fc1578f5d092a434c1e190d7019621046fa90d500ae41d402c90af0db6028c1d78027002e149c84d81470fae12d43da880b0736429c339854500760704a1886ad0d621a6c37b81ed037206f4119817706520c0a3ebcf5d00ae41d486a909b028e12743f8850b09ce1fca3c7c841075e009c00b8397096a1f9224ac2af21aa14949574357a10a426c0c8835720610abe1d780b701560abc1dc83bb092a438448490e2892b028c41f83af055e0ed41dc84948b2705ec94b449580b2015c0138017093a125486f90b320f2433c2548e830f6a428488f84012156031ca1887d51b8a436c01d81c10d5a43941aa908901c61a2a24ac49d00ae142c2929077219a1ed485490e5213e421c063922901c60d663d7943086af05ec3f142af855e129c168431b88be3d82157c0a31ec601647a980571e9635c47ab86db075e124424a82af0a16127429285271e9e3d84067884124da107c0e5880b21ca19cc7a6806b01c60c6c9758f5905524252157c3af117e4abc7b0926d083e0edc1ab8b270fbe0abc45d4357819e3d3a157cf57039601647a980571e9635c436d82ab055e3d9c1488efa839701647a980ab04e6099c7ac93e51ea907260e581c90c1d0abe98c9311075a00441ac835725d60abc2c942ab8aee09d498c9311075a00441ac835725d60abc15585938c9a183c3db40a38a3211242c980a3255e3d82051c5190b2611241d780b70156028c22f90048aab19cc17f811c8147164c22483af0f1e1f5c2aa857701451f5e2e880590b2e15bc2c788448f1f0ebc05b80ab08be17c480b46e187663fea34ed2cd0ce5155605b80ab00b2117c7dd40a38ba20b44224859301460ebc05b80ab00b2005c01282750d3a117c8098fa903f216e424a85550b291a7621685d10f1e0b4422485930dc20ebc02c858f24ae205c3f08fff03620d3c34e478f816e02ac1d785930892117c7f340a38b26112405186e08e0b13c440d46e18a461e3c370814b0fca054c7c640a38b260ebc05b80ab08be028a2bcc5390ac9039e0a982ee814711248098fe703c60ebc168925702a63fec1a780490766405407380a31fb204ac2bac5bb0b7214e42b4412b815616ec2e5828a8147015c7b880591f76070406680a301c9039e034806b0faa3d1c7c181ab03121f5a072c267255a1404790868b0e7215e42ba80e501ce081c307812b0f6e19343fd40a380b23eec13380571ee202d401180a307461094104900d0e0a1a2c0718f8309b249722c9c449075e0b4402b888b0b26495c0a992c1076a4b5482192bb221d1e2e035878aa5ab0b4492b92d1816e02ac22f916aa583054c05b80ab2582117c8b952cd823a4b1e17f82eea58302dc055805708be445495dc1470fc94ad62988548906709cc9f948178ff213b4453811709e2205a2c9c449075e02dc05588330b260eec958c45f21c149a692982a68b2711241d780b70156) (ReplayFast.packedGroup 6 0xf041df828d075e12dc24290d321ae196c24344b788ca00f41df828d00b6028c1d780b701560094954881b08b6474c8ae83f50b9a103c21380c7045e418c8d7826d045208dc14591ba890b11941e0828d00ae054c2429119257645d2242c15308ca0efc14680a3075e196c0958485090f02dc0558efa890b19a427d8057222a47048b9852d028e1f543fa889709fe1ff2233c23b0101119602d828d2392432c0a98057221a4aec8b4431b8f7e194a146c28d076a016c02b831b20e6051c84c431b86360a340a0908886370a341dc83b500b60ebc02b92d1028e410c887428d87760ee41da80a300b60ebc05b80ab051a0c6c954845f085612a4232431b875e016c1da83b90636054c254904321990c6e05183af00b60ed41dc83bb051a10ac05b80ab08ca117c866805b076a0ee41dd80b701560ebc051842b051a119422f91f5040713ec18d820288cb1464253849d0ff61fc432987b90e761214233846506af04bc28187470dbd0c6e02b8645093612247a6428d80ae440c83991130cb6054c3fd86530f72494c3f484d50fd5080e32d881680b70ebc05b80ab004e005c1ab805b072e1234101828d07720eec10290e0851b0ebc0138017072e123405b80ab24da3d84102ce8308b1080e1d78027002e016c1cb84a3002e0ebc013805b040a196c1cb8487014613ec02b849b0c920baa02dc2050046005c7aa805a81cb01647dd80cf1f0d016e1fa80a306ae10ac10283af031613ec05a80ab00b21b6c3c780e50406016c18d83bb21c242d40738401081a437481c90a300de051c25b8897211642fc19f828d1ce2370218dc42b016e01647b08f53118e3d94200840d0ae63d7c7998f4f0ef60304988931904ea17c47b3405b81460d5c102878f01ca146421583af00b63d84463840d1e663d3c0608507093a1ed47a8405b840a196c05183570f1e0394101842b075e062c02c831b1c9e3b242068409216242f486c806f06aa016a764c059206a40948148401206640840378147112d393e1d7818b08560fd4101865b0636393c20080bf006e0ebc02c85bb0b72157c2b68ec91efa051c847833d21193df625487e49d93424c85d90a5028e1dec21e94309c9f3df485e431b8db63e92101c6db07ea10ac1d7818b00ae41dc073840d0a5640743398203055e41ba101c0571e9602fc01b83bb20f601648368017004a099c19e82291d9241aa072c78f0db6028c1ab842b040a0ebc0c5805900ae0c6c1dd8e4f0cb6410c83b90b11f5240d4204841121b20d546c690bd00de016e13380c90776225c98c814100b64c4407283ad001e080c9754fa98db60ebc0c590430cb60fd47be90bd1f4b04ac6c6d131067f0cfc6c64f7d817e00dc02c90b1002e0094133833d045242a4764c2330abe07da727c0b701564ac218dc0b701560c6a3c7c0a306ae10ac10283b9076e3d943c78e4f0a3e3d3a727c8c70abe3d442268506918f01a40378f3308123d7a283c0591ea607040e586cd0e8e141c42480b70ada176c2f98f668f1f0d5c1dc8205076e3d942cec65b0fc50d5e10280a306ae231c86984491eba0f0c86b8f590cb6015c83a8421075e167472785bb0abe429c970909a8b3b3d741e190d71eb2108402b9075075e009c00b909b028e16741cc878f0abe1f7c97090a68b3b015c83a8f5d028e3d6406584fb07ea1674818840921a21374764846d0d561ed4a1890a68b3b015c83a8f5d028e3d6421080cb00d200dc22582290dee16740de924121713d6602c90af04ce09cc85c90c9066e44c2727c0b700d201bc818899b21a1231e7ac82049017087c903465780ae164e313861b09350d5e10280a3075e4abc7ac87070316039c2958673016a02ac02b80270046005c7ae90752136051c2c98ecf072e12d42598357258e05b22c9cf5d00ae41d40a380c70a3213ec05a83f5080210348188037096e42146e081771ae912de0a380c70b25081632b8205075e12dc82184a92439195e10283af004e005c25b83970802028c05b80ab00ae431422f8155104e371487287f309a6420225bc205075e02dc055849d08bd0816102848d1eae430c1dc90c6840b028c1d7805900ae231c21584b71fce441c8cd83bb23be1ed48c3912122be00ec063805d0d564ae49698131275200240088205075912de05188c7075e005c01183b9076e46cc7ab8f8d019e147c25b84a9024512de2ee80571ed6009c00b839707ea12dc02c8fb10856421c0c586570ce648749518141095e3dec74a88bf01c60aac09792170dbe1d1c283465780ae3dac02c8fb10cae130445f81410556202a463c0a3218647548ae851f1fc6449c463915c9b4318ac30f849a9b3f193c92a82a2912f032413388918eae4a9435592989117008c00b83010239153e83f854e8abb0ebc2ae47ad84da4c2a2aec0b70156116a073c0b70156039a2aac7cb0efd12560b68f7e867b099c0e0823b06790e8e055801725550cf6114808107461aec9af8208855f0cf46cb4243a0f20c3a0c5c027002e18cc318839a81cf102c22d40a3892a0abc1d780a3031614942958fe9200e3e640a980e720320ecc12140e78e22368432d80e71fb6365c0958d8c81cf054c3888da1016e02ac0118017019a039c22d8fa91ffa15742aa40e78cb6039a2aec3f500b23ef41339007004a206c2e6840f201e08bc7a484251f96010c11b82288317)))) (q (q (ReplayFast.packedGroup 6 0x99c06483af0156005c04a809704660a0c194836922ea0f0c1e09173081a45a21b4c059229a49fc1b4914304924544600930a86d302d46cd82a9063d095602b90ed01ba040493f8059229a1abc35586ad0d361b4435c80c900720ebc086847d04aa45cc27f916906da0da403f88c320a645449ef91430d0e01bc3ed840522e113fe0138017072e0fd4206807f20a5095602c914d075e009c00b8025087e0efc1e18f6322ea1ed41cd91430a8a07040f68233046a08bc8a8417f84aa05fc363825100b6052402b84ff222a47043d7c0dd0f5d13fe128805b0292031c01c844909fd362e23e810c8d8f016c128817f24821b1a6bac65b1f491b1e0a480390d8d05fe12a805b016a008c0bb817902fe05b48a0417f804605dc05a805b04a20efc0b6817e8f5f1ebc357417f82f205dc0a480c70e0e02ac02c80171c6e05fc8979137227a025c2048411227e3634037841d226a2c9e357826725b9231e224883e831b02d4011818d02d909561d780b70156095422f48c5a7a21aba12ac25100b60524063803904aa412c37a4883802e220a40bc0b5004605dc24a42558a32094402d8149018e02d401181b902ee095424ac16d02fd1106295867284ab05e40bb80b50156008c00b8097081a101412a84411b8a05ba220c707075e38dc2014255815605dc00b809502f205240638039016a016402b8023049609540b6913f225644cc89e912f21d20d44a1880dd11861ab2128c70700b60ebc05580571b2a3f8c7b780dd1f26050c09792fb0dea110424a9005102e03040668f431faa100c463833f04a1205e28c80571ede050c6ca87070372205c0c184031e85125628c80571ede03740a1812f25f61bd436f87471b2a1c1c05a80ab0046005c06781b9102e05dc0c181791e863dfc04b809502de173426186730a4e401c21085028883015c7b7805b1f2603740a1812f25f61bd41d79043200a033c22481b902ee060c7a180cf00ae3dbc06e8143025e48cc02c8fb70156005c04a84411f8e091422484431faa1f7c133844a8883033c02b8f6f01ba050c09792fb0dea01647db80b5004601b413692a5088212540dc488b8306222a461c06d038e1a2a45dc03f1117030403f481780ae3dbc06e80591f6e02d440b81b90dea4bec1718dcb05523f947f84817816a008c0bb849582f212523fcc1831ae91f8600b802518a607ca155c5630397189c247405b875e02dc05581cb08be016a146c4c1014711ac247405b851a016c0518fe31fc20ec47f340a380b60a3436088170396028c27d83af00ae054c32d84c109121fa424d864511160aac80590050a3e22ec2ed88c28557016c14688170d82054c32d83af014613ec02b81cb0982122424d864511161fa42cb805908561fac15583b10a3e3ed4800857711750aae02c8fbb202e15dc45d87f9118a1f840d882aa911702dc2f947e99f223e5c1d88f928d831a747fb9005077a402234ec3591ffe0ec480a44b787623eea232cf4707623d02101cfd307623f620e5c28d00b6028c0e584651f263e447a783b304063e6a243c4fb090d11960e5828d1f19072e232828d00b6028c1d781cb0bba362c7ab8fe31fc210ac1d8834f1fce0e8c25b8f3f0806063c34e44b78d8202dc055802300d2030402186cd04e6116c7ef83f500fe05dc0bd84859d823dea1d1cfe3085602dc9f383ad0ada15dc2f98fec83971194146805b01460ebc3f481cb1fee3d741d1900909f612da201c52b118e19ca1d1c1530e0e0ebc1de90050a56100c7a188c70ce6222c1d14403877a401429581530e0e0ebc0608043080612143394403816e02ac012845b07ea1734201822f20063f1c213826d045208dc1458fd4839712740e548c7816e02ac207845a8397028c27d805b051a072c1d78f4d1eb60ecc7b284a7090d223e02c86450b21141e28386cd1d8a030479e450784ce141a259c42b09f602dc9f383ad0ada15dc25985f320351fae02b8f6d0dc30ec47b84359876e1b820e5c0a300b60a343f487eb039619cc2958359102d21061d7888e902f21047b047eb89f6015ca0a47e98046005c3198b271ae1121e33484870a591dee75d85fc8a0f09b47e044b3816e02ac334852d08b617242d841cb80ae12cc0e58f4b1eea054c34e865b258d12ce1d98f5b02a6121634e84b32439072e21584fb075e141c3bd84850cde19943388017004a196c25b8f33039607cc03480c110e2112c17782e7246605043c7c2a902611dee00b802504aa07ca283c671075e121432d8574890b0d647b24465851a01647d883591ea50c0e02c8d810dd61212146c0a309f60ebc02c828d08ca0f041819197215e12dc8d44485890e19ca181c465007a0f0414680a309f60ebc242877b0f1e14643f483032186141c34ec023002e049425a811c8a0f015c88280c702ee141a181c52b0042008c00b83031e22435c3398153243a0474259c4b3258d0c0e063852b0a32008402b869d1bea41d433987eb102e141c0bb8302902f37d4010833f066642e439d90c88fd7015c83a81471eb237d40638021016a21c46cb90b928564fcc154831f21911a7632d80210046005c0a98db10d391fa684d915d096e45d23c7d2af0ef711941e083bf051a028c27d83af23aa434c25b91fa8e770ab4a154507828e13fe6a4805c896f196c0a980570046005c09184890b72191424d448588ca) (q (ReplayFast.packedGroup 6 0x101c6c687d9025610241fa83af031a12140bf805b03223e5c7c58f37083e224c068803f00b23e1c1338229047641147c24191825610241fa83af031a12140a0805b01ba05fc02c81911e8e3ce479e841f074506460a0805b01ba08020c6c4010d6d04ae242805b02fe04ac101818d03224aba100c1830f3e22ea0c8c1410922064406e85190a4a08141a780470aba0fd42028201014210ac3fc8f48840301641818faf04023cf2181c0dd00b203343fc83a31e71081602c8fb51fa63ff413380cd08564a920c8c0dd075e02ac02c80171af23e1c7c582670322410c2928f9908564a9476284051d9d064640d8027016e4c3c05584b6831b05fc2428203092204ac0a0805b01ba01640c68191084a0d541028fb51f223f4c7f78267019a1fb2102c0dd00b2011c1028f871f163e3c1338dcb055a4bbc36b8ec50d16230c0e08f8927be3e12102c04701ba01641028fd11f5e372c15682730dae4bbc34588c3018207047e08f3d27be3e8a102c0dd00b2092c7d982690409092e06e83a283230ebc7ca8fd71fe603341959277037a1464821418d82fe121410184910256050402d80dd00b200940c68f951f723fe47eb834f008e033423286b90d16230c0e08fc91f4e08bc11982491bd23d120c6c0e70d8205fc2428203092204ac0a0805b01ba02d42128355060619ac3378333032206342018047063e0aa43f0824b0dae0b8c9e78f7684970164345824b0966071c0e18f9e896701647d681c11f41092e012824b045d100e21280dd00b2100a0c8c6710922050406e83af016e02ac02c841708b2149425a819108073ed47e98267040a3e420c8c671082e02d40118017004a21040c890e509ba05b4313830103e615a20c8c1010cba0644408836d101d0c0e0bf80e70d82121410184910256050402d83af016e02ac201845f0d8212440a085250a5612d425f87010ce60d5421283af004a15741fa8dd1045e1f6c1d983031f36121c7cc430380b212cc1818fbe89670d5421282010a0e12cc7a447db80b23ed47c882011e811c0633686311b22105c4204403884a03741d78059255e100c6bc8d810746361a360c0b526ae019a248c0b7004e01bc248930f04391246360849100de0ebc05b80ab0e0210146cc840308bd1c0624883af016e02ac22c87db096a100c3ee836d1b211b06248806f00d20ebc05b80ab1ada1b647a2881b096f110422f449180d601a403680b5004600942488f351e7608bc180816c892301ac03780ab002e063476784051f01119636b812e840705fc242812b04061fa4066814100b60374232849108921ffa248c4b70fd203340a080dd016a008c2488dcb25f61bd40db817702f205b47c144918fd205047fa80dd24ee12440db4465890a04ac0bf82030d82039c3f4832906561c0420f84651fe91c06242812b02fe080c380805a904f4f1c38b8ed68e031fa425b8267019a05043ec922a8923008c0bb81791d823e0a232c70b1b3a02d4216842b202e404c6b783250b0215f415a84910c5904ae24280e7028205fc02d83af09fe1fa4360865b02564284898857504660ca41268465007e060c369c0c11ae512de02c84b71f691b4683c80b70156196c6cb812b08be16ec145863110e11b1683c83af1af23e441d98f9b0cb6365c095833e8d6f02dc0558027002e116425a83968d5f037409792fb0dea06e40de81830652365c82f468f8a32031c01080ab002e1b1409792fb24661bd435881b9037a50c40bb8329012a0a3c7618c532301121624284ff875e12a4821448582fe016c0738141090a031c01c80dd193512161d783b5077212141dd80dd1ec645e427f9055208a1a3c8a244ff89fe41148a244ff80b2453c01c8021038213fc20884091b1a45dc8ab806f06aa3aa4357468f817e4a6a242c18b1df90e8e1338205819a4a92073c05b0202209c07382051fce05fc20f805b00ae3dac06e810102aa3e343ea80cf08924a8402c8fb100461bd498c81b904e605dc0bc84851fbd081607380591f6205fc1028fe1069e1a3c36f92af0a4a0e8c7f4468f81ce016c02b88171ed5080601f806901ba222c06086bb0d6e4bec3478757040204b2102c20507ea016c07383af0d8a3cfc01f80571ed603747c6879f111508161d780b70156009c00b82048d8b02dc05586c481cf039c06380bf02fe0ed41d780b701561b4422d904f081a456a368c0e7018e419227fc0ab004e005c1cc809909fe151411986d30e0207b2073c05b0072017436880e700b6015c35592d302fe0ee440b910681cf0ebc0c580b70156039c22f86b10dee177402d80570a3214ac339888321d606e40c18179207e0634873488380b61aac969881781ba04ba368c6ab25a605fc1da805b00ae440c06e93a922b51b1e263816289ff02ac0138017012e0e5c0bb8d8a892b08ec03e4369828a1f921b3c27d0661095612a83bf078247ea12ad1eb078647ba128c3c11df105fe128805b02fe457412a915506ce42841298e510e0e36321b3c05721da037402c914d020249fc01c83af004e005c8298069017e205c1b486bb00fa01fc11983f51106450ca1881c10d5a1a2c3688367021a45a423e839686d3414c05f810124fe00e4825425580b605fc12880b5004609540bb849500b609440bf915d04aa05dc02b90ed01ba040493f8059229a1abc35592d31b96459c3598725259e) (ReplayFast.packedGroup 6 0xd661dd83588f3f18cc43c4781885a4f4a3b8c0c518c91d6e0628d888e0309bc3c0418b833e062a37fc03f11151bee0d0936e8daf166473046d1861a4922354c0d51d9d090e06a87c882e702fc3b8417180d601bc71d8e3900da38b49ed8e2b1cc6390431086190d5102de32f8173005e05c405c92b7033a019a013c0250462008c05a925f25b2015c37285e901c61c1c013865f016e4adc10e842504860164375826700ce4cf49a7832681fb067c07e46c58e8a0fb423686c186b6123a35bc57707a51abe035806d1c291aa62bb8595108d1a7613c83468d1f0404153468b8c0e193a344c02d003607e2343c1cf042d197600683a48caf383c32845eb9bee082a2cec6290b2115760a388328ab7180c75d86528a5703241e94507869e0ea204dc0d5013513fe11a868889af10e42fa44b7887612ce0d28516892b071c460449189ce13d427989f28807169c20144878b4e16842d58d5c890b0ee412a4481890233942e98ce88903176c2ea8ce088cb191c29c858a8823167c55544079552100e2d58ae687470dcc1b88aa0874316642d385a519c50da666e859f19b103f607e84d686af0704139820683ef07440fb433d88da137a181c19f024d0b4606284230451092e316835f0407150401941c98c6e499433b418b886e136428b417f81ea49d2073c96312ee07a44b240e58c8a162a02dc6390a62220432740458aee36aa00bc057008a05fc0e480171ed20ebc05b80ab08be0ee402b90ee802f072402b80450dca039c0bf805b075e092c01c83b507720eec0a4818b002e0fd40729043223a410432d8fa51116231487e40e5802e0ebc05b80ab08be0ebc1da818b0292031c1dc80570dca016407290f9082210246c6911b21fa01bc2128b26802f0ebc1da818b0292031c1dd83b90072015c37280b701560164013801708b2039487c911d0732196c2a2855f1f4a43cc87e81c128621ab435c869b040607b442590408497011402b81c9255e231c7b84203830612520c5c0570316385a0e4c05b09521f9424e91c681cb015c3f583b50772443a022c17f008a07241da80e504963d8a072c3af016e02ac22f80e500b607240a287d502fe0eec1da804501ba039c1d785190a56149410180c70f5e1a3c357420380b245b48a5916f08561b4444b915283930114072805b01ba039c0bf8101075e07240a186e705a2080c19e852b0a4a3e646bc8f910d8a195c1d98f8b1f36121c18185bb0fc215a2181cd7906050cf602d80450392050c3f443039e6e3b141d042d18cb63e6c1d98f90840704041d7828d0cb6128416884fb0cae223c19e41c9808a0394073817f00b60ebc0e4830304061302181c1010145080e1d7865b20861a720e4c0e50392129c3fd41c981ca011402d80dd02fe12743f881c90762107c27385190fe6142c1ab8ffc8393039402285ab0ca61efc3ad87b924a61edc02d849d0fe21f5406e817f00b20f141a7804706da12041b887ef0fee17243fe863703923eec2928202839307243499233025d080e32b82030ad10116072805b06d2039c181865b0b2e01141b283c50eb61efc329884e874301647c3826700d21b9c22085251ee610ac97582a9055a42547c74303808a05fc02d824b06060ebc0a283a1016e02ac24e845f1f2d0e8601380170736425c19ec0591f360cf42b98f86867b229c0848868860703943f2424b81ca016c0a187e48407078c43242018d5219da022c0e500b6009c00b8045028611243fa8e8301ca016c02281430892033c06e8201071a04bc97d86f5037205dc401420180b601140a180e5075e11243fa8027002e12741cd412b83823c82022c17f07720ebc0c580e500b6039c080812b04021b9c4498f370cb63e942608f8b01a20114722817f0772039c2ce8892808b01647c382670156009c00b8399013215142af82331f0a01140e081ed0df61bfc9678721040e0a0c154832905d10806095817f01ce016c01380171d060ee479b840900b23e1c1d788930cb610fc2dd87a9040504ae0bf80e500b60374073803f025608041dc83af004e005c37388930cb60c0c1cc855b04950c0e21f87a90605080602d817f01ce04ac1dc8201071a224c32d830387721f8c4494201875e080401380b7261e016c0bf80e701ca04ac01f80dd002e0e64250824b8a8a01a41dc83af031601647c388930abe06347c28f8b0382099c11d81ed0df64b3c34383a10411080605b8027080e0fb20c6c33f05dd04ae062803f00f20ee41d7818b016e01640138017072e0fd4095930f031a196c3da8f871f0a3e9419e8f8a831b0ee4449412b875e10fc0138017072e421c20a40e582fe016c07384850256063410083b7083e10fc36083af0316016412580e51f723efc224806f0cb60c0c7d28fae860701647c3814101ba008c09792a525f609a437a8fb3037205dc0bc8ec11ef1092e254817f00b6039c242812b031a08041db841f0282037425184af0406033c224812f0fbe22fc97d8e95254a1bd413381bd040b1a843294203875e107c06e80b71f2a224c03783550f6a3e1402281c1002a4f9c76583ad0bd63e72100c4ff0d820ebc0c5814101ba01648068fbb1f2e10941aa82011fb204bc36f93e7075a15cc6ba901484034034212806f00b23eec0a0824a831b04ac1d78027002e06340c8c4a3072d06361d7812b004e02dc987818b01ce))) (q (ReplayFast.packedGroup 6 0x5ac23d8e3498af0c1c62b4e63894a16e233bc6771cc511862ea8460854f07a4153454f8a9e0a827b6d10f1eda0ee4886485b8a66216a825c21b07a2171a192c0ad064941162d38b88a08714cc2e04fdb88723f6a34ec7f30d160c1434e4cff89ce13cc67f504189ce2e9a394c1e90e5140fe0f487a38f46182c806503d8c8e163280cc3732031220e3ca8882a0330dc465b445582a60baa228c45508a202ea66ccfbd19b1405e2778b94a027191431682038a7e080a807c37f091d1f2e31b87caa01b0c6c2a5500b84d2034493c500789da2b022a6d2590a99400e2ea85c2a0030f447834ffd88ea14fc6c64d4d9a9a13b46974ffba76a113a33dc0d10cf53fe631480e486371d2c18d4fe99fd2194a413c265104d389e31d8e269fe719347f4d21f20993f9655b84e9159d023e04781989fb701dc93e4fa38baa3e8a555c29315553f660f48a489faf13b45d04fd582ae064a3dec0510f793a1e74385c29fa714cc2e14fd183d23f2e92c904c9f93491c3a8c75105453f1e0c981951f8b012c0914fc3a42a19427e0c27d15253efe1e89260952b09f454a4fbd886e1d127dcc4750c593d9e21887448d1717547b344c5898a1a2a7d9c3d106ca104a7d7c04f032d3eb62ea89629f5309f42ff4fa78716159a7d2cd2b09e634227d1c5d31aa53e86334834a9f3f181c907475f886e0fb22bdc7bf0ebe15ea7cec5390acd3e662ea85fc9c770074018839699df38ec67784ef09ca33b2716c6311c5932f665684ef19793e5627384ed17f53e4631f86789f1f172400f808f072235d27c5c2930c760ac2786c07100ee02a40598f0c9caf193472b87be981f18dc31d8639181d3dfe223844916fd2e3e7bf8b8e9f1314dc2e985c29f0f111c2fe4f858b5629427c1c5ab17093e062ea81c89eff13bc2728b8c99b31d1466c849a9efb13bc2728be69aeb35d420b4f7b84fa0cb27accf5916893de61b180329a3313bc68c4f7786b60fb27b9c6370cf93dc62ea82869ed717542d581c89ebf16ac329460d88c618347af4f69a47619e27b3cebd0efd346e2ed859f0bf913162d1877f0f6e4844262863c914f1724453477b8ef61dfa677cd1b09d233ba7b0c1011c893d7e928848e9ebb2fec2748be89eb748bc0f94f5989d22cca7aac5d50b82181433c4f5383d21694394c6370e513d1e7a384f109de27ea7a8c35b07e13d3e2d285ab19b53d3631b863b18211ca63bf92210f72182c394486590ca194a7a5cf4b09de139467f4f4b9a8213a46824f4989e213945084f479a0a13dc50d4f4583d228fa7a1c10503521caa7a0c2eb06893cfe32385410c592e8e5d18d4309d628725d1c4e509e2284a5c7cb8f09d22e8a6a2cd45133213ac5d14d4589ca13c44cb4d019a8a13942778d009e7b0a4c33e4bfd980613945fe4d459a1213a46a24f3b9e7631f42748c949e7713942778c7a9e73274c27289d49e6f014c1cc468b8b461a2c6f44f3599463c8627889dc9df706cc47242a7a1060a9a779cbad1daf13c44ce4ecf85261e8a4fececf13fa13bc50e4ecf89ee13c46834ec9819a04aa671c30d241e338c3db851d24224922762cebf18fa13dc4ea4ebf89de13c44e74ebb89ee25d275bceb71a1213dc50f4eb789de13c44ff4ea99d522e3c27b89989d5313bc27889929ce711b468ec05500a2123a678cd1d09d233c2731cd2309d233da730cbef09ca2fc272ece5d09ca13ac5014e5d9a3613c450046a18d42193a728c89510cd20866f488210c79393e0f48a349c8313d427384ed141919de27384f31a0118f62f1863d0ced389e14987b31c4d38ee27384f309da33e248bc107122d38e627689ac9c5315ac2b283911c5138de08289489c5b19247794e2b83d221f643e920e9c2f16a4437459b8c72166a707c1e91bef0a4c1504de98a6e178c2e049f19bd237dc4f884ef140537de27884f719dd37a627984ed09ea27d26e5c27904b51cae186872a9b830d842a14db188620fb22cdc59b0c9d21f6149887c9b5714e46c6c6450c59362e218845e978f194c3dc925309aa0a8c1498bc69b1305744f44d7990ca19426bad2b708621062360c077006604743604d738b4a169c6734d5d871e387a69ac73f1a6718dc7064ce985fa1fea672c3070fdd338e18687ee99c315d42b54cd9817204fa42bc0b910ad326e08084d498cb055c70a4c01805e007c0914b2785260a92555c1090545258e31f830d0cf1244e3228594918f491465448c586161dfc9218ca889fb13f426a48c18872215a45fc36106b6158a45dc1df03a2159242bc23100624ada32bc6390cae215a453c387103d224e2ed859f242d223e0cd80f502dd1e8e43e86528e571cac371468b8c6e1a2c3d1488b8f42220e3d585fc910318f492548798bb634ca434c10b0212239a432d2690f71213e23b862c909711dc09d8e3e9083178c90b481b8276204623b80fe901f1d44198480d803e07e2401c6110ce51ff601282308ff718bc72e47f99c2a49149ce47f78ba634d23e5c7cb0ca11fd62ea85a503911fce2ea92168fe31cc415147d78fae483a3f7ce19241d1fb61c887eb83e215a23f2c5db1d7d1f8e084810b11c11f8600b880c8fbf16542d947dd8c6e18ec5b247db804e36320acc0cb02b11f5631f8e7280b7166c02d47c9819640f23dac06912251ebe0658eb680f7032c03d4485887e1212233c04108cd) (q (ReplayFast.packedGroup 6 0x38f23f8c8671ca21e6c30487f0a4db09843fec7fd1b91311e62389c109da26f2623c4f109ea311a934c02f08f2452e271914b09b9499664484f113a122562d48894a4c328242768a1c940b13c42768a04988b311427584e7137931164df84f5188931469308c5109e226fa930c4eb09ca27021cfc419082a0d941e8839e9e733ce427884eb192949661f1850d09b91fae2e583930fd5025e13080d3012d0a5e29e81ef1c79040e14b8103054544861859121211d49561b98866a4a336949258f2482e74f440b9524b87723c426efc0cb1bbd491606580c91d99490606e812c84170704105523b887a0eaa7a2cf4515b148c630582a0a45318c431785baa44310f489a521f880a0354218845aa43b070490ac2670411480621e80628eb34ae43ac51f588120e728f9c40d1c091f2606587c89c3318ec70c51ef8b4a32fa8f6ca09021226728f5c6310c5e2b8a8eec29523af087c17d4dcb860e481c196821b1b95441e13c9106a3a718cc91251cd820220b28e4c4e30606137286dc62d0b2a076486d492b803a24aa86dc2c504252ece2e5856496e3436c01946598cca198c12d88a48673196419c4aff95fe2dc410f8bb2a38f147c0dd51c18192099422548d1892623428d9c671032937f60e78dfca35f18cc8d4c65f0ce539560268e54a317424c1ad8066912b225470b518786220a6417a51858b9215aa35bc42d0d6d460605f8060a2ef033c3664ae395c62b9c2cc8aeca2e32b9c53081e9148d2b8e2d2859f15c545b601d805ea2d7381c08e516989d2261a8b3c2ff032906de0a381b6a2c302dc2f4515786aa10941d35155806e017a8a9c0ad0172116a8a8c3d109b945360b691458036451217bc29905ed452e0cf816c83f70154019838303f545160178398a0e700c40179072a287075c1095141862e0e9c424c00d0026212289fd13f194a24ec0d589dea27f44fc50f81a912ad44fe0d981ad11cd1e5e1e58796a27b0d6c3af41fb80aa07ea1b0c62709be138c1b0875e87d710dc1f547858a06058c9658784a277176c2cf9068a01710848054315863a0b920e6c2f1039a0c549e351078a661d2c3b191070a9544e69a282f69117222c2e0513780aa426278dc5770ae24762295c2670a55209631f8f1b2491096603a807104b2209289ac425262d44ce06f8162a25f03542188405012e007c1f55121a2421d3a895c0c900c10c26184832ca24f0a547b947c1860e1cda0dac7c30eaa1f043b481b50a46034419851218e7a1cda88fc10b0dc506de06381b726aa017a88dc157272544661da91f4a22f13b441f4143828a050c7cd51118c52186c16b510f852a183a886d253052a183430751079fa6078c10d825aa20b016402b8647219a18a416d51038b96072c2b450fd9db208c287cc143102d43ce0498dd09cbb1a0c2964e419c8239723f6c5cd0fd938f62e48e3c88cf030c23350cb8b96432a18cc27706311f261df941e8a0b051c3e483b924664ea400880030a09203e40784d4a1df0a1405d50eda47a41ba875c10b09a943a602983969c33386432750e7820a19f23a8c751211d439611882609ed30c2c7b450e380e201dc20b50df80e601dc27150dd82760b5a86dd0792109436630e861f01fd41c629d83830ac5321e8388c7b09e6321a86bc56b0aca14ec1cb50d5a5961ab2869c5890c59434617f819892330c2c48c50cf834a0c8a65eccbd09da13cc65850cd8c8e1642238c46d08e24972865c53d03de159245dc8bb046143260cc819501de3ac2087c16b021e065a862c29d24b932ae784908b0065304e6098caa9f7319247dc50c389de294a725c21f1c9508f610f823ca17b142c70d507189ce13a463c4f57a0e23e3488b8f568e931d242e147e7861e1f9c36c50bb852a42aa85cc4f314a542d611a832ca1670e0c237848ea16342c462884e9187542c627284ef187141de11a8ca8909f19144274fa5a0ee3e92857d25d0329426603b9098a14f197c85350ab86160bda452c30f00ce229437450a994fa13cc53f4b29964a13b45944bb789de31e229bcb73176a2edc5818537043e171a853d07910e9413e0b5904e90eb11cc43a44e18ce64f140ca43d787ae1382852c21f05e91f9e94587e7046e069a3b8c0430ee142860cd80f5027d427e0ce925c9c0f00b47034027804e06540cc8073212a03bc9bb805300ce42661ad8032a12f0fc429d835b0ad1229694588a4a12b00c4016865f24ba4a7c05c9093a61e019a268c73d0f66134417b4c1398da0c1c609508f86160cba845c47b02d6422c846c75f09c5422e26e84df07da05ac918508982d2137a353c6370d4e493a843c03b0f5d231e10f88c6a0db191c83c862c97ab41b45ea40f381e6293a734c30b1775299e01c805e905f20bc7348a669fc70edc1e18fe2a10b19244275079853641e23d3c04f0f4d420e15c862ca103124c3165079853a00ca417c30d062229e200bc017105d3f0e31b8fc2840318dc1004c2185de17725eacc2106222f5283bc4ed09de33da25bc64908ee0a7431642d9896e145c0d182d8a0eb024c20a4e439c861302499c307126541ce14f835ea0df014c0914bcd98320c445e6506d861a0c2c5e4506b827a38fa079d39d14f103c607880f30c59419623a8362918f4e7418588c6a0c70a541498bc2a0bf41443bf505586161f92829c0870329413e23d84de9c6b) (ReplayFast.packedGroup 6 0x40c2107c007000600ec09690230dbe3b449f381bb8ada1de481840638e1a4b3c9f386ab074e001c03141a1877204c4216827100da1d5c35581a1037615dc8128ed11b6a408a0ddc06d04e210b409883f8834304c436693e7253904e6139820e8263032c79940b1a06202c48128139203a068481682730336407c0358131206a40840678f330772107c98c9311017206ea157c3b11af506ee1d587810ada17cc81d4139826240d481080cf083e141479941319e6640c4098902d033a407c0359021018e069481b81a1203a3ab438080b1204a10ac0978897254e48cc814826d0d62409ca1888bd204504c6098901d2042031c0cd901f00d6068c81b80b1204a09cc09c9039017202b46d78dad079a40ac22f8519206210ac22586f7055e40a4195817d03750abe1e69153017202b422f82af0516173422041319dd202c481282ad02621b7439c80b1204a0ab44198357179e03248119027205222f61208db8827304e42aec0c7204104e62ae80b1204a40c42b983bb228209cc816870102724a440324701834240840a3901c8d23100422d455d8142157481b8585885640c22aec0b1204a068c0d2901d205a13fe2ae902086330324799413983420674983901c816b0324a1840b19e660c646d78dad0162161481d902b058208642c488d0816302c418c9021018e066c80f81a1205a02b402e86ab0d661a4439280b50426450c0df81cf204e408c27f87011bba40a205ad2db063102c618c80b5016236bc6d6803b007a408c81781cf042a084c32382c902723a9240cd2d520590c66810831920391d96278896886333ccc0638147117a40ec40c81cf204600ec02e86ab25a64b8418c8764a60f3ab409748bd9e66051c0638723117a4c1c000800300764bbc811826b04e240a498dd3d7204d4c1e0a388bd018e4c1c02e80091dd94c1e2c280c7117a1e7496f901f04ee067481652e1825e06747564819842a160c81c903104260aa42b68f330776206481b842b25b6407498383aa9033068c0d2901d063240823b2d40920711c7e38f87648b0b408440c90391b5e36b40a3901d20564b8481282c10432084c2c2849303b14b863918147203a40c406381a1205a09dc0cd901f00d64c649af9311274615dc8184819a0561c8c2cb85d110324094774901d0582084c10c81db01c9206613a9021018e20641dd90309dd3051c81048bd8552450c813827100da084c0e790231e664b84391c42d20610c6618c92ed207508ae799902d065609a406393cb20461c8c11982350456409a18cc8bd1e66031c774901f033e4c6c81b842f06320aa49e5902325c24b268a1806d204d0c668169037018e4b241a083189dd34c6c799806b206215bc2168ee8a6373ccc04f827104ee09ac813902d2052075c0d0819d2042407480f814727ae408c01d879d262f0aa4109530d81960582982c265260a40a296cc837261a40b498b92d9204d4c36134827726194c5e1328271261b40a481d80d7086a50da2f5c3bb0ae617aa94ec56d25394c2e8a19026a60f1d949198130917b17dc814479985e6059a107c2ad00164c64975935f001e083a005c00900161e6234dc20f252a1c520f6cf330386078c8188583207215b405e80af00760eec0308df90d5a40cc983869b205208d40f688bd0bf60d6c81a840107d94c1e06b9035007615b43d79030a51f4a3c030530581ae40d49829306a6134a449ff5307a062408479980d7206a02f42825305883e40c2981c141028e04fc80e52f1a5e23cca980d02b25ae408a0b6c17702d94bfe1348756a5fb01b41379318a5f340ac16090249d4b0d7c75252f5a0560b0480e52f3a81606f2978d2dd2052034401d80610d564ae4978903b087244d481952f18bf240a2974c03b25c54b9e19b902aa55709bc0b692ad2556407a972c5fb20514b8e0658060a5bb0ee479952db858240aa96cd14325ab0aec81547bb80da1eea746ce8d203d3a8e24b901c903315c4751800100162062968c15120554b362fc903aa58f09343d352c18602021c0cc4933959a0c2c53f4921922e24cc49d4917922e2482609cbd518254aee9078c0ca563031c9a452af895a0bba434c869129d36666c88eff1b310fa631883e8a5574c8c38052a980aa0e7277fc04f0c6218cc77f51f582820bba77fc35b23e93a8e13a8efe9bd718bc1778dea923723ac47b810b11a5246648c85710ae63c4a48ccea30ade3a4a48bc919123521a64348917133d06b65b18b0b03d2300a0d5c1ab03594a8e185830d17854a8627684f112e106ae95081b3035625aa950ca97035225d20d6c8fb11e206b446940fb81f605b2734c30d1cd14a165fc8c4f060e324a727ca4f1c9e2a62921c1b30ea136361dc83b11ffd22be2358d8c9077172441d483da41e490c903483b871a438a41bc837107616942d588431062172494248379e1220f42748836913b3c2444cc8af113a139444c48af89d213bc457483b9076214a1ebc65f016602c403b807307ad20ee250883aa53701c403a86690cd6098241dc07700e63c1c41d84e7107948962e692248ea30a543a842558b2e0eec12a52998c62172c4385297a62244d2786c5c91e1a4a161c390e28b3b187c2ce48bda046151c81748b1917a1394458527f82f606e293ec48d073545de9f391769c5317247145279806200bc14f52778b92158a0e5c38d0396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec9474517a05614249f28f3300b2409402b855d203a165c00580b1205a441424c88328a1314242cb85170b1e145c28488370b2e02c4a1b841b20623fe42be903508624b648198f3300de0eec2ae93148afb3ccc1dd8837001636bc6d681310afa408c9e581cf0c8e3a9481783d9007a4f9c35a92e28a2f20dc7998517204a0d047689023099a15f4818458583b208522becf33077600ec20d8eb48a2f142481d8837016202ec13a8f330836133481883d387760f4a284c8371e6602c40509035017604c421c9031206638843b387390a1237e401d90231da240943d6931a8a1302c441b80a1206a3ccc21c9033206238849f386b50ece1ce421d903708360f0c0988509204a16249718f33001636bc6d68003007a00ec81790232796073c75282a905921de2284cf33001602c42f5806505521266981902087b3107c1d887cc844740c481282670262106c2fc903b087240cc037822286af09e40e792f120450d060588219286d0c7e958816d203d0c5e0a392f48433086481080d7206a0b3e81582a905820d5c80e421782a204fc2498499210507067998217205240e421a902b280e409413390210632002c0588daf1b5a0b3c2b6857d0b0240c41e6865b0b760c5c1e983b5205e157c81181c104124b3c3559431028e4c0c80e82b921010c5e2c2903700463a8a167d0391b7640aa115c5830055085e81c84351b5e36b406b81bb879a116c81580d71b2e0cfc2e6828a81f34ae489a40a181ae4e0a011d0211e66051c07c802320520b3c05080a500b2409481580ab1b5a0ab46cd90230516093c3ed40f9837602c41ec80f8837701dc10b402381620164011902481f34084799902901f240940dd902d04561494154902106563ccc20d80b11b5e36b428b83170c9211cc80f93ff03b21b741a08c230df508ae7998147045506ee8108f3301f206ec81243178316085e8198425206106ee05892d5064d03e60588023a8561cec15483272059002e01790310046407c005841b0856109481b903309b24ada005c02d0016409498b800b204a03e480e81bb01b6085c97582cb80da4f6c8134217805a0b2c2b68214801703e480e800b055a085c816400ba0620c5c81d857701f240740dd80db0596002c9754217842e40a405882a9063d0b3e167902c862f0c5c2849020862f00b418b45098a1203e480e81bb01b64a940a38f32842f085c79945018aee07b210bc319005a085c18bc06d0df5085e07c901d0376036c77492a483db0c5c42483ac804707b48168023205202c410b902501f24074799902126d650aa0f6c0230a0240a2011c1ed207603e480e806b206206ec0118029016214242f880bb01ae3ccc8109035028e107c95345f183da40ec03590310376106c21c84350d9a40cc81a93e706aa4b741d24501842e409407c901d1e661cec81041eda062085c812857701f2407405885f103da0c641659029055a40b418fc31f205507b6818842d042e40942bb806b03761404366873927ce07b22f8d031085a085c812857701f2407403581bb01b60aa497582cba06203e480e80db004600a405880bd026202ec81a8433086240dc6f79032842f055c16580f9005a17c410b42cb805a0b2c96a82128597133416590390b061b7c818903b085a03e480e806b01b606ec97542cb82ae40c407c901d004600a405885970e021424384841b083e02ec81a82cb01ae408435590291e664b4c9378147055208aa384c0f902ae165c3808509203a01ac0dd844b24661b7c38a4701a1b23fe42c5862701fd0c7e19b831e8dbf00b498b45f1853a2042103c2ad040d07b6748804481f340c42f8903b0052008c05880f9017602f40f6902501ea407c03581bb0aee10b418b91228be317c407cd03101f240d40f69025099a1b7c813841b01ea407c03581bb0e0240ec21c903304474b741114701883606ec38040f9899a1b7c813841b015e03e481681ed204a06ec0148d77206240ec380c5770f7513362ae8f32859f369c8154167892e40da07cc0f5203e036c01682cf0e02496c07c843b08721c7c81b40f98e02496c07a901f01b600bc01680f902ce40cc118922d204e130c3cc416781ea407c380925b01b600b4118902705e613340b340f981ea407c01780f90e02496c06d802d206e1c2438fd033119a0bcc37d470989be4ada380c2cf01ea407c03581bb03da4094284844b08361c2401685ef0ada1eb437d4509804600a405880bd026202ec21a9034859f03d480f81ed204a008c01480b120760b3c05e8131017640d42198431206240dc81984d30a111bee11890268a133b2c38f8508859f40ec07a901f03da409403581bb0e464c6498890310aee448a0f6d2db03d90b2e8108f33028e0eec03241ed805a084a0ddc701005a084c38081bb207609dc40c41bb8e02036c01681ed086a10e481a903120661bec10b82a925ba06ec80e8133246a44d20ddc02d0e021bec10b8daf1b5a03e416782cb205a43f40dd46fb83da15b421c9033087640dc818870101b600b40588231204e09bc81683270df60aa43bccdef203907b63808023005200b405880bb0462409c137902d042a07b498045878b0e434a380d02504da409c36fc02d04610fe6058934c837709bc8134011a6a604c497e90270d564ae400480110eae09cc8128f3303763bba1abc147041e4c24098805f0772) (ReplayFast.packedGroup 6 0x2b5a10cc35b256d083e2798cfc841300bc00f811c840f07f45008105173107f60838109132d07b621884050e89003e007906120ae08d482d41d78cd219c41a141c388a610620e0c19f24b906ee34182ff068906869c3869482db11b431b848f06ca39420b3c29321cd058636182a082bf172c2b44133a30e4e4c112834902c504b61b283d121e503e610f918681b34e4c18881571c621f2a062c705107d02c693084f509e234a2055c6330ce502962e69074805718a430d82d2804b10247a84023922e248418683111245004617f8346800f108406283fb09a6058c377925b03fa1af41ed800700fd003e00791ad0472460a007c23b046e45f2006c0cf1b25002e1a883dc80130e841b44003809e4262000c0090552000c812800d203a00040129305261500260019025001a40747999021028e000401280bd0016003c81480d904d60994134903b204e40b481881c103ae0eec03280090d561ec480f400f8002003480e8025001e4c14813400f801e40b40019025001a40747999021028e009405e800b03ae002480f879d006a00ec811824103e5003e01280d7206a000c812800d203a3ccc81081470002029405e820f00ba1aac008928c80133b04960822e800740ac012800104ce40a4139902d066e0c94006901d1e6640840a38025017a000c81194310d564b4c3c74003800209cc816826720520cdc136802b204d00060009031001a407420f842b004640d2000c00d203a3ccc7748001204a0b2c006901d004a02f479992df000600ec977902305524f2a000cf33001a4074774800d203a009405e8f3300120ca400086b10dee408495884f10379000601280bd1e660174000800e801300240588322801f003c814800d203a225c799400f8012003480e8025017a3ccc949902b05520cdc007806b1d19003e006901d004a02f44488f328013009405e800d203a40b4055931926be4bec0049025055a081c00781328013002479980f900764f2c81140f980123ccc01280bd0156002c058849925bd02ae004800d203a40b40559025055a20a2055d2c90013003480e902d004a02f40558f3300160aa407c902502be01b40378009204e40cc0eb8161205e44dc8119021028e04b4948943082c3057c00480010552003480e8025017a3ccc0b0902901ae40d481083bf028e3bb402f416182be01ac80f80090552003480e8f33001602c4810832b02da4af20afc2a9004a02f43ab93190de24bec0af800d203a0094799800b016240d406b9021205249bc195831e82bf091c79940f9801a40748168025017a13fc799402b84820a22006c00d02be4092006d03100564ae4012800d01ae40d479983b9083e1e0489a83ab207640cc2b684d6805700940068f331b5e36b401590250432191424981d904264be4015c6ab004a003406b90352062107c07c827320560fe4816400da06240a40af902504ce058435592b9259e00340b3802b0412004c1d4416781b20092006c1610d5640a40af902504ce3ccc1dc90350056125c006903682c340a40af902502ce099c21580f9804a02f479981ed005640d41dc80f882bf002c05892d125b604fa07cc15f00021332006c42b2572009405e83ad001a1d5a012c025206101ee01e83bf25c5015e218807a805715dc0dd402582c2015c0128425034240ca012c0f9206a0094015902504ce0c640f68501037715cc0e0903a834303e481a80b124cd058607c9035004a00ac81282671e660c6480e81610ada068481d81c107a610ac01141a1804a00ac8128267063206820b0c02500564094133831902c240ec0d0c42d0a01058680e80f9206a009401590251e6607042b983bb108e14ac3c38023804640da07cc025005640941338f33063202c411183b9083e03e4813807501761f640af40f980564094036841f1e660ee401282670632057a02cc34f007a384a015c059016200ac81a9267206640c40159035004a3ccc07c83bb038240ec1358355084a01bc18c931926220eb413583191e663824355800b016215b476890232862408418b930281f31094037802b206a016401283191e6603e40e0903b04d64c540b0856d00763b4481140f9804a3ccc0588837017610d481d856f04d61e22015c02504f200ac9729038805700940158583259900ae8188025016208541ab802a804b40a407c90391b5e36b40e181bb004904c622d867508bd01ee1e48690804b070c81881a1016240d401290330456409c03a9437204a04c4799807b04e6093a115d03103423ccc81a8025206608ac1679024845740c40d08f33206a009481981c301f240e4058822b207609c403d42cf84da01ea012d035004a0a3a098c0b122623722012c1c3016201dca1b90252062068405d802500ae407437d841f026240ac19b902d055a4bf49af8494849f4b9c8164247859e40820e1c28b08363ccc00580b104661424338828f048e093c813902300da070c81583372042066481680c7255514261478daf1b5a0cfc81544cd87724b8a0d0c1a1204a15b481885770bda40ea1a0c5d315e506862b680f920723b4477781a1206a365c14582fd04c2172c1e685b4834315b477790270bda40ec81881a11e6503e679988370a1215b428b902506823b442669023007640c42b783bb2076018421c86ab01f240ca28bc5090ae640c2284c5090a2e2112105c20b0abb)) (q (ReplayFast.packedGroup 6 0x52c329832f05e60eec8944165a27e0f442398a1f133e272c4ef89ef09de27fc51681650202123c7228365144616a493d416589aa203c170872d0e5e18143b187690b8217e429140c580b612bc17e830102ca031479a40ff939226741ee89b2818b06d4332866f060212bc62e847309be13ec78390df0986209425180c513fa1f3c07f8bad143a255408288ac81ff0c2c1e884f1133a2394515829507ba3f2441089b30202289c12387390d8241e407f41b5895e0c04058416585fa0c040b288af036a059417e830104020c0e27889b6840306d40b2847300b63c1c17e8301040204042478825093e0d6c2788ebf0fc2091c23984df09f6437c3378849134641e485385e301fe080a100c1b502ca0bf4180912709e226420dac1650c6e0bf418089d5183a2de414a90e7126e128c457416588e6016c26f84fb05fa0c040b281b510521f4455486071736127c7c1877e836b0594180848709e2263a0b2c47300b6137c27d84af05fa0c04261830309e213b424a89bd1012271c92782010f9606d413b85e70896128c92d88d702ca06cc1779124860711cc02d84df09f620cc239805b09be13ec1808c5b188e127c7b58c2a80b70c040ab8c4d09f60c0c692805b0c6e12bc17e830107c213c427a84f7108a1fc460e8c89052a128c8738936908b0bf44148d330fa11fc631b84730fe2311c61d849f091e39146158365184616a47288c5a87c30f844cc89c113aa1fc691b93bd21750f8631b847309de0f844e788af0946127c2478e45108a0d944eb85a91ca2276a1f0c4ed07c2263c4ca87e7094623521f0c4ef0c6e11cc24a8c471376128c24f848f1c8a21141b289c30b5239444e3405b9a4a19bc33284730602313428a80fb0c5a14bc26c830305fa3adc02d8a1f09da282c24f848f1c8a27bc1b28a230b5249ca02dceb708e6130c27884f5175e34ac251849f091e391489f895719ae0d946a7810500b616a43f8909b07c24272692c301095e3494517ca2f09e23562692c30102ae12bc17e80b10946317479a8ef306161cdc890873f247e13540c28efb1439338e51784f51a75317662e84f1139132762778ae098ef2b342768ae0929326744a4899e989b11cc1808dd50935308e62c8c9d1122353a5e7c4a312a91f062788bcf0c7619443dc873d1846272c3e089de984713c49c98ce3136d2f3e4d089b51122268a50dc30705ed2526278898f090e2642490c5a520891f8e1858307136912be18082fd094212bc2538c4712922aa427a88af09da287c50d87e31242135439687270ec648449a290bb02ae3c1c1e88f54955313d4276899892932524501c99509e22e6a4a4c94912e213c471b4949915e25245058a03248623724a4c4f1129222b46954921924222ba4f6d0a3028643c24ecc4f1133d273627889de9337266c50584f11a55266e27a84ed143d25e656484f512f5248e27a897892430c2c623491792ca236e27a8a5491a3267c466c4f1175d22f627a8b6a915f499427a84ed13a922b60d48750908b27bc4e689ed108a1c244dc45e393be276c2f189d8912f11cc1808e1b1baa38fa448cd352175220e4bb84f5158921d650b84f51a49212631f83110f96194427d87b91c361cf488d4847939613d462746d18da226f408488d68da3042c082892887bb0c1c14c83dd0da1178e2f18200908b236c4e681b313cd20fe0bc908e90670c2c3e5482996de2de491b8bae904b125c6ea8e1a8c2f187c30b86250c5643f240cc2f705ea4f6494a87ac90230c4492447e783661c223edc3b71b191f6631988ae8f9f0f9493447cd80da47023b3c02d0ecd1eee21291588f630f0c97442af883e0aba3ced2c50fcd1e6605f91548f1f00dc8c0478982f244ca3c3c19b25011e0630c86210b2217b23bcc0d523e510ee17e90e485b310ec16c47678036422a013c665004d1cee32f88748e730a6c79f472380a2493238fc0c124fd1c56027835b08120e6219ac3351b0512ae25591d48e1f046c08982028e13423c9d7924e8c0709e421f86028e0b15142d947018a724e1c2c546fb84220782377cebd0c9d1b7e0808fd48dbb14e471e46c3a192098a35ec05b06ca166c3dc910d0f6d1a562ea85db1ac91a466b485d31ad519d68b2910b028e3fb232dc5c907ca0e0420b45f1886a117a2f5c515211116d62a082308b1f1754441886686af12341ab458980da1c3a2bec05324f9153e029848d247a048a28ec48d20dd145e2c282d68a13452487b81471f61141627d833c8a030a643d944ff8aaa1474456449983d21e5492992310a95121e185924f0f961f0c28e8486892b0c2c1fc87ca890f1d5484743dd904a1f3c3e992530e7a1d541ee84d487f313ec28e8e1b02ae44821eed08f116a42aa1edd051249d0f4e0ab91dc8793076414f43ad8b4e169467543a9989a13b462e43a3879a115a1d0c11b091a3de21c7c41f0a090da6082810913a10d4614a854e843310dc10c400b8852002a1a4c34906a22ae21abc05318020e6a1a8cedf06920db4554434987463b7a1a1c5d51fa50c96183831118ed0c7e2138eb2863306540258192862f087c7c442cf8b863ca417a416f81de05ba165c439133500262438008855b184430c867484e7169490b424f9c3a159a123c38f091d090629c85ad1f4d08e60d48105101d08ae1808192844b0adc10892d72316421475242238c6e) (q (ReplayFast.packedGroup 6 0x35fa113c017044d02ee00b80ba8067005c01948d7802e4832436c4f509e627820d4c1a9020a21b246ad1530a592336196821b04f2213245ec3070c760a546cf87910d4204040ab827d04562cb245ac5cd19d122be2738aa4915b13d44f448978b4a30b2448c5cd01260982434c6a3220e17fa42ecc2709ce30a2424ccc320323372422c27d146d20e6108903c8f9f0ed48d24375869e0dd200bc017093e1f3c41c48338b4a40fa414c68305fe0d2a410c10905c106de01d81b690130ed48b948058ba63ea23f8c41f07491f8613d859f0fc11fbe285885c8fc70c1c85a92068fc318e42e986ee84530a4c11447db8602024c2e682628f9f129488b457b8a6215ea3e0c5d30bf91e3e0298fae890b121480a911923f5121624287db20110aae2e4838d0555175e2eb84430bf917062e085fc8f1314f40e785648ed33d1452c47599e9e35cc6b047518d1a424a0aec15d08062aba39cc3ff00860ec41a783d90eb20dda397d20d091d1c261a787088e573ee45b84709885a4c4a23dc65f0c5a11e623d84790065070e2e681c28da3291c13e8a9c8343068403345c38c9e1ee43d086ef046a170a360c04d03f11a962778eba8d2b054c348c48d024118d63c490d500b9181e29284568bcf01843c78039000101ae03587568a570ee429545e3815a02e422f45c187ee17022e3d20f2426258a2d1d1f7236a16fc8f844ff947e13b451d44af9fb2298a24ac4f709e6278a225d1e11e36467a203ca3f09de28e202ec039018e052402e43f980da099498c43e181ae117a1eec6950d210da60cf843724be00bc98742f384121b120fec43907d902c6180805b80b602c40fe8ba30162016c18082f285f3086c17c42f389423902114c63b1b3d081e99c84d483fb0bcc10381fd09aa1cc43e18f5f00b60c041b4822909e2127c27289e486d302c402d83011c82127c4f384eb198d0cbe3049238860739a461a42f38602016c0588d44840f02c402d83011a8a02c402d82fd0602081c79c42398b5a15e2114c05b016208a2103c0b1040e128c02d822986023902103c1fd00b60c04103822904721f9c2728a1485d313bc4fc4239860208a4103805b09ca237a114c4f1040f02c402d8301040e254427588e0844713a44fa4207860202c40828974840326e4082892483fb016c18080b118a105960b2899e836b13d44d741af92fa13d4565417d89ce284a0aec5a5080d02c625480b081ff02fca1640b180b60c04253849d016203fc0ae814b035e05f446f84e711b906be50984e7141105f662286370ca21ee492984d5112220cc263820682bb03fc05884a7093a016c180815d02fa2444273890e82fb06a40be81af09ce2db20d7c1a909d61c245d2417d973e1c245b5415d82ba06a40828751188905760be80c502161b44448815d128d05f627a894d224e24a207fc49d00b603fc27a84eb1a4503fe24e805b060203fc0a5c99709ce265207fc4a70602127402d8a0b09ce284c46f89bf044607f417040b1893a129c02d830105fa03fc058849d029503fe17e830102fa02c2060c0c1045102c64e984e713a1016e18082fd095e016c24e80b101fe06bc4ef89dd136e264446c829506d23dca0d7c49d029605f627a893516ee30646488105224d052e27a8c9281ff12a402d40b180b612a424e90bd02ae146418084c3016203fc0d7814b02fa21a444886d08297041c082814b174106be0da81af0da204244488a0a81ff02c402d84a9060242f46ea81570a32130c07f81b5040206be4cf898f100a493c18588330e121f0c7e1842f035e1d541f9826b27850806180805b217a055c25480b11baa03fc285820113960b8431d8897136908067b9889105262684324885c836b239c46a889111ad03fe24e90bd02ae03fc0be84f5129e2244494417d89ea243a07fc49d01fe052c0b2c4f51741052e0d48709117903fe0d4849d0a1611cc27a80ff0e121cac71f8bbe81ff37141e88c4f05c208e426a86050e5a1cc469c87630f8617042fb865281630c04257805b093a12a485e8dd50a160bf42398ce31c7e02c2062c0c523da041c0828b9e8163048419082e917aa430405880c5929a23940858914816343046ea9101028a3f7a02dc2fd060212bc02d86450c9202c406280ff0296059427884871342271418684ff0b46127c4dc4165829603fc17e8301095e016c32480b1018a0c0c42484f11345052e07f82fd060212bc02d864901620314322814b02ca327c60e913b17a1052e07f82fd060212bc02d864901620314322814a82cb25d483192a302ca2f0c7a184a3125905960b284d50ea21c9c0be913882cb06140c0912081ff0bf418084af00b6192405880c50c8a18d407f8baf143e317c6528d531812418c183849f19ae168c6cf81851c3103fe17e8301139a0bf418084c3095e016c31a86490162031407f84f10fc6272a07fc9d9139a13c44e589b5052a0b843e087ef116a3c52062ca2f018a2eb450e8ca3180e3d0c5e740c59dae3c8426184f101fe0fe44e440b1895e0bf418080c51336059427880b109da26f424a89d082cb13c44a4414b97562dbc89d8b62818b0c0456184f512e9016e18080c513360314239805b09be13ec78384af05fa0c0451784a3093e0594466913f07a213c462f8ca512ae335c14a810521ce1354302872d0e5e1cc492987630d4a1f0c3a78d570b8e) (ReplayFast.packedGroup 6 0x1c0471f41fb8a1a165c323864b03f6188c3808e4283f7165c286853903222ecc41b81f10b96158c8658631096e00cc1c083228323143429c86470c6220dc2cb84651c0e498c0c8846b0f22158402a81fb122a1e2439747918c6220dc2cb85630cc61e420c8c1910be3192c260433386662c4a232c50d0a7220dc2cb85651f3a198c23283830fb20a6c11644658a1a14e42cb84650ac9064625181910a1a11962e483238b5632f2116c539072622b20c8c50d0b2e15e429c8563045a498c02a8190845b14342cb85791c0e20dc28685970a72158c2bc80550702191c01982258f12412209ac50d0c96165c41c85f108ca165c29c8bb303e2172c2b190cb107218c441b85e308ae0f8422f840d071a0e0446f80330982191c09a8323044904d609a8e9d05ba08b407881548be3165c28688390be21196453845d1b9e119241cc43508c917c62cb84570b9215e429c927700aa07cc41c8dcf0be126ee4dd89c98b2e41c431888370ac6189c310861b0f211e763ce8066938b044c24749c182760b6a174c2e9143213dc68142e989e20ba24dec8df0f3d0b5e31482d6937720dc2cb856b0aca26e61c9891085af186c16b87890429089609b86471c66089416d43dba49e1f0c3aa87b90e7a0c2c1ed9077278526ce64d8c62934b3b6412d49a388d6126a4d0c33d086e26424cec2ff02d20c6404c91668bd711cc2f549959c9a453419e499188da47224a1c4ed124313cc55b491d8c66197c236862c8f3b05d43ce48bd89de2eba456c63311ae245244fc62b0592126a43fc0b104c121b612d86c104bd20662798abe8fcb189c86647918e46123a286c5a50a191cbe3c088388a1b192c0ae84a50e5d0f9e28684dd24b239741f38db08e5f1cbc56c475f842243323acc4ed09722b12397c64b02ba13b424f8ac48d4f03b416b4505863a02ea24acbdd09da2f6223ac47512510c96436849519590c0e25182ea85ef17547c342b1860a19f2139c3011b6d04ce0998aae84030c449089345249213ec17b8157067904ce0ae8273064a0804158830305321414188855509f61d7c3dc873d05ee055c19e9253053204cc275818105462e0a282c63b13de2e2c6cf84f1020a335c25a8942860708045f18b5b134a13f44ca8105096a2472158ccdf17be2e1c18887910aaa055c282899c84032eec5b4863b0526367c4c884b5040109ce0ae832502ee09cc53d830314d22ac4099c311053218ec3af90690aaa1ee43db85e109f61cf49088733230e4e4c15982b102ae038c0e381328d432f5c2778bdc86070bfc66f8bdf170e0c443c886df09f909ce1928177060622f43af87b90f6e1cf4908873304e61a8431d829905ee0bd415982b102ae09b407181c70d4e155427d8133867a155417b863b1cb2131c5c18f5302651a9e31d8b8b1b3e40fc080822b165d1a863af87b90e7a2f8c5ad8f5309fa1cdc582810102ae08aa139c75f0f6e1ccc908830310fe2eec5b48c35182a09cc31d87a31f161f9470c86a10bbe3b2233ec683002114c60f1889e864b0c946198be119d60c4431f8cc30a6233344dd8743136514c62738cc2864b1cbc1928531198a2f644f191ef17020c443c8818109f914c6192872f134622b44db867d1242167c298467d864a26821d6c68306950c963978177064a331465f8bd923de2e04188877f0f221e8c7a984fd20d215543dc84c703ca037c2f085d50e7a04ca192c72f0eb229a419285a5075914c618882990c6e194433e86a70f721edc084873d0e6620647c543ad875a0c4431b877f0aaa1ee43db84fb0e7a1ccc9c9918702ae137c23185010a6214cc52f8e2b0edf1dbc7c543258eb2169419247598e5e0eb45ef831113723f0c2ea875893732f7c5c3831109fa1e4445e810102ae0bfc0c943ad99be2f8c1d68b8b0c760a646cf903f020213cc5978e7119711cbe6168c2717762da461a872f0c7e0a4c39484f51b3e2c5427989b9020239c461249bb8fa6396467349b3a726055c27690bd19a926864d089b30c6e1dfc3db921113762f641888e59198126ee4db83110efe1edc90886371cb213d44f549b789ea26924d9ccc5134713d44f749a1984e13d44dc485d8baa21a2192c32510ba268c18889a11989268e31d864d0f721cf417b89a3198a32ec3eac4c70fa9268e31d864d0f6e48444d084e71cb2332a4d0c4e7199d26766c48cc8875b0eb466f475f8c9e1dfc31d8be2864b2f642738bda86070c0c5e58303064a3052181c303060e39a45f142f385e61d7a4cdced9045d1af629886390d7926660d98ce4913f0d9444f4995934a13c45ee4991937213c4615498f931e13dc2788cb0931f279c27789e0929325245284963a4ba459a301c60324e1255e3718955820239c24a7c3650c1a389a4a6d073073125260f48a36928f32c42748cc6926f0a8c49acb8509de2dfa496cfe914bd22461808890917b30b466e8c7117be22f45c34897a142064a397c8971865005e00b872e88f7005c23d4479802e11e2395c0170e551c8e00b87228e1f005c38743a1802e0e82127c017049d089600b82248407005c1014929802e404a492c01724cd000e00b80028143005c0504915802e41b2488c0171c3907ee00b81fa921f005c87748e7802e32aa472c0172131238600b90a688a3005c22848df802e41e246ec0171c51092e00b824a9057005c41548d9802e)))) (q (q (ReplayFast.packedGroup 6 0x11be237900e874312241d041678c76059a486c0cd25fd1ade1e1924a84df09d435b41cd84de0732483c9071016243229ac891209643ca1b5c36b0a6a1522498c19302ae428450d8f571261287e2229208929f194c3dc92530f2a14cc4a78866943b06445e38a5e923f247c08289ae934313ac5c64991803e02440298d74824f26441f680b9024e268250cc77f10ba1efa4cac0b91329122e316835f091643a250ac5331ca211fc30749d38cbe3c244e94a0f9aae13b469c4a079a6213b46a7421980ce086424d49a9935213d427389aa93532fbc27589a8940b2fcc2768c0293f318ec32687bf0d4620f4904844918b1275e13e93c2938f0c2c3f949b19f2a39824cec9c709ea312a4c0c9b109ea2fd24a5cb0909ea26022cfd0d101de459a286c6630c5a03c490c42c997ea2d7c58491dd177d06462cf82c9026a29cc09a82c91296064428684b1114e29b42798a6a9297167c164813514e604d41648a050a1a064445389a28593064424f82c88eb3256449c8fad12b50b2616485a5032226743ac894a933b064425e894b859216943258ac51cd6204c47e47598eb22b624a1c4ed15b1238e1888e589107252c27a88e28b8f17542e342c9940a0b2243ed0c314b10c8e056899c8593064419188a7059210464a18ac309de2aca191c59703220b242088323071227e22bccd39189e324c4058b428593064424f82c888cb294c2748a568593064425e81910592229c29c88830c7604d42cb864b05d615e432887c30eaa11940f18bb3051221f452a8a3b1f8223dc50387d702923f3a43ec4f311ea204c529446590fa42e44eb42c98322119424f82c888cb104440984bd08c919ae334866b04b527e63eb887d0202078c24786270acd27760d283268af3229c17f882913ba15e41208e7f0332459c077812293bb432445689cf849a39e2441c88313f212c40c8492393ba13dc4e7488391060b242cf89229107064444188a70f21281e51d83671525220e2d28882940b127c0c849f98322127c4fc4a03820239324fcc19113f227c24fac4e513e927ee5018a0709e627ea501c4f509ee33ca4ffc97709ee2ae24fcc9f9114e0c8a4fcc5a5109527de2ea8d5e93df10f48ab49c58c4e2714488487590ea21f475449eb9016317a4f3cb3909de2d3a4eacc5f09de310a4e8cbed09e62fe24d1c9a317d213cc5f849b7980a13b45fa49a389de13b45f2487590ea13c427b8be8928f251c50584f313fd251e27a84f719ed24d64e88bf109e226a2352c6a5156e13c44b74875934e13bc4d6484b940a21d2380cabb09ee25ea1acc9d525422b0a0c8c35903210aae1c682aa8d4313a42778d3e87a7192c099435986b212744db43598b56192c09a83d30b2e26dc0998359109611b432f864b02660d6435085390c6619143ec92790ece0a7c91785790ce21c021e9c9b7093a0f4a425c84b128d1c06325813306b224d425186450c763cf408081930e0242844d143d38b56165c4db81350c9604cc1ac898e8157173405542e185c2194408087b903261cf41e943598a721f9212ac25506b23fdc1de900493cb3f8c7f383bb23a9278627b84eb17cd145623584dd09c6247428a80fa93bb283c27489f6939f13ac67d49b7939e14e44db85971f0a16ac4f08bb2936f26dc2d58aa2936f3e144e789b70b56165c27989dd0c7621f432881e30f721f0c2bc873d0eaa17245958c6f0fc630924f1c04f21a1277e20680270e5d277609a8a68936f27744e785390c62165c2d589b713c2277c2b084e71706197c39784ed1f05277e93b89de93c3078c09a887d14d126de09a81e31f0a21f44db49df89e62dfa4eec9cf0b2e15e42e485ab026a13cc65a8cb917ae17547e183111849276e53b887d14c5275e52a887d14d9275627a84ed12e9274e239892893a313d471c483d843e20f2409c63b0526204a4e7c64b02b927365bc84ef16e9272641b8597091a044c12748ffa18a0b6a479c4f309d22cea473c301103922be1c09276915b0134028819891432aa4501484b89de13942d58cae9073044c08d824e845b0e0c11647e5871a49da155c5970b920aac8c2811313911e26318873b0a7a239a2e2c21f23ba22842e2472f8d06488a112c47909b904d609a849d04490c9627d91508593167c5634225844a06442528134844b04d425287890a1a14e409a86310c9620dc42582c905de1a0c11286630ce217242e5832524c6381c8648fc71caa013429680fd1229089609a884b0c960b2417786830f12143429c85970ac601541128e3b03e61f9417e872b8cbe2072112c7890a1a165c29c856300aa191c31888370702237c3f2822508f50b2628685390b2e0b2493b872e8593212c41c87890bba143429c86470c62165c3958c0106be41241648f568fcb16ac4578aa2844b191c112472b906e015446f85970bba24543f282110e55212e25481348f1314342cb8f9d0af2198c29c8631106e1e24120837d11be1d7e3af872a8f131e2428643258b560c9241cc5ab11e51e463c88ab309ee25c23c8c4f509e625ba3c4c5c90e5f16ac25bcaa309e62a82208c59f14b904d609a8191093e1042232c59f11fd104609a83238b3e07ee56d84ed158d06462d58410826b143409a81910c8e20dc2cb904904220f3c4158701109506460c8850d03f6165c29c8bb303e220dc2e5907108d6432c019813b0c8e) (q (ReplayFast.packedGroup 6 0x1a8c3ed860304f20e1c2ad85ff092a110c22685d908922f4443989270661045e0c885790ca61ee49298023071a045c08881e3035a2d8c4d6886509d604047268bfa835b13c4272898d135604665018864822320ec0e58e3d022204644884117871a045c0e58e4d03c606b4272895796c64e745e141ad96c24e745e0415b92ae15e40118191094628145178533035a4032086c15b0219255e4a785790046064425186530f721e843ca8935140a14cc80689e110cd253e2bc80230946268a498cf7d1eb91f8e67f8a688af315e44988a5f0c76064432787b924a61f0c3aa873d0fc62a6a425c9eb09e6212a49cc07500e23c62498c57914be0a4c498863b004606446cf84a312f6042c56449318af218ec0c8864f0f72494c498895714bd24c601184a90af224c401184a3109633ca498c023094615e427784f31a4d212e2768d048b8f072c1c6829703e2005a2bcc5790952008a2bcc0230946171c4a7863b0322193c3db92110f721cf42bc8fad09da24e22bcc63b0322193c3db92110f721cf47d685788b8f212c01185c709461734058863b129e064432787c30eaa1edc90887b90e7a25ac7d684f5133e24c44e5496b8c76193c3db92111f5a2b32425c94f0b8e008c42584a312d612a4058865f103a192c342496b8c76064432787b924a6255c3db921112d63eb45d0496b9f5a4102425c96b129e064401184a9109525ae2e38023032218ec32787b924a6255c4b584a30952264a498c9311d9d228603a807104c1212e25188a1160a212a4c9cb9d09da2ea24b5c64f0f721e843ca893a929f008c254802309460c1a0e1c365038524ee2998e5113c241322e3c0230952008c251893b0b8e3e9249dc023094624ec27684f318f924ee5db8c889263078c6e548999e62226248bc64b0b71241e4c984e9132d20562ea8814910717242ba91848d9f0c443f9415b82b61b3a417c46d211a0cf2011c02314ea008c480882f0046064431d864d0f72494c52f907d12f520be441882f032218ec32687c30eaa1ee439e92530046297c3f1cdf7148a1f8c54448838046297c41781910c7619343dc92530c960bb401186e302020c04498482f9536008e0c8802314ee20bc3f9483d94de13b45364023907a008c0c8863b0c9a1ee446984f111f62ccc475483d804606444838191004620f424e8882920f18ec32687b924a62cbc48b48838c7619343dc9253035633944b4907d12d520f601181910c7619343dc92531079038629c87d8804703844418022912f0f2c7e791bb1bbe46e2441c5c71209008e07081911276008c3f940e19106171c07081910c7619343dc9253159a2aac53148838322220c5be87f306222d9a441c0e1032218ec32687b924a62aac6498bcd0fe51d6652c84ed14a90c1e54b84ed1525038624e8307133218ec0c8864d01c20c1c2e387b90e7a494c6fb86e303c604040e589070c960bb418088971ead0c1e24e80e1032218ec32687b924a6293c54b86e31bee13bc08081e303962a42070c0e10eb20c1c4a788828eb30c1c0c880e10c7619343dc92531626245a070c1910c7619343db921101c2286c3ac4aa9879a16ea50dc30701c2253e0c8863b0c9a1ee49298ac51556296a405cba106a713cc5cb4307893a0c1a070c353060e064431d864d0f721cf4929849d101618ec32687b90f421e54433904d0e7a494c0708b1486a70c1c4a7849d06a5253e0c883070c7619343dc879510ce0d9482681e30a661e8450d85350c7619343dc879515b612c456343078c9606441768307129d27d624f85ba929f06ac8b185bb0b660f341e5856d1f1a457c8ad915d00f610f41ec43078c960bb457e8b4907a61304183864b032216ec26089f508ae21f48ef894f08922aa25a4cafd032218ec32687b90e7a494c24f84111017202c4fac63b0c9a1ee43d0925312ae27d452d4afd83222bf21a9c35319152bf631d864d0f721e5450d87a1153227d457e4b33a4a6127459788d3223e23da597d07d155625c24b5c4f114b120f64788a4f20fa25aa405c83d165e2aac51d880b14fd2cbe518880b14992cae0e58e3d164b046c0898910907b23bc41e88e8963b072c71e811b022620ec4884999949a23ac4cc8a58962b42e452a4b1388d223dc83e8970960b18ec32687b90f2a413443387a10e7a494c070ce0f08d2038257ecac7093e2b6e54984f315212b1e548885b151d286e54c8e4f2099180e30187da835b13b40d649f9a01617f24f5ccf309de349a498c1910c7619343dc873d1261279e2248b32927327ac5a7490793ce202c4ea469781da3f12349cb25191a0c5c60c44cb88921f02264c4ed18f911a690787b70c760a4c50a4353832218ec32687b924a624e45558b7a860f064431d864d0f861d543dc873d06a612741e983071216202c497430783220c1c4fc8b1c860f20f4183924716910d4e0c8863b0c9a1ee439e894f120e12741a98afd10162dba1a9c1910c7619343e1875503663394198827d15f103860248e110a661b8c0f28e2706a6038434b86930e2e11a426484cb2086382c50d8271278d2aa62e38d4e94e70ed47f54a6999e613a468f4a2f96be2fcc81f8b0893eb3fcc2998e5113c3078c1b28534934f27844d384e9135527ce4fa89f2913f187c44f4a2b85fa414a513c0cf238d0e3e063838e91bb22bc46e4767805e1d9a457c53b115d) (ReplayFast.packedGroup 6 0x268a1a9cb0f0d3a2c4217bc0d914d2008c17f86830322274434e899481b30d4c4a280d914d21d9c01183010e564a6c1a9843b02be2aac3f5838300660e245d9846d03220c0439585cb0c9616e41808a2909de2aec55f86cf14f903661a9894515560d4c0c8863b0c9e1ee492980d91c9a0404371887c81b318ec32787bf0d461ee439e846d064a055c06c8ac71512275453e82f715052b1e9c98e1515e6087c5244aab86a610424ebcac309ce2b3a3cbc4ef14f90f565278a31149a275c531435394d218ec0c886310c9a1edc39983530b962aac011909710e21884033815f17660c149be8ef707aa3e2c2ee821d0dd21b9c19b879700de10a4187856d1d912aae5558353893a0d4a504ca5f0d3a298a1a9c1910c761934534802305fe1a0c3dc83530e7a494c37181010326055c8549393103228221a9ca5f152e1a741a940d9949a03645314ac182be2c948814ab5956a3d62514c63b0c8a3b7412d82791452342461d86cf1a0928a62ad86ef145211142ea8cd2956b13bc2728b308877172c29e8911011a10ea555ca690cbe172c318887100452a6e59f84ed16952a461c48a7287ab172c52f82ff032218c4341872f1406425c54880670c9e0c143db821d24220f5472c8b96952f1a745d04a918d3a2e9a534ca690f2129d627b896694e716b47ce4a69893a1a92093c209024d28be28d85fc9453335c2228d0882e705cc07f42d184ea0b424f3c5fd1f52279a50ec231012d286e59c8c851a26201468b496b982e2c5ca0c8fa88d27194c3db92110f7e1a8c3dc87a112d61a4a12cc55304b22442504ca6d159a28ec53f80f91591159e2dc856694071a0c8d449fd9b2e136c052425980ea09624fbc1db0429096641b807104b107860f0862c91af01d403880a91e450966007825883c3078446b49ed8702220a4f5d22f1b65278614c91d6939f01344e74945928a3f924cacbf509e62faa00bce47002d261e8a390f5028e3eaa4a2c4e509de2ad2226c44d09d613d4560493d84fa28ca495c5f70479114622884149093476453991ce8d8b1b148a2914a86db0db4424435f92560d7c2a147c1928a24f2266c03b0999083e67884e7041d195e3e08fbf0cad26162ed8fa88d271a4c647496b8fee3ea458c8b3d20aa2d0a221c5fd087e110a4b0c96109ea13ac59d44c9899231e24b0c98509ce261a404c4ed18b11e1607187848fd31fa47b183bf1011047e246811e92bb0dbc4b9439b92ba17544b0414392d6050c7b2411f823e0e6a43ccd8b082d1b167a8913d132a1b12434c7f709da3e8c4f08a0e8fef1fdc2ea88788b331664434447b803e00c403b847b0e891fde3fb8d38812f025c12d436d93d60db4697417d82fa34842758a0886e34a145e6830b061a2efa1b6c36d06e234324f5c36f06e233d2223d205088d279627584f119f127862ed8d509397174c4fb47c78f8e4d04259849a938b3fac8b18147221126c6315849a935b3d1c4fe868b1d6d255e32f866300ce462c4ab49978b76265a483d1fd120e406a4d0c5ed1341253e4a78bd6934312048f045718b7615c24ccc67d061e4df42f2499782ba1b524c9c40d0bc642ba4c6ccd9005e0fc24c1d179077245d24b5c9ed0292051c83d484f909e25ac1da83bf23cd213e8f28fef0772478a23ac84f08ea00ca3d4c6450f52126a4b9d16f1ffe051c8894675890219d2223ccb7088e33520a1c1431ee924fe27b896c927b24f4223893e92d73fc41d88ff4928b11242228944929f111c5ee46e192d63ec22b9cf6d129e1b847b74571877a04ca2b7c56f0ae215cc8ed456fa32e15bc8d0496ba32e0ee48cd47cf88ae09521cdc0530735121624287ce92af10643a2411f805e007c08f47cf9f763ed41d88fb6890b12141df83b9234512163e791a6800300e401b800084ab0954242494f877e0ed488a4935a0223f342df901a920f0ee49014877a3fa47e42df91b687831c2c38183b10e0d0ef61e0887707860ef47f048779fd60efc8e7482f93ca21da255c4ab105e3b847f348779fd6477c1dc91d890e711142248be882fb13d40be483f8ba628a2417d1b107623f823d4d38721b50f068ef8fe70782472a193c34b068a4fec19346a184fa28e231ec9111379180e1c9811b1c99178641d838d1389005e00b81ca8bbf1a8467e84e51a050a5e27784e909ee283200bc83b071a17248598d75009a005c14b8095015e035495b87a88af3241c27b89a0892b125427b9168892b260c2758b308297052c27a84eb173111364b984e712e1110e3ca87a110ce3ecc821432588da20bc1ad84e2844713ac11142c99d3e080c48a41e7a1fa22420d6cde9064a18f20add0bb107e1352086c579021a29d2011c579021a008c0d68c110a3205dc43b8bd3028206443bf87bf0f861a8c3aa81e7161e3ea490483670bc2177c0ad41e7821a079c73881011439079e0d6810d0af2008c5f584f3096a2fd20d6c579021a008c25189b682b7033c493410d804612a40864117961213b4585410f935a13ac5fd410d82b6253c2bc81910ca61ee49298117021a043c2768956821f2d7c9ce8bbe821b15e44a7815b022e24d40c88023021e26c426181770ca61ee439e9253028204342768a6e821b2c245af8bbf0592079c26a80df0219043e4d8893502820c040498f0d0cb606b40f881ef021e00ca0d6c93502ee194c3e187550f7e))) (q (ReplayFast.packedGroup 6 0x90453982e9004619c42d686470a7243341088791208e0b4a17bc08d0c9606b40c882e90a72008c31882ef05ee0c64208873b1b8a142c44f89131b9e10e422d84ab096d0c660c8808d035a008c318853905ee0e2418c873a87130ba42f843199b8a142c1ad83ed113e10e448942f78cee321c3f1868b04fa23cc35042e989521042112c8e5044906b60d6849f0632104212cc13b0a2d06b618c82e9011a192c3428397011a0c640c881ad2162096479d830b1a0106b60c882e90632008c04683890ece2264301891108da197c32987b724221efc35187b90f42494c3cf809b05220a6c726810107420a8c1e889cd0a6e06b417b43978b960c042dc84948713192c18c808d03220ba4342838906021cac67743898d26194c3df886909e632f435189e709910d8652f882d18d506b61b081ad102a31cc4e38c2e86c3297c27e8c1f1862287c58f4319893a1294174808d0322192c18c85cb19c2172c180923d095241bc1b0819886331a4c27984e70632321c33b8cff138e30e218cc4f30ca61edc90887bf0d461ee43d08473143625ac18c81ad20aa32021aec04b14390ba63c8849f0b3e02340c8835d0c96194c3db92110f7e1a8c4c78ec51e8e3adc4d682e909961f8444085d70502131444d83f286bb167c0c886530f7e1a8c4c78eb7102a3d1a191c9e513e50c6659a8c3d17260f6c63f42f795f626145c942d386fa18c446f850d10550236046849f05a50b5e3138b25091d0b4e04684a5082108ae3c388fe842f0c5c579420f8bb628b204dc393070618f2046c09b05fe023401181910c960b4c10b85cb19c20e4c1c182d7212e08ac038824511be0c6409d820f05ee0382107c6310b721b5419f820e863310ec0198bb308ea16e2115c5cb04c208ac2dc88ba85af172c6708383072618c432f87671e6211b421d89150ad5085e325809b05a60234011821705ae034c77280990236028a16bd3fb05fe459c0cc811324b9085e77a860305ae0e0c6708e7f1dea0c8c16b846d07061d9c301891120ca159c3238ce10cd2197c94582ff0c62085c8b384d9068a0b3424d42d78c06237c3c442178ece180c488846d0cbe18c419f91670aae159c3238475122a085c16b84d920c90bde03383370bb90b4e325809b011a09e40c882f70b96338418c82d282ab0b740aa43198b960bfc318872f1406009c18ac02502e90bde046827903220b4c046809b1b723974285851125060c92169c84b0d163e92115c5cb05fa098403a853902be191c31887eb0706237c9ed891d212e05d416941e1952e297a04dc08d04f2064432589ad093a023413c819113f61a2c4a3408d804618c404d85390c8e29a417f81e10b96096c131815f21220234162838327b6237c48e8f510456115c2b6879f061e1ba410e86e70dd61c2c037841d1d9108ae17f887105ee08c42a7909504550b1671d823083c3008c04d82c50a7218c432581e1062a338433181d708d60b343d443158046026c53482c5062a226411641e194d2008c04d82c5062a192c44c822d19c2198c334928b05fe191c29c8631068e0ad418e82bb03c108b61c983830c8e14e446f891d1ea22294116928b08e90c5617f86470a7218c44148f010cfa0ad418e82bb2516159433181e183c238b42388318858b29a417f864b058a3384334834b14d2192c011809b058a33841c4866305fe14e431888290cfa0bdc15a831d1c5a486c7e3873b24b90b1604d8a69004614e431883ad05fe191c18a82e5069619841ae8199058a43b21aecee5009e373c1cb835d21b50b1691e8e3b05fe191c0cc9167022a122c039925d11ca11e416284dd270e16521d6ca690c62008c04d8647075a48f417f88290cfa0bdc7e382b520de4a7c0cc804f1b45177e0938e4c8b3f12743c845658d0618c43398a03212e229223ac29b0df50b5e4d884748137192c16b82ff0136172c12d85b9219608c212ccf4b1a0221042ef409b85ae192c011809b0b3e0bfc2dc88990f960e4c2ab856504b21d9c7a58b8f1a0242c455a863705c1155e33183830726155c4de459f85fe1a0c4148f010cfa0ad415f82bb251616e424a859f0f97159c3138839091d167e33186310726155c0f0456b8b722eca16bc2d70d49125631885650c4219ca16bc49d013504de84b80668137192c01182d7092a026c2dc85f105fe04dc7d0820e892b026c01183ad8c960e2616e84c086c316e4670804f21ad0b5e04d89f0841f0b5c2b2409b8046026c414867d057e0af43f7867d060a19dc449820e864b167c4b1409b8c96008c19283890ce20bdc09083610ace186c31886630b96189c4cd85b90d0606441d6809b0a5a0d1c27d849702860c143e58904875b0644007849486c3192c19285670c360d846ea87ee87130c9448b856a864b008c318923d0f220bfc414867d05ee3f1c15a82bf20de4a7c4f18da285ef0b741d642d3866a0cfc1694155826e055206cc68305fe0c9a011ca6905ee008c4ca864b01b228a4498819101b2192c53482f700460bfc4ca8a290b96268c1eb8ac107120c944e8865302ae1ee439e8e150436096c13c855b10e6253a514c5cb0c62128c43889d585d617724cac19101b229a44ca89a300460bfc4e886530f72494c39e84d50202064c0ab89d509de2fac8ee8b0693ab30148ee8b0a93a32ef42778bc293472d742778b62932b127417bc0d905ee) (q (ReplayFast.packedGroup 6 0x4040d6836510ce494c52f84d5151106b604181e10a1a036493890f30862127c1f08181909a4afc3ed40eb8816277a073c9970e5d036632580e703c2020c25a82eb01b1039e0f080e70ca60d943dc879510ce297c24c8181163e06b458740e78106078478082e90a1a028c38781130202127c2a283d305fe05dc32987b90f7e1cf43d086a30636081c073843706c211a431d82290a66130c5818b7308a211242eb821f0a0227842ec855b1c1603ac13f8792840f1ee431b848b040d0c6e322846b0c6649ac9be831b08aa0f2218dd37d12250ba622f836506360ba222fc1e1093e15141e9864b0b62117c3258c0f010614340f084a30c9a1efc35180a302021ee410382ff0916039c7a082290cd2195c5da445fa68249ac22f82548917020c28682ff0baa1142174d2b510ce0ba42458b5288d3039c21b822909ca2e9a22ac28b0d190f261e4862c840f297c24c8207163d0d4e077906e8473144439141e1810614340f080930b9a39c48b380ef05fe192c2a2823906a5028697680a11dd6029211cce71012608cc194817704710d4e8648123003a439211cc2390b760b161e583cd24e108e60a0815322c6419c36980371fd507860f0835304720c143f9843709da0b1211cc1e101060d4c28682ff0a8a194c22885d5047111463dc879510ce0d943df86a30f42410c2fe85ff07a210fc13c84130cd20d1a162c2c516850d4e52f84950301045630c8802811f045404741e181061434325854503c2024c8b38353033e22ac0499167033e173478084d908a10d4e73886831cba114c2dd8997244a115477341e181061a0c17f832903c2194c3dc92530e7a126425b939d09960d4c1888fd883c3020c34182ff0c9615143ee8a5f03c20c9c44a846905d512de58f84b71645143609381e30f461432288c0311019143609381e31259132e26a86df0e6d06b63bf87b70e661ee439e8637062206b435e876f195110de21b8bae8993314c864417f8e2605fc0c944c5833e2352073c0e716c9125652f8729153511a625e83d28107020c0864165893a052a041c5a5010611a40b2863b0991059623481650106125426285331ca20d9432787b924a618343d982930993302427889b4898b11a404188d088d312740b2c083159a12540b284c508d213d453644c5810625fa24ac08312f2297c5168c1105263d3487384a312bd05960418164830340fc5ac40e7a07e2c42041c77f0106039c17e87bf14d2173442e408392f6020c2788adc8107297c4bd80e705fa29a42e6877f0f72494c34184f509d612543718181010602ac5644495930246bc5ff40e781ce0ca43bf87b724221ee431b84f509d6122c24a85331ca20d9425b88e31296443457b44b78efe1ee43ca904d0a661efc35187a115f21754345900303ca19ec2fe4495963e2d1c5878201167d122e3bf87b90f2a1ca452f8533209a11e631b85d50b85039e3bf87b90f2a1514073904d14be40fc4c4410f821e13c427289aa88eb1ee43e192530e7a1d540ad435d86ba43920d6c64f1ca214cc0d6443b9752254c50b907d180510de81f8b4e880f150423a422389ca088a179c43705e50e8608983a087b7046c4e44397883e14aa174c867256a359a0b6c293052a2992093c191024e05b464e8abe82db12740b641ad8f721edc1b2910c82db0e5c093c2e9035a08cc1948023024e101c0b684ef087505b63bf87b924a60f6c55b8a8309aa13a456e810102da2b3a203c77f0f6e48443df86a315b213bc68582d38baa28bc7b84127824e1dfc3dc873d24a60ba40d682fd0046192c34182d3080e1a7454444078d060bf426a810121a2064c0ab8737060a19f412991d30962265a169c683035a0bf4119832905a6101c279843a880f1a7456442d38d0606b417e802305a613cc11643db92422b0a093c6a5035a08cc194802307b61e440938923080e10ea238d04d187d049e23684b1024e1b142ef443b8efe1edc90887bf0d4618dc55d88351cb21a2c3fa85d513f1101e3bf87bf0d461ee43d086370e020fce29983191ca10f6e25a879085d30ba45cb88bd05d22e5c279849d17410ba6011864b1cd60ba452f8a530efe1ee43ca88670f4214cc3df83ad8d460c662ea85c085d3008c73381ad00462e441d682fd0d061a7452f42d38d3a342a116c69d1a5906b60d6822d05a60ba409a903f14910ba61698b97117a0b4c0d6822d093a202c09a903f06310b4e11681ad026a0b4c17487291472127409a872909de28fa174c87d093a0b4e0d68023026a0ba2116c023045a008c24e82d2875b13bc5d441ad832206b2147c5a5148106b60d68023045a0a3c11c439790322b321c4c42f0f090c6659c84f3168506b6011849d05d22b345248ae9157e29dc5318373035a0bde83f85ae85d30b4c174872916290ba651c84f314750b4e55c84f315890b1681f8ba0851f101c394887c84732924574903f14c508b656c84ef157106b65248ae91c1e298a046c2ff2351008e3258023011a06b411682390a721fac0af838311ae237c07088630bb908e60d68539045a057c2e58239011a02c471d90e5009e0b1404b825b010e0a3a120c3010e5508b612082e9035a090454881910ca61ee4929808d00460b4c32582ef051208b2174c49d128908b629c846b0c8e3cc448e822d052212742478457020212ac49b42d3894609060d682f70472) (ReplayFast.packedGroup 6 0x1064b88a55020a23da005c62100ae172c00588af1766158c1c38041264e1034187870b0bf61b52020c65f0c42186436a879d08024adc383870b08720edc2c584810625002e005804103de08c2020c00b27b6015c05b81710cca197c31286210c32188c1fa85cb046611a48b086e90dd6010c13186d902ea010420088c10e160b441894043a7b61bac03a865f07ea0094045840d048a019c10e870b061e107406882670bf20c4c46c87070e220d541ef831e801718843f686650cbe015c2e5800b04c2027418a8698801719942e5855f21c6002c021825f1ba2106421880d70175010e02b85cb0466010c2af8413011e3bac189408fa64e0882021d3272512019c0d3830f0dce087441180cd06261a342df842904da1baa005c5cb0abe015c05b81710cbe0fd405c8043005e35d484992b7264e069420988230e06069c18786e70e22087418987510d96002c066940307bd010e2e5855f21c6015c33286190c4607c4021932702be023c1a5834726a24a1a0afc6210c464a241b1408f8abe4c9c05c80ad21c602dc0b8808f02be067c6c79161034e0c3c1f787110e161b9c195888c833f02dc0b8855f264e50540afc0b90cbe12cc1c287070e061c2c373841f22ee0aba047c3f50a3214b48678707061e0fbc1e0870b0dce083420f890d0f89010e2af805707ea172c20c882306261b64383870322c2069c216804304e21e2c37340578c620c04049801f1ce236dc0778057244a0904270909f212a02e44ab82310bb1015e73883011b6e03bc039801f0126015c04786611ce20c046db80ef00e6024c318815f03e20e0432d90f31196215c755415f9ce20c046db80ef003e1f6c0cf87db060236dc0478661003e18c44fe90fc811f198473883011b6e03bc03986310c3a187c30d87ed011e23740af8655070e24a42dc40a5814a089c26e419fa76e4972047c08f1ce20c046db80ef00e6024c0f883810cb643cc42b925c811f39c41808db701de01cc00f809300af224442681f1276e196c92e401f811e15dc2af927121e610c40f78f010c62024c18085cb1ce236dc07781f10cb60b1492e8787213e02b40cf8823091604c415681bb0c4a007c388805705b5023e2bb8f010c62024c18085cb1122159c7388db701de081c04789110ad20e1c1c0802700661cbc45a81dd0b72274c92e899310ae1052103c3010126081c2cf85c08aef3c0445783010b6a39c40778db68a5739c408084d50e4e494c9a2874f119a32a2264cae323c10306063892680af13ec15d868305fe0b7c33e8e5d01ae36e42dd8233103a09043738067280608c434f8f6700ae487c1fa87030db2010c06044698c6215a4331862c87d711a44378948874f1a2445683a70a5607e21d3c4c903e9018e2af8394808b13641f540138c7215ec2cd4005885a15dc03180450026001490083a68d271a4c37d83bb076e3e5a37dd17307863e4a32ccd7b075647442bb91948bef22b40f94589a7c6035c20a4299a7c6066213ad3fb068d084e14a82991495007e2ee865f0e02084c37d801f0c421864017803104ea05d447287070b2a0f0438183b30e0909d610986eb062609d437d8031061e17dc10e82310852069c32c933d038e16fc93182330b1117de18986210c32007c017803111ca16541e085f70e0b36ec36a42138062084a37dc0310426197c37d8701a6fa4bb46e78fdb00cd1bee31086190626165424046d38c9627b401146c583c63d8443246c39c7a1f940f1859720bd0c36149830d1f911aee0f181268d53087c3a484d48d4f04d439446a583221a2a2f8c5f11531056e3aa87310e86056a350cb8b273a30d20f8c1f103de00ca000c00100bd1a4e4c18f9a8cf701bc212931887630ffc1bbc3b10d761d74988834f07b20ddc2b687048cef1e8c496459997ee13b460345298ba6166212bc6831c49013602686a91caa095c294442b81860fe21fbc41d07ee1df2097d2d3257210ac905812e8ce300f402f87c9018e453a334c8d309ea23da104c209023a237c3534657871a461231ed19708564672301c135242d17c613e8a408bb3365c42645c591d209f4478426d838e09b42c445c386021b0a2e0c5cb21c916d6865803303e2237212cc64911be096401945af8b9607c41c98ce08b3f172c29e81ef0ad115ae32f88b488bf192422f4567871a2b022b2c29d1035146e68d851b1101044608880228aa711b42a945578efe1ee43d0873d1f02175427d85c48aa7197c3198e731eb515064dc82d68a6f154c16b452ba12a3f1a270c5c909c1042e511810b1761039e0738a488a2f176c6b1410b821634c2286c28902ba16ec8c1450195be13c44be44b79a6e13b46aa449595be13b4565449393ae1394803412d8b1e04b4445448b90f2115a234ca5f03d2291221bc43711d10b3624982cc88bf0a7486e445591960fc2228c6690ce20d2a1a2c11b0f1e123a191cd5909da34ea18ec2ff063a0d12047c2ff011d025e76c8096852f0a5c19144439a32356221bc1e911d50f865a784ed16850f267eb8bae86c3175452f435380ea01c412f431b8b6a4f6c86642e980e601d403891b304c109fe2ea8442842f494c39e84ca840f024c1808e7106a606520f0c0d9021906b61ab819881cf2bbc10b8a8c81b31694041864b0a8a14340f0863301b217340d684b101cd06b6286808301b2194c3dc87951ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x2be24b838f21ed003600680a7a33a018c8cd851f229100368ce800d20b2029605380a52331029e7d8803700c6466c210808102b2018c8cd80af07ea0ffc05c400da32e4674006919d23320d54069919100c6466c2108081017a029c8c792b307f1029e8cc80632336029c9ef8fb1099a45ea053c35500c6466c21080811bfd0036069919100c6466c2108081017a003435586b525721cd4053844f0bf20d341fa81fd23410036069919100c6466c2108081017a02bc744800d089e17ec2fc83f5233e468445181fd09ae160423d40b99eee4652053c08100c6466c21083a4801b4524031919b084202043bb87732622029c32e800c814f034c8c880af04ca463c05383ed006208c2053cfb100c6466c204807b232902967d8803700c6466c210808107f60562047c3bf1f61020603186e080d3018c8cd80af07ea0fec7bb919880c7035482c8fb1014a03fc052914901aa416406b9191017a1aac35693530d72023c05c90ad01d20ebc7d8803700d2465c403863d07761234029890d0856467c8c9918f00c645ec23380a707ea05dc0bd923d1d8244b2031c0630abe0fd40fb8233010103a67d880370a4a465c40383bb00a6467c1d183f508ce02048bd8233046e157c0fb918e81731ac437b86ad0d72060c6a386fe811f465c35592d3014a023c8d080b9084a18f48cc8525092e43dc9ec818b225902e635592b9074a35ec89a834d232a466420081fc814b3ec406a9059006e01a48a480d7232202b40548e891d1605042848149011642b40768497232e18f405c80a50d564d4c95c890d085635ec1d29193231e46541a682cd03be014c01940b99f6245242848141029242b4076851d100d029605e8060811f3ec406a9059006e02f404780b9233a201c052805f01cf125c28440b9811e035c8c885d101aa416421787b52622201c32c9196814b1aac06b919104d6035482c8069017a1d5c2169196813b125c87b408fa32e10b406b919104d63ec406a9059006e01a48a480bd015a1ed49a992df00ba0504284808b215a04ec28e408ba2923ec4284814904ba42b2021ce031c0219ca00fc53301260e7c21f812c800f05841ac801f008605dc63b8307061609f4196874f0ea61d3438c873d0f421a8c90880b9043e17547258f5502d208fc743860101d2001a021c4110086023c0458135003e1d6481f81168087022c073853906b2124c31883d705fe007c119804324c622b447040438926039c29c88a70b9218c404583d7011e15a436980428117023c0c88493003e02940c0808b02d6155c04e4181803e023c31d864f0f721cf40b080f9030102960cf808f032202945079069136d067e05c85d5013a05840c0c08f07920d6417f801f0c760b82073c08f01ce05840fd913b18ed039e41e808f026a007c119816103f618e432787b90f7e1edc3d086a32422039c18b851b15b905c610f8168811f023c3ac416b96c613b45af408f811e12541ac84930cbe18c417f86810d921042047c08f022d05a62ea82f5059e1d0c302819e822f250c562408f86b20bfc249865f011e1fec24a408f892a007c0f48161052a02e410f808f060a319a047c01f043e124c0f4811704f2075c04787f90e5a055c3b190011c15058654184ed14fd045e14a801f03d2058411e40b9959213b456e40a5989613b462d408f803e07a416f939d1c1e022e5df84ed1785007e24983590172022c20884ff07ae007c30a8667011e0b740c080930b9a0bfc1428db7219205a405283e324d9023e04985cd05fe0c749618513121d007e1eb83590172022c32f841109fe024c00f82ff011e189c314861b03ce48bc118884d22ce02940b588ad05923702047c4110a260d6404584ff0822173404980b90cbe05c41eb808f003e045c32485eb121e21349ed89130fbe21a4264417185ba0cfc2e140b981160d6420884ff003e045c05c8a0701b20c8a05cc117011602e406c85990c7e12dc1d4831102e2055c9c98743033f1f4c72c417186b2104427f808b05fe36da05cc08b06b2104427f801f022e353450281910c6e19343dc873d0172202462440b985fe02e49c9411789fe1044045856b0925022e04584108143065c10d8c648117028424a81a50142022c0cf81170376045c18383590fb609e40b841a581422b7c050808b034a3074644819f022e2de4650927b090620b20d2ca830142069404541bb83c619da0d2c359022e06ec0d28bae83770c043bf830b0f721f0c39e87551b6e0754196419f86b2015c08b8d4d033e31640dd8ba883ab09e40ab82f9109906ee1ac81a592aa20b20cfc4ed06b2015c6a681171ce23124080882d173905c62ad815f8a424f0208bc1910929033626a8727268a0a54180889104360bec05cc1571b6d022e05080b901162ca41f0830b019a045c30185d515350336154810c81732d042768b4c814313fc1ac849308220f5c05c80570d1214440508033060222b2050c3590822015c1eb80b90a220284317801d03aa238441e40b98cbe18bc2e68301017102861ac84110cbe18bc2e68301014202e644887db1b6e3b549db87fd0b12136c32081e681430d641eb80570602144434480a1115a00ca050c3590142078c54181d1109a09e41838c5714b102862768a7f060e13b4154837106b214ac52a409d97f213b4604408f81420602045cb1909da2c6a021c39111c1) (q (ReplayFast.packedGroup 6 0x127c003400f906e01c403a8ef5001e2182023c28b08a100fe24f8037894a001a006c5db0baa2baa001c4a7000d00068a48003008e466c28f80cf00024664213806f006e42b402c800d124e05dc0bc912d008e466c06780012332000c213806f006e42b402c8dd5245643da006c05d21ee003402391970dc200048cc83552622011c3f8919a801b011c01f9059009a465402780710006466c28f80cf09f6000401b90ad00b2003437a81b9037a05dc0bc827b012a44b48c88245049a03d444782251e1e137202ec0470006466c28f80cf00b2003402e919100be4bec37a92f280bf00dc87c90ac80bb00dc85680dd0006011c8cd851f019e016413d87fe809b011c001919b0a3e00048cc805901023ec2023c04d232e201c0238001233201e494b867a808f027c01b90ad009a46540238001233201647d89197100e01aa026c037215a013487b90f924661ac402e8fb0809b01fc896804d09861e1a026d19700fe44b404380012332017c7d880c7075e0134001842700de016406092ad0a32376c3dd83f508ad021e07a819b00e600dc00680bb086a4684135827704e246448c9918f1b2e3b0417f829880ff3ec401b90ad0002466400184d30c69017e7d88001233200dc85680590072031c02f86ab257202a2026c037215a05dc0c1877920b1000e00186e1233a013400684331211000e001919c807f00dc8568183007d01e60638fb08007465c0009199006e000c856404da32e00048cc8037215a0ebc001c497226a01e487b40018006000482c4003809a10140014079a46a43e2026c0870007466c001919500b201e4355804c80f3000c8ca92b9055e465a000c0791f6202fc7d88003232a00dc8568059232e201c00086ab25724b4c6bd863d102e0272001c00300fe4162035d22100bd00fe8cd8037215a00fc02c8fb100d646641fd86e1015901ae03f919b232a01643ad8fb080071024027835b00b23a0c0018e530946487c0454003a32e013c204800d1c0a3b941ad8037215a01641d783c70796127c7d8919b233e0e7401c80cb083e432c02f80030d564ae4057806b21ee125c827407f80fe466c2008087810e452203fcfb1011e465c05790f7092e46748a48037215a060c28f807e815f0e3c8a4408f887e1b82043cfb1010e465c01b90ad018e02bc35586b125721bdc05a817703064164897877909b24654403808e816b10c4006845d00b214640dc40af818e00dc856803908620164006805f075e116a043c037215a016489680df02f23ec401c80c7015e1bd437993532596017c0b18087100d02be8cb8fb1018e00dc8568039225a05e42188059001a06e428c8459075e0f1c02f91950d564ae496980af27b235ec87b81a30c7902be0068924810f130c91340818f9236fc1fb4037810e00dc2548080809b1f247d84037806e46548a4808702ee146402c8fb1007a031c0dc86f526a6201c02f4037806e41648a4818f009605dc04380af1f62146402c8e891d16031c0dc86f50dee4d4c026917b016a46441218440809b1e9c2068e891d164b1c124804d2322463c31e87cc815f45240bb80870a3201648cd80cf03721bd49a98fb10dc250ca01bc087015e465401b912d01de12a428e407f817e01646a48798806f45247d88037017e02bc8ca808702ee146402c871f0dea1bcc9a992fb0d721e6403f83af07ea01642a7814f27b243da057c0af017e3ec2057c08706ca05dc28c80591f6245240dc86f526a6201c3cc40ad8f3202fc6c2408f8c7a35ea043c087000d022e3e0919a810f022c8cd80ad0116466c2469195011e11f402c8fb1007a021c3e440ad891a0ff48ca408b8116127c22b40a9a26a465a052c23b02e5022e1fa847d091a46547d89149100e031c01e805900be021e8cb86ad0dfa0dd2040c49d024101ae8cb913507564664165856e80b301648a440699de208e2031c0ed0a3901667d880e70c7a465c0a490ad0a1203b406381410a3a46544038058801b02a4056800d0c3e452403490591f62021c0bb80630282052404590ad00960822031c06920b23ec40699191015e46748a480632336147c0528421001a020405e80ad28661aac35886f71d5606f4896827b00d5021e034905901a646447d880af233a018c8cd8421010202f405c86f50dee4d4c3e685fb231e467c043867122da017c8ca917b006a157c12481f6810f003403490591f62034c8c88063233602bc8ce8421229202e437b87cd231e077407480f702820524856804b045e021c08e40b980d2416407480d3232202bc8ce914900c6466c28f800d017a02b451381b9065605048c982c7011501a6057919d2292018c8cd851f0842020405e8069089e1dd435c80b900fe00dc7d840b981f642b48a480a5015a05dc0bd80b880d3018c8cd83ff00d2465207dc063233602bc8ce91490a3e108404080bd007e060c08b919500d23fec03f40a7a7a2370a052c0af001a18ac26184df014a05dc00680ad01f5029605280af014d029607f9059015e02948ce411787fe3fec3b840ff80c6466c057919d0842003405e80ad01a646448a4851f01d203fc8c9832b144e1bc43c1850281ff03dc163813f0a0605043a386f9037103a6031919b015e46748a4851f017a14240dc86f526a63ec40409432815f45247d88063233602bc8cb40b982de44b2006c063233600348cb8fb12292) (ReplayFast.packedGroup 6 0x192423586330946123c0348091024e066a048c071012211ac029848f053a18cc312864900d2128c0bb849d03160ae41778da10652181c2dd815d088e09548bc918d202a06dc88e40918946014c24e85df052d01c62518053053a0a6c314846b0b9a438c04880a300660474832827307ca060a029c29d0536189402988e5033e01c4019809b06fe0dec24e81a30942144409384570b76062c223815d05720adc15a901523fe47a48fd9179223a46ac063806f084a051c74a41a38942014c14d829d033e01c40198625013612741bd84a306fe066e177818b88ae16ec417819b0315067e24e829b00a602c42468199033e068c722846f1de2237a0d1c29b053a014c47286290c9202c424681990a2a0a5a0cfd0e50b9a29a2029c29b01620244029804f033229a2048c0b108d61734048824700a243920cdc59d1ff24e1c44f418f8b760ef20c5c0090b6226820c2c2e50d09060e14e81c120d649720c0c127088e115c80a90e1010205248bc403f8942128c24e82ef0bba00fc53440b78a8e000a01fc0b10d0a02aa014c0290aca04ec324829d05b6128405b8633007e11dc0c0808b0b0906060ae814282f7241c073402980521a420bcc4f112ed00a634a829d005a00a40178477003612b42be86310bba022c12c417387160df446f86310b5a14e43af416f8762370a0b5c1cf0d8105a617b8e0e82c7102c22b416189aa2a0a0afc46d1c9a1c542714143828602020aac0e703561a4a0a7c8b914bd041e1888f9081f3146400340418082041c08489648103241404084a102a1020648088eb11ee13cc47a814f11fa19a40a8862f000e19fc477829509ce23e432f922501020a8439393450e5a1d2c474904d118e03e42cb88f10c8623b20a8c14f11fa240c4828637249e1ee43ca87a102a223dc33484f311ea24040c88677127602020a8c903120a493c3df86a30f721e54475814f11fa127c07385a90f460204480885b11ea173413f414f829e127447b815109e623d20a8c90102a2240c0a7890525ee1a947e1866904f20c1402b867d0b890546253814f800e1284481800711f605440f1814f09de23d20a7c903000e23ac0aa87b924a6053a0acc1e30202072c01141558ca2194c31d813511d9054601186570dba127c2dc414f8d1e0e3424f828c827f16942fe412d8a7227da08bc83b0b8d03fe18082e881f7266441440e781f6027c07340fb894e039e07d8aa1127e294408b81e301f62a845568aaf032203fc41887a309e613a40018aa3154a04643b38ab107061a940f880e6822f03ec5508aad155e064407f810d0046000c55885330c6e03d472887b90f7e1e841d640ff94a22abc07d812703c629ec0c8905f156103ee07d80ff022e0bf402b800b12da095c2788aa6822f2abc51b819114a22abc81f8003022e2a9c00384e5071a2a9444181e30231045e07f8a51155e40fc0018ab10c62172453d868314a213f482f810103c6072c55184f509ce25b40468aa481ff2abc0c88a51155e2ac43bf8a8f01fe25b423a8a7a81ff2ac407f805701f503fe55780e703221a2c55640fb800615145588aaf02ba04cc3bf87b90f7e1a8c52886a7146e173413f8aac8017198400540f7a73a443c0f1852f015103d609a877e800703ec07a800319b903d666f863701ee2f7c09a80fb197e03d46388b87185a13f4410810102aa250207dc49d19a2337c07b8bdf0942337431b81350c9e1edc90887bf0d460b4c66d40f781f6334415483d301ed03ee28c800705520f4c2508cdc81eb03ec07a8c2c81f704cc04f84a7026503d666d80f519be175402e80f7894e337207accd1170e337c6168295061613c44f484ef196614ac596817119b503b6188817081d304d432940e7908a2a3a006c00d0681030625d8006817f174c5ab40b99b4a02d678883b51e0502be05f8eaf0bcd02b60628083110902a671e802281431284001409f8942001a04ec05122d5025605985f4811f15bc225408b8c6236aa043c4af15d1018e0a78062810310dc47e407fa2e2462200fc5d50b9a007a03cc7e5071a20ec16b406b8baa1dea025c04b01de062408e405f8602024c050889080bb0c2c3014059851207d402c805f00ba01e403f903f00d609f4527407f80f2017402c805f0f4628c203cc05d00b2017c727807904fa01fc3b486530f72129424e879507d628ea03fc5191c9e01e413e805d00be01342dd84ed1476128c17784370366458a03cc05900be156c727828900f2057c3b44079894a12a42dd82ef237d01762f8805900be0a2432987c30eaa01e4727833100ba16cc8df82ef05ce054c0a88141055201fa02ec5f100b2017c32987c30eaa01e47278331051215b402e82ef237e16ec1e583cd075e46e48dd91bd1f9e012439c834f07b2107c82e8761112e1bf40a4814706f242dc87d847d0d2d01762f8805f051201748df84ad0b7501760a085f100b2017c32987c30eaa01e4727833105120b9c154805d0b76054c0a8807fa17e43fc7ee82e3018e4bec37a855b030a14840dc405d875e050432987c30eaa0cc410287bf0d461ee438c855b0bfe1484211827700fe3924067805c80ff033c42f805d80ba1b3203cc5f103ea0a24035d17f255e143202fc19100b10176493873509ee113a02cc6d103ea45c4144850d22fe0bbc25e828903ea1b448b8917f05de143425c8006809b))) (q (ReplayFast.packedGroup 6 0xc60b08a588053127c24e8456803300a40588019032500ae23085d50c0a222a00cc48d093e128c01584a1000618cc018832124d64d0400c81310b9600ca018c48d093a127c25184a1000600c400c85cd0b96115c019c13305d6063a00cc02b005228ac246849d0162127c2358345022612840018633007e115c01980190fb2013c14f833f0b3e15c200cc2030a720062019c49f093a12340148a2b007e115c05884a308d60d1408984a1000604a42dc8033122204cc17583bc8067000c094848d0942127c0198133093e12742468029145600fc22b84a10b720952019c02b0226128423580b100520d1424f80030c66167c2b18033053e3ff42dc404f800602c423586330c8a1f6414f81d3134900fe049848b24e100c6246849d093e128c08084a100060bb40868c1323863f7c01883b5238900c60408c7519d633545f0830d171100ae01484a3000611ac24e865f0c321f1c0338273131900a625080290312044c08d8073093e000c2358633005600c432282030bba1f6414f81d31db2079c43f85cb0266253401f818e806300c401f802b0946000c850849f00a6013a01fc49d005600a40c48113093e000c05885e308ae00fc92f80ab27320612029c49f006216e401583bc809f17b433a8080807f035c22b85cd091500c624680288057128c00182ea8053128c00190a10942128c00182eb1eae0202004d3eb04c5000e24f863308d619240298071000600a4250802b001216dc36a402b8a2227aa014c0290c661924001846b245e01c468e81f88053000c250807108d600a432f86210c92177401582bb05820862015c5bb0b2100a6310864908d6123c2ee8dfd18aa1642001c4a3093e11ac018848f0006023c0158031093a01c4250805308d618cc01f8029024e265c3cf858702ba111c02784570582477a027c5930c0e438480a911d240605141cd4029805600fc108808f000602c40188071094211ac31985cd048e11bc4508033027601a402782bb012600a2034c5cd00a602c431985dd05aa02ac19a82310cd500fe015808f000601c425080b100a600c424e864908d618cc01f85cd048e228403485dd08be092a034c0b10b9a2284324899706662704125404f84c6265c19f403f82ba0602001c08f00e212840298031093a11ac01f86630b9a1e7c24781630a5e0d94177815d23be111c32987b90f2a20bc2a48002807f1284018849d051a02c4015805300e21284235863300d2098c02780910cc23a7c1cc87db007d0246610867280d302c4038863300d21c5404881750ce502460158071009e023c029849d08d618cc3308e9f07321034049815480d3023c015831b10fd00ae03884a10b6e00c424e807100a61924058846b0c6601a42e680a308de02443cf80ab0a863b640ed887f04b622442068155067e0cec015409180e2128400486d480d300c403884a100a61924235863300121b543cf835f091d00c601885cd0cc601c4029846b0c6601a474f8f37093a115c047825501cd01a60388031094217342d880e7093a0d5c3e7403180d202c403884a100a61924235863301221e7c018809503b2150c2bf815d012e0b54118818d04b5025e15d89c501010256034864900a60b6c048879f222202c431983390ce500c602980910f3e01a40588633006214fc3398095222219240298096812b0244029879f0a7e00c410a409180e212844cb4069891a01c4250808f00d218842ee86d5058243340044069812204ec32480b108d618cc034882513220472034c06906b90246047849d027602c445080710942014c23586330236125c048809501360b24879800908ae09542f6848102f5026e2ee927500cd025603880530c9218cc04a809303da11541e086e90e0602dc36a409581621e1c0ca4091823604f409d807100a6192423586330cbe24744e984dd067a370445b8ed910fd023e03884a10b7501c6038849f094602442e580b11142023c09d809b0129023e058805300e21e7c251808f0a7a11ac0458649103a025e10a833905b502562508ce08123014c038879f0ab2023c23584a101620254048848e812b15642e5863305ae06341a94091811e1284177805300e211ac04585cb0c9218cc0a683331da20b6a047c49f00e202c4319805308d6022c3cf853d0a76172c25085af011e096494c8938811f18cc029846b00e2022c3cf853d0a7612842dc85af04b204b479888b1012a023a038c5dd012212742518053012e019c15d82bd0552087403886e50dd605d40379377061e17a499e826701c64bac2f2841b0be5025e048849f0016197c2e584a107e216e445f4091893a128c24f86210016197c25080530c9211ac2b685dd01223ef43a2849b08720b042ca40918bba0aa4033821d057a0aec38d86e50dd60c3c133807124ae4ddc2cf85e904621a6c0e381a680e3177403382bb0dd6087438d830f04ce0af4372806f0cbe0aa436d80dd267a4bac2f2842705b21c42034c01d012d014e250806900a618a42e58569093e158c2dc856d0946165c0f18071093a0a44235848f02020244063844702720a9439686a31f3234542778d548273405c52c40c78ca61ee492982a514b2297c7bf806a8123115c14884430ca61ee43df92530d461a8415284ab0fd2296452f88eb05720adc15a81b10bae15cc2428139109d01a6250849f00e2014c24e829d0c4a) (q (ReplayFast.packedGroup 6 0x18c411981f5001a3b4c73d82351d7100260318049000a01d4024808f007a018c002807d0011023e00286310c5e0ebc2dd925080fb18c40fa856d00fa160c7928f11210e39ea03ec62f0c62016419481f50ada01f42fc8e7d00761ebc789407d9e4e3c2c73a826b007644ac35586b325721c948ab80c31e2e3bfc6e640098c5e18c401e81f500c601242b6800500fa160c2dd8009075e0244785407da4a20f3c0734009801215b431886130c2218bc2c585bb075e17e478980b31e0900f60318049000a00f403acda50b0636a42fc8d9c807b018c0248005007a3c2c78885830bf23c4a01ec063009215b4002800d0cde19b401e85831e4a494407383cf00ea098c73d8eff007644ac03e8f1c807b018c2b680050c62184c308862f0b1616ec1d7808f01220294782803d01670f649f386b5225502962fc8062812300349228f271dfa09ac05b408f801a19bc336807504c63bfc0478e751e2e00ec4f7912a811f17e473e8f1f007644ac03ec43d1c41018e006800500923b4c7638ecd00c639940068d87007600147668ec70772039c065856d07963b0c6f983d880c70034318862f00ea0fa40b581f51d8600d46de823302dd012600680491b0e001476683c301ce165c2b68ec7079e0f0c00680751cca1ec420f923a8093165c2b68005009217ec78583bb01ce0f3c031807580aa0fa2031c00d248a18c4337862f0cda39d401d8df91e2e3bfc6e6826304760a3c8b84049800a17ec6ce4005904600142cb86310c261844317858b15c50016002800d00c60ebc1e383cd00123c0c6d28ed31e2244ac35592b90a0e35ec2b6804880c7039c00286310c5e01d42dd8e7b0166003476986310c660e54206806307ea02946e940758c6218bc2dd8da4809310b42128f2f09ae3c72004c0bb1b2201246be40058012001405a8633008712f40034005800a165c03a86310c26184403e8043011e16446fe80e51bad023e8f58004808701d4002807d016a165c1d786310c26184402180911ae101f62cb800d0c62184c30886670c5e18cc571808f0b224b5c00882ee808701f405c80431be102e62cb86310c261844048cdfd0b2247aa03ec62f05d602040a2807d001a18c43178df51bce378c35592b90a0e15b4571407d826a165c31886130c2218bc6fe859115da024448c4043828a0202002c0b5075e01d433786670cda02e405e8f031e2200f41a7807d0086001471180c901cb0034318866f0cda073c160914301b721b40fa40c9801a3b4c0648f110c2618442c88ea104de3cbc048c4350be901f60068ed3019218c43198dfd02a602440908ea11d6208cc0bb912b01b61ab446186b91d7201f41248dd2800b003476980c9028a299c35592d3000a0aa492040059e22039400286871d4100160a2800d1da6032453386ab025e3cac0028d6f1e5d039630986112796164205ec3cd016902e605a83cd1b4902d60739229017101d603a8edb0013015400686310cde18cc33681f50a2237941ce840d001101d6318862f00ea2aa477340758c5e18c40ae863300ea114c0c88ae715960dcc55e40b3816602d205dc03d007639b205cc0b9016702cc1288d9481670ecc1dd8d9080c719bc333866d1b4a396c0a481470086018c711403798da1754634400d801a18cc01b400d8c6218bc2dd815d01ce003430980e51046494203bc4a9000d0036318862f0b6618bc3188ae3001a18bc2f683dd1e5d01d63198006801b06442f68f2f00ea00340c885ed1e5e18c403b89cb1ab501de0c8821b0c6617b479787f704f219b40f080e90f721e543d08aeb10ce4954705836501760f449f1841680eb18cc0c885ed1e5e1fdc03a82790c623ae403b80b314be356c6b38f530c6e395c5a9843f09e613d46888a25112214c493840b38c62272c31987f70322078407487b90f2a495405d80b3032216f40f080e90f721e542a581e310ce0d943d0853516aa20cc57f40bb8d4a344a059c4f5107d01de2e981911d7218c428b81e101d21ee43ca84f309ea02f405980bb0a2601da05dc5db1a2d02ce05d80b301a6374a05ec4f5041e17ac03b40b384e202ec05e87a50dad01de27385db1a9501d6319807500ee02cc41b8f091d723c742f78f2f0b7e22a427388b2826709f47b441319efe2962096cecf02b208a2095c30b0995026e00586830482239c33e89cf0135030e061823b050501fe0fa807e82530934093411b978a41f44e140ab8156243a088ca5d273a2a1a07fc5d51a3d03d622084aa809f0424027400b80164a62071c27d0d16297a06ec173103d035e5458a85007e28ca063c2ff0e5e064c84a85f6809f013c49340b7809e1c22058c04f261902b6027812a802b013c00a40ab9de203fa04dc5cb001604da04bca95147902560118f8f0bc202a2048c7bd1d61023e0628135015901ce3419167098a0c92038c09321a101be49586a880d3040402f404b90b2149c025833c80a7186431086d50f0206442c683dd062500b63c393db0462185c016909f05b5013e027806900a618ec31b887a80a7013c029865080db078c0884069809e03a4029c7b900a61e84036806f1c5e2152029c7b90e7a297c3578886809f013c2538850809f027c037806d119e21ac46488890d5e1db43a0403f807e08cc0f08135095e19da01fc1e1026a1a9c07a87bf0f6e1a8c9088a5905a6297a019c64b00b1) (ReplayFast.packedGroup 6 0x155c605406b80e201ac3db924e80d701ac48f820100e101ae08d808080cb064406c87d71b3e35e45868c0b0c1611e2030c4a300ed017e03080d900be0154073806500e2493c03587b924a610ea038cc0d1446059c4ad406b81b2493c3df86a309e216ac2248f991441018602f806100cb128c02f800680c3192c00c84c080bf017c0c8806100c61a0c17e80650202066496081290cfa0c149a0855509f6116c296406580be0644030877f0f72494c031805501b213f45e286bb164d018e000868305fa17340389225012609cc5018991212a07e4872406180be064402a80d901ce303431d864f0f72494c0308d0f136601c2030c0d9181a18ec0c8864f0f720bf42228e5704f219f4182821718c5017e02a80d90322017c6068a23052618ec6cf8105021612d44ad405f8002015402f82fd14d2173450184eb0011017e0c880d9135e2884149877f0f721edc9088a6900021cf431b82fd0b9a280c4e1800920d2204418891870b7a134202ac0d914b501265ce86e317e5001600280e6807716840734009814201540048ad500760124086400995a22b5456b86370076017c08680e90f7e1a8c3dc87a10322002403083f31719018602f8a5e80132b5456b86370076017c02a810d01d21ee43d087950322002449d8a5e80bf2b4c01d8ad515ae017c60d81910d160a04568805515aa064456b868b0076043407487b724221efc3518f991ee2108411987b90f421e8c0f288270685017e56a8ad70c6e00ec00480550602043407487bf0d461ee43d0873d24a606449ce84d50256078c0808c971932017c1f98c7a80ab00ec04b8ad515ae1a94569404995aa03a43dc92530012015c01181e314ae4e74540403b95aa00ec06c8ad7009228f43538a5680932b5401d8ad700122b4c01ec0d901d21ee43ca8135209a007c35d403b95a22a0456a8ad70322002417f803b0d061a74569403b95aa2b5c0c880090076417c0f18095000d00ee52f8ad515ae06443bf87b724221efc35182d3159d00e63bf87b90e7a13f436f91dc806718fc1888811272619e41c482b2803b2554066400980121132009c5450065002624e8008801b06448e681ca8013002479c801309e2003400984f1137e121c56b401394b200245418c95141a2b5c0098bfb061611d40d480e912a203046a1401395ae056c3e98fad1a81003604f8a1280130024050800d01d22b5c3dc87b70c6e494c009801d007200ec5068b450d4e13dc69e8cf9000e0e3430680f7150500ee24e844c8073004c0b28a588017002c534401d8012000c226401380120284006813515ae146402680e7089201ac7a4400d82fa12745d1400981422b54009800d001200742bc89a7006b0644096401d822e002c08081911a8a08a40874009800e002c004401395ae18dc009801d029626a41498e0d0fa23114076810701fe13d4508401d92c2004e006849d0322004c0968d44802726ac2788bfa801b020c5684009892233b427b8a00800b16842d58aec80030024002800d0c6218bc009856d007600046c38ea71d0a49143d692cf0d5600741d784030b763b4a00ec00d0c6218cc6da806100ca399401a803902821a240918de6800318bc01d80130ada0024002800d0c6219bc336803d03ea1a24119886d003a06fc02a924500023a6c133921526be4b3c39086ab05060ca403183af080616ec7924001801a4914336866f0c6207d443681bf003a08cc344856d0c6601d400083290092018403280390282048c6f083971be9012635586b3259e1c9490a828304ca3a02000c07501ce18bc336800d0cde18c40fa886d037e007412f85110d1215b403186ab259e485400091f5009101d6318862f075e16ec35b40638c66018403280390282048c6f54055807619b4006866f0c6200f40fa886d037e097c31780130ada00240028d9d1b0217ec90a8da50e1a16ec9f383af00e901261d7856d00923a3c3e486ab25720f6474940498c6218cc77f92a91d263a5c0498e21024a4f9c6f086b514cd00ee01d93df000a07446f2805500a200d431881f50466004c004862f0092018c6ce8d6d1b2217ec6e183ff1b4a0ddc6ca40638cda1064318863300c6373477e8dfb06920ebc0c380ae80c715b40318e8f072e3be2031c56d00f61aac35692b90d720f646e18dc6809300347668d871b7a3b0c053807a8077003401e8e651b0e00ec0028ecd002615b43d78ec6807b18bc00480130ada001400686310cde19b402480631b3a36042fd921d1b4a1c342dd803d27ce0ebc13180759b2a455c1ec8d9880c7004c3178009009215b4002800d0c6219bc336924500c63a6c2fd8ea10b7600f41d782631d2636d435592b91c420f6474b8eff1d1d018e009862f009200ec2b68631243a4b3c355912b0806023a024c56d001200146be8e5f00c639d201ec0130ada18c431785bb075e00f42cb8009000a00340248d871cca3a14922820b1b6a45c431d86ab0dde4b3c73b40498b2e15b42fc80491afa397c031c3971cdd012606886310c5e45c40439217039209a421080ad1b0200ec058403d801200140068d9d1d363b3473a92450aba4872009c0050c5e18c457185b31e4a003476985f90bda3cba004c005001a18c4337862f0cda07fc00485b315c63bbc7698f25007a012473d825b22e2290c52085f90025012600686310cde19b40e780da807b)))) (q (q (ReplayFast.packedGroup 6 0x11fc009854b09e61edc3df86a30f4208cc62186370c1e071461f8073182d01a627980150a6630fa02ec03d09e600540938015026a03a43dc8795007e078c238403f807a005401f84f3157604d407487b90c6e1edc90887a1142a39641788342807f005401e803f09e6345a01fc015026a03a43dc8795007a494c4339255090613545cb403d802a004c01f8cf7186e33cc2ea805d14d200f45494043805a001a01fc015215203a43dc92530e7a00fc0098007005a2a4c021830102562b32021c0e90f721efc35181351742024452f403f94d200560f080130006005403481e101d21ee400981350f2a010c0738e170f7e1a8c2e6827f189d005603481e101d21ee43d08533002600fc09a87a303c61e5443383650a6a010c0738e1703ca07ac1b5809b0cbe130c39e925307ea13540808e4d000e0254549801509aa040c06f90bb141500560038519002a13e423a8acc80d300fc0f080e90f721cf4929801300d225e40f080e90f72494c01f809d09aa040400981350f2a1cf4034809b0cbe1edc90886bd00de191c5128d6709e2025c6a88095194d027600981e101d21ee4929873d007e01a4001899c80d301a4544409b807e078407487b924a6026c39e801300d2016c226409b8026078400181e101d21ee400484e70f421e5409a80131896313c31b893b1889016e009800303c1012e26a89688087127c02181e101d21ee43d081350026012c01f873d24a601a43ca805b0c6e24ec544405b807e078407487b90e7a494c009804b00d2020424f87a10f2a04d46278109065e24ec635404b8096127c0f080e90f72494c01f84d5108e078407487b924a600fc26a81e101d21efc35187b9026a004c2e6827f1339012e24f8040807f00fc0f080e90f721e540a781e30f42297c0098533026a219c1b285350b9a012c52c8a1913b1012e01f81e101d21ee43ca814f03c61e8452f80130a6604d443383650a6a1efc2e687950d46151413f8529133e2ed427a84eb0c8e2e84004806f009646ba01fc1e1026a03a43dc879514be219c1b2814f03c61e8400985330a6a016a009c01301b203a43db92110f721e843ca813505520ca401f809d0a66413425786370baa1fd41a18e59208613ec0e683d10c1e118c267809a813b00fc522409b89ba002201fc03f0026036409a80e90f7212643ca814f0026036409a80e90f7212641b084ae807f00fc00980d901d204d43dc849914c500fe00980d901d21edc90887bf0d460a1c27d813f087e004c72e803e812f42ec91b815709f6131c19e8008811f09ec18440738d161fd47cc834305021084413407182ee0c2c27e88c50e6e48dc9e180df0d8e1bb438b89c71d3101be2368f311c9a11bc123836511be025c2a44063893e00ca016c6830952018c94c805704821294039809b005a0934414830f0bca4e1c4118e5c805b018c94c86210b9615a402b84a509521a0c120807301360bfc08a85dd066e03ec12d802d0a9e064a031c4a5094e12a417f808f00e2039c0318683013a19f40bf899700de05742dd8127028602045738abd06ae257204ec08f04a6265c0414071905217741298070811f0064253806309520bfc341808f024e0e540ca84c5010205742dd836d12e6473c85082c302fe0b04115867d08e60f9c055404b893e12d408f804a812f14bc48e40958b9a01c2020c041123501a69ce84d503c601a2048c7a10f2a14cc18c886680030004063408f80020e9a046c0010119021e0008a0281070004397407d8002266a03dc0010e7501de00080f080eb00041254071800221c2037c00118a501ae000922e80cf00043394065800218b2030c0d714c22b9c5788a4700bf14cc26a872d0d7e0a540f4806f1fa10156000844101ea157c41740499092039a013c4a30139005e24e8017004e00940f18874802f128c01380250066192c073838d0322005c38e848905d6177404585b9109100e60008f2d03e616e40e98928804f128c0138191021a00e452f8a630ca61efc351868b1f321fcc13c82b1026100e601380e7006600940c881e30c962194080849d08ae028c2af82eb105d009e00080330b9200940f1864b021a009c25a89d50e5d009e41d838d05ae0aac0138a5915063b3c3618c08804f0e3432987bf0f6e139435192110012046452f82d313b500960198023007200940548657107614da012c0330072001c000810d05fe008c2e4872f1406188c30c86210c4a11a401380eb004a39744ee8066807300cc01180390dba245c32b40398072012427a8966809300e44bc819109ea25fc3678968807325e45368acd0c7638342ea87d1020e29fa019c10d00aa017c030806b01b200cc606895b102634c2019c0d900e21ee4929804905fe00cc485819112b200e4497403381b201c43dc9253009200cc00484e7000e036417f8683032208b2019c0d900e21ee4929804902ee1edc39992110e7a130c003851900ca2fcc14980331891019631b810900c9012644280490dc606d2035c49d01b201ac5fe80d900d6002403887b909ca1cf46a78a830faa4e4a035c0d900aa01c43dc925300d613543eb8bc480d70364038806b0f7101c692792ba80d7015402f80d90202018424e92530e7a01ac17f81910ca61efc3db86a300e22d446318d6323ba055c0af819680e348440c880d900e22a0c1698c6080e3064406c8201161a) (q (ReplayFast.packedGroup 6 0xbc3b5878d0f5602dc27785fd004202c46ae846f11be019429785490f36139439884d50292148c27d8017015e01d4054402f8f2a219c011402d89e2023200dc0330016127c05a81e909321eac005849f016a11ac247836506a212745418087006e17f2009c2eb00fd004602782a28003000400884bf0149004624e8001094e0272000c101002200b434182ff0326012c868852d0f4e035425284a7243e0004041840f0132006c0094001805a198c4cb800119c1004625384a905fe1a0c08090d1008e034c1a582eb005a040417f81930d06434402380d300220d2c94580bb010602240428f01057e0ad407e80651b9e01ec0178045094a3a0c033407b9222173a023c10105fe064c868807b094e3c0401682ff0d0602ec02384a90179019e05c8066817b0bac287850481774e6c1b481a1034e08742df802280f700b434182ff05160d1a033c5cf0046154443b8935015a168a009c07b0025011e1a5806701a6094c02340b98076057429c80a8816f0f1407340ad876a039a043c44901cd01ee261925c8013138c004404d88fa021a025c19d04e9007e052801f01ce01340528023009602e4005849d00f613cc05b8094803f008c02580b90016169c056801f012902e605c8095017613cc03d40bb893a296405c84ef012902e602b80a4810f029400384e705fe021a037c133061618240b84015814a01bc00380730a6e13942778009007e015c71e80150c8a154a043c087001102de735801e815b169c222804b06de163c01140a5815a127405240b58b4e039a031c16900c502ce035829e809f0a54149804e816302540f480968017002c57340618016018201bc00b006d01fe005807e815f002c05f40ad801606ba055c00b0271003e005800e8153002c57640a7801645c2052c00b0a01027e0058446813b002c062409b8016328a04bc00b166d02560058b948123002c641408f8016341a046c00b131501ee0058b9e80e7002c56f407180162bd2037c00b10a501b60058b4c80d3002c43040638016301a02ec00b1ab1016e0058c4080ab002c590404f80162f22025c00b177101060058a8a807f002c55e403d80162c0201ac00b148d00ce0058a608063002c54e402580162b2a011c00b15e1005e8278008802b127c2dc87e480273764004400da2d6123a005c00b0a32001c006801315d2005c009800d150a210c00a800b0c96493c3dc9253273a13540f18101004604d4251800308d619240a88a410fce2a64093846f1aba237c2728009123a2b942978478804700340314017801600340098178801b005400580230062003400b80e90f72494c3b2939d03c60092018c49f0019008e0058519000e127c018802303c60054005801701d21ee4929939d0f2d00c600a864b0b92127c1c682ab00f21b142ba40158016192c0068015006200cc02b85c9093e0e3403c801719c216e432384e50aa60022019d0c3001500c64b284f1001500560098a5a801b03e4005c015001a002c07487b924a600cc01a8a5912ea00c45418105273a01b40404035893a00ce006800b01d21ee49298033006a236c00580e90f72494c006803509aa13d453f403580962592019c00d000e12a40204015801a002c0098a5b15b225dc54280e90f72494c00990eb093a2b12006c00b01d21ee439e92530026192c0068a5b002a2a6402c830115d204ac542401580260034019800b026a0bfc3418ae90d3a2b92006c033001603a43dc9253026a003417f8683006a0054004865f011a095c09381e30ac24e7408c90a8802b1a0c17f813509ce005434e849d1599005624e8ac8801b003402b802303c600f400683010066172c02b80231272002c32580150b9638d42858dd903e2398c45f401580ae008c2e583011272197c32580dd0952039c1778054801b002c07487b924a604d4006802303c6005429c803d00f60a441508a4f14c6038c5184015801a008c0f1800b01d21ee49298111002a03ca01ec00b01d21ee4929800909d211949ce8a7c801b002c07487c30eaa0f5400580e90f72494c00681e3273a2a2453c8a8d127a1a92006c00b01d200fc0bb87c30eaa1efc35187b924a604d401e8a9f151a48241b38fa91ef61354047800d0846033c0278932807b00cc31b803d14f200345498821095223c201ec00b01d21f0c3aa87b724221ee439e9253026a00f413e86a5151100fe07487c30eaa1edc90887b90e7a494c09a8a35149228cc01ec071273900ce0098ad90016296407487b924a62a0c9ce81e3000e00960068022801704340058033004a296451f8a6f15062b840b683111f3e1cfc8528adc804b0bfc3258683064e0bac01a816d097a009201ac191141100ce005805b0066292c5318a31149a084c0768a5e806700cc0b68025006a127c01e402581ce00942d581e305423b3c39893ab14ed00f645384bd181e06440208d9e8067004c325803e80170434325803d00b6002c019805d012a12f424f812105d601046f6403d821a004c016803c80bb004c4ff403f806600fc52d403580ba29d401a879080bb294c4b78a6b006a13d4559405b802600f652c803d15b100fe53884b1097a2b144098150807b29bc01a8006802b03a43db92110f7e1a8c09a801520aa176c7d48a32802b03a43df86a3026a29244028af28027016c0f0803d01d21ee43ca8015026a00fc02e80690a92) (ReplayFast.packedGroup 4 0x1284251800900a2127c001846b0032044c03c82eb0bba00e2002c4a10012127c00a8113091a003c41b89bb0a82198c0068004801f128424f849d013e115c2358015022600440048051001e477c7718038802b002401380118942128c004849f000611ac00c871d05d6177404580a90b7200ec24680488013002425084a30102127c00c8003093a005458e809f02020f6c055802100221cb427786a300da482404d40158032000c40084a1093e12745958457013e1234016800f8942000c181400d800611ac32280e100ee02ca004c4a10149000e25084a3002e000c24e838d00e613bc01f4003801e127401b801708d6000c2e4848f023a04ec077802f04460022001c01708d6000c01b800f001a127c670400f893a000c00b846b091e00dc324800f03e64dd4035801500a5003e24e8003093e005c011846b091e044c3248ce111060f6c3318457013e00fc03e800f0aa216e40328407113a0e841e8802d0572368427d84ef00560172007c00f049d00de00b846b0726387c052402f88d60bcc71f402da3963f9c05691d4802f128400b4021812e025402d808f012206cc13e880e802f005c24e81010006018200dc0a703ea05742dd8986802f128424e800300161924235849f0946123c05a808106ca006c01e806900da021c016805506a2))) (q (ReplayFast.packedGroup 3 0xc0028011002a004c005846b001a0d942478101001e0a9a00ac08700d9004e0438a58802312d42dd8012801b021c006400f8a66008a004c4a1014a003c0048005093e128c0088015081a0bfc0d64015800a128425180810032127c001849d0146178c12e801a80231284002801900b1003e01480098946128400182eb0012477a006ca5900c601b2004c4a113ea001625184a100060bac25080050946020424f849d1c8a027c22b90c71fce05248af40058942128c24f8003000a0e34004800d05d60122006c00500120e3424f9277094202e2004c4a30012003438e84a1093e000c23582eb0bba022c2dc400d800a) (q (ReplayFast.packedGroup 2 0x40218008800300040118009004a00d40208005009a017c2e4800a8003002400080068013029400280410046002400f805701260a540058007001a078c00e400d9f9615340e180b48013008c020803100e200d42ea806e800b0094279803e80071284002849f02ba128400180190149000e250849f0012) (ReplayFast.packedGroup 0 0x2840018033014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39600 : (runProg 6 (evenMask 217) (s39600,get4 s39600 0) p39600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h20 h28 h30 h46 h56 h64 h68 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,(R Z6862 u68 68),(R u1 Z4 1)⟩,⟨Z928,Z5013,Z7846,Z928⟩,⟨Z1951,(R Z5487 u127 127),Z1951,Z1951⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6162,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4384 u93 93),(R Z7058 u28 28),Z270⟩,⟨(R u56 Z1202 56),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2145,(R Z5604 u117 117),Z2145,Z2145⟩,⟨(R u126 Z3303 126),Z6402,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7248 u28 28),Z440⟩,⟨(R u126 Z1546 126),(R Z5206 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,(R Z5731 u127 127),Z2415,Z2415⟩,⟨Z3495,Z6620,Z3495,Z3495⟩⟩,⟨⟨(R u46 Z659 46),Z4922,Z7514,(R u46 Z659 46)⟩,⟨Z1744,(R Z5353 u90 90),Z1744,Z1744⟩,⟨Z2644,(R Z5978 u68 68),Z2644,Z2644⟩,⟨Z3749,(R Z6773 u68 68),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4122 u20 20) u84 84),(R Z6886 u80 80),(R u65 Z24 65)⟩,⟨Z1038,(R Z5043 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R Z5519 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6224,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4560,(R Z7079 u80 80),(R u7 Z306 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5127 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5634 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3333,Z6442,Z3333,Z3333⟩⟩,⟨⟨(R Z489 u90 90),(R Z4812 u127 127),(R Z7294 u80 80),(R Z489 u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5233 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u46 Z2469 46),Z5766,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3547,Z6672,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R Z4952 u93 93),(R Z7596 u28 28),(R u71 Z748 71)⟩,⟨Z1768,(R (R Z5381 u90 90) u127 127),Z1768,Z1768⟩,⟨(R u56 Z2672 56),(R Z6018 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3803,(R Z6794 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u20 20) u84 84),Z6912,(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5067 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2035,(R Z5540 u93 93),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6292,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4668,(R Z7128 u28 28),(R u7 Z336 7)⟩,⟨Z1375,(R (R Z5149 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2294 108),(R Z5668 u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3380,Z6500,Z3380,Z3380⟩⟩,⟨⟨Z546,Z4843,(R Z7378 u99 99),Z546⟩,⟨(R Z1653 u80 80),Z5275,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2548 121),(R Z5819 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z6723 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R Z4972 u93 93),(R Z7713 u99 99),(R u1 Z814 1)⟩,⟨Z1834,(R Z5423 u93 93),Z1834,Z1834⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6064 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,(R Z6818 u68 68),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4248,Z6990,(R (R Z164 u3 3) u20 20)⟩,⟨Z1127,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1127,Z1127⟩,⟨(R Z2082 u120 120),(R (R Z5573 u93 93) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3195 126),Z6352,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4744,Z7165,(R u1 Z396 1)⟩,⟨Z1430,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1430,Z1430⟩,⟨(R Z2345 u110 110),(R Z5698 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3434,(R Z6550 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z620 u15 15),(R Z4903 u127 127),(R (R Z7450 u28 28) u80 80),(R Z620 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5319 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z5858 u117 117),Z2605,Z2605⟩,⟨Z3644,(R Z6743 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z859,Z4991,(R Z7768 u28 28),Z859⟩,⟨Z1897,Z5452,Z1897,Z1897⟩,⟨(R u56 Z2834 56),Z6118,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3955,(R (R Z6840 u28 28) u68 68),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4067 u93 93),(R (R Z6867 u68 68) u99 99),(R u1 Z12 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5019,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1957,(R Z5493 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6176 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4415 u93 93),Z7065,Z288⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2166 108),Z5610,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,(R Z6410 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z456,(R Z4770 u93 93),(R Z7255 u28 28),Z456⟩,⟨Z1555,Z5212,Z1555,Z1555⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z5737 u127 127),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3503,(R Z6632 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z683,(R Z4933 u117 117),(R Z7529 u28 28),Z683⟩,⟨Z1752,(R Z5361 u90 90),Z1752,Z1752⟩,⟨Z2657,(R Z5988 u68 68),Z2657,Z2657⟩,⟨Z3756,(R (R Z6781 u68 68) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4131 u20 20) u84 84),Z6890,(R u65 Z28 65)⟩,⟨Z1049,(R Z5050 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5524 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4576 u117 117),Z7090,(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5132 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z5649 u117 117) u127 127),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3341,Z6452,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4816 u93 93),(R (R Z7300 u80 80) u99 99),Z493⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨Z2488,Z5772,Z2488,Z2488⟩,⟨Z3564,Z6688,Z3564,Z3564⟩⟩,⟨⟨Z770,Z4956,(R Z7616 u99 99),Z770⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5397 u90 90),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2680,(R Z6026 u68 68),Z2680,Z2680⟩,⟨Z3826,(R Z6801 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4174 u20 20) u84 84) u117 117),Z6923,(R u1 Z45 1)⟩,⟨Z1108,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R Z5545 u93 93),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6308 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4715 u117 117),(R Z7138 u99 99),(R u7 Z340 7)⟩,⟨Z1381,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1381,Z1381⟩,⟨(R u46 Z2300 46),Z5681,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3386,(R Z6508 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z557,Z4861,(R (R Z7413 u28 28) u80 80),Z557⟩,⟨(R Z1657 u80 80),Z5292,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5831 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,(R Z6728 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z825 1),(R Z4977 u93 93),(R (R Z7741 u28 28) u99 99),(R u1 Z825 1)⟩,⟨Z1856,(R Z5429 u93 93),Z1856,Z1856⟩,⟨(R u126 Z2815 126),(R Z6076 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z6823 u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),Z7037,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5090 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2105 u43 43),(R (R Z5582 u93 93) u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3201 126),(R Z6364 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4751 u20 20) u84 84),(R Z7181 u99 99),(R u1 Z404 1)⟩,⟨(R Z1443 u90 90),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5704 u117 117) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3445,(R Z6568 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z629,(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R Z7461 u80 80) u99 99),Z629⟩,⟨Z1714,(R (R Z5328 u90 90) u93 93),Z1714,Z1714⟩,⟨Z2611,(R Z5868 u127 127),Z2611,Z2611⟩,⟨Z3651,(R (R Z6749 u68 68) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z882,Z4996,Z7789,Z882⟩,⟨(R Z1918 u117 117),Z5457,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2842,Z6128,Z2842,Z2842⟩,⟨(R Z3986 u90 90),(R (R Z6845 u28 28) u68 68),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R Z6872 u68 68),(R u1 Z16 1)⟩,⟨Z958,(R Z5032 u117 117),Z958,Z958⟩,⟨Z1969,(R (R Z5505 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6192,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,Z4474,(R Z7070 u80 80),Z292⟩,⟨Z1235,(R (R Z5116 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5615,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3322,Z6420,Z3322,Z3322⟩⟩,⟨⟨Z470,(R Z4791 u90 90),Z7269,Z470⟩,⟨Z1566,(R Z5221 u127 127),Z1566,Z1566⟩,⟨(R u107 Z2434 107),(R Z5743 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,(R Z6646 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4939 u90 90),(R Z7578 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨Z1757,(R Z5367 u90 90),Z1757,Z1757⟩,⟨(R Z2663 u99 99),(R Z5998 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3762,(R (R Z6785 u68 68) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4144 u20 20) u84 84),(R Z6894 u99 99),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4632,Z7102,(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2279 108),Z5656,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3355,(R Z6468 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R (R Z4822 u93 93) u117 117),(R Z7333 u28 28),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5260,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5778 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6712,Z3570,Z3570⟩⟩,⟨⟨Z776,(R Z4962 u117 117),(R Z7646 u28 28),Z776⟩,⟨Z1819,(R (R Z5407 u90 90) u127 127),Z1819,Z1819⟩,⟨(R Z2713 u120 120),Z6036,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3833,(R (R Z6808 u28 28) u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4183 u20 20) u84 84),(R Z6937 u80 80),(R u65 Z69 65)⟩,⟨Z1116,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1116,Z1116⟩,⟨Z2058,(R Z5559 u93 93),Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6322 u80 80) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4732 u127 127),(R Z7152 u99 99),(R u7 Z344 7)⟩,⟨Z1388,(R (R Z5166 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2308,Z5687,Z2308,Z2308⟩,⟨Z3413,Z6524,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z582 108),Z4876,(R (R Z7427 u80 80) u99 99),(R u108 Z582 108)⟩,⟨(R u1 Z1666 1),(R Z5302 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2587,(R Z5843 u117 117),Z2587,Z2587⟩,⟨Z3616,(R Z6734 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),Z4981,(R Z7747 u28 28),(R u65 Z843 65)⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨Z2825,Z6092,Z2825,Z2825⟩,⟨Z3883,(R Z6830 u68 68),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R Z7043 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),(R Z6376 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4755 u20 20) u84 84),(R Z7200 u80 80),(R u65 Z421 65)⟩,⟨Z1458,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5712,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,Z6584,Z3469,Z3469⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4911 u20 20) u84 84),(R (R Z7468 u80 80) u99 99),(R Z649 u93 93)⟩,⟨Z1726,(R (R Z5335 u90 90) u93 93),Z1726,Z1726⟩,⟨Z2620,(R Z5958 u68 68),Z2620,Z2620⟩,⟨Z3670,(R Z6759 u68 68),Z3670,Z3670⟩⟩,⟨⟨Z909,Z5002,Z7806,Z909⟩,⟨(R Z1922 u117 117),Z5466,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6138,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4010,(R (R Z6849 u68 68) u99 99),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u117 117),(R Z6881 u68 68),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5037,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1976 u110 110),(R Z5511 u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),Z6204,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,Z4524,(R Z7074 u80 80),Z296⟩,⟨(R u57 Z1248 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5628 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,Z6428,Z3326,Z3326⟩⟩,⟨⟨Z481,(R Z4799 u93 93),(R Z7276 u99 99),Z481⟩,⟨(R Z1578 u15 15),(R Z5225 u93 93),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2454,(R Z5752 u127 127),Z2454,Z2454⟩,⟨Z3528,Z6656,Z3528,Z3528⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4945 u90 90),(R Z7591 u28 28),(R (R Z704 u80 80) u110 110)⟩,⟨Z1761,(R Z5374 u90 90),Z1761,Z1761⟩,⟨(R u56 Z2667 56),(R Z6006 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3780,(R (R Z6790 u68 68) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4150 u20 20) u84 84),Z6899,(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5062 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5534 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6268 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4648 u127 127),(R Z7121 u99 99),(R u71 Z331 71)⟩,⟨Z1370,(R (R Z5142 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 Z2283 108),(R Z5662 u127 127),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3373,Z6486,Z3373,Z3373⟩⟩,⟨⟨Z531,Z4832,(R Z7357 u28 28),Z531⟩,⟨Z1639,(R Z5267 u127 127),Z1639,Z1639⟩,⟨(R u121 Z2535 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z6718 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R Z780 u15 15),(R Z4967 u93 93),(R Z7689 u28 28),(R Z780 u15 15)⟩,⟨Z1825,(R (R Z5417 u90 90) u127 127),Z1825,Z1825⟩,⟨(R (R Z2717 u84 84) u120 120),Z6052,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3859,(R Z6812 u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4196,(R Z6961 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1123,Z1123⟩,⟨Z2078,(R Z5566 u93 93),Z2078,Z2078⟩,⟨(R u108 Z3116 108),(R Z6340 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4738,Z7158,(R (R Z386 u68 68) u80 80)⟩,⟨Z1392,(R (R Z5172 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨Z3425,(R Z6536 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z605,(R Z4890 u117 117),(R (R Z7444 u28 28) u80 80),Z605⟩,⟨(R u1 Z1675 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,(R Z5852 u127 127),Z2596,Z2596⟩,⟨Z3632,(R Z6739 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),Z4986,(R (R Z7752 u28 28) u99 99),(R u65 Z851 65)⟩,⟨Z1888,Z5444,Z1888,Z1888⟩,⟨(R u56 Z2829 56),Z6104,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z6834 u68 68),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,(R Z4356 u117 117),Z7050,Z247⟩,⟨Z1182,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5598,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6392,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4760 u20 20) u84 84),Z7222,(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5194 u90 90) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2370 46),Z5725,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3475,(R Z6602 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z653,(R (R Z4916 u20 20) u84 84),(R Z7481 u80 80),Z653⟩,⟨Z1736,(R Z5345 u90 90),Z1736,Z1736⟩,⟨Z2633,(R (R Z5970 u68 68) u80 80),Z2633,Z2633⟩,⟨Z3696,(R Z6766 u68 68),Z3696,Z3696⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5007,(R Z7821 u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨(R u46 Z1926 46),(R Z5472 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2888 56),Z6148,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z4030,(R Z6857 u68 68),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u90 90),(R (R Z6863 u68 68) u99 99),(R u1 Z5 1)⟩,⟨Z932,Z5014,Z7848,Z932⟩,⟨Z1953,Z5488,Z1953,Z1953⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6164,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z271,(R Z4390 u93 93),Z7059,Z271⟩,⟨(R Z1203 u20 20),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2154 46),Z5606,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3306 126),Z6404,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z446,(R (R Z4766 u20 20) u84 84),(R Z7249 u28 28),Z446⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5207 u90 90) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2423 u15 15) u43 43),Z5733,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3498,Z6622,Z3498,Z3498⟩⟩,⟨⟨Z663,Z4926,Z7520,Z663⟩,⟨Z1746,(R Z5355 u90 90),Z1746,Z1746⟩,⟨Z2646,(R Z5980 u68 68),Z2646,Z2646⟩,⟨Z3750,(R Z6774 u68 68),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4123 u20 20) u84 84),Z6887,(R u65 Z25 65)⟩,⟨Z1044,(R Z5046 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6226,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4564,(R Z7080 u80 80),(R u7 Z310 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5128 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5636,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3335,Z6446,Z3335,Z3335⟩⟩,⟨⟨(R Z490 u90 90),(R Z4813 u93 93),(R Z7295 u80 80),(R Z490 u90 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5234 u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5767 u127 127),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3548,Z6680,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),Z4953,(R Z7605 u99 99),(R u71 Z749 71)⟩,⟨Z1771,(R Z5390 u90 90),Z1771,Z1771⟩,⟨Z2674,(R Z6020 u68 68),Z2674,Z2674⟩,⟨Z3805,(R Z6795 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4168 u20 20) u84 84),Z6919,(R u1 Z42 1)⟩,⟨Z1104,(R (R Z5068 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u56 Z2036 56),(R (R Z5541 u93 93) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3048 121),(R Z6296 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4670 u127 127),(R (R Z7130 u28 28) u99 99),(R u7 Z337 7)⟩,⟨Z1377,(R (R Z5150 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2295,Z5670,Z2295,Z2295⟩,⟨Z3382,Z6502,Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4848 u127 127),(R (R Z7404 u80 80) u99 99),Z547⟩,⟨Z1654,(R Z5276 u127 127),Z1654,Z1654⟩,⟨(R Z2556 u117 117),Z5821,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R (R Z6724 u68 68) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z4973 u93 93),(R Z7733 u28 28),(R u1 Z817 1)⟩,⟨Z1837,(R Z5424 u93 93),Z1837,Z1837⟩,⟨(R (R Z2741 u54 54) u61 61),Z6068,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,(R (R Z6819 u28 28) u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4266 u90 90),(R (R Z6994 u28 28) u99 99),(R (R Z165 u3 3) u20 20)⟩,⟨Z1128,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1128,Z1128⟩,⟨Z2083,(R (R Z5576 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z6356,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4745,Z7170,(R u1 Z398 1)⟩,⟨Z1439,(R (R Z5178 u20 20) u84 84),Z1439,Z1439⟩,⟨(R Z2346 u110 110),Z5700,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3437,(R Z6552 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4904 u20 20) u84 84),(R (R Z7451 u28 28) u80 80),(R Z621 u15 15)⟩,⟨(R Z1706 u99 99),(R Z5320 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2607,(R (R Z5859 u117 117) u127 127),Z2607,Z2607⟩,⟨Z3645,(R Z6745 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z864,Z4992,(R Z7769 u99 99),Z864⟩,⟨Z1899,(R Z5453 u127 127),Z1899,Z1899⟩,⟨Z2836,Z6120,Z2836,Z2836⟩,⟨Z3974,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4068 u93 93),(R (R Z6868 u68 68) u99 99),(R u1 Z13 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5020 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1962,(R Z5495 u117 117),Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z6180,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4422,Z7066,Z289⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2171,Z5611,Z2171,Z2171⟩,⟨Z3319,(R Z6412 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z459,Z4778,(R Z7256 u28 28),Z459⟩,⟨Z1557,Z5215,Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R Z5739 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z6634 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z684,Z4935,Z7558,Z684⟩,⟨Z1754,(R (R Z5362 u90 90) u127 127),Z1754,Z1754⟩,⟨(R Z2660 u99 99),(R (R Z5990 u28 28) u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3757,(R (R Z6782 u68 68) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u20 20) u84 84),(R Z6891 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5052 u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1995 7),(R Z5525 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6244,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4584,Z7092,(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5133 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5652 u127 127),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3351,(R Z6456 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z496,(R Z4818 u93 93),(R Z7313 u99 99),Z496⟩,⟨Z1614,Z5247,Z1614,Z1614⟩,⟨(R u108 Z2497 108),(R Z5773 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3566,Z6702,Z3566,Z3566⟩⟩,⟨⟨Z771,Z4958,Z7625,Z771⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5398 u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u56 Z2683 56),(R Z6028 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3827,(R Z6804 u68 68),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z6925 u99 99),(R u65 Z66 65)⟩,⟨Z1110,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1110,Z1110⟩,⟨Z2048,(R (R Z5547 u93 93) u117 117),Z2048,Z2048⟩,⟨Z3071,(R (R Z6312 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R Z4716 u117 117),(R Z7145 u99 99),(R u7 Z341 7)⟩,⟨Z1384,(R (R Z5155 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u46 Z2302 46),(R Z5683 u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3388,Z6512,Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4862,(R Z7415 u80 80),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1658 u80 80),(R Z5294 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5834 u117 117) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,(R Z6731 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4978 u93 93) u127 127),(R Z7743 u28 28),(R u1 Z827 1)⟩,⟨(R u108 Z1858 108),Z5431,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2816 126),Z6080,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R Z6826 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u90 90),Z7039,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3203 126),Z6368,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z7192 u28 28) u80 80),(R u1 Z405 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5707 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3446,Z6572,Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R Z4908 u20 20) u84 84),(R Z7463 u80 80),Z632⟩,⟨Z1715,(R (R Z5330 u90 90) u93 93),Z1715,Z1715⟩,⟨Z2612,(R (R Z5871 u117 117) u127 127),Z2612,Z2612⟩,⟨Z3653,(R (R Z6754 u28 28) u68 68),Z3653,Z3653⟩⟩,⟨⟨Z884,(R Z4998 u117 117),(R Z7798 u99 99),Z884⟩,⟨Z1919,(R Z5460 u117 117),Z1919,Z1919⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6130 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3994 u93 93),(R (R Z6846 u28 28) u68 68),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z6875 u68 68),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5034,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1971 u110 110),(R Z5508 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6196 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,Z4486,(R Z7071 u80 80),Z293⟩,⟨(R u57 Z1239 57),(R (R Z5117 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5616 u127 127),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3323,(R Z6422 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z473,(R Z4793 u90 90),Z7270,Z473⟩,⟨Z1568,(R Z5222 u93 93),Z1568,Z1568⟩,⟨(R u107 Z2438 107),(R Z5746 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,(R Z6650 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4941 u90 90),(R Z7588 u28 28),(R (R Z701 u80 80) u110 110)⟩,⟨Z1758,(R Z5368 u90 90),Z1758,Z1758⟩,⟨(R Z2664 u99 99),(R Z6000 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3763,(R (R (R Z6786 u68 68) u80 80) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4146 u20 20) u84 84),Z6895,(R u65 Z34 65)⟩,⟨Z1076,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5530 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6260,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4636 u117 117),Z7104,(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5138 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2280 108),Z5657,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3357,Z6472,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z4825 u93 93) u127 127),(R Z7336 u99 99),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1633,Z5261,Z1633,Z1633⟩,⟨(R u57 Z2512 57),(R Z5779 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z6713 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z777,Z4964,Z7659,Z777⟩,⟨Z1821,(R (R Z5408 u90 90) u117 117),Z1821,Z1821⟩,⟨(R (R Z2714 u84 84) u120 120),Z6040,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3835,(R Z6809 u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4184 u20 20) u84 84),(R (R Z6939 u80 80) u99 99),(R u65 Z70 65)⟩,⟨Z1118,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1118,Z1118⟩,⟨Z2067,(R Z5561 u93 93),Z2067,Z2067⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6324 u80 80) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4733 u20 20) u84 84),(R Z7153 u99 99),(R u71 Z363 71)⟩,⟨Z1389,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1389,Z1389⟩,⟨Z2310,(R Z5689 u117 117),Z2310,Z2310⟩,⟨Z3418,Z6526,Z3418,Z3418⟩⟩,⟨⟨(R u108 Z588 108),Z4883,(R Z7436 u80 80),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),(R Z5303 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,(R Z5846 u127 127),Z2589,Z2589⟩,⟨Z3617,(R Z6735 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),Z4983,(R (R Z7748 u28 28) u99 99),(R u65 Z845 65)⟩,⟨Z1876,(R Z5439 u117 117),Z1876,Z1876⟩,⟨(R u56 Z2826 56),Z6094,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3886,(R Z6831 u68 68),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4343,Z7045,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5593,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6380,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4756 u20 20) u84 84),Z7210,(R u65 Z422 65)⟩,⟨Z1461,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5713 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3470,Z6592,Z3470,Z3470⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4913 u20 20) u84 84),(R (R Z7469 u80 80) u99 99),(R Z650 u93 93)⟩,⟨Z1729,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1729,Z1729⟩,⟨Z2623,(R Z5960 u68 68),Z2623,Z2623⟩,⟨Z3689,(R Z6761 u68 68),Z3689,Z3689⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5004,Z7809,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5467,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6140,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4018,(R Z6850 u68 68),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R Z6883 u68 68),(R u65 Z21 65)⟩,⟨Z1023,(R Z5038 u117 117),Z1023,Z1023⟩,⟨Z1977,(R Z5513 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6208 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,Z4527,(R (R Z7075 u80 80) u99 99),Z297⟩,⟨(R u121 Z1276 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5631 u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3327,Z6430,Z3327,Z3327⟩⟩,⟨⟨Z484,Z4800,Z7278,Z484⟩,⟨(R Z1579 u15 15),(R Z5228 u93 93),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u46 Z2456 46),Z5761,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3531,Z6664,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R Z4946 u90 90),(R Z7592 u28 28),(R u71 Z742 71)⟩,⟨Z1762,(R Z5375 u90 90),Z1762,Z1762⟩,⟨Z2668,(R Z6008 u68 68),Z2668,Z2668⟩,⟨Z3783,(R (R Z6791 u68 68) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4152 u20 20) u84 84),Z6900,(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5063 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5535 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6272,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4654,Z7122,(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1372,Z1372⟩,⟨(R u108 Z2284 108),Z5664,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3375,Z6488,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z535 107),(R Z4837 u127 127),(R Z7359 u28 28),(R u107 Z535 107)⟩,⟨Z1641,Z5269,Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z5788 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z6719 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R Z782 u15 15),(R Z4968 u93 93),(R (R Z7690 u28 28) u99 99),(R Z782 u15 15)⟩,⟨Z1828,(R Z5419 u93 93),Z1828,Z1828⟩,⟨(R (R Z2718 u84 84) u120 120),Z6056,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3860,(R Z6813 u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z156,Z4216,Z6980,Z156⟩,⟨Z1124,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R (R Z5568 u93 93) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u108 Z3117 108),(R Z6342 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z387,Z4739,Z7160,Z387⟩,⟨Z1393,(R (R Z5173 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2339,(R Z5694 u117 117),Z2339,Z2339⟩,⟨Z3427,(R Z6538 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z606,(R Z4893 u127 127),(R (R Z7445 u28 28) u80 80),Z606⟩,⟨(R u65 Z1692 65),(R Z5315 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z5853 u117 117),Z2598,Z2598⟩,⟨Z3633,(R Z6740 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R Z4987 u117 117),(R (R Z7753 u28 28) u99 99),(R u65 Z853 65)⟩,⟨Z1893,Z5446,Z1893,Z1893⟩,⟨(R u56 Z2830 56),Z6108,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3931,(R Z6836 u68 68),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z267,(R Z4367 u127 127),Z7051,Z267⟩,⟨(R u56 Z1191 56),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2128 121),Z5600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6394,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4761 u20 20) u84 84),(R Z7238 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5197 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z5726,Z2401,Z2401⟩,⟨Z3488,(R Z6604 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z654,(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7491 u28 28),Z654⟩,⟨Z1740,(R Z5346 u90 90),Z1740,Z1740⟩,⟨Z2635,(R (R Z5972 u68 68) u80 80),Z2635,Z2635⟩,⟨Z3703,(R (R Z6769 u28 28) u68 68),Z3703,Z3703⟩⟩,⟨⟨(R Z915 u90 90),(R Z5008 u117 117),(R Z7825 u99 99),(R Z915 u90 90)⟩,⟨Z1928,Z5481,Z1928,Z1928⟩,⟨(R u56 Z2897 56),Z6150,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z4042,(R Z6858 u68 68),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u90 90),(R (R Z6864 u68 68) u99 99),(R u1 Z6 1)⟩,⟨Z935,Z5015,Z935,Z935⟩,⟨Z1954,(R Z5490 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6168,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z284,(R Z4392 u93 93),(R Z7061 u99 99),Z284⟩,⟨Z1222,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1222,Z1222⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5607 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6406,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z452,(R (R (R Z4767 u20 20) u84 84) u127 127),(R (R Z7250 u28 28) u99 99),Z452⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨(R Z2425 u15 15),(R Z5734 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3500,Z6626,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z665 46),Z4927,(R (R Z7524 u28 28) u99 99),(R u46 Z665 46)⟩,⟨Z1749,(R Z5356 u90 90),Z1749,Z1749⟩,⟨Z2648,(R Z5984 u68 68),Z2648,Z2648⟩,⟨Z3752,(R (R Z6779 u68 68) u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4124 u20 20) u84 84),Z6888,(R u65 Z26 65)⟩,⟨Z1046,(R Z5047 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5521 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6232,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4566,Z7084,(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5130 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5637 u127 127),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3337,Z6448,Z3337,Z3337⟩⟩,⟨⟨(R Z491 u90 90),(R Z4814 u93 93),(R (R Z7297 u28 28) u80 80),(R Z491 u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5237,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u108 Z2485 108),Z5768,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3550,Z6682,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),Z4954,Z7607,(R u71 Z751 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5395 u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u56 Z2677 56),(R Z6022 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3806,(R Z6798 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4170 u20 20) u84 84),Z6920,(R u1 Z43 1)⟩,⟨Z1105,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1105,Z1105⟩,⟨(R u56 Z2042 56),(R Z5543 u93 93),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6300 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R Z7131 u28 28),(R u7 Z338 7)⟩,⟨Z1378,(R (R Z5151 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u46 Z2297 46),(R Z5671 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3384,Z6504,Z3384,Z3384⟩⟩,⟨⟨Z548,Z4852,(R Z7406 u80 80),Z548⟩,⟨(R Z1655 u80 80),Z5285,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,(R Z5822 u127 127),Z2560,Z2560⟩,⟨Z3609,(R Z6725 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z819 1),(R Z4974 u93 93),(R (R Z7734 u28 28) u99 99),(R u1 Z819 1)⟩,⟨(R Z1844 u44 44),(R Z5425 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6072,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3866,(R Z6821 u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4274 u90 90),(R Z6998 u28 28),(R (R Z166 u3 3) u20 20)⟩,⟨(R u7 Z1132 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z6358,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4749,(R Z7173 u80 80),(R u1 Z401 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5701 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R Z6560 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z7452 u28 28) u80 80),(R Z623 u15 15)⟩,⟨Z1712,(R (R Z5326 u90 90) u127 127),Z1712,Z1712⟩,⟨Z2608,(R Z5864 u117 117),Z2608,Z2608⟩,⟨Z3647,(R Z6746 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z873,Z4994,Z7771,Z873⟩,⟨Z1902,Z5454,Z1902,Z1902⟩,⟨Z2837,Z6124,Z2837,Z2837⟩,⟨(R (R Z3978 u20 20) u84 84),(R (R Z6842 u28 28) u68 68),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R Z6869 u68 68),(R u1 Z14 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5029,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1963,(R Z5498 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6184,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R Z4467 u127 127),(R Z7068 u80 80),Z290⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u108 Z2177 108),Z5612,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3320,Z6416,Z3320,Z3320⟩⟩,⟨⟨Z462,(R (R Z4785 u90 90) u93 93),(R Z7265 u99 99),Z462⟩,⟨Z1560,Z5216,Z1560,Z1560⟩,⟨Z2429,Z5741,Z2429,Z2429⟩,⟨Z3506,(R Z6636 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z686,(R Z4937 u90 90),Z7559,Z686⟩,⟨Z1755,(R Z5365 u90 90),Z1755,Z1755⟩,⟨Z2661,(R (R Z5992 u28 28) u68 68),Z2661,Z2661⟩,⟨Z3759,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4136 u20 20) u84 84) u93 93),Z6892,(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5053 u117 117) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5526 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4588 u127 127),(R Z7097 u28 28),(R u71 Z320 71)⟩,⟨Z1358,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5653,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3352,Z6460,Z3352,Z3352⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4819 u93 93),(R Z7322 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5252,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5775 u117 117),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3568,Z6708,Z3568,Z3568⟩⟩,⟨⟨Z774,Z4959,Z7641,Z774⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5401 u90 90),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2695,Z6030,Z2695,Z2695⟩,⟨Z3829,(R Z6806 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6934 u80 80),(R u65 Z67 65)⟩,⟨Z1114,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1114,Z1114⟩,⟨(R u56 Z2049 56),(R Z5549 u93 93),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6316 u80 80),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4720 u117 117) u127 127),Z7147,(R u7 Z342 7)⟩,⟨Z1386,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1386,Z1386⟩,⟨(R u46 Z2304 46),Z5685,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3390,Z6514,Z3390,Z3390⟩⟩,⟨⟨Z575,Z4866,(R (R Z7416 u80 80) u99 99),Z575⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z5841,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3614,(R Z6732 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z828 1),Z4979,(R Z7745 u28 28),(R u1 Z828 1)⟩,⟨(R u108 Z1861 108),Z5433,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2818 126),Z6082,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z6827 u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,Z7040,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),Z6370,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4753 u20 20) u84 84),(R (R Z7195 u80 80) u99 99),(R u65 Z415 65)⟩,⟨(R Z1445 u84 84),(R (R Z5185 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5709,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3447,(R Z6576 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4909 u20 20) u84 84),(R Z7465 u80 80),(R Z646 u93 93)⟩,⟨Z1723,(R (R Z5332 u90 90) u93 93),Z1723,Z1723⟩,⟨Z2613,(R Z5954 u68 68),Z2613,Z2613⟩,⟨Z3656,(R Z6756 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R Z887 u20 20),Z5000,(R Z7800 u99 99),(R Z887 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5463 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6132 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4002,(R (R Z6847 u28 28) u68 68),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4092,(R Z6876 u68 68),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5035 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1974 u110 110),(R Z5509 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),Z6200,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,Z4490,(R (R Z7072 u28 28) u80 80),Z294⟩,⟨(R u57 Z1242 57),(R (R Z5119 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5625,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3324,(R Z6424 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z477,(R Z4797 u90 90),(R Z7273 u99 99),Z477⟩,⟨(R Z1574 u15 15),(R Z5223 u93 93),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u107 Z2440 107),(R Z5748 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,(R Z6652 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4942 u90 90),(R Z7589 u28 28),(R (R Z702 u80 80) u110 110)⟩,⟨Z1759,(R Z5371 u90 90),Z1759,Z1759⟩,⟨(R Z2665 u99 99),(R (R Z6002 u68 68) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3776,(R (R Z6787 u68 68) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4147 u20 20) u84 84),Z6896,Z35⟩,⟨Z1077,(R (R Z5060 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5531 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6264,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4644,Z7105,(R u71 Z327 71)⟩,⟨Z1368,(R (R Z5140 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u108 Z2281 108),(R Z5659 u117 117),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3359,Z6476,Z3359,Z3359⟩⟩,⟨⟨Z522,Z4828,(R Z7346 u99 99),Z522⟩,⟨Z1634,Z5263,Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z5782 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R Z6715 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z778,(R Z4965 u127 127),Z7665,Z778⟩,⟨Z1822,(R (R Z5411 u90 90) u127 127),Z1822,Z1822⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6044 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3854,(R Z6810 u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z6941 u80 80),(R u65 Z71 65)⟩,⟨Z1119,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1119,Z1119⟩,⟨Z2071,(R (R Z5562 u93 93) u117 117),Z2071,Z2071⟩,⟨Z3102,(R Z6328 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z364 71),(R Z4735 u90 90),(R Z7155 u99 99),(R u71 Z364 71)⟩,⟨Z1390,(R (R Z5170 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z5691,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3422,Z6528,Z3422,Z3422⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),Z4887,(R (R Z7437 u80 80) u99 99),(R (R Z593 u68 68) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5306 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,(R Z5848 u117 117),Z2590,Z2590⟩,⟨Z3619,(R Z6737 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),Z4984,(R (R Z7749 u28 28) u99 99),(R u65 Z847 65)⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R u56 Z2827 56),Z6100,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3895,(R (R Z6832 u68 68) u99 99),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,(R Z7046 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5596,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,Z6382,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4757 u20 20) u84 84),Z7213,(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5715,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3471,Z6596,Z3471,Z3471⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4914 u20 20) u84 84),(R (R Z7472 u80 80) u99 99),(R Z651 u93 93)⟩,⟨Z1734,(R Z5341 u90 90),Z1734,Z1734⟩,⟨Z2629,(R Z5964 u68 68),Z2629,Z2629⟩,⟨Z3690,(R Z6762 u68 68),Z3690,Z3690⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5005,Z7810,(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R Z5469 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6142 u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4022,(R Z6851 u68 68),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z6884,(R u65 Z22 65)⟩,⟨Z1027,Z5040,Z1027,Z1027⟩,⟨(R u7 Z1981 7),(R Z5514 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6212,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,Z4528,(R Z7076 u80 80),Z298⟩,⟨(R u121 Z1277 121),(R (R Z5125 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5632,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3328,Z6432,Z3328,Z3328⟩⟩,⟨⟨(R Z487 u90 90),Z4801,Z7285,(R Z487 u90 90)⟩,⟨Z1585,(R Z5229 u93 93),Z1585,Z1585⟩,⟨(R u46 Z2458 46),Z5763,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3545,Z6666,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R Z4950 u90 90),(R Z7594 u28 28),(R u71 Z745 71)⟩,⟨Z1763,(R Z5376 u90 90),Z1763,Z1763⟩,⟨Z2669,(R Z6010 u68 68),Z2669,Z2669⟩,⟨Z3789,(R (R Z6792 u68 68) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4160 u20 20) u84 84),Z6901,(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5065 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2024 u99 99),(R Z5537 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3029 57),Z6276,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,Z4656,Z7123,Z334⟩,⟨Z1373,(R (R Z5146 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 Z2286 108),Z5665,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3376,Z6492,Z3376,Z3376⟩⟩,⟨⟨(R u107 Z538 107),Z4838,(R Z7370 u99 99),(R u107 Z538 107)⟩,⟨Z1643,Z5272,Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z5817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z6720 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u15 15),(R Z4969 u93 93),(R Z7692 u28 28),(R Z783 u15 15)⟩,⟨Z1830,(R Z5420 u93 93),Z1830,Z1830⟩,⟨Z2732,Z6058,Z2732,Z2732⟩,⟨Z3861,(R Z6815 u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4224,(R Z6982 u28 28),(R (R Z162 u3 3) u20 20)⟩,⟨Z1125,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1125,Z1125⟩,⟨(R Z2080 u120 120),(R Z5570 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,(R Z6348 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z389 1),Z4741,Z7161,(R u1 Z389 1)⟩,⟨Z1426,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1426,Z1426⟩,⟨(R Z2342 u110 110),Z5696,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R (R Z6544 u28 28) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z4899 u117 117),(R (R (R Z7446 u28 28) u80 80) u99 99),Z609⟩,⟨(R u65 Z1694 65),(R Z5316 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z5855,Z2599,Z2599⟩,⟨Z3635,(R (R Z6741 u68 68) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),Z4989,(R Z7760 u28 28),(R u65 Z854 65)⟩,⟨Z1894,Z5447,Z1894,Z1894⟩,⟨(R u56 Z2831 56),(R Z6112 u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3935,(R Z6837 u68 68),Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z268,(R Z4374 u93 93),Z7055,Z268⟩,⟨(R u56 Z1197 56),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),Z6398,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4762 u20 20) u84 84),Z7243,(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5201 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z5727,Z2404,Z2404⟩,⟨Z3489,Z6610,Z3489,Z3489⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4919 u20 20) u84 84),Z7510,(R u46 Z656 46)⟩,⟨Z1741,(R (R Z5351 u90 90) u127 127),Z1741,Z1741⟩,⟨Z2640,(R Z5974 u68 68),Z2640,Z2640⟩,⟨Z3708,(R Z6771 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5010,(R Z7832 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1935 46),Z5482,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6152,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨(R Z4046 u127 127),(R Z6860 u68 68),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R (R Z6866 u68 68) u99 99),(R u1 Z7 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z5017 u117 117),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1956,Z5492,Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6172,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R (R Z4407 u93 93) u117 117),Z7063,Z287⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 Z2164 108),Z5609,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,Z6408,Z3317,Z3317⟩⟩,⟨⟨Z453,(R Z4768 u90 90),(R Z7252 u28 28),Z453⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨(R (R Z2426 u15 15) u43 43),Z5736,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3501,Z6628,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z670 46),Z4929,(R Z7526 u28 28),(R u46 Z670 46)⟩,⟨Z1750,(R Z5357 u90 90),Z1750,Z1750⟩,⟨Z2652,(R Z5986 u68 68),Z2652,Z2652⟩,⟨Z3754,(R (R Z6780 u68 68) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6889,(R u65 Z27 65)⟩,⟨Z1047,Z5049,Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5522 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6236 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z4570,(R Z7088 u99 99),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5131 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5643 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3339,Z6450,Z3339,Z3339⟩⟩,⟨⟨(R Z492 u90 90),(R Z4815 u93 93),(R Z7298 u80 80),(R Z492 u90 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5239,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u108 Z2486 108),(R Z5770 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3563,Z6686,Z3563,Z3563⟩⟩,⟨⟨(R Z754 u80 80),Z4955,(R Z7613 u99 99),(R Z754 u80 80)⟩,⟨(R Z1788 u3 3),(R (R Z5396 u90 90) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u56 Z2678 56),(R Z6024 u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3823,(R Z6800 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4171 u20 20) u84 84),(R Z6922 u28 28),(R u1 Z44 1)⟩,⟨Z1106,(R (R Z5071 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u56 Z2044 56),(R Z5544 u93 93),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3059 121),(R Z6304 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4707 u127 127),(R Z7132 u28 28),(R u7 Z339 7)⟩,⟨Z1379,(R (R Z5152 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u46 Z2299 46),Z5680,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,(R Z6506 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4860,(R Z7409 u80 80),Z551⟩,⟨(R Z1656 u80 80),(R Z5288 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2576,(R Z5828 u117 117),Z2576,Z2576⟩,⟨Z3610,(R Z6726 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u93 93) u117 117),(R Z7740 u28 28),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R (R Z5427 u93 93) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6074 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,(R (R Z6822 u68 68) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,(R Z4284 u90 90),(R Z6999 u28 28),Z194⟩,⟨(R u7 Z1135 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3200 126),Z6360,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4750 u127 127),(R Z7178 u28 28),(R u1 Z402 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5181 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5703 u117 117),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3443,(R Z6562 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4906 u20 20) u84 84),(R (R Z7454 u80 80) u99 99),(R Z625 u15 15)⟩,⟨Z1713,(R (R Z5327 u90 90) u93 93),Z1713,Z1713⟩,⟨Z2610,(R (R Z5865 u117 117) u127 127),Z2610,Z2610⟩,⟨Z3649,(R Z6747 u68 68),Z3649,Z3649⟩⟩,⟨⟨Z881,Z4995,(R Z7777 u99 99),Z881⟩,⟨Z1908,Z5456,Z1908,Z1908⟩,⟨Z2839,Z6126,Z2839,Z2839⟩,⟨(R (R Z3979 u20 20) u84 84),(R (R Z6843 u28 28) u68 68),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R Z6871 u68 68),(R u1 Z15 1)⟩,⟨(R Z943 u3 3),Z5030,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1966,(R Z5502 u127 127),Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6188,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z291,Z4470,(R Z7069 u80 80),Z291⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5115 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u110 110),(R Z5613 u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,Z6418,Z3321,Z3321⟩⟩,⟨⟨Z467,(R Z4789 u90 90),Z7267,Z467⟩,⟨Z1564,(R Z5218 u117 117),Z1564,Z1564⟩,⟨(R u107 Z2432 107),(R Z5742 u127 127),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3517,(R Z6644 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z695,(R (R Z4938 u90 90) u93 93),(R Z7568 u28 28),Z695⟩,⟨Z1756,(R Z5366 u90 90),Z1756,Z1756⟩,⟨(R Z2662 u99 99),(R Z5996 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3760,(R (R Z6784 u68 68) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4142 u20 20) u84 84),Z6893,(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5056 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5527 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6252,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R Z7100 u99 99),(R u71 Z322 71)⟩,⟨Z1361,(R (R Z5136 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5655,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3353,Z6464,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z4820 u93 93),(R Z7325 u99 99),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5257 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5777,Z2507,Z2507⟩,⟨Z3569,Z6710,Z3569,Z3569⟩⟩,⟨⟨Z775,Z4960,(R (R Z7645 u28 28) u99 99),Z775⟩,⟨Z1818,(R (R Z5402 u90 90) u127 127),Z1818,Z1818⟩,⟨Z2706,Z6032,Z2706,Z2706⟩,⟨Z3830,(R Z6807 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4182 u20 20) u84 84),(R (R Z6936 u28 28) u80 80),(R u65 Z68 65)⟩,⟨Z1115,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1115,Z1115⟩,⟨Z2052,(R (R Z5550 u93 93) u127 127),Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6320 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4731 u127 127),Z7149,(R u7 Z343 7)⟩,⟨Z1387,(R (R Z5165 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2306,(R Z5686 u127 127),Z2306,Z2306⟩,⟨Z3412,Z6516,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z576 108),(R Z4867 u127 127),(R Z7418 u80 80),(R u108 Z576 108)⟩,⟨(R u1 Z1663 1),(R Z5297 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5842 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3615,(R (R Z6733 u68 68) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),Z4980,(R Z7746 u28 28),(R u65 Z840 65)⟩,⟨(R (R Z1867 u68 68) u99 99),Z5435,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6084,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3882,(R (R Z6829 u28 28) u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,Z7042,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5587,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),(R Z6374 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z7197 u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5710,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3449,Z6580,Z3449,Z3449⟩⟩,⟨⟨Z647,(R (R Z4910 u20 20) u84 84),(R Z7466 u80 80),Z647⟩,⟨Z1724,(R (R Z5333 u90 90) u93 93),Z1724,Z1724⟩,⟨Z2619,(R Z5956 u68 68),Z2619,Z2619⟩,⟨Z3663,(R (R Z6757 u68 68) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z897,(R Z5001 u127 127),(R Z7801 u99 99),Z897⟩,⟨(R Z1921 u117 117),Z5465,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6136,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4006,(R Z6848 u68 68),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R Z6877 u68 68),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5036,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u110 110),(R Z5510 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),Z6202,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,Z4514,(R Z7073 u80 80),Z295⟩,⟨(R u57 Z1245 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5626,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3325,Z6426,Z3325,Z3325⟩⟩,⟨⟨Z479,(R (R Z4798 u90 90) u127 127),(R Z7275 u99 99),Z479⟩,⟨(R Z1577 u15 15),(R Z5224 u93 93),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2451 u127 127),(R (R Z5749 u117 117) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z6654,Z3524,Z3524⟩⟩,⟨⟨(R Z703 u110 110),(R Z4944 u90 90),(R (R Z7590 u28 28) u99 99),(R Z703 u110 110)⟩,⟨Z1760,(R (R Z5372 u90 90) u127 127),Z1760,Z1760⟩,⟨Z2666,(R (R Z6004 u68 68) u99 99),Z2666,Z2666⟩,⟨Z3778,(R (R Z6788 u68 68) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4148 u20 20) u84 84),Z6898,(R u1 Z36 1)⟩,⟨Z1079,(R (R Z5061 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5532 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6266 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4646 u127 127),(R Z7118 u28 28),(R u71 Z329 71)⟩,⟨Z1369,(R (R Z5141 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 Z2282 108),Z5661,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z529 107),Z4831,(R (R Z7355 u28 28) u99 99),(R u107 Z529 107)⟩,⟨Z1637,Z5266,Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z5784 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R (R Z6716 u68 68) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z779 u15 15),(R Z4966 u93 93),(R Z7671 u99 99),(R Z779 u15 15)⟩,⟨Z1824,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1824,Z1824⟩,⟨(R Z2716 u84 84),Z6048,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3858,(R (R Z6811 u68 68) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4188 u20 20) u84 84) u127 127),Z6957,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1121,Z1121⟩,⟨(R Z2077 u120 120),(R (R Z5565 u93 93) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u108 Z3114 108),(R Z6332 u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4737 u93 93),(R Z7156 u99 99),(R u71 Z370 71)⟩,⟨Z1391,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1391,Z1391⟩,⟨Z2334,(R Z5692 u127 127),Z2334,Z2334⟩,⟨Z3424,Z6532,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4888 u127 127),(R Z7439 u80 80),Z599⟩,⟨(R u1 Z1674 1),(R Z5308 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2592,(R (R Z5849 u117 117) u127 127),Z2592,Z2592⟩,⟨Z3620,(R (R Z6738 u28 28) u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),Z4985,(R (R Z7751 u28 28) u99 99),(R u65 Z849 65)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R u56 Z2828 56),Z6102,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3899,(R Z6833 u68 68),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4355 u117 117),Z7048,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5597 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6384,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4758 u20 20) u84 84),(R Z7217 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5193 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5716 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3472,Z6600,Z3472,Z3472⟩⟩,⟨⟨Z652,(R (R Z4915 u20 20) u84 84),(R Z7474 u80 80),Z652⟩,⟨Z1735,(R Z5342 u90 90),Z1735,Z1735⟩,⟨Z2632,(R Z5968 u68 68),Z2632,Z2632⟩,⟨Z3691,(R (R Z6764 u68 68) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z913 u84 84),Z5006,Z7817,(R Z913 u84 84)⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨(R u56 Z2885 56),(R Z6144 u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4026,(R (R Z6856 u68 68) u99 99),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u127 127),Z6885,(R u65 Z23 65)⟩,⟨Z1032,(R Z5041 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4530,(R Z7077 u80 80),(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5126 u20 20) u84 84) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5633,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3331,Z6440,Z3331,Z3331⟩⟩,⟨⟨Z488,Z4807,Z7290,Z488⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5231 u93 93) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2463,(R Z5764 u117 117),Z2463,Z2463⟩,⟨Z3546,Z6670,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4951 u90 90) u127 127),(R Z7595 u28 28),(R u71 Z746 71)⟩,⟨Z1764,(R Z5380 u90 90),Z1764,Z1764⟩,⟨(R u56 Z2671 56),(R Z6012 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3801,(R Z6793 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4162 u20 20) u84 84),(R Z6907 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5066 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5538 u93 93) u117 117),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6284,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4666,Z7126,(R u7 Z335 7)⟩,⟨Z1374,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1374,Z1374⟩,⟨(R u108 Z2287 108),Z5666,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3378,(R Z6496 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z540,Z4842,(R Z7377 u99 99),Z540⟩,⟨Z1650,(R Z5273 u117 117),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z5818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R (R Z6721 u28 28) u68 68),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z4971 u93 93),(R Z7695 u28 28),Z811⟩,⟨Z1831,(R Z5421 u93 93),Z1831,Z1831⟩,⟨Z2735,Z6060,Z2735,Z2735⟩,⟨Z3862,(R Z6816 u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4231,Z6984,(R Z163 u3 3)⟩,⟨Z1126,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1126,Z1126⟩,⟨(R Z2081 u120 120),(R (R Z5571 u93 93) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6350,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4743,Z7164,(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5176 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2344 u110 110),(R Z5697 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,(R Z6548 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z618,(R (R Z4900 u117 117) u127 127),(R (R Z7448 u28 28) u80 80),Z618⟩,⟨(R u65 Z1695 65),(R Z5317 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,(R Z5856 u127 127),Z2602,Z2602⟩,⟨Z3642,(R Z6742 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z4990 u127 127),(R Z7761 u28 28),(R u65 Z856 65)⟩,⟨Z1895,Z5448,Z1895,Z1895⟩,⟨(R u56 Z2833 56),Z6116,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3947,(R (R Z6839 u28 28) u68 68),Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z269,(R Z4375 u93 93),Z7056,Z269⟩,⟨(R u56 Z1198 56),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u46 Z2141 46),Z5603,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3302 126),Z6400,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z436,(R (R Z4763 u20 20) u84 84),Z7246,Z436⟩,⟨(R u126 Z1542 126),(R Z5203 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,(R Z5728 u117 117),Z2409,Z2409⟩,⟨Z3491,Z6612,Z3491,Z3491⟩⟩,⟨⟨Z657,(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z7512 u28 28),Z657⟩,⟨Z1743,(R Z5352 u90 90),Z1743,Z1743⟩,⟨Z2643,(R Z5976 u68 68),Z2643,Z2643⟩,⟨Z3741,(R (R Z6772 u68 68) u99 99),Z3741,Z3741⟩⟩,⟨⟨Z917,(R Z5011 u127 127),Z7835,Z917⟩,⟨Z1937,(R Z5484 u117 117),Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6160,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z6861 u68 68),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39600 ok39600)
