import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s19560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112156897542188) (lf 90117) (lf 90117)) (node (lf 4228243499) (lf 7969669054559328321544) (lf 4228243499) (lf 4228243499)) (node (lf 13134568224772871192612) (lf 8191327236412815376420) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408255)) (node (node (lf 13691363460) (lf 8634085132875273601078) (lf 13691363460) (lf 13691363460)) (node (lf 1613893) (lf 5903624713299868942348) (lf 1613893) (lf 1613893)) (lf 974947) (lf 1080947480969412632)) (node (node (lf 119307280507017) (lf 1053962166686400584) (lf 119307280507017) (lf 119307280507017)) (node (lf 114362968260748) (lf 7674539170375017906196) (lf 114362968260748) (lf 114362968260748)) (lf 3293455) (lf 123151745237020)) (node (node (lf 11275640964) (lf 9372026973210245202010) (lf 11275640964) (lf 11275640964)) (node (lf 53332287332377) (lf 7674755344256643710998) (lf 53332287332377) (lf 53332287332377)) (lf 3457357) (lf 1144006672785031208))) (node (node (node (lf 1597603) (lf 123152013983788) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 8191075019440519381000) (lf 12282388627) (lf 12282388627)) (node (lf 136355549880488) (lf 7969786166841337839658) (lf 136355549880488) (lf 136355549880488)) (lf 981868287690506264)) (node (node (lf 1812111379) (lf 589882) (lf 1812111379) (lf 1812111379)) (node (lf 57729259987013) (lf 7453160222693544607756) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 119856968712216)) (node (node (lf 18143888236557) (lf 16643981384) (lf 18143888236557) (lf 18143888236557)) (node (lf 101553901350691461298487312) (lf 7969732111551181389844) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3522845) (lf 116554944118812)) (node (node (lf 2751782921) (lf 17046683748) (lf 2751782921) (lf 2751782921)) (node (lf 136354476007576) (lf 855768596293861402) (lf 136354476007576) (lf 136354476007576)) (lf 3391835) (lf 981877084455125032))) (node (node (node (lf 11074183301) (lf 1144042956669141036) (lf 11074183301) (lf 11074183301)) (node (lf 450601) (lf 765686708141637640) (lf 450601) (lf 450601)) (node (lf 7315742797) (lf 1044939574134489150) (lf 7315742797) (lf 7315742797)) (lf 83566776385560)) (node (node (lf 83572884127876) (lf 1144034160575987770) (lf 83572884127876) (lf 83572884127876)) (node (lf 57730333745161) (lf 7969741114352389636108) (lf 57730333745161) (lf 57730333745161)) (lf 16712007896) (lf 9150638986443679940632)) (node (node (lf 1318945) (lf 1080976068271964236) (lf 1318945) (lf 1318945)) (node (lf 1531272257522516036) (lf 936830091722801172) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522861) (lf 16107044892)) (node (node (lf 128104447402121) (lf 1044925281758674980) (lf 128104447402121) (lf 128104447402121)) (node (lf 12913288357932669026382) (lf 882793492593016864) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3342697) (lf 100060390408236))) (node (node (node (lf 92369178402948) (lf 1008906378532159542) (lf 92369178402948) (lf 92369178402948)) (node (lf 1432179320012849198) (lf 909801896486158344) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17047609578) (lf 1044953867785797702) (lf 17047609578) (lf 17047609578)) (lf 819738701776470040)) (node (node (lf 48930482233367) (lf 112156897542216) (lf 48930482233367) (lf 48930482233367)) (node (lf 128657491853515) (lf 5682272796012252938260) (lf 128657491853515) (lf 128657491853515)) (lf 3187075) (lf 3892674588)) (node (node (lf 15235063971) (lf 1144030862041186388) (lf 15235063971) (lf 15235063971)) (node (lf 7986733079) (lf 7969714098252183502870) (lf 7986733079) (lf 7986733079)) (lf 3440955) (lf 1080956277062205480)) (node (node (lf 1917099) (lf 6272559592575707807752) (lf 1917099) (lf 1917099)) (node (lf 123709958062288) (lf 7969759141945038684196) (lf 123709958062288) (lf 123709958062288)) (lf 3408249) (lf 131948912001068)))) (node (node (node (node (lf 155659) (lf 1117004865827602476) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 6272586614173472079880) (lf 7449600047) (lf 7449600047)) (node (lf 62129454227529) (lf 7010528451209908797478) (lf 62129454227529) (lf 62129454227529)) (lf 2953019399)) (node (node (lf 1140957193) (lf 1053942375477182518) (lf 1140957193) (lf 1140957193)) (node (lf 55531042086981) (lf 6493920523659648335884) (lf 55531042086981) (lf 55531042086981)) (lf 1007667) (lf 8265060162915189489688)) (node (node (lf 720660063086346376) (lf 123152013983816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5436465223) (lf 6051252713483388846100) (lf 5436465223) (lf 5436465223)) (lf 3227925) (lf 116553870278684)) (node (node (lf 10846928735012546469894) (lf 1117015860944076896) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 66526963769417) (lf 6125039693076896153626) (lf 66526963769417) (lf 66526963769417)) (lf 3391829) (lf 92365688209448))) (node (node (node (lf 1409359877) (lf 1144037459110920236) (lf 1409359877) (lf 1409359877)) (node (lf 4228309031) (lf 6493992579054663139336) (lf 4228309031) (lf 4228309031)) (node (lf 1925227) (lf 8560226092389193351210) (lf 1925227) (lf 1925227)) (lf 1116976278524887064)) (node (node (lf 10403094675) (lf 954875276826345530) (lf 10403094675) (lf 10403094675)) (node (lf 44535120453641) (lf 7010456379322219577356) (lf 44535120453641) (lf 44535120453641)) (lf 1040503) (lf 8634085116382599184408)) (node (node (lf 1279038238836817932) (lf 1144042956669141064) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16107839692) (lf 8560036929110215540756) (lf 16107839692) (lf 16107839692)) (lf 3277089) (lf 1144030862041055260)) (node (node (lf 26940786647049) (lf 1144046255204073572) (lf 26940786647049) (lf 26940786647049)) (node (lf 12765696389844703002650) (lf 8560172040397571784730) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3318163) (lf 1053934678895788072))) (node (node (node (lf 188423) (lf 100060390441014) (lf 188423) (lf 188423)) (node (lf 991273) (lf 792708305905909768) (lf 991273) (lf 991273)) (node (lf 7584194605) (lf 8781695118660283990078) (lf 7584194605) (lf 7584194605)) (lf 981868287690637336)) (node (node (lf 116558232961156) (lf 1144037459110920250) (lf 116558232961156) (lf 116558232961156)) (node (lf 1663051) (lf 7969786150348663422988) (lf 1663051) (lf 1663051)) (lf 1007675) (lf 92361929850908)) (node (node (lf 1297089471455658000) (lf 139651667968076) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1531272257522401300) (lf 7969903248337021779988) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309873) (lf 1117024657037197340)) (node (node (lf 128104984289417) (lf 6051162634893771505672) (lf 128104984289417) (lf 128104984289417)) (node (lf 17114587355) (lf 999887084515278880) (lf 17114587355) (lf 17114587355)) (lf 3457387) (lf 1008906378532012076))) (node (node (node (lf 352267) (lf 1116992771199664182) (lf 352267) (lf 352267)) (node (lf 2089151) (lf 1044909887320539144) (lf 2089151) (lf 2089151)) (node (lf 13577312605488510992464) (lf 8560262142076933308496) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9371765728147973521432)) (node (node (lf 2214797333) (lf 1144026463994478664) (lf 2214797333) (lf 2214797333)) (node (lf 44535388921925) (lf 675621312663830548) (lf 44535388921925) (lf 44535388921925)) (lf 3482023) (lf 6711246876)) (node (node (lf 12013887651) (lf 139652204838996) (lf 12013887651) (lf 12013887651)) (node (lf 6510288981) (lf 7453232285785140805654) (lf 6510288981) (lf 6510288981)) (lf 3244351) (lf 819747495990444072)) (node (node (lf 59926672416811) (lf 7453151213295266594824) (lf 59926672416811) (lf 59926672416811)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 3506553) (lf 116553870278700)))) (node (node (node (node (lf 548883) (lf 14227767340) (lf 548883) (lf 548883)) (node (lf 91882494582086001678942224) (lf 7674539163777948139528) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 57731139051561) (lf 7453340380972290916390) (lf 57731139051561) (lf 57731139051561)) (lf 475147)) (node (node (lf 2214731785) (lf 131953610063926) (lf 2214731785) (lf 2214731785)) (node (lf 954875284410613892) (lf 7674512144379207122956) (lf 954875284410613892) (lf 954875284410613892)) (lf 13651140118577370775602) (lf 8043735262827291246616)) (node (node (lf 972865490711117960) (lf 1144037459110920264) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6375989319) (lf 720657308937617428) (lf 6375989319) (lf 6375989319)) (lf 3293463) (lf 589852)) (node (node (lf 12215189671) (lf 139653010145376) (lf 12215189671) (lf 12215189671)) (node (lf 136904298930389) (lf 8191075029336124031002) (lf 136904298930389) (lf 136904298930389)) (lf 3539285) (lf 7822338313941447966760))) (node (node (node (lf 2483200005) (lf 136347495727148) (lf 2483200005) (lf 2483200005)) (node (lf 100617327796375) (lf 8191093033839028895752) (lf 100617327796375) (lf 100617327796375)) (node (lf 109412288167125515646877738) (lf 8191291214212866113584) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 756688305114120216)) (node (node (lf 1220629) (lf 1008922871206674490) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 6051252709085342334988) (lf 48933703852101) (lf 48933703852101)) (lf 16712130743) (lf 10201366552)) (node (node (lf 1564833) (lf 954875277900152908) (lf 1564833) (lf 1564833)) (node (lf 745555) (lf 855765297758978068) (lf 745555) (lf 745555)) (lf 3227943) (lf 15033171996)) (node (node (lf 3288670217) (lf 139654083887216) (lf 3288670217) (lf 3288670217)) (node (lf 122060489179290) (lf 8560226083593100328986) (lf 122060489179290) (lf 122060489179290)) (lf 3490145) (lf 128654135607336))) (node (node (node (lf 79790579942186610048679940) (lf 100062269489206) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638576050203) (lf 7674701293364533772296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1957999) (lf 1044942872669372484) (lf 1957999) (lf 1957999)) (lf 1053925882802307096)) (node (node (lf 10256632912558071889926) (lf 139646433263674) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 99739700883462732043010058) (lf 7969876222341210996748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 14093884496544902529118) (lf 954855485616750620)) (node (node (lf 1843361) (lf 8855419056655101018196) (lf 1843361) (lf 1843361)) (node (lf 119311307415701) (lf 8191327227616722354196) (lf 119311307415701) (lf 119311307415701)) (lf 3506485) (lf 92363808931880)) (node (node (lf 1044931881915957384) (lf 630578719320277000) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 53332689952801) (lf 8781650066171335786528) (lf 53332689952801) (lf 53332689952801)) (lf 3441009) (lf 1080963973643681836))) (node (node (node (lf 42334217805837) (lf 8265096208204882935862) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243169) (lf 8560226073697495678984) (lf 12819243169) (lf 12819243169)) (lf 132507192074417) (lf 83569595072536)) (node (node (lf 2214797321) (lf 14227767368) (lf 2214797321) (lf 2214797321)) (node (lf 12249124496039062568972) (lf 8191029990041315360788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3260681) (lf 139646432804892)) (node (node (lf 55528357437477) (lf 8855446081551400173658) (lf 55528357437477) (lf 55528357437477)) (node (lf 6510288969) (lf 7969786155846221561878) (lf 6510288969) (lf 6510288969)) (lf 3162439) (lf 100066832859176)) (node (node (lf 59926672416805) (lf 8559955857719852957704) (lf 59926672416805) (lf 59926672416805)) (node (lf 128658095751330) (lf 8560145024297365651492) (lf 128658095751330) (lf 128658095751330)) (lf 3391869) (lf 589868)))) (node (node (node (node (lf 1335429) (lf 1008926169741606956) (lf 1335429) (lf 1335429)) (node (lf 450611) (lf 7231844327605877866504) (lf 450611) (lf 450611)) (node (lf 66527500509225) (lf 8560226090190170095654) (lf 66527500509225) (lf 66527500509225)) (lf 819738698689249304)) (node (node (lf 5436088337) (lf 116553870278714) (lf 5436088337) (lf 5436088337)) (node (lf 5302198343) (lf 8781316788803793485836) (lf 5302198343) (lf 5302198343)) (lf 1859795) (lf 8855392002071987912728)) (node (node (lf 10404368996933625331722) (lf 136347495727176) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 53331750395977) (lf 6493992585651732906004) (lf 53331750395977) (lf 53331750395977)) (lf 3277083) (lf 139646433034268)) (node (node (lf 22542605918217) (lf 9372063005305799114848) (lf 22542605918217) (lf 22542605918217)) (node (lf 136354476007636) (lf 747682205236772890) (lf 136354476007636) (lf 136354476007636)) (lf 3490135) (lf 8265096200508301541416))) (node (node (node (lf 13221568645) (lf 16643981356) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161190) (lf 7674593206973476683784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 130857655943338) (lf 882809985267433534) (lf 130857655943338) (lf 130857655943338)) (lf 8633832914803465977880)) (node (node (lf 5704491029) (lf 1117009263874179130) (lf 5704491029) (lf 5704491029)) (node (lf 57729259970569) (lf 720652910891106316) (lf 57729259970569) (lf 57729259970569)) (lf 1693419988264484952) (lf 128653061865496)) (node (node (lf 1826971) (lf 9371900864724097204300) (lf 1826971) (lf 1826971)) (node (lf 14698569923) (lf 7674728321559367811092) (lf 14698569923) (lf 14698569923)) (lf 3162411) (lf 131948912345116)) (node (node (lf 92919941079177) (lf 666609718919331852) (lf 92919941079177) (lf 92919941079177)) (node (lf 69825498701915) (lf 8560027928508030550048) (lf 69825498701915) (lf 69825498701915)) (lf 3424613) (lf 9150638995239772962856))) (node (node (node (lf 79791760605869320014209030) (lf 1144014369366425654) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1564735) (lf 7453367386077380771848) (lf 1564735) (lf 1564735)) (node (lf 139654084813034) (lf 8560262135479863541828) (lf 139654084813034) (lf 139654084813034)) (lf 819738699897421848)) (node (node (lf 18143619768341) (lf 1117024657037197370) (lf 18143619768341) (lf 18143619768341)) (node (lf 129206375243971) (lf 8560226075896518934540) (lf 129206375243971) (lf 129206375243971)) (lf 140204243271870) (lf 11274616860)) (node (node (lf 2886000675) (lf 9371954912317672259668) (lf 2886000675) (lf 2886000675)) (node (lf 118761551593620) (lf 7010456384819777716246) (lf 118761551593620) (lf 118761551593620)) (lf 3227961) (lf 1008898681950535720)) (node (node (lf 90067113590792198824411146) (lf 5682263782215928414216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1585320401054597152) (lf 7674593222366639472676) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424627) (lf 119852807700524))) (node (node (node (lf 81000834017453136398098442) (lf 981884781036519478) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 13624713411) (lf 8781650052977196253192) (lf 13624713411) (lf 13624713411)) (lf 132507124957360) (lf 954846689523990552)) (node (node (lf 84122774184073) (lf 1144030862041055304) (lf 84122774184073) (lf 84122774184073)) (node (lf 112713566560397) (lf 6272586620770541846548) (lf 112713566560397) (lf 112713566560397)) (lf 3244301) (lf 12214255644)) (node (node (lf 88255274378863047984037892) (lf 1144034160576069722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286937) (lf 7674728322658879438870) (lf 5973286937) (lf 5973286937)) (lf 3490121) (lf 92365688094760)) (node (node (lf 3288719399) (lf 7010438362724686807048) (lf 3288719399) (lf 3288719399)) (node (lf 57731139018789) (lf 999889283538534436) (lf 57731139018789) (lf 57731139018789)) (lf 3506557) (lf 139646433034284))))) (node (node (node (node (node (lf 155653) (lf 13690830892) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 8191029983444245594120) (lf 7449468971) (lf 7449468971)) (node (lf 13134568226422339960868) (lf 8560262117887677497380) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3441023)) (node (node (lf 385041) (lf 8855446061760190873654) (lf 385041) (lf 385041)) (node (lf 46734412161093) (lf 6051198665889813790732) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 1116976278525247512)) (node (node (lf 88520954912905) (lf 1080983764853276744) (lf 88520954912905) (lf 88520954912905)) (node (lf 112713499443340) (lf 7969687075554907602964) (lf 112713499443340) (lf 112713499443340)) (lf 3326223) (lf 6711361564)) (node (node (lf 88858040197222780681601030) (lf 9372063002007264231514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426865737) (lf 8560226081394077073430) (lf 66526426865737) (lf 66526426865737)) (lf 3490125) (lf 918826688061177896))) (node (node (node (lf 106663500726404) (lf 15033172012) (lf 106663500726404) (lf 106663500726404)) (node (lf 303125) (lf 8560009900915381501960) (lf 303125) (lf 303125)) (node (lf 16108036264) (lf 8560081977201117233194) (lf 16108036264) (lf 16108036264)) (lf 83569594826776)) (node (node (lf 1812127763) (lf 131948912115770) (lf 1812127763) (lf 1812127763)) (node (lf 40136939708425) (lf 7674521151578461880332) (lf 40136939708425) (lf 40136939708425)) (lf 8523817079) (lf 9371927857734559154200)) (node (node (lf 15944730714125) (lf 17046683720) (lf 15944730714125) (lf 15944730714125)) (node (lf 132506252353741) (lf 8191093040436098662420) (lf 132506252353741) (lf 132506252353741)) (lf 3178785) (lf 14227767324)) (node (node (lf 7046766631) (lf 1080992560946430052) (lf 7046766631) (lf 7046766631)) (node (lf 1794139) (lf 7969849208440028119066) (lf 1794139) (lf 1794139)) (lf 3440987) (lf 1008898682219397160))) (node (node (node (lf 13221666949) (lf 1117024657037197356) (lf 13221666949) (lf 13221666949)) (node (lf 450585) (lf 7674611221371986198536) (lf 450585) (lf 450585)) (node (lf 7315742765) (lf 8560226103384309628990) (lf 7315742765) (lf 7315742765)) (lf 83567715909656)) (node (node (lf 954846693886673028) (lf 123152013983802) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485877828) (lf 7453250294686092181516) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1040507) (lf 9150666008041444212760)) (node (node (lf 53328528777241) (lf 1117004865827799116) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531272257522515988) (lf 972858889278636052) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178801) (lf 16643981340)) (node (node (lf 97318121808009) (lf 1044949471014486096) (lf 97318121808009) (lf 97318121808009)) (node (lf 140202833862875) (lf 7674728328156437577760) (lf 140202833862875) (lf 140202833862875)) (lf 3359083) (lf 918834384642424876))) (node (node (node (lf 11275534473) (lf 100062269603894) (lf 11275534473) (lf 11275534473)) (node (lf 1432213954964668462) (lf 936823494653034504) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1974385) (lf 1071984262045827142) (lf 1974385) (lf 1974385)) (lf 100065759117336)) (node (node (lf 1677910025) (lf 13690830920) (lf 1677910025) (lf 1677910025)) (node (lf 1053962173263995074) (lf 5903633724897170210836) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3227907) (lf 4832198684)) (node (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (node (lf 12618104422856315781190) (lf 6125057705276382412822) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3473723) (lf 1116985074618040360)) (node (node (lf 15704875170) (lf 6493920521460625080328) (lf 15704875170) (lf 15704875170)) (node (lf 123709958062240) (lf 8191120070829955956772) (lf 123709958062240) (lf 123709958062240)) (lf 3424633) (lf 136347495383084)))) (node (node (node (node (lf 286731) (lf 1144026463994478636) (lf 286731) (lf 286731)) (node (lf 1450033) (lf 6493947543058389352456) (lf 1450033) (lf 1450033)) (node (lf 62129454227497) (lf 792724798580326438) (lf 62129454227497) (lf 62129454227497)) (lf 2953019403)) (node (node (lf 2214731789) (lf 1080963973644058678) (lf 2214731789) (lf 2214731789)) (node (lf 117111747289283) (lf 7010429357724455305228) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 918817893578801176)) (node (node (lf 972865490711134356) (lf 15033172040) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 6376005711) (lf 6125039689778361270292) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 119852807815196)) (node (node (lf 100616656707747) (lf 1144037459110953056) (lf 100616656707747) (lf 100616656707747)) (node (lf 66526963769369) (lf 7010483408616565243930) (lf 66526963769369) (lf 66526963769369)) (lf 3424597) (lf 11274879016))) (node (node (node (lf 2483101701) (lf 819244) (lf 2483101701) (lf 2483101701)) (node (lf 4228309015) (lf 7231862342004387381256) (lf 4228309015) (lf 4228309015)) (node (lf 61030076604459) (lf 8191327239711350259754) (lf 61030076604459) (lf 61030076604459)) (lf 756688303235072024)) (node (node (lf 12013707411) (lf 112156897542202) (lf 12013707411) (lf 12013707411)) (node (lf 57730333745223) (lf 7231817308207136849932) (lf 57730333745223) (lf 57730333745223)) (lf 8523800631) (lf 8855446045267516456984)) (node (node (lf 1279039888305586188) (lf 1117024657037197384) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16107962577) (lf 765693305211404308) (lf 16107962577) (lf 16107962577)) (lf 3195173) (lf 14630469660)) (node (node (lf 2751766537) (lf 1144050653250650212) (lf 2751766537) (lf 2751766537)) (node (lf 12765696388194831515674) (lf 936833390257684506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408225) (lf 1080956277062664232))) (node (node (node (lf 319495) (lf 954863182198292534) (lf 319495) (lf 319495)) (node (lf 991257) (lf 7453277314084833198088) (lf 991257) (lf 991257)) (node (lf 7315693645) (lf 936856480001867844) (lf 7315693645) (lf 7315693645)) (lf 1008889885857513496)) (node (node (lf 116558434312324) (lf 819258) (lf 116558434312324) (lf 116558434312324)) (node (lf 50033081294923) (lf 8560081960708442816524) (lf 50033081294923) (lf 50033081294923)) (lf 1007725) (lf 819747494782369820)) (node (node (lf 1297089471455625232) (lf 9150666036628746534988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 119311307530437) (lf 8560199058696801173524) (lf 119311307530437) (lf 119311307530437)) (lf 3375413) (lf 1144050653250650140)) (node (node (lf 792726454291169416) (lf 6272523563778688778248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139653010940122) (lf 1044923081460072480) (lf 139653010940122) (lf 139653010940122)) (lf 3285391) (lf 100062269456428))) (node (node (node (lf 614411) (lf 1144014369366540342) (lf 614411) (lf 614411)) (node (lf 17114325175) (lf 7674755336560062316552) (lf 17114325175) (lf 17114325175)) (node (lf 13577312605488510992432) (lf 8560289163674697580624) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 83567716024344)) (node (node (lf 48930482233365) (lf 981901273039798344) (lf 48930482233365) (lf 48930482233365)) (node (lf 44535388921869) (lf 7453160227091591118868) (lf 44535388921869) (lf 44535388921869)) (lf 3514795) (lf 360476)) (node (node (lf 15235113123) (lf 9372062998708729348180) (lf 15235113123) (lf 15235113123)) (node (lf 5973385289) (lf 7969741119849947774998) (lf 5973385289) (lf 5973385289)) (lf 3309887) (lf 7822239234749645635624)) (node (node (lf 24741897609229) (lf 7674512142180183867400) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181475939) (lf 8560081973902582349860) (lf 7181475939) (lf 7181475939)) (lf 3187075) (lf 119852807815212)))) (node (node (node (node (lf 548899) (lf 1080980466318344236) (lf 548899) (lf 548899)) (node (lf 11216124826914795094032) (lf 7969687068957837836296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66528037642313) (lf 8781505954281794551846) (lf 66528037642313) (lf 66528037642313)) (lf 819211)) (node (node (lf 3288473609) (lf 136351656640566) (lf 3288473609) (lf 3288473609)) (node (lf 112163408068740) (lf 7969660049559096819724) (lf 112163408068740) (lf 112163408068740)) (lf 2023651) (lf 8265096191712208519192)) (node (node (lf 1269787) (lf 819272) (lf 1269787) (lf 1269787)) (node (lf 7449731143) (lf 7969714097152671875092) (lf 7449731143) (lf 7449731143)) (lf 3162395) (lf 128649974579228)) (node (node (lf 12215181474) (lf 9150639026026098540640) (lf 12215181474) (lf 12215181474)) (node (lf 123709622493337) (lf 8560009910810986151962) (lf 123709622493337) (lf 123709622493337)) (lf 3359063) (lf 918826689671823400))) (node (node (node (lf 9463472261) (lf 139646433263660) (lf 9463472261) (lf 9463472261)) (node (lf 105015642742935) (lf 8560027915313891016712) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407411765419) (lf 8191327243009885143088) (lf 131407411765419) (lf 131407411765419)) (lf 7822176175558769311768)) (node (node (lf 1946361877) (lf 116554944118842) (lf 1946361877) (lf 1946361877)) (node (lf 57729796874309) (lf 6125039685380314759180) (lf 57729796874309) (lf 57729796874309)) (lf 17114783927) (lf 1080947480969642008)) (node (node (lf 1826977) (lf 116561923440716) (lf 1826977) (lf 1826977)) (node (lf 14698586323) (lf 7969849205141493235732) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 1053965465221333020)) (node (node (lf 57727649128457) (lf 139654620758136) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410617757850) (lf 8191327230915257237530) (lf 120410617757850) (lf 120410617757850)) (lf 3514795) (lf 131952670539816))) (node (node (node (lf 79791760533807327459983364) (lf 12214288438) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957909034) (lf 8191210127429340741640) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69826572574827) (lf 7969930296323065118788) (lf 69826572574827) (lf 69826572574827)) (lf 1080947480969183256)) (node (node (lf 12282175639) (lf 16643981370) (lf 12282175639) (lf 12282175639)) (node (lf 99740291179273090748661770) (lf 8560172032700990390284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 14093884496544902529086) (lf 981877083783626780)) (node (node (lf 15100813465) (lf 1008922871475208276) (lf 15100813465) (lf 15100813465)) (node (lf 118761551708356) (lf 8560262109091584475156) (lf 118761551708356) (lf 118761551708356)) (lf 3522869) (lf 918826688060948520)) (node (node (lf 1044931881915941000) (lf 7453115184498247565320) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1585320401457315920) (lf 8781695102167609573408) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457393) (lf 1144014369366392876))) (node (node (node (lf 80999653353768227677749252) (lf 116560447045686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450145) (lf 8191327221019652587528) (lf 1450145) (lf 1450145)) (lf 132507191877809) (lf 10201022488)) (node (node (lf 48930482233353) (lf 1053958868151468104) (lf 48930482233353) (lf 48930482233353)) (node (lf 12249124497688531337228) (lf 8559964871516177481748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293449) (lf 100059450884124)) (node (node (lf 6778331173) (lf 9150593986731289870426) (lf 6778331173) (lf 6778331173)) (node (lf 8120967257) (lf 7453340372176197894166) (lf 8120967257) (lf 8120967257)) (lf 3227975) (lf 8855256902879259574312)) (node (node (lf 59926672416781) (lf 5682272789415183171592) (lf 59926672416781) (lf 59926672416781)) (node (lf 57731139264581) (lf 7969876235535350530084) (lf 57731139264581) (lf 57731139264581)) (lf 3416479) (lf 128649974579244)))) (node (node (node (node (lf 1597573) (lf 14630469676) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 720650711867850760) (lf 483379) (lf 483379)) (node (lf 13282196222757233557544) (lf 8191327237512327004198) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 83566776254488)) (node (node (lf 5436219409) (lf 119852807815226) (lf 5436219409) (lf 5436219409)) (node (lf 12027628456416746422278) (lf 6124994649384040972300) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1859763) (lf 9150539907251877609496)) (node (node (lf 10404369013426366930954) (lf 139646433263688) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 62127843418185) (lf 7231862348601457147924) (lf 62127843418185) (lf 62127843418185)) (lf 3391773) (lf 112156897542172)) (node (node (lf 3288670247) (lf 15704342628) (lf 3288670247) (lf 3288670247)) (node (lf 123159866671256) (lf 7969741122048971030554) (lf 123159866671256) (lf 123159866671256)) (lf 3227993) (lf 954855486690852904))) (node (node (node (lf 10000375941) (lf 17046683692) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 8191102041038283653128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 129207784521898) (lf 7674728344649111994430) (lf 129207784521898) (lf 129207784521898)) (lf 9150341748868272947224)) (node (node (lf 83418980732527781374738436) (lf 1144030862041055290) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 57730333810761) (lf 8560009903114404757516) (lf 57730333810761) (lf 57730333810761)) (lf 136905775456473) (lf 131951596797976)) (node (node (lf 1564823) (lf 9150593979034708475980) (lf 1564823) (lf 1564823)) (node (lf 1744981) (lf 7969876226739257507860) (lf 1744981) (lf 1744981)) (lf 3244331) (lf 136347495727132)) (node (node (lf 128104447402149) (lf 738667312957390860) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523620447) (lf 8191102054232423186464) (lf 8523620447) (lf 8523620447)) (lf 3457381) (lf 9150666016837537234984))) (node (node (node (lf 92919001325701) (lf 918834384642572342) (lf 92919001325701) (lf 92919001325701)) (node (lf 34638576148527) (lf 7674728314962298044424) (lf 34638576148527) (lf 34638576148527)) (node (lf 16108085482) (lf 972891874627551302) (lf 16108085482) (lf 16108085482)) (lf 7527091320773662916632)) (node (node (lf 1677910037) (lf 1144050653250650170) (lf 1677910037) (lf 1677910037)) (node (lf 129207314784459) (lf 8191327223218675843084) (lf 129207314784459) (lf 129207314784459)) (lf 140204243140798) (lf 1116985074618007580)) (node (node (lf 11208532131) (lf 14227898452) (lf 11208532131) (lf 11208532131)) (node (lf 6376071239) (lf 693636810684973078) (lf 6376071239) (lf 6376071239)) (lf 3277113) (lf 92365687980072)) (node (node (lf 90068884532267569981440010) (lf 5903624711100845686792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123710025179345) (lf 8191102056431446442020) (lf 123710025179345) (lf 123710025179345)) (lf 3506547) (lf 123151745237036))) (node (node (node (lf 1155204) (lf 119858981978166) (lf 1155204) (lf 1155204)) (node (lf 14161584323) (lf 8781695088973470040072) (lf 14161584323) (lf 14161584323)) (lf 132507124760752) (lf 1008889885857742872)) (node (node (lf 119307280507029) (lf 1008926169741606984) (lf 119307280507029) (lf 119307280507029)) (node (lf 114912724033677) (lf 7010456383720266088468) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 1144014369366392860)) (node (node (lf 92370051022980) (lf 131956025983066) (lf 92370051022980) (lf 92370051022980)) (node (lf 8120901657) (lf 8560172038198548529174) (lf 8120901657) (lf 8120901657)) (lf 3195211) (lf 11274764328)) (node (node (lf 4228259887) (lf 7231799291609604079624) (lf 4228259887) (lf 4228259887)) (node (lf 13134568226422340206660) (lf 1044925280483328036) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539325) (lf 954875276826345516))))) (node (node (node (node (node (lf 286725) (lf 1053954470104891436) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 8559964864919107715080) (lf 4228243495) (lf 4228243495)) (node (lf 1908841) (lf 8560289139485441769508) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 647185) (lf 9150593966940080570422) (lf 647185) (lf 647185)) (node (lf 55530505183301) (lf 6124985642184786214924) (lf 55530505183301) (lf 55530505183301)) (lf 1007715) (lf 1143997876692123672)) (node (node (lf 119307280490633) (lf 1117012562409111624) (lf 119307280490633) (lf 119307280490633)) (node (lf 114362968211596) (lf 8191048004439824875540) (lf 114362968211596) (lf 114362968211596)) (lf 3178773) (lf 136347495383068)) (node (node (lf 10846892702916925472774) (lf 15033204832) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933972287513) (lf 8781650060673777647638) (lf 48933972287513) (lf 48933972287513)) (lf 3342673) (lf 954855485617012776))) (node (node (node (lf 1089541) (lf 1080987063388209196) (lf 1089541) (lf 1089541)) (node (lf 169328146415636) (lf 6125057697579801018376) (lf 169328146415636) (lf 169328146415636)) (node (lf 16644907176) (lf 936842186350706730) (lf 16644907176) (lf 16644907176)) (lf 10200776728)) (node (node (lf 3422773267) (lf 136347495497786) (lf 3422773267) (lf 3422773267)) (node (lf 48933703852103) (lf 6051225687487578062860) (lf 48933703852103) (lf 48933703852103)) (lf 991351) (lf 1008889886126374936)) (node (node (lf 18143888187405) (lf 1080992560946430024) (lf 18143888187405) (lf 18143888187405)) (node (lf 131956429430988) (lf 6272640663966070390804) (lf 131956429430988) (lf 131956429430988)) (lf 3211553) (lf 1080980466318344220)) (node (node (lf 57727112241161) (lf 1117021358502264932) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232909840411) (lf 882790194058133530) (lf 52232909840411) (lf 52232909840411)) (lf 3490139) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 1144046255204073516) (lf 13221798021) (lf 13221798021)) (node (lf 991287) (lf 8191120055436793167880) (lf 991287) (lf 991287)) (node (lf 7584194661) (lf 8191327250706466537534) (lf 7584194661) (lf 7584194661)) (lf 918817891967926296)) (node (node (lf 116558434312338) (lf 15033172026) (lf 116558434312338) (lf 116558434312338)) (node (lf 99135164195684672269221896) (lf 7969759128750899150860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1007723) (lf 9372026936926361485336)) (node (node (lf 1297054836503805968) (lf 1144026463994675276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12544182333624451366932) (lf 999880487445512212) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244337) (lf 17046683676)) (node (node (lf 128104984289445) (lf 1044953869060997208) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101321435) (lf 8560172043696106668064) (lf 15101321435) (lf 15101321435)) (lf 3391851) (lf 954863182198259756))) (node (node (node (lf 106507) (lf 12214403126) (lf 106507) (lf 106507)) (node (lf 1564855) (lf 972852292208869384) (lf 1564855) (lf 1564855)) (node (lf 62129856913457) (lf 8781695125257353756746) (lf 62129856913457) (lf 62129856913457)) (lf 8855256894083166552088)) (node (node (lf 5972893719) (lf 1080976068271767624) (lf 5972893719) (lf 5972893719)) (node (lf 128657491845314) (lf 6272568606372032331796) (lf 128657491845314) (lf 128657491845314)) (lf 3318163) (lf 112155286667292)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (node (lf 12618104422856315781142) (lf 7010501420816051503126) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3506491) (lf 1144006672784916520)) (node (node (lf 26941055131685) (lf 7010429355525432049672) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709957996704) (lf 8560054952304818077732) (lf 123709957996704) (lf 123709957996704)) (lf 3449251) (lf 139646432919596)))) (node (node (node (node (lf 548875) (lf 1008922871206674476) (lf 548875) (lf 548875)) (node (lf 62125695672361) (lf 7010456377123196321800) (lf 62125695672361) (lf 62125695672361)) (node (lf 66527500738633) (lf 7969786164642314584102) (lf 66527500738633) (lf 66527500738633)) (lf 360459)) (node (node (lf 3288473613) (lf 1144014369366769718) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289221) (lf 7231790286609372577804) (lf 117111747289221) (lf 117111747289221)) (lf 811059) (lf 112160387203096)) (node (node (lf 972861642219094152) (lf 1080987063388209224) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7449747535) (lf 7010483405318030360596) (lf 7449747535) (lf 7449747535)) (lf 3227927) (lf 123151745351708)) (node (node (lf 100066833784994) (lf 131956428636256) (lf 100066833784994) (lf 100066833784994)) (node (lf 66526426767385) (lf 7231844337501482516506) (lf 66526426767385) (lf 66526426767385)) (lf 3473749) (lf 1116985074618269736))) (node (node (node (lf 1409392645) (lf 128649974808620) (lf 1409392645) (lf 1409392645)) (node (lf 3691307031) (lf 738665110377365512) (lf 3691307031) (lf 3691307031)) (node (lf 109412288176133265261609034) (lf 8781695107665167712298) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 6715371531134182948888)) (node (node (lf 14161191059) (lf 1144026463994478650) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964745) (lf 693631313126834188) (lf 48933166964745) (lf 48933166964745)) (lf 974903) (lf 9150593950447406153752)) (node (node (lf 1319067) (lf 1144046255204073544) (lf 1319067) (lf 1319067)) (node (lf 696403) (lf 7969759133148945661972) (lf 696403) (lf 696403)) (lf 3162407) (lf 1080983764853276700)) (node (node (lf 7046766629) (lf 136355146301546) (lf 7046766629) (lf 7046766629)) (node (lf 122060489244874) (lf 1044919782925189146) (lf 122060489244874) (lf 122060489244874)) (lf 3440993) (lf 1116985074618499112))) (node (node (node (lf 581639) (lf 981884780365168694) (lf 581639) (lf 581639)) (node (lf 8120508441) (lf 8191147077034557440008) (lf 8120508441) (lf 8120508441)) (node (lf 7315693613) (lf 972885277557702724) (lf 7315693613) (lf 7315693613)) (lf 83569594957848)) (node (node (lf 1237015) (lf 128649974808634) (lf 1237015) (lf 1237015)) (node (lf 50032947060803) (lf 882782497476739084) (lf 50032947060803) (lf 50032947060803)) (lf 25502367852) (lf 92362869375004)) (node (node (lf 10625756950164750401552) (lf 9372062994310682837068) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 119311307530389) (lf 8191291198819703324692) (lf 119311307530389) (lf 119311307530389)) (lf 3424565) (lf 819747494782402600)) (node (node (lf 1044931881915957412) (lf 6493884492663606050824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1843297) (lf 8191291205416773091360) (lf 1843297) (lf 1843297)) (lf 3375473) (lf 12214255660))) (node (node (node (lf 1155085) (lf 918834386253217846) (lf 1155085) (lf 1155085)) (node (lf 1564849) (lf 7969930263337716285448) (lf 1564849) (lf 1564849)) (node (lf 13577312604388730732592) (lf 8560289168072744091736) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 981868287690752024)) (node (node (lf 1677893641) (lf 1008922871206674504) (lf 1677893641) (lf 1677893641)) (node (lf 42336231399437) (lf 7674521155976508391444) (lf 42336231399437) (lf 42336231399437)) (lf 3178761) (lf 131948911886364)) (node (node (lf 1351717) (lf 1008926170010091610) (lf 1351717) (lf 1351717)) (node (lf 8120901717) (lf 8560036930209727168534) (lf 8120901717) (lf 8120901717)) (lf 3350935) (lf 8264961092519480180776)) (node (node (lf 59926403964965) (lf 7969660047360073564168) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772442819) (lf 855774093852000292) (lf 15772442819) (lf 15772442819)) (lf 3219847) (lf 123151745351724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874179116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686377) (lf 8191047997842755108872) (lf 16174686377) (lf 16174686377)) (node (lf 66528037642281) (lf 7674728331454972461094) (lf 66528037642281) (lf 66528037642281)) (lf 756688302966538264)) (node (node (lf 5435957257) (lf 139650191573046) (lf 5435957257) (lf 5435957257)) (node (lf 116561454579844) (lf 8191020978444014092300) (lf 116561454579844) (lf 116561454579844)) (lf 2023635) (lf 954846690597830680)) (node (node (lf 50031738724379) (lf 128649974808648) (lf 50031738724379) (lf 50031738724379)) (node (lf 7449862223) (lf 8560009907512451268628) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 131948912115740)) (node (node (lf 1384489) (lf 9150666047623862812768) (lf 1384489) (lf 1384489)) (node (lf 136903762026649) (lf 6493992588950267789338) (lf 136903762026649) (lf 136903762026649)) (lf 3408215) (lf 112161460944936))) (node (node (node (lf 10000343173) (lf 15704342572) (lf 10000343173) (lf 10000343173)) (node (lf 135802505322647) (lf 6494001586253917896712) (lf 135802505322647) (lf 135802505322647)) (node (lf 130857656139978) (lf 8560289146082511536176) (lf 130857656139978) (lf 130857656139978)) (lf 756688306993168408)) (node (node (lf 46731190542357) (lf 14227767354) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120437257) (lf 7010483400919983849484) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 1116976278525476888)) (node (node (lf 1269911) (lf 8855392030659290234956) (lf 1269911) (lf 1269911)) (node (lf 14295916739) (lf 8191210134026410508308) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 1117015860944044060)) (node (node (lf 7046766601) (lf 9150666053121420951658) (lf 7046766601) (lf 7046766601)) (node (lf 1826911) (lf 8781650062872800903194) (lf 1826911) (lf 1826911)) (lf 3375461) (lf 136350717116456))) (node (node (node (lf 79791760605864921497911300) (lf 1053942375476838454) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909018) (lf 8560145008904202862600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69826572574799) (lf 8191291225207982391364) (lf 69826572574799) (lf 69826572574799)) (lf 1116976278525018136)) (node (node (lf 100065759912082) (lf 1117021358502264890) (lf 100065759912082) (lf 100065759912082)) (node (lf 99740291233317385788735498) (lf 936825693676290060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 14093884496544902398014) (lf 1008898681950502940)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 118761551708308) (lf 8560289130689348747284) (lf 118761551708308) (lf 118761551708308)) (lf 3178809) (lf 954855485616783400)) (node (node (lf 25841543503907) (lf 7674476113383164837896) (lf 25841543503907) (lf 25841543503907)) (node (lf 1585320401457315872) (lf 6494001601647080685604) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023) (lf 4832313388))) (node (node (node (lf 81000833945388945089052676) (lf 9150539923744552026166) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12752126112) (lf 8560262102494514708488) (lf 12752126112) (lf 12752126112)) (lf 132506789224625) (lf 1116976278525132824)) (node (node (lf 5972959257) (lf 1080980466318344264) (lf 5972959257) (lf 5972959257)) (node (lf 114912724082885) (lf 6051225691885624573972) (lf 114912724082885) (lf 114912724082885)) (lf 3178765) (lf 100060390408220)) (node (node (lf 6778363941) (lf 14630551642) (lf 6778363941) (lf 6778363941)) (node (lf 6510288921) (lf 882787995034877974) (lf 6510288921) (lf 6510288921)) (lf 3293511) (lf 9150404808059149271080)) (node (node (lf 11068532857727317475340) (lf 5903633718300100444168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59930162520101) (lf 8560172045895129923620) (lf 59930162520101) (lf 59930162520101)) (lf 3441021) (lf 131948912115756)))) (node (node (node (node (lf 1335443) (lf 1080983764853276716) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 7674566185375712411656) (lf 3959873587) (lf 3959873587)) (node (lf 136905372803241) (lf 8560289140584953397286) (lf 136905372803241) (lf 136905372803241)) (lf 83567715778584)) (node (node (lf 1204243) (lf 123151745351738) (lf 1204243) (lf 1204243)) (node (lf 44535120453701) (lf 7010438364923710062604) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 8265123213309972791320)) (node (node (lf 14631002258) (lf 15704342600) (lf 14631002258) (lf 14631002258)) (node (lf 62128917192781) (lf 738671707447132180) (lf 62128917192781) (lf 62128917192781)) (lf 3440925) (lf 13690830876)) (node (node (lf 26940786663433) (lf 16107044964) (lf 26940786663433) (lf 26940786663433)) (node (lf 1117015867454554264) (lf 8191120065332397817882) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277145) (lf 116559507521576))) (node (node (node (lf 11074117765) (lf 1080992560946429996) (lf 11074117765) (lf 11074117765)) (node (lf 1107986125593821334) (lf 8560036922513145774088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7584194667) (lf 8560172060188781084734) (lf 7584194667) (lf 7584194667)) (lf 9371702677753190219800)) (node (node (lf 117108257235091) (lf 119853479051322) (lf 117108257235091) (lf 117108257235091)) (node (lf 48933703852041) (lf 7969732107153134878732) (lf 48933703852041) (lf 48933703852041)) (lf 16712122600) (lf 136349643374616)) (node (node (lf 1826967) (lf 13691027532) (lf 1826967) (lf 1826967)) (node (lf 46734814781461) (lf 8191237155624174780436) (lf 46734814781461) (lf 46734814781461)) (lf 3260715) (lf 139646433263644)) (node (node (lf 97318121824393) (lf 1044912087619141644) (lf 97318121824393) (lf 97318121824393)) (node (lf 69825498701903) (lf 8191120068630932701216) (lf 69825498701903) (lf 69825498701903)) (lf 3506533) (lf 9372062974519473537064))) (node (node (node (lf 10201669764) (lf 954863182198407222) (lf 10201669764) (lf 10201669764)) (node (lf 69823216705591) (lf 8191237149027105013768) (lf 69823216705591) (lf 69823216705591)) (node (lf 139654084813034) (lf 999913472794427462) (lf 139654084813034) (lf 139654084813034)) (lf 8043600154838469885976)) (node (node (lf 18143619768329) (lf 954875276826345544) (lf 18143619768329) (lf 18143619768329)) (node (lf 119860459299010) (lf 8560289126291302236172) (lf 119860459299010) (lf 119860459299010)) (lf 140203706269886) (lf 1144006672784883740)) (node (node (lf 11476967587) (lf 1080980466318475348) (lf 11476967587) (lf 11476967587)) (node (lf 5973270551) (lf 7969687076654419230742) (lf 5973270551) (lf 5973270551)) (lf 3359035) (lf 11274649640)) (node (node (lf 1400994) (lf 6051198663690790535176) (lf 1400994) (lf 1400994)) (node (lf 123710025113761) (lf 8560036937906308562980) (lf 123710025113761) (lf 123710025113761)) (lf 3252619) (lf 6711361580))) (node (node (node (lf 13691363460) (lf 1008906378800791606) (lf 13691363460) (lf 13691363460)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (lf 132506722107568) (lf 83569595187224)) (node (node (lf 88520954929289) (lf 119853479051336) (lf 88520954929289) (lf 88520954929289)) (node (lf 114362968260804) (lf 7231817312605183361044) (lf 114362968260804) (lf 114362968260804)) (lf 3244303) (lf 4832313372)) (node (node (lf 11275640994) (lf 136354072559706) (lf 11275640994) (lf 11275640994)) (node (lf 53332287332425) (lf 936831191234428950) (lf 53332287332425) (lf 53332287332425)) (lf 3391821) (lf 1053934678895444008)) (node (node (lf 7449485359) (lf 675614715594063880) (lf 7449485359) (lf 7449485359)) (node (lf 13134568226422340206628) (lf 8191291207615796346916) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359103) (lf 981896874993221676))))) (node (node (node (node (node (lf 548869) (lf 1080976068271767596) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 6051225685288554807304) (lf 7449468967) (lf 7449468967)) (node (lf 66528037642341) (lf 8781650068370359042084) (lf 66528037642341) (lf 66528037642341)) (lf 83564762955783)) (node (node (lf 9961593105863934033926) (lf 12214632502) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 55531042054213) (lf 6272559594774731063308) (lf 55531042054213) (lf 55531042054213)) (lf 1007699) (lf 7822338305145354944536)) (node (node (lf 119307817394313) (lf 1144034160575987784) (lf 119307817394313) (lf 119307817394313)) (node (lf 5436465227) (lf 8559982885914686996500) (lf 5436465227) (lf 5436465227)) (lf 3195157) (lf 112155286896668)) (node (node (lf 10846928731713944436742) (lf 1080987063388242016) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 66526426865689) (lf 6051252716781923729434) (lf 66526426865689) (lf 66526426865689)) (lf 3375445) (lf 981877083783888936))) (node (node (node (lf 872488965) (lf 1117015860944044076) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 6272631650169745866760) (lf 1499191) (lf 1499191)) (node (lf 136355549880488) (lf 1071950177185087530) (lf 136355549880488) (lf 136355549880488)) (lf 1080947480969052184)) (node (node (lf 10134659219) (lf 139646433034298) (lf 10134659219) (lf 10134659219)) (node (lf 57729796874311) (lf 6125012663782550487052) (lf 57729796874311) (lf 57729796874311)) (lf 8121147447) (lf 123155503644696)) (node (node (lf 1279039888305635348) (lf 1117021358502264904) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15034097868) (lf 7969741118750436147220) (lf 15034097868) (lf 15034097868)) (lf 3244321) (lf 1117009263874179100)) (node (node (lf 3288670245) (lf 1117024657037197412) (lf 3288670245) (lf 3288670245)) (node (lf 12765696389844703002698) (lf 7674728324857902694426) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162463) (lf 11275108392))) (node (node (node (lf 73735) (lf 1144050653250650156) (lf 73735) (lf 73735)) (node (lf 335897) (lf 8560054936911655288840) (lf 335897) (lf 335897)) (node (lf 7584194637) (lf 8781623061066245931070) (lf 7584194637) (lf 7584194637)) (lf 954846689523761176)) (node (node (lf 954846693886673028) (lf 1117015860944044090) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485861384) (lf 8560054939110678544396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1007707) (lf 9372062965723380514840)) (node (node (lf 10625756950164750401552) (lf 136353133035596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1531270608053633044) (lf 1044916484390305812) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260721) (lf 1117021358502264860)) (node (node (lf 128104447385737) (lf 5460866824533992112136) (lf 128104447385737) (lf 128104447385737)) (node (lf 17114603743) (lf 936836688792567840) (lf 17114603743) (lf 17114603743)) (lf 3441003) (lf 981884780365135916))) (node (node (node (lf 221195) (lf 1080963973643829302) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 999873890375745544) (lf 17114325175) (lf 17114325175)) (node (lf 62129856716849) (lf 8191327260602071187536) (lf 62129856716849) (lf 62129856716849)) (lf 9150404799263056248856)) (node (node (lf 18143619751945) (lf 1117004865827602504) (lf 18143619751945) (lf 18143619751945)) (node (lf 1679437) (lf 7010438369321756573716) (lf 1679437) (lf 1679437)) (lf 3350935) (lf 123151745122332)) (node (node (lf 15235080355) (lf 136353669906516) (lf 15235080355) (lf 15235080355)) (node (lf 1777753) (lf 8191093041535610290198) (lf 1777753) (lf 1777753)) (lf 3162431) (lf 819747495050919976)) (node (node (lf 26941055131661) (lf 666607516339306504) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709555343520) (lf 792723699068698660) (lf 123709555343520) (lf 123709555343520)) (lf 3473785) (lf 112155286896684)))) (node (node (node (node (lf 286739) (lf 116554944118828) (lf 286739) (lf 286739)) (node (lf 11215841098488869093392) (lf 693629114103578632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66527500738601) (lf 855775193363628070) (lf 66527500738601) (lf 66527500738601)) (lf 12214255623)) (node (node (lf 5435957261) (lf 128655075131446) (lf 5435957261) (lf 5435957261)) (node (lf 116561924366530) (lf 666609715362562060) (lf 116561924366530) (lf 116561924366530)) (lf 679987) (lf 8855355973274968883224)) (node (node (lf 972865490711134344) (lf 1117015860944044104) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5302214727) (lf 7231844334202947633172) (lf 5302214727) (lf 5302214727)) (lf 3277079) (lf 6711476252)) (node (node (lf 11275657378) (lf 136354475212896) (lf 11275657378) (lf 11275657378)) (node (lf 103972048137830297449857048) (lf 720660607472500762) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3490133) (lf 1144006672785145896))) (node (node (node (lf 2483134469) (lf 131948912345132) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 7674584199774221926408) (lf 34638307581975) (lf 34638307581975)) (node (lf 109412288176133265261609002) (lf 7969876242132420296752) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 756688304174596120)) (node (node (lf 12013756563) (lf 981901273039798330) (lf 12013756563) (lf 12013756563)) (node (lf 57729259986953) (lf 8559982881516640485388) (lf 57729259986953) (lf 57729259986953)) (lf 17114800375) (lf 9371954879332323426328)) (node (node (lf 1319063) (lf 1144050653250650184) (lf 1319063) (lf 1319063)) (node (lf 6107603027) (lf 7969786154746709934100) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 1144034160575987740)) (node (node (lf 57727112224777) (lf 136355548954736) (lf 57727112224777) (lf 57727112224777)) (node (lf 122060489244826) (lf 8781559990880253329434) (lf 122060489244826) (lf 122060489244826)) (lf 3473761) (lf 1144006672785375272))) (node (node (node (lf 1122313) (lf 1008906378532044854) (lf 1122313) (lf 1122313)) (node (lf 1405189058061467672) (lf 855758700689211400) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 7315497005) (lf 999906875724578884) (lf 7315497005) (lf 7315497005)) (lf 10200907800)) (node (node (lf 3691192343) (lf 131948912345146) (lf 3691192343) (lf 3691192343)) (node (lf 58829979623499) (lf 7674728317161321299980) (lf 58829979623499) (lf 58829979623499)) (lf 2089087) (lf 92363808899100)) (node (node (lf 1319065) (lf 119860995244116) (lf 1319065) (lf 1319065)) (node (lf 117112149942421) (lf 8560226080294565445652) (lf 117112149942421) (lf 117112149942421)) (lf 3473717) (lf 92362869407784)) (node (node (lf 1044928033423917192) (lf 7231754255613330292744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332690018337) (lf 8560226086891635212320) (lf 53332690018337) (lf 53332690018337)) (lf 3408241) (lf 1053942375476805676))) (node (node (node (lf 24740957888517) (lf 112162400469046) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564833) (lf 8191291192222633558024) (lf 1564833) (lf 1564833)) (node (lf 132507192074449) (lf 8781695136252470034526) (lf 132507192074449) (lf 132507192074449)) (lf 1008889885857628184)) (node (node (lf 5972893717) (lf 116554944118856) (lf 5972893717) (lf 5972893717)) (node (lf 44535388872717) (lf 7969669061156398088212) (lf 44535388872717) (lf 44535388872717)) (lf 3227913) (lf 136347495268380)) (node (node (lf 3020234789) (lf 123159932829786) (lf 3020234789) (lf 3020234789)) (node (lf 5973385241) (lf 792716002487304214) (lf 5973385241) (lf 5973385241)) (lf 3547567) (lf 819747497869492264)) (node (node (lf 26941055082509) (lf 8191020976244990836744) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772442787) (lf 8191210142822503530532) (lf 15772442787) (lf 15772442787)) (lf 3375485) (lf 6711476268)))) (node (node (node (node (lf 1204357) (lf 1144030862041055276) (lf 1204357) (lf 1204357)) (node (lf 16107577512) (lf 8559982879317617229832) (lf 16107577512) (lf 16107577512)) (node (lf 62129453998121) (lf 936839987327451174) (lf 62129453998121) (lf 62129453998121)) (lf 83565836730392)) (node (node (lf 3288604689) (lf 9372026953419035902006) (lf 3288604689) (lf 3288604689)) (node (lf 116561924366468) (lf 8559955859918876213260) (lf 116561924366468) (lf 116561924366468)) (lf 2023603) (lf 116558433779736)) (node (node (lf 10404224881745549475850) (lf 131948912345160) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1712209) (lf 6125057704176870785044) (lf 1712209) (lf 1712209)) (lf 3244315) (lf 136347495497756)) (node (node (lf 2751782949) (lf 9372026976508780085344) (lf 2751782949) (lf 2751782949)) (node (lf 136904298930329) (lf 8191093043734633545754) (lf 136904298930329) (lf 136904298930329)) (lf 3424599) (lf 9371864816135868874792))) (node (node (node (lf 11074084997) (lf 16107044908) (lf 11074084997) (lf 11074084997)) (node (lf 855784546461073558) (lf 747672309632122888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 130857656139946) (lf 8781650074967428808752) (lf 130857656139946) (lf 130857656139946)) (lf 92369177608216)) (node (node (lf 5704458261) (lf 1053958868151468090) (lf 5704458261) (lf 5704458261)) (node (lf 57730333745221) (lf 7231844329804901122060) (lf 57730333745221) (lf 57730333745221)) (lf 8121032793) (lf 1143997876692353048)) (node (node (lf 1564827) (lf 9150539935839179931724) (lf 1564827) (lf 1564827)) (node (lf 14295916691) (lf 8560145015501272629268) (lf 14295916691) (lf 14295916691)) (lf 3326247) (lf 819228)) (node (node (lf 97318121824421) (lf 9372063010803357253738) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510338139) (lf 8191093047033168429088) (lf 6510338139) (lf 6510338139)) (lf 3391845) (lf 139649252048936))) (node (node (node (lf 79791760605869319544422404) (lf 1080963973643714614) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11585104749883086422042) (lf 882780298453483528) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140203907735787) (lf 8560226106682844512324) (lf 140203907735787) (lf 140203907735787)) (lf 1143997876691894296)) (node (node (lf 1253401) (lf 1144042956669141050) (lf 1253401) (lf 1253401)) (node (lf 120410282221763) (lf 1044912086343794700) (lf 120410282221763) (lf 120410282221763)) (lf 140204243271902) (lf 92365687947292)) (node (node (lf 2617548835) (lf 9150593983432754987092) (lf 2617548835) (lf 2617548835)) (node (lf 117112082825364) (lf 6125012669280108625942) (lf 117112082825364) (lf 117112082825364)) (lf 3211577) (lf 981877083783659560)) (node (node (lf 58827831877675) (lf 5534689829625983565832) (lf 58827831877675) (lf 58827831877675)) (node (lf 12986944728738332016672) (lf 747687702794911780) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359091) (lf 116553870164012))) (node (node (node (lf 81000834017446539126980612) (lf 9371900852629469298742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033746499) (lf 8560289124092278980616) (lf 5033746499) (lf 5033746499)) (lf 132507124957392) (lf 918817891968155672)) (node (node (lf 5972893705) (lf 1117009263874179144) (lf 5972893705) (lf 5972893705)) (node (lf 114912724082829) (lf 6125012668180596998164) (lf 114912724082829) (lf 114912724082829)) (lf 3195149) (lf 1008906378532012060)) (node (node (lf 6778298373) (lf 1080983764853358682) (lf 6778298373) (lf 6778298373)) (node (lf 8120901705) (lf 7453367393773962166294) (lf 8120901705) (lf 8120901705)) (lf 3457353) (lf 92363809046568)) (node (node (lf 3288719403) (lf 6493929528659879837704) (lf 3288719403) (lf 3288719403)) (node (lf 55531981545509) (lf 936838887815823396) (lf 55531981545509) (lf 55531981545509)) (lf 3473789) (lf 136347495497772)))) (node (node (node (node (lf 1597587) (lf 1117012562409111596) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 7969714090555602108424) (lf 12282388643) (lf 12282388643)) (node (lf 16644964585) (lf 792726997603581994) (lf 16644964585) (lf 16644964585)) (lf 954846689523630104)) (node (node (lf 1543675923) (lf 6711476282) (lf 1543675923) (lf 1543675923)) (node (lf 48933166964805) (lf 7231799293808627335180) (lf 48933166964805) (lf 48933166964805)) (lf 135255098540210) (lf 981868288362102808)) (node (node (lf 18143888236565) (lf 16107044936) (lf 18143888236565) (lf 18143888236565)) (node (lf 62128917192777) (lf 7674584206371291693076) (lf 62128917192777) (lf 62128917192777)) (lf 3490077) (lf 981901273039798300)) (node (node (lf 57727649128487) (lf 16643981412) (lf 57727649128487) (lf 57727649128487)) (node (lf 136354006204568) (lf 8560054946807259938842) (lf 136354006204568) (lf 136354006204568)) (lf 3359067) (lf 9371900844932887904296))) (node (node (node (lf 13221601413) (lf 1117021358502264876) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220062870) (lf 6494019600652427411464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315742821) (lf 936853181466984510) (lf 7315742821) (lf 7315742821)) (lf 819738698689380376)) (node (node (lf 117108257235077) (lf 1117012562409111610) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729796874249) (lf 8560027917512914272268) (lf 57729796874249) (lf 57729796874249)) (lf 16712122584) (lf 139648178307096)) (node (node (lf 1827007) (lf 1053954470105088076) (lf 1827007) (lf 1827007)) (node (lf 48933972254741) (lf 909808493555925012) (lf 48933972254741) (lf 48933972254741)) (lf 3457325) (lf 15704342556)) (node (node (lf 128104984289447) (lf 972858891627593748) (lf 128104984289447) (lf 128104984289447)) (node (lf 8523604059) (lf 8191210140623480274976) (lf 8523604059) (lf 8523604059)) (lf 3539301) (lf 100059450884140))) (node (node (node (lf 11275411588) (lf 981884780365283382) (lf 11275411588) (lf 11275411588)) (node (lf 69823216705583) (lf 8560172030501967134728) (lf 69823216705583) (lf 69823216705583)) (node (lf 17047617775) (lf 1044949469739221062) (lf 17047617775) (lf 17047617775)) (lf 8264961083723387158552)) (node (node (lf 2214797335) (lf 1008918473160097864) (lf 2214797335) (lf 2214797335)) (node (lf 128656552321218) (lf 8781695091172493295628) (lf 128656552321218) (lf 128656552321218)) (lf 3162371) (lf 100059182366748)) (node (node (lf 12013838499) (lf 1117009263874310228) (lf 12013838499) (lf 12013838499)) (node (lf 6375923735) (lf 7231844335302459260950) (lf 6375923735) (lf 6375923735)) (lf 3391803) (lf 1053934678895329320)) (node (node (lf 15704875170) (lf 6124985639985762959368) (lf 15704875170) (lf 15704875170)) (node (lf 123709622460577) (lf 765702101304426532) (lf 123709622460577) (lf 123709622460577)) (lf 3375481) (lf 475180))) (node (node (node (lf 1671309) (lf 123157516910646) (lf 1671309) (lf 1671309)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 1007735) (lf 10201137176)) (node (node (lf 119307817394327) (lf 14630469704) (lf 119307817394327) (lf 119307817394327)) (node (lf 936861435992506508) (lf 693635711173345300) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260687) (lf 116553870163996)) (node (node (lf 11074289796) (lf 139652607492186) (lf 11074289796) (lf 11074289796)) (node (lf 66526963769429) (lf 1044917583901933590) (lf 66526963769429) (lf 66526963769429)) (lf 3440973) (lf 1116985074618155048)) (node (node (lf 3154468903) (lf 7674521149379438624776) (lf 3154468903) (lf 3154468903)) (node (lf 13134550210374361710628) (lf 8560226089090658467876) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3383707) (lf 1008918473160097836))))))
set_option maxRecDepth 524288 in
private def p19560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc03e457185c20b9413c83048ad70a6c2b8805484c307ec280856b04c13456019807c96e72da45b94d13838a33d2688c22b01a1343601c8d0c99df0fbc6774d0f845e16a428781829a1b072402f416182c20892685c22d01a1333e2858cce8a73115c21c451388e2085a0edc2510402144c29c8d0b001e076a685c251022d33e601b805e84f709ec14a4cdb802e0172129ccdb04a533761168d070a22330c0c4414799ba051a66dc55d0bdd32e60108292995b00740bf4c9782be05fa532c22d19fe143c68345ff8b3e0e9a17dc2fb00f909ee13e827b093d17ee0288cc71a0d17e666284d08bef17d42f9c5b107a5125e01b805c847f03746834237846e125c11f45f1896e093a0c0c04b030117b62618cda8bd700d402e4007809a001a28cc2010a31076603481d88bcb07ec10945dd880a29922ecc30919f101de03280768bab130c65c45cb898632b22e4c2bd192d0156023805480a3011c0284057808e015a029c04700a50166023805888631314218442f898a10ba216c4c508590e9e26383a6822f019c08b41838096060a08cc06702310a6e026829a80e7019403942d380d60b4a08dc0670235061e0258186830b012c0c2418980960622168c06b05a101d6032807480f3019403c41db80d2076a16ac06b05a9134626184d084a7132412943ab898e0eaa1d4c4c70751095e264825684ab132412a44d38986134a2dcc5e50bb1165e2f285968b6717942dc459b8be617c22bec5f30af9146e2f9851a802b177400a456f8bba166a2acc5dd0ab114262ee850889f717ac27d44df8bd6137a2a9c56f0aa515062b785408a4315bc29045b18b6616c22d2c5b30b4916662d985988b1f16cc2c745838b66160a2bcc5b30af1147e2d9851e8b8717542e445818baa16022bbc5d50aed16ee2ea85ba89c717fc27145c18bfe170a2b6c56d0b8116762e5859c8ab7172c2ad45298b9614a2295c5ed0a5513362fd84cc8beb17e426645f18be213322f7c5ef0999176e2fb84cc8baf17d426644918bb61242271c5d709210056271801489bf137c00a4cf38122011c6794d0984a208041304cff809633fa683c0a301a301240684ced898e33b226ac4c309a9322e01c8c8a9a0b00cc02e4cf399e60142677c3ed004514fe2ea853e99d707ec66ac097041d330611485688a3301a41288519022d051667581448b53012c1178cee8a3314640ed453d88ae137228cc53d0a3115ae2d4856a8ad308140258cd50a62330229ac22d0a6914c629885dd0ad12da6114822b16d1144e2f58512811b019404681ef005e01ca681c01f002e0a52643c037190d13fe01c805c810f13fc04345718ae213b2680cceb029533fe0ff8cc08af717b42bd4cfd99ba052a67dc22f0a6901de013807699f3011c154829a89fb021c27e84ef00a913ee27d8086830306040c24cf7808e0664015805099ab09441304cc989de151229ac04719aa16a429a8183001e00146644cd5808e13cc2888cd499eb11d410b4ccb810e332c0a54cf399ba0512678c15b02f513e627784f899df028c06841d984a20762676c331076e0ea22afc5f30abd33ae28685268a7b172c29e4ce9806a017a2c2c15307cd1386270858499cf13342f085f30be113ae275858e99cb32641ea4ce38c0216862f985a08bc717942f145018a02021a670c5990b6618122c4c5f30b11135625483bb09a917f62ff85fd196114e62f5853880c300dc0304cdf8bba14c266ec52709df1774277455d8bfe157227bc5ed09ed31fe24884cd18fe175a66dc4d5198b133463f85fc8a5b124466285b48a0700f403d44e7806601ea272c6eb02ea1cda270c08709ce140a003c52d0a6a138427284ed0aea001a66cc4fd010d001e00380548ae717742b94103806a040a66bc0a319a53356028800301a1321601b8c8499a7334c043450d8bba1432669c4ff192a03422a4c4e50a91001e003829a8a1717ac2854cbd80a2021c65e84ec99a317ac29645158bda14522b8c5eb0ae1333e2918146999b05140438ccb997a148a287c50f0b9614ca664c0d100a2331e28585eb09d9141e29285ed0a0d33162ff85d69987139429a45c58be617120c0c535010e1394280417d82fa00640c04cc182b2060a65fc0870a8632f62f584fa997700ec03d45d388d613a627485d29973128c2698c7998f212e265bc03900bd059e18b82fc82cb05940b3849e89d713ac2f44cb582860f52659c115024d32c6251854c995f12c425f4cad89561352655c5890be616aa2a6c4c309a9058626681610a9917662ec8490995314742c5c5e50b15329e25784d8994b161c2cfc5ff0b3d328e2c385938bfe164a650c5e50a99327e00e801f07e1327616d82fc8b9b130c26884690bfa17fc2e64c9b87a632662f185e50b5930be1b58ad1865a0d02148c017003e0a42536cad103de30ba0e3c15d03b901860e3806094cb326453682a714c9326664b8a710556298a2b3c5eb0acd325e15d82a514d1040e081805c992b172c2874c93888a32462018c8f899a16e40b0c5e50be9057e0af8161093d323625783ca9917041c02e45a78bd6169a644c4af097d321e0e1805e990b071c02f4c8384f20bd416e4c81874e13342cf8c7f8bfe17ba63ec16303b931ee2f085b78be616da63cc5df18ef17fc2fe4c75872e12fa639c163032531c61b9837710c124ee18d831f1275) (ReplayFast.packedGroup 6 0xcd419982e49c4b10643d34773848a09243b94e23877e0e9a613c4c3184d32661c4838b0cf9324e1ea8c990971270e4e18c929c4309144454e1f8b8e16cc6c24ce78b42339a063c01f0036031a70ec3490682088c19e4d19887e346270dc3471c33163c2de4e17896608e270ac37f07062442709c41309713846203846a9c1f163c1a34e0d8b9e11a22e4c453123d0d8e1a08363053a0f4a15ec2bd0b9132961978575194a0d02705c2871a661782704cca10b45381e05c8d3e9c0b0a1c6174a758b1e17a46bf492594ea2492701c153073d3806122887c9bff130c2cd85e11afd37f61be837f123137ee2f084b88c5b091412582490c5937e60a082749bef12bc26d4df59b9e1d22218c4c5087e0fac21849b5936a11144d241478122051a667c091199d14d60d0853488cf026c2334d5180963542687c2051a1d352e21f8d4a9bbb0c5c6ee4db5814236d2270c2af09c1361e21f8d86819f0cb406741d9840207622f2c0970bc900de0dc80369b6f00b46db4077811201da6f9c03300bd00f601e817e9be30b8416f833304f20d5a6f7c31d07a537b626185da9bd70da41a04de98992176a651c0b71945379e20284bc9b2b099c6ca4de5888a0fea678c0dd157133ae0498006806f00dc678456b83ca33aa003c56b000d378e0ab81970305352e1448d4a8c3f187c30e83830c51378625284a9136503be07789d69bbf1024209899e9bbb0aa415c4ddb924629d6229891c8bbb248420a878a857b0af42ee45c9857a29c42e48a749b6723bc05c870e857b36cc15e4dd98172032a6ebc289050e1e0a6eac923050a25226e9c9671ba30a244a34dcf8812101c490414581be028c090808b028937360ab8205030531e619983ae97af128c63c84d08cd319a412286c683332f5c0ce8198999f0374667823e9b9703c40488050828b05146884dc99b9205bc0b986e89b931b240ba86d69b8f056c0c94dc5892612640df8dc382ca063a6e0c03f00f536fe4f680e315dd36f61b7837506f6255a6ddc44b07f536e614e8a6e9a930cbc1a04c279a920f6215ccc27056a0ae462f4c2798960afc62841ff840e07fc613419983322f9a6dbc125011601d26dac02d024602ea28bc0bb0a12145a6d6ca19143a0a7450d44e1854e36b20a3c0dd028e0142190c4e1064113ae27584b8971f2e3c16144f989f233da6d9c2ad05520abc6344db18a9e100a535c1e703de289a4eac1eb147d0bb653582ed13a936be5e082a917850b065e682a917910af616082bd057e3182160cc5b0582317a6d6c2a114b533ee1f5843f07f92e3e2bc85e89573081467d4aad955a2e3c0918ab8955b049408f8aac9b57128c2684da985b610d2168c27705a1369e0ba844d08050ffe11183fe8ad7004c002856a9b4b12bc25e4c0b828204220b8c44d02e12f5e5eb81a9181527d607289f49b47037c4eb49db93ea036c4ed4ae381e203b40718ae29b4315342f9c5f30c09367e25884bc9b3b35f46734d9b8392018a6ccc019031914d60718534800f001c0c24d9785f209e416e4d95896613626c9c09f01b634426c8c0190181363e02182928b87176c2e1842c8acb15942d283a88ae315c41804d8d8b82152a390cd8d0c4602dc3904d8d816602e434a4d8b8c7e01c430c4d898bc216dc1fd4d81889636026c3c2871b0b0fac1fd4d838966099c26d4d81850a10341fd4d7f894612e26bec44506fa10246bdc2871a650cf6245833d080135e616d83028b03113c03885db0b020bca6bbc5b30ba135d61ca84be982b087412e8252954730541168b7882e305c42014a9f9aea2a8c1748a9e9aeb0bac1768b789ae70c742fb4d719a920f526b7c153021535b622884dc9ad7163c1a044918b1e12426b4c11519d9153e2dd854e9acf2c240908a829ab70cbc1a14ca3865a0dbc1a140cf895a033c1b780b506ca328c1a14cc58aa616425c5c02700a12c362ed84e908d1158e22181d704ae10bc2e185628ba7174c2ed4ab58b8610ba269ccc509a5094e264825295532aa46ad8b0d02462ad2554caa9171535961dc83a89ac713ac1a14d619a420d026afc4b90bc235762db859b090a0ff2554cafb024a2aa26adc11f02422a2a6acc163031d331e66380d09aaf056c0db818e8f231e6c3c882850f093556240848b06c5094e22181d704a505a60b4816b093d354e0ad81bb031d137e025815709bd35461028cd89a9f0ebc6414d4d881a101c48f45fd8bfa177a6a5c3eb0801179e27485e699c7338c1d441178146045a6a4c5b10be9351e04f80a314fd35160c7801900bd119e23382129a8705041ea4d4184562daa69fc32d06d20d0a065c32d019534f61dd84d50c070f542d8860481970da426a83430b16180a062c0cb002e031228dc51b0b5534ee19983529a73125425f42978b66171a147c28f00360a5a0fac17503e934de1dc83d49a6b0ccc1aa4d338b1216dc1fd848b068134c619983569a5f0eec2684d2d842a11e2695c21504e910c62ed85c3086134a610a847c9a4f0b6c1d94d2586460f9a691c3431a43163c2fa4d1f85b60eb268ec51f0be9346e2c483bb19cf16ac1e94c1186660eb2309c26f07c9184605c81288c1b1844309844d0c19184603380690c2213242f7821b0aba095a5b9cce709712da65b98b69045a304268cc3eb086115d619783aa8017012c2ba85731986336400581849a2f)) (q (ReplayFast.packedGroup 6 0x15ec0668cb7037a085419482e705ea308409f8b69053609dc18782d30852078422e822d045630242158c12853708b4607418197da088c598401382c60632006ccdb01a9002e005829b001a004c0c04f01862a0c341e9445587860eba1dec455077a134277fc0a701a93bf61db83d49df701140bf4a75865a0db453a83429df3101c2228d5f9abe120423f8e289def053c77ac26504e92e3e5c784b899d707e467544fd808e13f20b5c1e103ba05ac21a4ef388ae10da6bec31f088a35f2778c3951911303e1158c0e9ddf0a8c62b4eed81720d22775c4c909c7086c2714d639ac612e2233c1fd08cd10b621f842c9c7310fc71c4d85887e3612460c4c31181235e26188d69dd312c463a4cd38092334a148c2291b99030e14880c29dcf12941bd84b89dcb0cc408a83a89dc712bc63a4ee1878e0f92654c32f016a0d0c6548cb29dbf0e4c2204d8d87860f92610c39302a60f1c1f145fd8bfa35fa5f4c3b90b9521d624d8493047521c6438887497c3063c11b4973877e0eec4b94ac9877617da562c319124110be6c6842e8a0f141c05d48d78992131446b48c1898e13244604abd957a308456481eb17d12af655e81e503de2b1255ecabd03ce2f82600cc0115b607bc6194dbf9b7e03b406d8a009db309e401148b19db222741c188b09db30dfc76c463d8492092c31e427f84fe0b7276ec23d027608e2438c87107123b7260dc22918353b7642e886106fe21a276dc32708f93a2e1b98e8a9db30e2444c4ed783ba10ea70ac7ed06fe1fa21c5c21f07150bee01f82fa92d71fdc413837d1029256609e810e871708840114387870e19e41c588ec870f0e1c1bf867a910b25ac70a895890eb221443a496b925e25ac1be89988d3b0eec1df869c8d470edc3514ed3827e3b4a76ac4b11da902ae05580ad093d3b561108238909f086c10c884e9da704f411b45cd88a61732764c513194d3b1e764836f1d8d3b467688383070e190a768c7e9071a191a767c37706f6190a766c36d06ee1fa2479c36d06ee23ca765c32f1a353b2634d837911ed3b1e1b586829d8b2de44fd82a916e93b0e1208ec1848618ea71ec1751c7934e669c83549d7f05d441c415d82ea05cc3b1403d82ba00f2183c307064110b61f5842c9c1b12945b94bf38b6e3832536ca6d17e5346e68d85ee9d7b12a467084d09d77092c3524e7b848a39ea43cc24510f13ae6058835499cb05046724eb785160d5a670cce106c93ad624783a89d6302c47584e9384963a4a759c5891a953a7e1da8e9e9d630a041ac4eaf889a10fc41f4e1f9c3e38e272ac1751ca9338e144828711c9165e1988597075117fe2ff85b4892312441a3454d89520cc41df8ce30a99312e0b98c4a9b3b0df46ce46038c061532416c82d087a110c21f882e9c730fac2174c8f898a323a6bbcd7708d9367618f8d9c9afb35f47064ab58bb60fac55a45978b2e0d92402ce3910093ab670c84029d5712b41b24ea988a20ed471f41678592059a6a5c5ab0c02352a68dc59f075130be1be8d1b185d352e25483bb1a953a9e18e831911e93a961da82591bed394672883b29d47130c26289b689d712942758c2e9d430a0c6174e9f88a2135a74ec4831ac135961978d649d370dfc1c183870cf53a66122885c92b325641c488f8910b22141be88689d2f09143b6487190e20e0c4304e959d2e0da41b98e949b7b3a5c1b483731b7a1a6a74bce9906da3a5a74cc95706ee23b274bc36b121d3a561b888f69d27091431f4ced8946129c44a4ce799da0edc6734e91894e2dca747c25904e93a3610582749d170dec1bb867a9d0b09147424e89872a1302743c24b0cad19a6125866899af012466b49b5936a110c21e884282f70d9c1ac415f82be05ea742c24b0cbd388e1988e229cbf131c72f49bb80e226ea4d1c175192120f61dd8cb48b47050c6b845978b2e168a416c83d08921114416483d9346113441e4e838486193a647cc8f1b093a060ba81730eb139fe6508e7d891a089273dc24b0cc11dbe12282490edd39e618c83d298f731ec25c4c4b82ea1d5a15dc2bb056e0aac6254e73994216cc1128e73080139de124874c9b1f0ccc6c74e7599760c124a4c4a31291363e1a98d3504f2363a739c28101620d5a738c3331cdf0114736c04106ad39ae20e82150399326e64d8d7e9cd311342cd4d87850e361c6b5cd6b0b79399e2028da4994b0a246524e65848a2232731c0b70685352e2688d4b07a539861be82870681397e1978d609cbb0a246994ccd813233323b2c2490ec9396e12287c09cb305d47154e5786be2a5272ac1730ec90bc626282f09ca712c411c4599892a136a1b1c5b10b32163c254832d07760d8a728c4950979393e72585f49c9b02dc30e4e4b8b1e328a724c21508f5391e19183e49c8b12c471d4e4386460f82720c32308ed38fe25784d69bcf10746d24d4b862e114423b45838b66379c1fe444182a60f8a218c4511a590bc614484410bea175c21885830b660bc40f58d4a9c7b09143e14e3b883a12f271cc43f1c7124fe2a98224900b24fc226844b100924fe416844f127d38e622184411001153e2a782249c6f16f42df85530b1e089424783469a4334841a44e358172348a719c32d1a4538c61b489889c5f0a245684e2d877635c2715c4c507d610fc714cc8f07f9170e26283eb087e170a713c2f506a6) (ReplayFast.packedGroup 6 0x5c0378a0713ad01be00b808b0292149c27782af004e04d409b80a500de2832052c06f15e5005e09a83170502279c5748b45004e03740a3862908320d845c740158282022c07c8a9d002201941e680170292149c292852309ee02944f3802700ea01cc00a8c79168a320c2b98b3e802b0b9c02383db027a0d5469a8b4315d209fc07980a3167e188416682cb002a13ec0aa81d503ba2caa052c08b00220f3407c80170292149427b857b0a2a096c12c8117014a0f6c09e835c814b31e44f78c83062227a413b83a505aa046408d8003014a094c039411784b6022c00883cd01f2050454e80170292149427b8515004e01d4039813f07c631e41c88c83022e04ec578857315d5045e22782af055a045c66780dd099212b45b9862884b701340458011079a03e400b81490a4a1454291806505320aac4ef83db1a6a320c1ae82ad16662d24577830f022e333c12d84fa86bb27b41ae89d685570e3c05181190746320c4f083db0e5e27b415589f08e5f0ab41578b52871f275c1578af2853301340458011079a03e40a08a9d002e052429285150a46019409e8c7913be320c1c789e10232046c14c809d09f6035412f8d830e5d27864f082af13de27961d289e893c32d541d28b4a93bf022c00883cd0292149c27780f913be28244f749df809a022c0a4852300ca0c4427d8a1313ca07ec102820113c6277c4f08163037e063a509c08b0292149c2778a09804e01ba2b9c3a501e21882037c14104ea11d410b81951b95005e0458065079a276457f8047055a2c0c1ed8b050622052429184fb142604ec57d820504022bdc63e8af880230504090812500de15cc50480110ade2c0c1568afe802300442b98017024204941ed813715fe2c1409d8a1386be2b82506cb5506be2d1a504c0110ae6050404580f9024204944f389d9026a275c2b783db140f0d7c4f74573802e05041a8820f827e0f8a0b4c16903b9029e664820e802f01bc04580f90282005c1a883e306a2010c0a083cd014e256406040a782720484045809d014e08cc06f814b0ae6149c5d0859d8a1a34422b9c1210116052c293850d06ba34445d140178022050413a806f024a048404580f9079a15cc00b89d915fe009c1578b07029611d429384ef00a2065410b40178282005c2b7c13907c5005e0a0808b01f204d4008806f024204942b9827500ca0f341a583db0ade005c08e83ad02960bd413c85270a460ca414984ef08ea085400c8025071e063c2ce8a07009a0a6427d4a0793ce2d1c0da8050802f022c03283cd002e007c04e82930646085c0a581950a4e148c277850d140e279c0138dca940f0134503829909f608046888ae4940f2cd41af8ae68b3b08141008b248adf07840ee8019003a008408e83ad05b60a4a1c7c9e516620abc59b434f83520142119c9f316ba0ab45ad406f82822b041a883e30086022c07c83cd027201bc09080d70182029c2ce8b5680df022c1e68b2900de022c07c812102822b041a883e3027200441a78043142608cc12c8275096a12dc50b8475083d08d612c8df8846728341368a0b140e190c122810f04921f043a88233046a325c0e5406f811603e4090814115820d441f18139079a0cec03780d716b20e3c2b785270295281e0f381ef1412071c5034b598116284c594c0271651014e013805280df0d4402181210116030400e80a716ae01bc2cec0f301c227ca037c33b0c860e3c037859d1df619f4278817500a6281a5abc08b14262d7401380dd16512b0600881250242022c07c8141153a2d5c1aa836707222d641918ac116c615cc321867d16d305d477c4b65889211143f74b638ae61a025acc125024215cc33b80710c852d5e0a0808b01f2049409083cd06960f8c09c89d91606009c0798b2999fa014a580c52902952a761c981108023022c07c814107ce0e441a88393002204940a083e502422c0409c8a9c964f0aa45744b01824a0484560c5730d052a7657f8b010552276254dc21d04a900460458245049200422ecc2150c6115ce0788507026a27622a7c24b0d0100460a083e706a20e4c1f280f9079a153c0908125002204d44ec80271b9603c467e40118a0e2a6c103814b0022149c2b9813915fe2c042ec89d89537141c4eb8ae915da0aa433f454f82820f9c1c983910a9d156607485068a9f189412587428a0f05045718da288cf011465c8efa88bb08cc13a42d383fa32fc233429b813e0364092802d0517141c0a542079a02034207cc14109fe0e4c1f1813901f107fe2a78da681f3050427f80d703fe0e4c1f38cb707c60f3421581bd042a070c103832905f60b9c14d80f9027e052c29284f705a611742ac828b04522d5a2acc22916c511761148a9a85a72d6454e8b65051704840178074840f13fc06b81ff079a052c2938cdf028213fc1c983e7196e065401c81c9042a070c19482fb05ce0a2c103829b017a008c0aa818685370e4c1f1813d0215081e29284f70a4e156406b82070be22db45ee80f904462ca2103cb6b158203e46db8b2683ff050427f839307ce32dc0ca83e3079a052c29385250a46143466f829b1a0e0344004800f027e09d40de8215065204e417a8c2108be1174024816b05a607fc103820506ba311a22ecb9906ba2e6a169c18309f60b4c5cc429b89fe0e4c1f383e3053610ae09f827485a70c3c1898bae8537))) (q (q (ReplayFast.packedGroup 6 0xaa45118099061212f425880df0272285c03380a319a608041028a4718e628f204fca710066096c25e849502662f3c0788091027e04f409c8c4317062ec408c822b0146081c1e68d171a4e0f2a019c0310066138403e8c57054629c203ec2a9053a297a019c0310982096c019813300ba04fc02281010272327403e809e806700cc099813f027a04e404fc09f02320a745bd8c3d15a62f140a28ba882332ec46218b83179e051456c409f85420a9c61d8b7917862e9c0a28ace806300c404f8a69057204f409f813302722dfc5d68bcb188205146e08ad6813f00c462f847d04b6027c10a8062813f321c04f8c510982028602281390175027e5fd82b118c204141118b46806311f412d8133006204fc09e8139013e046405d8c9d1a2a028205dc4bd098212541ca8d27051d028605d80a1056630e45668b75028a2f02050cbc7014230fa0acc2b318b5046602284c0813f321c02e80350072341405d809f178e0acc5e040bb97560acc5d2409f8302027c15980a196fa051456a409f959a05145ba4045872e0f2a018c13304b6118c15e804514c6286c159809914ae00c41e583cd072217fc09f813d027228dc527804913fa283c1028067013e05144e8409f9b2e00fc03e8a6105ce0c1a018c47d0266286c1d1809f146e355c2ff8a2d06760d444f3813d027200c44fe8a0f0146036408f85170231027e23b8133143604e42148a0f1ca20b6c2198a4102b20a3c1a889e7027e028408f8519149d011623b8133057e2f1c15c825b0852169c022833b06a20d2c1e58b41027a04fc09c80e700522df461f83b31756027c219811f184a02ec0ed8504808b04cc5e385ff182e0a3c173804517ee09f414a802104f109f60488043007e2d0456a80e709f236da13cc29504fa09e476b4045808a0a540108efa8b4f04cc15f8bc705720e442d38c170bff367c0c985dd8032008414a45a7857e069404880f1027a04fc5be8ab9187d15ce1c884c08adf0f6c260452d84e60f92293c15304e914962c78515865a0db41a14509865e02d41a14507876a360a27bc405055e0ae226fcd6715e9134e5588b8702462c22255c123156501d655680748833106425589c903ca2732255c1e703d628a21fcca8307f22a3220cc9cb144e07bc51f43398672075220bc367191110566ac8dc5086d0f462228e10878308b410343a587a2052a1c7c245110d0d86740882102de1e8a1aec2490ed50d3e124863485ab14b41fd42d381721c5a166c43f191d0b2e718895e85570e0c15542ad921237f447742ab8712254a14dc0b70e4d0a6634e86a30d5d026e04d82d28517086c12bc1d704ad09de25584c304ba134a12dc4570299094e055802284670ccc0eac3b302720eb20d9cd331bf506a62288b0c810300ec04041999aee100a024c047009201344fe40a7805a06a4053414d9c7e04fc6534149877236aa0a3c32d095213541dd836919c1046e1c98358822f1f740b9874e81f30cbc1f582891b760b3c2ff40f580860d4a056c0a9015a0eba075c22901d503ce092811f154d03ae102818881d301a40338b9e80ab022402a40e184d2136a052c2851b75027620e84c0811b0234091811f156d02365558125171901d603a8a8e80e701cc542407995fa048458740759622048457f407395ee04845854059962a2a5c0908b06805f0164017406f824a048c5c9405980b21e9c20387b280b3103c20a899c805f00bc3c687ad08121eea017c02f125610444d3402f882e1772016c02b069d00560d980588023022c07c801506a200b4008801781be03c407a8a008023050404580f90022005401683cd029a149c29284f700de02741a883e707c6148c2778139002e00bc0218073021e030430b801d1df601b455e807514520ab45f3407583ce29ac1568bde80e7050404580f9002a00b41a88043021e030400e81dc80a70074060402f86a20f9c029807905ce00bc194405386a202c4140802f021e186c31386230892086c11284091b6100be1f38475042a043c26086290492185200bc02f00e601d4173801706520854087816f0c29005e0178073011a01940528053002e282c5258a4918fa028c13b84df1469014e0f5816d00da014c63e8abd055a307a052cb7113ee0ab45b7409d811600b40a0801506a203e408780110c3901be0a0801506a20f9c02182f504f20a4a029c02f00a6014467b8199055a3032016c141002a0d4409e83e2802f00bc04689d500e5005600a80e9011603e40088015005a0cec1e6829b002e01bc0a08a9d029a18a429385250a1213dc05d8db500ea027417382490c2a02941f280e1027634ac19440e18116053429185a70c0e019450189f313fa0c4427d811d07460f0430d825f026e27e2052c13d027227ca037c141079a0cec1c883e30ade04f44f98a01014203ac145401786760f340458015053600b40a080f9153a0044073814d0a4e13bc284805300a236d4124862907220f8c2b7813d046500560a0808b01f22a74008801507ce0e4400b802701e233cc1248628802f022c07c8141002a0f9409e89d7011603e40088141153a18940668506802b022c07c801102822a7400a801701e2187200bc141002e0f6c09e89ed13ae038430e401787c627bc1a589e706be275c09a89d918f2353c4f2870a802b050404580f9153a00441e68015026a15bc1b3839107b6) (ReplayFast.packedGroup 6 0x271c6428a8300022a1402580051a8e04dc0c18a8a800b00046858a8480072a3c0098003152e00045428205000a29f409a813d025e29fc54a8a8100ce024402b8085151211d4041852302960f34195408380022a140258082810b015c0028a7d025e2a04048813514fe019c09e8a9500062a5c0008a85033a02140a583cd0656000454282050096118c23785e5153204642a14085800a29f40978a81012204d453f8067027a2a540008a85040a012c291808388ee13ea02bc607000b186c0008a85045e081400281551502024429a400580022a142888cc303420004542822f00062a5c55c8dcd01262a0c6898a888007000454281a500060244540812f025a04c453e8a7f151608bc30d81551a1e325400284f100ad002e239832a8007000c0008a85034a2a3c157800b040a004e0538a8a8007000454281a5010a000c23b8a9480070004542813d027e04cc53e8a8b19e22a02000c18d000600040a08013138e06f406f8a7d027609d2009c0f100070004001850b02b62a240df81bd152e271c0b18693008e004c5458a9509e213bc29481b5150202440a581af074a0f3453e8a91026a29fc033832b08e62a64041831519b106d6097841b02a906361c38a8082c704ec15f8a7c82b72a3c1c3820b014e09d2095c13d027229f46a38d10814f04ec09f833a8007000c00081b509da150c00989c7070e06f40dc8a8115122a0c6398a8703ee079466a402d951a0fe415b40138002004c54b81bf03762a245418015812600b2009c001036a004c54481b7150600ac02b401381260052001c0010026271c00181b703762a2454b8093014e13b400ac15b0029029e0008003036e089c28581551de9000e00989c70002089c0da8a830056029c54481bf152e015c276850b0256000a02bc05702b70abc54740038026000454180a7151206fc54b89c70056089c0da850b02aa2a0404881af1b9629f427880d30a52156c0a585f1049e0f340014155825e04b453e8d0714fd029e00989c70056089c0da809300a213b4285812b014e2a2a095c131027604dc540823f14f9029e04981fb014e079415e401380020e1c0de8ef4800712d41d08a928003000400189c7064e034c0314003800204bc54080f1000600040978a810122011c09e8a9502762a2c0da805109e213cc27785290ab61524095818d0026056c5438a830ad613e454483150616085c54c8473152104ae000812f150204f454a81b5044e034c127814b0776360c31e400380562a0c0ad818e8003063c00c805f14fa271c001800114f9000e071818f150204c4545812d1a8e29fc0da89b902aa056c0b18a83150e0944366812b0a4213340f681d90b3a14ea000c9c7036a024406e80011532063c0ad816315062a1c015805109e6152415f8a8b035e15ac3134001938e037404885ff0bb2082400080030056334c5418203038e2a1a104c0dd036a1764048820900a2002466342098c36011c0da80910bb217ec65e8a7f041204dc54541b58ab2271c0da8a971aa6169a0dac1b5138d1a4e09e813f026629f40d78a808c4f2a5c2898a888c3703c4540812f01c629f2303ca7d025e03c454045ff86262a3a2b7c1bf04e9020e0fe80830add17661138190835f271c0da8a8b0456271c04881af150600ac2fd8a7f027213f654a835f151d08fe11f8a7e835f05046ab82748107271c041820304122a1c5458163026204ec09b8a8114fa29fc06e81c7150600ac0d785fb044e064a04ac09509f90afe547835f057d169e0d58a82874b025407883a48adf2a5c0df8a88830f055c0c34559832a35120c1c22b02ae065c10281830a66337c64a8cd90012034228cc1bd04e9106e1158a7c856f0adc25b841a870f0e1c5474517825e08da282cde315050d6e54a835b152513e6034820119b111de1888a8e801f003c0c14387870e10a60998e56870f04bc53e433b952a0d7c53e43279b32017a183c0d304750afe09f8a94857b31f454342b9870e3a6c1c683890d2509f63268279889e1a2a12dc44d0896202a103c44b0c89076e0eb8ab4835b06b450f80e316c106b607b89f4830303c40718b5e828b109423b4119862a13ea06cc03b0191033e02180c88147028c5ee81b51449028e0d581ad147900e631280b70e4500ce3e4817510f900c625e80310ade125464683270272349a018c4c1006211dc22883b500660e441cb8039095219fc1da84d10c0223c42c48ca28073096c47c86851b3e21ac0678718806700e41b3803108ee11441da825b07963274019839504b6028c488868511d2246c22588a7099235c40a18718814712a426886010c0a16c426180d9014619f465a870e8147130c05140d991be2424225859a80670d9c12d8032817736cc69f40a39cd2166c04fc44b0fcd00ce478803311c60a244894039827200e423e8031097a12c404f40a195c615644ed409f813e196412382150ed1027e12182410bb100e612d809e8067242c49188f1065a3acc1a0403184b6130401980310072028402e409f81760112018c031098200cc099809f01460abc1538a1d0272284408c839506a227ac06c811f0c490466018809f01460a9c1578139142204fc5288033026628742ff8a39040a068c06f8cdc813f04f4018809f055e0a9c4ff409f827a00c404f82a91409028e018809f0552028c09f8a54814708ac0188133013e)) (q (ReplayFast.packedGroup 6 0x14dc3a0831f08d211243754537880a115c39b8d870e7d14d63988c89072a1c8c3888da5080a16ac29a831f0e82107439b86d9050e38142c685bb02e21baa29ac36707a514be1f3813307c114ae2588d748a5307b446341fd8986132446d40478126011c0fe83131979148e4718933050e24f228dc2a919d514661df898a87df0fb41f783ce8a230e0c1bf87ec84a700d412940e786d624ba028c13309b500a6014809101ce0142287ce8b121e0dd43414209841226ca286c3230a0b0c046e082fc8a0314044a1844f10611406226844b101113f675788310886269227dc4b30786136a27cc58b06ce356a27accc51ab50e060a18381195113ce2048d7c89df0e041be861c88ef11dc2f044ed86fe356a00ac4f1002901b6036830285d7103422582ea89a301bc55d811f155d125e08a832f0aca2a6a0cfc115033d11f637980b9109502260448b8a81a3034405c869088ef16246ad429b88ee02cc14d44778d3602e431440a7814e1b0a232c32308f910a63bc843f0ef9106e66281ec87f3331411243d987b232ac77640af815e04721f8c97313050f3e05e80bf00450f062258e5c86c70dac1b14339895234ba03ec2a700f90c3e16b833885a30c3c1684291832e0a421d3c4cf1bc10e9625a8de084c310244bd4097812e09821c3c1ef1d8d0d6e1228ec2867710fc70f4335881a3892193c907077623ea18ac0c1018a010c69d430b829e09d20d9c28906fe06ca175c5d716e616cc2408d8082cf0f4c0b383a6857f0eec6d042bd8b360c7c2d58b0d1d3e0f4a12ac3bb04a90ade67284b8855f0ee46d0429396e612e42428d888517044c1d9427b888e35ca077c44701dd098e1c8835484ab09742f6423f822a346a11ec01f052508e622485d6845b0a3c59d4213866a007c75b421186520f8201fc295007e0c02104c9af08a626b20fdc44f0b3507de222845317e636120fac45f086907be1bb837b06da19e2063c351018d030e0218351018507b610d822483d7130c71941e79b8608f20f2c1930395077e659851b1df907661b48d3c838f39f41fe41b9870202dc0dc80b702c106e62478d2282570da471740a3814604aa0dacce311ea0a1449a41af803e0fc464f8d90835b0dc41db85f6834b0ccc0d1c2db03a9067e658818d8c02157c2d08eb504a9061e52d82eb14b1061654f8b768307060c0c28792818f010c0638294830b1e440c182830f11060e6eb8790807300e405c80b30d2d05e601f827a82c7114c71c415b88ae365207ec0fd046d055e28c823682ab3474659414b92e62662051c1a3014500260048ddf024610344ce412b814606840cb8a328247377c4d7404b8096103463d411980420772082c2db0a7104061bf8b7281ef04142f540ef863a11a2075c2891b750396146835681bb120c23f8d2281b702d4691401f803e006c06040d1816e02cc38f400d801a2b2c55f81e5158d029e0598748810f021c57680ed13fd021e06d80e313d502161dd896e810725c41dd898080ef125424e823a80ab13d4276854300ee015418d8210802f005c0d64057843610fc0ba828b03ae07d4091822480971034201402d92e61342012c49b092608e2009cdbf01ca03dc077400f8452098a006c00d184607ac5f5400d83de079c5f24009922635346e7892a800f0bd419440058056038c2fd4003837e085a000ca8f00022a140048a7d02762a2c1028003152204bc5408099000a271c15483090342001a002c001150a012c0018a91001229f40978a8101320c2409a8a7f00ce04ec545820519b2337c0078101000a089c006400f801229f409e835a8013000c548830900022a140258429150202641af8a95027e04e45458a7f1a8e0814117806719b2334c66f80d701ba271c002c001150a125c0318a83032a3732001c001150a001454b81a3001e00245448003138e00045428c8715060a44545813b14fa08b40c3400f870e2a042998c95001e29f406f801309f9003e09d8a8b004a003c549402580022a1409d8a8b026a29fc00189c702020174660801903ba2a1a007c5330ab614dc0028a970006271c0008a85001e13fc06b82290be1003e00189c700122a24643856d000a00b454b4009800a2a5c0008a85033e002419583cd001e009402b80eb1515015e06b83cd070e2a0404b8001150a04ec09b8a7d1a8e0f02012c0d7070e2a0404b8b010a65003e004832900022a140fc8005152e067c00189c709fe017424b83f9003200945418157030a14bc295817903ca2a1c0ef830308662a64232899c8013118c0008a850006271c0028a97033e003c004820b0399003e1c38a81012e000454281f9092e035c10985450a8e143466f85290296004c54a83cf1526040453e822d001e0342009c13f02562a2a004c001150a001454b819f0006271c65b8cf9151a0fe43c482a1151d001600189c7070e2a040008a8500122a240fc8097000900260e48cf4800b000c4e38c8515060e1c5408001150a001406f8a7d027604d409e8057151629fc54a8cdf00ce11dc6a8400580022a140428a9508ee004c033800914fe04d409b8a7d151600141178082810b021409e8a7c810b04e453f813f15160004542822f0b52020e2878001150a000c4e38c850a09004e00189c7190a2a0c0008a850096021c2808c951986015c0098a7c80af0004542813b151608a46f140138006) (q (ReplayFast.packedGroup 6 0x10d410883c1095e12fc1b38da5080a238c1c0c91f0702242a21ac2110782245c47089090d3a0c7448b842d9c7e11443138da5080a2c321e0c2110752000a108c9211226084447a836d094a00243138b73089a1fd2108c9130c4e111420382111d2a3832108c913080e1114001821107860ff41e080e104d2173c2e88495094213742e285e31a3e0eb422884b9059210b447943fd8786363470183e087830c5c23482691ad9084648983c111ea237447b821111da3a5418e8407088a189c5b98b0d094e11446ca885c84230f0447b88f51226101c22280030c4e0f0c1088d8306ce3a4442e43c1851e0f0419283fd11ce24ac349890f063a0e6474a8c5287fb0f04489862707fa23940da836d0d3a175c2d9858b1c390ff674a8407088a189c70643c180060f0c1e0892b1b0615221e0c00304220d9c1e18d831226248422284070c4e175c5b985b3078108461e182108783120425380eb10b50ea61e182691bed0e0614484451a6616ac2e78def1d5203ba197c3c31c86380c723419b8512066c24084831ad636ea07cc3c11bf5000e00180f904ff09fc6cf82671b063654167c471052f04cc13a427f90ca09042578e3b0f1506e62388ef7073506a619780b707f2398a07cc00301f223dc1258245049219e442e82d50f0903e607c800303523a541b3832307ce054c1c341a991fe0b3c1c08003059e0a5c19782f1037209140d4815b02ce09fa0dcc6270dc61c342268175037216a412483fd1dee085436741a98c4e1f04226827f047e115c1da81a8852f0b3c14b88fd120a1fac3858175017207b42928550852f0b3c14b838192321fdc169817507510a5e00182f10836091431387c1052e1bd2178c24b048a092433e88630f120b5610a8ef6859f189c44f889b0faa1bf414bc44d065e38d213fc62704fe141c11f427f8c4e175c432891d07d60b520e3c24b048a19620d4c4d70966219200dc01b05c9059e226843f0fe5000e47881a9095e059c48188a3122e071c25f8c7500060d9c4868867076e12b438a8115092e08ac2cb41c791461fd4340821b016e05d41128e4b0aa1059e0d480f902ce0a5c00181c711fd000e6d28d831da6000c77b41c796ca12bc63a81c7065e09fa14bc8ff01f206a40b382cf16ca0cbc644836705e20ff414b83810a1202d43f68591043605d449f42f199120d9c1fe82f108370f1c6c143fd8c86187434880b9075313d40f642f1865e090c3e08175016e106c73142cf91fa19f4197870f022a32241b38e630b0e090c2cf88630a0e0ea20e3c6270b3614d20b3cb65095e189c44f889b0faa0cbc0e3866b097e31d41b3889d076e17bc2fa8e5f0b3e16c41408166838f05d405b8c891b4a0d9c2028e630b1a16442dd8553038d0a5e313870d09de187405b8d2284ff189c13f823f076e218213fc1150bde08fc2ae8ea5153506a60d488eb113223d447788f71d32101c22286271b060ed43f481750e1208e411f85b309160ff20d4c009124203e413f81a9052e240c197824510ce360c1da87f50e2a05d408a80b9075238240f642978c4e0a5c3f581750e1608e405c8ca103d90a5e2228627065e0a5c6c18d95076a11443038b0d05920c5c28242978c4e111426685530bb616ec14b84a70c210a5e3e081751b4e3be419f81ec8353228c4528445035109fe48c891716ca06a625286a281f3238c4788297035209fc48988ff01f2247213fc4af08ae0b3c0b5827f02d10b3e29c863d1de50a5e47181a9059e0a5a16ac21d094e16e2167c8ff12260b54478891d059e0bc43f842d582b60b5474c88f685ab24840ad845705aa10142078d2d0f150b5619782890896189c432821d094e0b541f4843505920db428e8ca4882f113c3f74297913e229444d88990512112c30d40f99cce0a2416780f91d520a5a0d4c8e311e223fc0d482890d3a105c37941a98d3a13e4379811311fa245c64483670c4e17bc7658e5f0b3e0ed42ba8e3f1cce0ba40d446f391c623c434e89130512189c47f8921065e0db46b044f991c613e4379461b8c36397a379c8e311e2002420f88a1051e244c1448ba90a3a23fa351c6270c230db45b9451d822a1c4227cc8ff09f223c434e8289082f105c72f44f98fde23bc44f84af1b661c3c03881150c2212fc27c851c8d3b111c225891687630b6c09b83b08d2723dc6e889188d2305d433e42d385a623da31ec3ed05b918a62748e8d08d5179e2f380ee8c4f1324450461b86da226201fc03f1939181e2638c808bff092c3d64187830e273a2fdc47f090e358a2f8c59f1ad117960d581a117b517661518bc68677075c19d41b39c3237920cdc44b036506060cd8a2881bf06044fd80df143116a612286f48a8316d42df855d0a82154c02b45a7822a339a2cec2850b0115b63da899f0822248203ec07d14e23bbc62f456b86ee1fb203ecddd00fa29a22b2c24b0c950a5e6c282970859157e124875a89bf09243d44125824a137a2acc8d9081222922a6c547081a101c2a4c24510cd151e710841309a70914431412589a6049408f8aa481370c3404d416582ca064a0acc2a102b1151662c8c61053a31a22a1ceed01720fe2033c06719ad14ee0348067173901ae08a854c80cb01a4032806b1585061654f818515420bbc5c045378356372a29ac7310b9e32246d28367072a10143888723065a14d41da8e3f08a2) (ReplayFast.packedGroup 6 0x1e943ce8c2f0f6d022e0458cca8b9306c40d581a117a90c9e5168a2f053a28aa176c2ed064e0edc48842b39bb6172203ec2b300f9038e0718ec5056a0a8c5be461d81da038c593437986e20de435640838c3a020a2e4c5c9125918a618c894a8107265c1df80828c3b0edc041461b850e3ab470246118bb616ec14383fb09163582279c4f31d3e3672303c9251251037606e8b728bff12941b98b728b970fec1a3c48b068d16e605885b881f30db407c448f86ee123a2e2cea1100116e61408d308b5302c41ac459786ee19da2bac3770c3915b63e28d5b0f8d1576038831b05e5153e00188f883370dfc0cd4537865e15b211fc02b0a6d0816001891a811f132411f4055811e01520d6c4c70359003e102800e882b06fc20a451192d63854288838910190b7e16f82328a930a1c14286868a7f0ddc1b688f8866f1324262885481ab035477f833706a914f619883bf047d14e605c85148223054c08844ab88a62682253c21910ad0cd61dd833481e7129c443407380e603cc2558b888a6b1324262877c810b0efc04241d3842a07460e98dc703a114260a8850889ef362c32d444388861f2c21f87ce8887110c226888889c313dc270452584d2118227bc40d08aa0e3a270c45505e10ace27b84e114ae0acc53141278726049a290c4870681147610d85428a33115424dc4b5081a01aa183c26b060d079e24d81e682af055c084449786da125a284c3c507c90c0613283008a0f188c34580710c9913e62308e4083b3103400140cb8196051c0ec80b1019a302a27ac93d030a1ac2240c9851a7e256a22ac48109ea11521fcc4c907f1137e26f84430abd120624082d5065d13d6206824b0cfd0cd628c896c865f0cd41978335122505ae0b5843889df042c674810e89c70e4c2c2434f821232dc1ab424d896a0d3c12685ff0c69135e199849e89a700d41ab44ad84921eba24bc3730f310c06069823685fb04e41d9417985fa05e4180448f86da23ba07ac0f506a9120625a8008815302a408e446b898638b206dc32d01b5115612586b0886b09243d543f9898a23321d4c24b0d650b4e19680b907f20d0a13fc24510e101ae001862705e224bc48c8869114a1c5c035890f04fe063448281130fee11342f7418d84ba2fa41dc8115031909fe1788869114a0874169891880d71c5c4528003125e24641d4806b04fe2412035c25d00d50ea610e82d38c4e0b4c3fb83a9089a05821fec44d1345049e0a98d248023049c008812885db0efc193427f84fe059a089c25d18ee15742e583b51536044c63c427f86663b7c0a9839302720f9c1d98d8f05b6389a0edcc711bfd058e0eb816282030ed4220405782022d9448b4003800609fc02b892082cf090c341405780060bb402b844d02ce056c72d405785da000c31381db05e2056c38885ef0bb6175c2ae853f194222843f8817b00ae2402145c2c90515076e17680030c4e2284178815b1b0636541da845103b6045411f848b091e1fc42b1891c83b7000c6ca845102b6189c37181db0e250bc6122886485db0bc4001417b8792360a0aac26904e9000e001817b1de219fc121891f05da000c0bd8b6507fa05541338d831b2a367c22884050c4e176c274846b04160a5a203c17503d90556778865910c2212405981430c4e13342908127022617d42d8815510be31e464483b506ce32d21fec6270e1a1bd465782671b0636546cf8367076a114420286fd1ae237a40a0862885db000c1fe817b923e248412280031226040417686270bb613a40bd82671b2a11441e8820b061505ee20386270bb616ec266855310921f040ba8da703da3be414080b102f50bb6176854f12550bb6489862716ca0bb42668553086a1a0c05983a903da229221ac6270b3617842038ee70cfd0bbe22d84d885db1c5c125861c85d3246464c8908815b02b418a418786520f92028c27100a106160c280e3030e0bb417482ef13a510b61e3845b09b9103e125867c87fb0e4464443f382ea1d421e0c37312150ea60ba87f6870302e4726432f881e1e2a108c47309b906e61b38d2082570a2433b4101889a11143fa40bb8786347a001c0bb020212bc71d8003075204ac3c5824110c904ae6cf8caf03723652036c2c900d904064788003017604ac082832f11420844080890f124e1c5c05c8d3f0b1a161c2c8853f0aba154c02b87f682033a540804211800602ec095832f1d2a041431389151b660cb469184430fdd04060b386270bae17bc2c5890b0c4e1294568821107e60402108c627065a1294271410588ae0b6c0b58104825723c41c08211100a04ac4028e950c4e0cb46d98d22870302ec00183c307fa09a407084dd092a11cc22a812d04e9084605d800304220e0404f812a8703056c269891884230f0c134853c8257189c2eb858b0255027e226809e8257238c095890a817723c448f800304220e041d4862716ca32246d28367080a02ec48585d70b1610b41e08d3f01723964389442d885a0a04568442d865632721e0ce070dc502ee108800316ca0ea431389090bae162c05d43818422189c1e0838111ea23bc46e88ed088a3a9c21683b519120d9c2fb442d870223d41e088ed11ba3a9c4778445085a08421c0c3c10422189c21a83b5090232246d28367080a0e044728445065a38d438344818c4e245c4708909063a1a741b485f6886b))))) (q (q (q (ReplayFast.packedGroup 6 0xa961bb8dfe84fb1ecc12586bf098637fc2cb8ecf02ea3244142867e8257152409541218bf21ba2006c121001a15320dac17500e22afa090c12102b30ddc17841218242003403f8159030f0ca42714159896a107c37a84a504962dcc4de824509ed04860908367001a12d420f82f1051e0ca40ac4121801a12d420f807f04fa0a940a984a502420bfc6c64121801a0bc437a81b5030e04820dace1316e6178426384c90cb635ec4574121851e38840da8ad3178a2fd45d4812102ea1bb217fc00d065106d60da8e20854b003425a841f018a0a94601822316a50a9625a839e84fb1bd46ff82f119da12e42f0820f04fa1574290854f12c109f649c8d7b1289083e12287b4839b017427f80351a61003600684b500d610341c7400d841e00340e6862d02a609f42398ee084fb054c0aa41cd842a05440aa400d801a18b410781cd06ce09f20e6c1cd08e614ba0e6c15304ea04ec277400d842a00340e6861f0a4d073610a86691cf613d46ff836702a210aa006c21519da083c22882a502a6149c12c813f00fe11041f2836708de17540e68c7d0b8a003441942a5896a19a473d84c309ea14541b382a5076a0e341f0420f896a083c17f83dd0ea50bfe10782fe84fb092413e451589ea37fa1eec26d0f450bfe25a806b04920ddc13e420f842a083c13484dd04ea0f7423d420f842a0bfc0a985270a2a0d9c107467b89921c4a28ac2150a4e145430fc13f1dbd145625a806b0a2a39942e2c2450b3b1f4c2bac24502ea216443b86fb0a37086c16945159afe17842c48dff054e13d42e2844f0a2a02e438d44f5848a1e4a1c6c06b062e0e3217fc669098639ec10a84b508f60c5c03582ff1d9e165c2ce8574871b0e0c1c684b50cf6187c2a485810d0d0bfe33487b31bfd08f61aa80f5047a0d4a0cec19d0a35095617f84f480ab12a412a4027804e01523eec2671c2d146e184851a857f12a415f40ad815a34d23d9c24b040d1e560968c7881df1e943d980ef0f291d9e4c2899d01de24f23adc21904361d9a3a9c3c709b919e619982df0cf10dd6410864d06ea1ba20cdc8291016066c40b454f85120a142a7427d8f6e37fc13cc7530eb5081e13e8279040d13ae1c184ea8a430e0c14185208d0b0dec1bb86848a4314842f084b908fe3a72290c5890a41131626484c5116d18861968eea81a30d246a480b701a218820f3c49903cd06f60de810e8fb3054477a47d186e60ddc48847cf82a60ca41f347c3846e087c0c740fd81fa072a22ec1cb08ba042207ec0fd04e91f0609e8c788aeb0dec2ba459786f6165a3dacdff112d1eae26384c910991e161bb87848edb092474b457d849209142be4729899217fa2bec76d07121da2108cee1078e0842215c42b07c50b7e00f82de8abb16242be859b1bfe121c3138341102e1ca42ae89388cd312d433445319552049403982910a62003a3d4c2db03e91486290859a8f27112c22687c28ea7112c226875286eb0dd441e475b8eb6113c3c9426b896609ac17747a3884a11e23ccc5150ea916562ca8d5484af087412b40f98eb61d4c07c87548ba7082c2e947918bfe1e8a3c6c37306f6192a3bec4c709921f623bcc7590eae35a43a7442d84d210b21d8c41707611dae18f81ac8e170e6c657466d898e1324336430789660c1a03ec07d00051a4e3858692811b062c21d4079811a01e4000474986ea32d2397c4c9098a2352352c83f059a20c20c3c12d0272061a33bc1370272136a303c6070ced0a7e14f809e8233096c352402399de046401140eb8986132424388ad01d622ea38fc4b51d291c66224882a8e2b111422688368de711343e846ad8d5a111422687e08d5b1f7422488ce8763261c224882081770f0c05d83b10b310b6616c86ac8d4b251422788328bb3130c263898285d30ba41c686a486df36b46d782b50bb103ae1448e1b01d5036e1b780da8d471a8c4218445106119e66f881d48bf3113c38d412b8cf204ac33e45458bd6073a20bc44d088a209219ecd850d710b6634e84450c990a4e23f829285970cac18242bb888a113437642b18bb634846b085bb06790ab61f6811982320b62155c2ad05560b2a152c4c30bf1021604286f2853f14041c182a682b3056415d829f18ae0a94628415982b21512153c715089611343fd409f813e105c470415982b2314c1538c4c853f0ac414f8c5e8e1f107c0048c488e171c2c387895e8e2b203c2278930839f064c0e747139baa3242387c283050e250a385c285050e24da18ec93b063909e622682788bf717ec06e450f93660eec4c744138a1e104c20686b28e13363c11946a58d6a32643524707898e132445f465b898e132445e43a78776264a016c3a7005910ee0ee865a85b30b6421d46fd8992234237ac6f50892111c22288008deb1bd4417844f12811bd6225844d100d021604283b712fd1bce04289908d5b1a7432946ab8cb620b2351c449089a269a1f8cc6f0297052c1db83f08d3b112422686b283430c7c0d04691863e0f5a347c285050e1fea340c8310812210a0d0c681035606845ec4681945e065c51c461f8c3e0e141c687268cf73b4440a83850ca90c7649588e7063a243a33bc6810cee0c7433d46078d1e1aac18d86888a1f1b0c20486b486f30de428742b38566181a347c319063e1a3a1bcce8b06f1196e22f84368cb329746dc8a668c7b) (ReplayFast.packedGroup 6 0xdb43c242e986ee0f02122c4550bfd083e22a8dfe83b7087c0c58edc82b3175c73f8e288233085c13a40dd8492125a019c49b048a056463880dd00661eac7064033806603740ed81a50231037622687cc8067056401980dd0f56357c2eb858b02ea088c2b640dd889a1f243df87c50dbe1f1c05c84ed0be2161a019c03301ba129470684c9090e11f46b1884a81bb110c2228119020a2242019c0330df6216443b84c9017203740ecc44d0fa505660ac811905e2076476f8393065e0f1c019833d041e2da43e941d983b21eac01981190cd20ba419b42f183b21eac01982f1066f0cf470642f182320ba42ce42ab8726138c713823283b3056401981d9111e10fc0edc3371c19076608c82db01761f4c4358377046615d20a4c39307cd00ce12281d903b60764226803305561f22019c44d03b200cc19e8d7f0bbe31dc3e387c90772052473b8c9b04ff114418b8e4883b30564122811903b2128c26182f10c5a054c1c98d2504fd0bc608c84a309860f9413fc33d16e50766178827f03b20d741bf876c83b300cc17881d91afd0bc613f81190c5a0d7423b877305e211141c18e0b1afd11de0a984b5064634947238367076a10865eb83f988a2051213fc03307f212d40ec827f1afd07662f485b10bc216842c484c31cd209140ec43f982320f940ac83f8881b086c0ba80b904490fe66bf85e10066091419e829e87cb0854191847b0a5e11440a883671d1e17521aec24506b900ce1228033067a05646ff433d888a1bca019c245067a0f9417884430946130c2ed8b730b760e24440803319f50f960fd8118867b091408c81fb0946130c25a87cd089a2dcc0d28870867705d410c82d285170a2c68c41459c920512197c3230a5d0ba60a883231dc10a7e2cd8d5d02ea1df201fc32305b600fa149c235192507ee191850883b31b7c3e487c50f8e0dfc2768d65023e34da0dac54119f5046608c824510dd046624d844b001a05b40ac8d5e8083010465680c081e7086c25340ef89861bf204fc0b908ee35fa006c249013e03bc079800d04f2046426184c70f5e05ec3d0411988aa1e42079c09f0ede03be04f800d096a046427081b51b2a1144124827901e6076421080ef099227040ba874e81df166c2e780ee83b3365422b85350bfd06d604f800d09c213d412482450e9a05d42be8d5e8233027c00684b502321154124827901d603cc1c484250ea21b3c3c1807f036904862dd8dec8233003404f84f5065e15f407540f384921e9204fc00d0232027c09080f3081a3654228845505aa1bd44c281d9099211fc46788ab0bce12e20ecc59b0b9e1d9a0cdc4c9118503ce08c800d013e03cc00183891c0103ce08c80f303360a7c37a81d88337046400683e501e6066c0eccb7309920914428419b899612e40fd85e08243003408c84b505d2027c0cd8d83076a003408c81d91d76048412586b3067a19c20ecc09f1b060ed4133800d023208540ad8275100a0fe40a08d711d75066e08c8e7a8243092c34541198232027c1bb80028233027c0ec809f02321bd46af81751006066c00141198232027c10a8ef70006066c27a81208337112c14941219c7a357a08cc09f001a048437a81190336360c1da833b1abe05d412586530c820cf6264827a8243027c10a81210336099c6c1815b04ea0ed440281411ae211fc649419b8f66066a19dcd5f049605d4322419b9abe05d47494121813e00347428d9502b611440018121050a066a090c1210496192c354866f0a820cf2090c7330e020cec37341199abe05d42b2409f813e11542a6809f001a0f9204fc00d013e048408c898b0e522342090c121013e24f2090c00d013e1034090444f84961932206c37306ee2422090c00d013e37fc6bf844f0bd220842d887ef077639e204fc121096e027a19fc1751375027e04f800d02420dcc08c882902ea19ec464409f8242027c19f838911c50cfe04f8121001a0ddc46f409f82420dcc00688230986112c2ed85bb099a154c0908367013e05d46d38e29050212342d4822485570e2417841218a32048408c82ab10160bae0ba8d5e8557048408c8d5f02ea1fe4149c2eb050a0a4a090cd7f0bc2130c6ff8e690241066e12586888243112c401409f813e04840cd829f88aa151a0cdc121001a12d41558121013e1bd46ff873d12c202e42fd41218a320484006871e8243003404f86f50335027e00684b5013e0aac1f2840d096a0aac08c82a71afe17842c48539024107ee122886d03f61f2a04fc00d096a027c44284c3001a0f9445884b5053e144426681750aa632440f6833f0a4611be14288f0813f00341f2819b001a0f942258949097217842c4844d0896027c15386e50d1e3bb20cdcdff1abe05d40cd43e5842a101476d427d848a092c33140f987261c22075cdff1caa357a006c00d083603ac13e800d08aa061c12480f90dae1ebc3cd80b914e903e6006827d01d6061c1248455030603e436e87811caa14fc28e879e81f309e426184a3134603e20c3c1530726034c27740eb801a106c13e83e50dea003422a818701d6123c206cdff128a0814290896081d7003413e83e5030e115407583670f9d03ae25286f501d50f9613e82d5001903ae5b98d5f090a088c07543e1850e13aa1eec331011d0e3629e869e85ff14f4324427d801a106c006845504fa1ecc12586b70cfa)) (q (ReplayFast.packedGroup 6 0x132415e429f92aa1c54478896512d20c7c12dc4c3159108d66c98364846705d409f41f9931e248441c8ebf050e0df4226813e8387111405fc0bf0bea163c1968dea8367242c411819f82ea186a0c4c58f068904fe1588485090e35ac20040bf890a121c3138e61081206ca05ec319185d00de291828908dd003e075800e80470024108400f85aa00dc01f80d7032a089c12785570af6008c007826b0a56116410482e7016214ac004841f027e0e8c63182d118ca0b5c1e7818b0601008e01b80bd017e00fc0078189055a008c1c5819e831314ac0588233027d003e295803f01ae0654113824f0aaa159c0c484cf04ce360c09c800e833f062c3ee400f864a096c004841f18862ec4684800f185231f460c41898a5600fc00481fd011d00de16a803f0a5600dc0c48ea30012107c22c8209046a34c41408210806f0b5401b818984ce360c099808981a6055a01bc52b007e067c06b8195044e093c2ad84f10aaa3344004841f053e0f2c0a58b55044630140448a77038600dc61a8c1d03f20622044c0890a062b7214fc2db065614120cfc52b007e035c0ca8227049e1554285832504b6067c13380030246107c5a78c431b26034c5c1419f864a00fc12d819f0012107c0a583cb18d5067e01f81ef033d096e18e89950c5224aa11ac3cb07e104fe2ec86a3001205640b6813f107108ce1f787a8813f027c3524221859a32440ba8834811f023c10841b7924206dc4c7419f9a6a34c41b384671a2e08842fa85b1033e263a110c4c30e96211c19f894c84230ff441c41ef8dea391428041b792fa251c18c81ac833f251c2878e79124104fe1e5814b083e05d46024117874e26da04fc72f07f9023e4908285128d012e2618118807f00fc047844d013e023c226804b007e115420d8e870496081c1f282d8811f045c047803f03dd045e047837b007e012c20d808f06ce045c46084550d0a11ec32082ff0c2d045e1998d3b1a6a02b411980f5062a00740bf800d05ea04cc1f3408f88aa37fc01f804b0836045c743404b807e012c21f844d0f1a023c743824b05b2056c328408f88aa35fc2f0803f0096113404f843f0496081c16c8651042a190c047829f0c8d023e320864b08aa35fc2f485b10c2e069432483b9033e08d469b404b807e023c15c804a81b3129415b8274811f00fc22a80d900961e341b3824b0cda11ea025c04b01b2360c1da803f08aa092c336835d16e6185c32486410906023a06cc17b0095027e124824b0c55012e025803f1d15012e22a8dff007e1154125835d0cad00fe22a80d902a600fc0be800d009611341bf812703f6027c3b2826704223bda04fcecd013d012e06c803f030e04fc01f80d9030e11546ff841b009504fe12482f081bb0694155403f81b203ac06e844d1d9a037406c80eb08aa00fc0db82a7027e0aea0dbc44d088a106c12d813f108900fe06e80d9083603ac22a803f1afe17842c483c103f60cda01fc44d088a10fc12d8841108a0c3c01f40dd81b206dc1b380dc836f036420d81b6827f054c10a8e47027e149a0dbc4551bfe06da107c2db1af23b5c00c807a837b099c27d41b781b203ac1b6411788aa0baa075c39301bb054c215830101a606f206cc4b501b203ac06e844d04be1d942888116813f09243aa8757013e1b2208bc4551afe17842c4844d049206dc3cc40dd81b203ac06e8116836f1d5405c86c8822f0e0c06c84551abe0d84394811681d70364075844d036e092410741b781b203ac22680d708aa088412f87651afe06dc2f085a104921de212fc307043e063c180422181b203ac226843f02fa0034199824903461d7a107c3730eb104660ba815881d70ba410780d902320364110817d001a11540758d9504ce360c77b815b026611cc2b880d3197601dc1a7411988aa03ac1338d8302660462110c0d9070605ec3b240d9896a036422682210a22097a153c44b089a0a9c3fe809f0dc90aee22684450576207404f8812866f112c22682a70fce1a3c19b429f850e0cda12fc22101b2113406b845507a20f8414f825e87c3099c6c1813304ea085438a43d184420364226845502f6097c6bf85e10b120b541e0c44d088a0aec29c881284bf205c1f087f884430364226822106e615aa110c0d901ae115411083ff04be0a7e6bf85e10b4211340db829f042a0f0440c87db077e3b921e0c4a307760a4e14985fc853f113422284170d5a35a440e425f889a20ea110c0d902f6082e180826501a63bdc63e8875042a1aaa0dbc6e70dc2182c304825e81b303641e0871e81b311546ff83c108b611541b68d9504ce360c2288133076a09d418080d3060e082c10a81b702ae088400680d9019e0c1418b829f0b56173c1e983d113190db622a836c88b70f0422a817b06d90f061e0845b08ee11f426183730e62206429e87da88fb130c1b3845508f705d46488eb102b111de1b38d35017a0ccc07a8d3b04660c040c58ed888b70ffc3e843c1841e0f041ffcd9504ce360c09982750602034c1838215031606dc22d81570442003405f8022878311541c188290bfe13243f2438388aa0d72025c2491caa1e3c3cf828700950dfe226844504921d8212fcd7f0bd216c42ef8c77094613541dd833904be324c1e98f0119990db66af835d044617ec40b404b894a012a1aec44d05d50cde2db858906820d2424583fe85e3) (q (ReplayFast.packedGroup 6 0x3c41934095805a03c451840858426045a015cd9f08e2365423a8caf1b3607841b383611b9201a40a1802b0142007c65d80c7060a201404282df05c500ae03483611b92050c6ca81350366099409e8c4b030214ec5108bc9177e2ef45e68bd100560b0418982010129065e30a862f0c5606d431c4093896209c404941858f8608ea0c0c36107723952057c4231b3d02b61e5817d015e02b20b1cb190362277208fc0690c66150c30a40ed834e06ac4f140e3804a367c25880a7001f11c420a823302d2003a061c5e5146102be09280e30daa1b741dc86d2814f029c77a40ad82fa0a640348615176e2c8c08f8b96814f001404dc26f0962024e049818f0a2d024e10f82a6811b02342e48181144902360d38197035628d2042c36100d206140b9846b0f2d01a60ba806881072c644ee8b1d163e067458b406982e618aa012cd9f000a108a007c26d086e10540124005801e0014013c2150fb1003e04d800f000a106c01f86a301063a8c2f785c1004e01a405380b30e961c143a381630ddd01a601f809b0d46001420d80831d46175c650806901260214057868104690216351808480d3026c01f80050836020c75186a30bae3284034808d015a02be0ba81ed0ab102b675186a302310236056881e8107026c01f800f000a106c041829b016207f4046828104220b446fa408d86ae125424c849d011a3b72041c09b007e1a8c002800f083602bc0fe85d71942024c0618083046a0e1420940c3807e1a8c2eb8ca1012608d4143829e815f001404d841b007e002435181fd05aa05640d2897d02ea02b60fe86ef108e14f43f1409b800a32bc1c8800f007232bc1c883671b3e101420d803b105a235c719882d010f0464408403b8962076c6cf841b056e1f62013c6c10d8e19d436181630ca90016002800f007e00ec0138086812722e42038814810f08540498e450536021c20284611a59021e27e80858e5e3afc0ac4037806e3242041c6a30bae34846508287046901de6cf8275056e06fc10f8e52804f009c002800f0e160e746de803f018a0a6c03b8b1301060cb41a185910aa605ec01d821504ea0b7412c81c281071a6c4ab81430e4d00ee00780050e1600fc1ce829b018a36f44df870b1b7a00ea03bc00f000a1c2c6de839d018a00fc14d8027026601dc349822c80ef347c137812f00ed009e002800f007e1c2c1ce8dbd018a0a6c4df80270796056c01dc6a31c66259a013cd8302962d42002c26501da009c2588e4505de003c01380ed031619e40138e45001e03b40c584b103b6078c6cf8195007e089c1e5800504ea06fc0e281c91ca602bc0428015802a00b40788a53147629142b48a14805b2efc5dd8b910ad22ef200ac325007500161e58e45064a116400784b103b6078c6578d9f032a00fc113807f05c20194097812d046e06ec0e081bf0092030c0568005002a00b4159404980920f2c19284590106001400a82b3010e187404d8a4c8317367c109818b036f06cc11b82d70add062e722832b022f0b9428240ed804e367c07681039b06099c09982ba81db009c25881db1b3e391415b826501d903d60ba864e81db076c13a843b025e21d2071cb2301da28c2010c26500410056192824f0c0e156c6188bfd002a29ba056c2ed0532038c0c2841910160eec3ff4083864a0bb404182b9053100ee12786070ab62f345fe8a6f09e208fa010ce45039a0082016c0e30cb1009e013800f007e00b410a803b0127099c14b8d82807708541328379074209d409981e1015a04b40a58bb31856311412888d2805b009c007803f04d626d439782090bea166c2d88601005a0ccc0ea82c90b86264c36081170e921d1a016c209005a26ca013c00f007e024c0d28195044e099401d821502b63bd4099812f025a01dc11b8875031631f476b814b07420de41a9835518562ecc6228c3305f2320c77d81030402342456d8c0118ce29cc2b38026807709940d28707036e12cc6c182ad0d460ed409e807704760e2c14680e501ea00ec0588367060a0c5c2eb85f719420b720dbc14b079606da16ec82702ea14a20dbc009083e0e841bc8c6c80470a04011402188be05ac16e802107da10ea049c03f012607bc0db42d782661e5216ac009011d024e007809285a302cc35e41cd8366022c11b409387421c22045c875011901a6007867903f600fc0078679083611641048009083e318c132841f0012106c22c870f009a0f340f08c2d02a214241e2806904022f4c0e68c1118de29ec17b831101e2022c56f400594f2301c5c28bb5186e024c00242cd866606cc1d080ad01ea04cc02e8016857715bc76942b9810e0c7c30e831b08321ffa15bc26d037e009421d42b1872232ba155ce450932023411942a7825e08ea119c4b1093a3b720d9c1350f81003e16a800f0366106c774803f0d460024073c0e712cd06d60ba81b481cf039c143892081cf0a7c26180e70466211a0c4c1890b790a7e64885d7044616cc2c585ca846b22943fb840d0e2d07e605c81ec836700fc00781b31c8a07e44b341c3936637643a141b3807e035c0ca8227049e1554285800f053e07e46cf8caf080a0d9c0e184170365070e153844503860a1c00186270bde31dc2c9862712460cb471984a9077608d426a42a78e2a20dc0cf891e853f259c6cf8caf09620d9c14f89550006101438a8965116a) (ReplayFast.packedGroup 6 0x16c10a8015000a3bdc16686b080b701141d28049071211540028215097217842d0804d066a0a4a026c73d11a235a44bc4049801200144ce4045802a00fe002899e805b0ccc0164037848e1ad2004c009006e118c22a8005076212941bb819b16e500de0048015000a2622016ce7102bd00861b885f6801300540108d83076a3654228837108c6002418f83d30b5a16bc2f184e908d21a8c2528e1280430054002831f06e203bc01084490bee0eec12289aa804320cc41883bb08aa326a00fc6b7049626aa00ac015003e05f46cf81bb0601007e00a817d1b3e00540dd870b0962076c119817f1df639b200acd9f002a391400f8d9504ce11c404d8274803f0054722801f004209b4069806680433bdc00fc015003e0082015c0ed02c500a63d783b90f410086722809b04ca32bc1cd8e451b3e001413a847500ce06cc04288050f4e091c07786b70c460e34338401f802a391404d8ef5001f367c258800e802b02bc00a81031b3d005605784b1096a001407780151aea007c0f785f50b1e00ac0a782650111007e00284b1002a35d4077801f105a17d42c7814f00520084015c0b109010086187808904da008422e4029832a005400f882d029e12d411380d7049e156c278855519a200142588d75195e367c0228029016200aa014c265105a00140ca822704ea055c0df81c903c204d40158037005a00a45228cff147500de19a802f8e7a02e44b0401f995e007c1328076805703bc2fa858f0901008602d84e7052a0b2a00fc27304de03fc04580fc802b09943858d9f036e32bc6cf802100560c9425881db03c600140ca8367096a089c1e5802f0162007c06380a9010206bc129803705c60cd401f8275037e005201fc12f04a900be1e584b103b6078c0ca8d9f096a0014113802f04ea06fc0e4807f1daa047400a83350a621cf2017c4b103b6078c0ca8d9f096a089c139807f0a2e0b840e08065025e04b4024402b8e1609940c5402180560084385402b995e00ac063802e806f1cf4468898b12f21adc0a181de805f0cac73a402b84ca0ab438582ab01ca0e2c25882a700ed0016002841b006d009671b8402800b00ac01b8025000a00fc017853702ba05f40a98187009900be0128005005e0014015803f004a00dc0c386a301cd0136212808f09f201345fd408f8d260a3c5fa404d809a2ee423183cd05ce11942868e410646391c136843317fe04e45f88be501d202641848201064100de00280250a6e00ac0128005007e097c01b8999104e130c047844d0e6a255c04ac0b90231023e0478998806f097c04a81fd02ba00dc22686ef0fc6205410d80aa806f057401b409f92ce02e43a140379d2a00da04ac25f02ba05f40478847089a109404a408f83fa05740be80b50666023c27e809f0b720562047c1fd0346023a05ac9730796109460240ad9b520b6c24c849302d210e2055c36905a502564e0811907fa02c41408d310796052c602409188960242015c005004a00ac01f80950156091c2088682815718ec3b186db02ea113405980ab0f7a36540ad84510f721dfc1f581d7085e07b2055c4c3099a154c0f6877e812b00ac0028025007e025412386bc812b18ec3b186db0166012c3de815b0f7206d43bf404b889a012a015c03f004a0254015840b000a091c0b9842702fa1954106821717d502560128005007e1eec0178427000a009401f844502fa1d8c0ba89c10c761b6c05981188057091c3614025896200ac25e80250156025425f83911dd202b4002840503f6091c14780c502fa01a4103812b1636186c1c040ab800a00ac012809509623ba425f8391097a10141b3879d016e02ac0fd818281571e7406080b501560d22060c62f0436047a05bc6c90d9e185414380b7065a06246d34095805602540608ee9096212fc25e840506ce0cb406182470cfd030e14383410b1a16ec0b882470c9d0306258802b1dd212fc1c88095015b091c34b40958056001404a84b1097a12fc774840507220d9c05683f30f0e18c43bb821b035102b614380d1015716342dd8da70eb9025625884bf072200143ce409185120a7a015c0050056097c002802b012232bc2588d7506ce367c202809501561134373880d0a361f6a055c0ab0e1a227428d88ec8157186c4aa4095995e12c46ba8367012a113405680ab0de21f9428d8816815b1b8c3f4851b0fa902ae22680ab06c6154437581f90fbd02ae2268d75102102562588d751b3e101405584c3012a189a055ccaf096235d41b38d9f080a00da04ac61b12d100de71580371c5232442fa83e909160a042d280950c22029e69180b90e21025639188b512c635a4107894e81270a1c09f4091995e12c46ba83671b3e101412f817307e639542618091089a1d72048c6110f3900ae657802501c6029c002809300560e6a033c4b1030900ae6cf847108ea0784002817d005605cc1238d9f1b3636542588005044e02540f3806709ae09b43e1406787960a640618bb714622f8c5fe8c0716ce063c0488203061a0074033811d172d025609a81b304ca04f414c8b9714622f8c5fe8bf917de0944154866a8057367c6cd8005080a12c40cb802b03ce028405580c104da00645f0402b800a367c2028197195e366c0be802b08e2365423a81e10962089c09a81b304ca04f4042807f015a06bc063834d093e08c404a82ed06de)))) (q (q (ReplayFast.packedGroup 6 0xcb41b48741015a1144229873f0f5210dc05783cb18e6306c0a340bd898202a405580b701772594478895b063e0dc4222825a816f107403380b904821b6205ac0ab0071009e04e8329004d02ce0a9809a815f0334085810d0282180c1178d410382356421b40ad87760ce475e8605019a16c46a1810a815712fc24a8eb8815302c469c8caf10e632bc05c86f8814f112415e4009851e002431b40a586e2096a050c2830179027e263853c81370e5c1f1813d09dd026622485f4812b02e44aa408f82a20f0c047826909b9023e0aa8d8d08e610b405d8328811701c4223840906360a142c082f3090a15fc2d980a4810b0dc415e406784821e7200dc01b00cd020631e878a80d339543d7816f1065016e034805a80db130c254832d0921006e06b801a80d700c403282430d4d0196018800510fe01dc0428081089a01ac018800500da0cf40328792810301ac040807709820d9c26180050776168c37c4089800a091c3b44085800a221a040c077000a369444a406b800a198a018c00500d6198c035862500d60204346807709820d9c2b98da500d6086404280310ca61a6416981750d6500c6232832309f200c4296408580ee01ac2b984c106ce369434b864f00721afc22481ea810301ac327808100ef01dc008408185ce01fc0388573018a00e40004077800a09f200dc247000a18b400d406b8496004400282430df200146d28573048602cc260807700d60d9c448889510e6130c1968e3508921f3203bc24300df0014123877080db0014123874c80d7031400281d31a0a1f3410a8465000201c44374067800a18b41ad866680cb38ec04e841d03a612541cd805d0bd6039202dc64d02de18d202bc2fd0795014e22285ee804711440b54011800a224c41c87430022263c033802300b6014c4a388d3043a267c22680651366015c4be811500d626b41f581b50ac61014218853680d7019c0118053128e234c3a180051126267c41c8011131e016c22680651366015c4be81151242115c0a28371062e339a02bc839089a015c08289ac80cb06342f7811312f9014e4cf805b0022263c5628053107216043a140238022019c4c780051126267c02d82191d7e20e44d784490046175c6508225016234c44be876b1241014e14289208023267c75f8839089a001444982190022251c032805312fa090c07c86bc80a720e43a18005112608644cf844d1d7e00444a3806511a6090c35e8edf076a0f72008c8d3133e3afc002889304321d0c033805312fa04540358331002101ae3a180b101661af4490815302923b7c08d812702460bec09c841f00de2aba029c067000a014c4494011844a152c2a8859f0a3e0eac094801100d9019e46984c9133e3afc41c844d000a224c10c809f02c101961738967013e374c1128e370aa210042c7834680a70374029405b8992234a02bc83903ae086419983eb1d7e39cc2b085c70516095a029c2430d79013621e85cc80930eec2f98338808b0064029403d87460f2a00fc01f007700140354029800a071c002816710d1009e1cb8584803f247c0138367005219fc1ca891311e2111400f4027923e009c644803b1246244c22280551141009e014803d0cfe009c211890b02a63b7c4ac803f839210aa01ec8f1004e101431380570fe21c4404a8912807700144324027804e00de33f8029800a090c43240279d1213041b3805711e2007e1968627014d006e7608774802b04c40998df6801f002c0a6400d80ba13fc26940098306037a002c01f00120054007801b0836054c0be800d1c8e0ed40028127091e0c8c22a84b5084212b200dc005003e003c2af8435089200540048455030e123c00d81bd1b2a099c32d84510ba6149a00dc55f0892006a00fc00f0012005400280eb08361154105848f00370e9425c85e101de166a00ac00908360014007824d0012009c00780050752001422784b5003e103c22a84490549003e0048029006e05f4002800f003620c43d68015084a14dc0b78187011d006e00482b11b3e3ba40028721018a054403f80010a0e1f640318475014204f4296400f805200dc002899f00120c8c00781fb0ae2141400d807a801f003c3ec4037800a108c6cf899e805300a4722803e805300240148ee9083607f400289190d4603ac4af836b065a38d439d4029801200a4351803b105900a60028029001203143908037073e1ad41c3895f137e393a01bc41b000a32bc1b380ef1c66256a014c009000a0ac44cf4015806e1eb2004c009002a001402282490f11005600a804508aa0024002820500520dcc1dd8c9b04fe2f5a014c009008a189c22a80570bfd00260048015800a2612004c009002a0114002825f0499002600a8d83076a099c022838908aa0024014821501b100a622a8005119e1ce425284b90bc205ec2d08d6912ed0056002805b008a0e2422a8015074a10940248399138a00a401e828f18b209240c1403d8732001422a803d16e6137c0d182db015a125424e800b02f100a61e58c6d049200a2024c04508aa0e241d284b90bd216c42ef8c770bc2168402d800502fa012400a800d01de013419981a309be166a026c04d066a0f4c6d5831707f1016e0248045002a0e9402d83990712085401ec00501de115425c85e90b622dcc77b801f018a1c841ba8b2f03e207a40f98b21165a00f4000405b8092) (ReplayFast.packedGroup 6 0x10a024c00100c60e5c1b38317002a002c03784510f6e01243d2406f801612f4249800500be006400a81dd086e1dec3db87b10ee230543ae4015802a0142036c0a500050136026824e80cf0ccc00840659a62004202ec3ad0021016e1b5800280ab00243274033878e12bc26d8613095e32241ed80e0805339bc64b40279dbe04f41c98d6e803710240014011800a00440198878802300444ba8029007e253c0018287004e1cac00d897f098600041b380b91a4200041b380b9003625fc10c854307ea01b2029c2b5000500ee1548002806f0a1c001402384563aaa001c03b000600041cb803680070014489890b10ca000c49187f11142113402a400780a6008c026895f000e379c4ae4023809a257c7718022800f0134003895e80a7002c3cd402380121a52003c00709921bfc4aa8627063e12bc26484c7115e131426584851b4a101445987d702ea022c2c188a90ba20b6c0118468800f369420284af12aa00041b38003000e029c4074051802201360028033071d012e13484d8805b130c01640478012002c31b404386e20afa016c59b1a9500ae1cb8000801700b4015819504d2002a015c241000a011c01f802b111a21dc43581730822076430d402b848200144328241000a00ac20888868057090400288870986010c0008367048200140b987cd077600aa021c043008f001412082470cc5010e0008241000a00fc1cb89550f9205bc120800500020d9c42782d30ded00fe1ca8000805b0924008402b889a096c1fe8e691c520a742ca4027800a21ea00dc4cf0036005600a8269194e09d42388da4803f04dc09c8df68037007c013894f003600a600486a08037006c4bf84af09e611142048c75033e2062013c01f0036254440e8287000209846d383670b7a163c776872c803f00243508ef112fd006e001897e801736946fb8ca7059e002c10b830a801712bc002800b001218dc33982410cba199433081730c7e05f430c8677041a045410b8b948017006c0a7800a8037002c0478009000a006c31b8063000212bc1cd819100a200b4046400b811e0024002801f003619fc31b80011b4a12bc653827504820e6c6cd819108e2002c32f8665005a068200fc275004e023c00f83991d92369200fc3c90b32007a013c27507920ccc04784dd075e002c09a801f004e03dc1a7402782120d44289807c803f0f241d7813509dd00261218005048e1dc400f80d7004e019400084bb00121014002841d1122221c43f8445063e214c2648085014a2252013c01f01ae00040048065080a00141c8887300de10744488887088a186c0ba87cc804300143b8401f84960042004c0d7001200a200bc39b0001004e1c880008013035c0328089083a007a003c4450579000625f84950002001c01384c1080a3224004809d002620ec64484bf092a130420280270002001c004809d002620dc4158c89097e13042028001000e1254004809d004e004c4118445003e0c7c05240138026130c00b89850762046200bc4c30096267448983bb08920c7c0104013934226444918175089a0dc4049835312d1002601384c1191232bc0048087080a012c44382410f4d00263ae8caf04821f32003c4c1195e001c20e80130982001c20e8281004e10146578009098232bc20280271912090444a804b110d004e3e682410eb900263b880090f4d001e26084230502000401384c1080a12fc2508493191232bc0ca8013000e20ac4ce89a1122611241b884c307760c7c13d804d035a24f44cd87a912e9001e38a80071b4e36141fd883710761fc441a848506e20eec18f827b035a200c3d4881a800f1c5430685b50b7a16dc63b85790b9e001c0ba8177106e1f3441d87f106e20ce418f82c7048611b402382c2800f16fc2a985bd0b6216d463b860d044a07b410c801f0c1e2254448831f09aa0eec1de8199012e001a009c87f130a208c004c21902ea07fa003c3710d210006000800700ce12fc24a83530982054c0878d0d0855001e0a884bf092a00041318353008600241408067098210142498c8907ce0c5c02e8007002e07d435f86bb0d6207dc35c4009897e12540008053065e08f2000c027098232bc01f841d02fa014c06280910002390c692832304e604f40c880830026016a000c09100a60314260841d02fa009c004812f00fe004c00086250d1a01c43274009801211d41f3400984ea00ac09d80088123014c260841d00c5014e260841d016500fe0298caf1122090c01f86ba80a7014c2248caf0f9a00fc7414087912a09043db4053991232bc029889504861afc01fc44102a6256401f84c080a7130c23180270982101425f84a1191232bc04380530122221c39b88cb01b6097435881010bd9024626184a101221be410c832d18fe05642fa83f71c1d0246261811901360244401409b89261ea43ef809f1035014e2508053110e232c4cd84ab04ed014e261822102b2046402983f70c421f7a043c4c3010e256a033ccaf01aa04f422040278156322405780ab004e026c4aa80bb0156026c05484c1083a019a04dc027015a02ac05c8711012a028438e4027815a02d40a98027013502b605a80ab01621304056809502a6044401fc03f013502b664480ab015e0f3405640af8e8a02e44b44095812a1cc2056c0ab016202d405484bf0942124c2608c89195e0eec05b80bd0172)) (q (ReplayFast.packedGroup 6 0x56028800101f6003c59c40138016035c00280091a06177406781e5021206fc09a813b1b820052001c05100020d9c776858d0aee0334012816d0052004c0278003004e0042009c0050016042400981ce8053014400083671dda16342bb8011080a0224013c0510b1216ac000836706be0f4a012c0110042010c01d401980a200041b38eed0b0e164c00c80108047130c04c401980a2001c0008367065a0d941dd883b02ea2682008c0070016006c004895500220064010c051001610740078d28803f0cb40108586803b0144002800b003600041b3800912aa1cc444189870676209200cc3b11322130c01c400b808e002c004879d003e002c00c80510b0e0cb400f801d044e001c0008367010e00862c98c770776008a00fc051001600ac3d2401d8016008200cc05100020d9c0124011804e002404a400f80a2000400883df00320cac028800900020e6c083800e803301440008011001600241ef8141062e0d9c00c801d184e0eec1eb85ab0b12007c012cad11c0e00dc36b401f8eaa11343cd401d918a1b5410d80288023002c028801d002211d413a8259004a003c18b801f00a200041b3800900320afc4aa88c506c2146c36a4019800e1b743c0821b00790046028801d004a003c0be8031062e001c00083671b3e12f424a8493006a0644051875b007e004403f82f700f600f4014802d00ae006402e8ed70b4e10a201fc051079a00ac035401180a212f424a8d9f000e00041b3875b007a00a403682bf04f2352c2d083030592388c008844304ba10a2014c05100020d9c004802912a900f6028800106ce002403482d30f3d00d602880070012002c02386cb0da21b3436e802b04ba032c398402580a200c400e8317000e00041b38009006a03dc273801b0736085471d841d004a11e413a84a10606149412c8063026e00f439882af0e8900f603c807500e2134402c403180a2007400485dd1df600c401a8e45032639aa018c009003a0a3c1918281062e001c007800b01010076028832b005600c200ac125155201cc14882290a66156c02440138012006400e80c8800f004c00a8009000e259401dc00501e60144000836705a62674019c175106d004e02880331b4a010c202803b0026111438c403b8992232c26480330012003445a400780a200cc6d284050076010c003800d0e06132400984490dd100ee00a873900a2002400a872500020d9c01b8ad10b1a16ec6d386ec800f002400386ff088a132402880331b4a1014021801380a212bc0008367002500ce0288033001223142648955002a00ec01e8037130900f602883b10012255405c81b9000100ee02880330e6100a61b082d2804b01440158215083a3b6a00fc02b008d006e028802b0049004e5868e9f0bed00362228037017d00260048dc1001900260288001001a0e54009800909fe0014023803b0655003e0288e45007500260288001072a011c004805100020e5402a4009800a0024028800f007a01440008395001a0a0402084bb003618940288001072a1ac40288001001a0d2c014835102ea007c092401b80361a74358803f0d7d0106028801b1b4a0104358817500d6010c4e140418d3a1acc362803f8242369a00dc6bb00361ac201ec051001a0004645803d00a2000425d800d19160d2c014827300b500f613981d08077014420e81d2801f1074694400d80a200041ca800f0076019c006403b8012014401e803f00a2022c0098001072a003c01d841d00c2341418285eb00bd00f60288001072a131c04580130976101400a803c801f01440458013011a1074195800e80770144009841d0655003e028808b011a10740078065098e000425d8405072a004c01d8009007b00f435d805308a2012a01ec05100020e5416c403b80a2003c0328001072a004c01e400f80a200041ca804700a200ec0008395008a004c002804103ca01340078050809b01440008009011612ec01d8395008a00140ee8cbb1dfe0d340b2801500260c14303808300a20024134801f0099016e0b281ca807701440008395008e00140288001072a022c020841d069a011425d80131dfe07940df8cbb011e0cac18281690012181c041804d027201dc01d404d809a01f402d8baa811f01440008395008a010413681e481072a8c27b8ace807b00f4041408b80a200041ca8d9f011a12f424a8357008201142a2405f807a0c94303805f0116088c5fe4083811e00ea029c6a700862c32026ca43147227fc0268a10807700ec52e8a6f0106299a01dc09100a600ec627409198aa01f462e408f8012017a046c03f00a101de35383bb0d7d017e1df83b70d5d00c601880468047008c26a405b987e305c02f8c248073016c719403180ee009600480130062101401c8027011a0b643588697006e0092046c00901ea1ac2045cb45167a020c5a64039883a00c2013c02700a200ac01c40278162004c0138076807f00fc023401180c6004409c805c80070b1400140898586000a042c2c70005020e14e800280fb0a8c00140718542000a008c3b30021018e16d801080bf002c660404d80162992024c00b0099010e18f8002806b0c5c65b800500be018c01a804306b20c5c65b8005009211d46428063008637cc00580030f4e1d743ce828706d629b2021c3970016000c00a804280df0da412d40438ef61edc3d2877104ba) (q (ReplayFast.packedGroup 3 0x1c0088003002a00dc01189a900a2001400083670e72222c00f8e068047000c00a8019806e004400c80430e3201ba00cc009000e00bc69f858f106603bc04c40158022004c004802112c9000e010800900062594008800300270024003896900a2010c004800106ce096c2248810800700840018741001f0144003800106ce2b442c7874500461baa001c0510022000c0108005000e00041b38eed0a8616242c58489043216ac448804304720f4c1dd87d280071394028800106ce3bb42c685770172004401080070006006425084a9097a003c02180331351003e028840502da00041b38085009e004c00a800f16f1) (ReplayFast.packedGroup 2 0xa20004005801b0012005a000c0090016006c000895500260024010896500030144002800700060504010800106ce00741dd83d50b5616245688e07006e1ce2002c01100320012003c00f0016006c0038991001a2682007c021000e26c2002c05100060504000836700860f6400740038042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19560 : (runProg 6 (evenMask 217) (s19560,get4 s19560 0) p19560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h51 h64 h79 h94 h96 h100 h107 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u99 := (R (R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107) u115 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s19560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5262 u86 86) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1143 7),Z6760,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2585 u58 58),Z7561,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3882⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z5490,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1712,Z6886,Z1712,Z1712⟩,(R u57 Z2939 57),(R Z4846 u100 100)⟩,⟨⟨Z581,(R Z5683 u100 100),Z581,Z581⟩,⟨(R (R Z1974 u110 110) u118 118),Z7063,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3388,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z5836,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z2255,Z7278,Z2255,Z2255⟩,Z3675,(R Z5114 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5292 u86 86) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z6790,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2714 u114 114) u115 115),Z7639,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,(R Z4743 u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5527 u51 51) u93 93) u100 100) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1821,Z6911,Z1821,Z1821⟩,Z3018,(R (R Z4878 u51 51) u115 115)⟩,⟨⟨Z654,(R (R (R Z5700 u51 51) u100 100) u115 115),Z654,Z654⟩,⟨Z2054,Z7091,Z2054,Z2054⟩,Z3458,(R (R Z5015 u78 78) u114 114)⟩,⟨⟨(R u28 Z978 28),(R (R (R Z5856 u51 51) u114 114) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7363 u99 99),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3735,(R Z5166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5309 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z6822 u99 99),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u62 Z2780 62),(R Z7780 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4770 u86 86) u93 93)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5565 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1838,Z6967,Z1838,Z1838⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z4899⟩,⟨⟨Z758,(R Z5740 u114 114),Z758,Z758⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7153 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3534,(R (R (R Z5048 u51 51) u78 78) u115 115)⟩,⟨⟨Z1006,Z6395,Z1006,Z1006⟩,⟨(R Z2425 u15 15),(R Z7461 u99 99),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3800,(R (R Z5210 u86 86) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z5447 u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6863 u99 99),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u115 115),(R Z7828 u99 99),(R (R (R Z2877 u87 87) u103 103) u115 115),(R (R (R Z2877 u87 87) u103 103) u115 115)⟩,(R Z4807 u114 114)⟩,⟨⟨Z553,(R (R Z5657 u100 100) u114 114),Z553,Z553⟩,⟨(R (R Z1921 u69 69) u103 103),Z7037,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3318,(R (R (R Z4923 u78 78) u86 86) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5778 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z2208 43),Z7198,(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3593,(R Z5070 u86 86)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),Z6736,(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7508,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3859,(R (R Z5232 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5266 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),Z6767,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2678,Z7569,Z2678,Z2678⟩,(R (R Z4053 u78 78) u86 86)⟩,⟨⟨(R u7 Z335 7),(R Z5495 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1729,Z6890,Z1729,Z1729⟩,(R u57 Z2944 57),Z4852⟩,⟨⟨(R Z593 u92 92),(R (R Z5687 u100 100) u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u7 Z1984 7),Z7068,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3415,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R Z942 u51 51),(R Z5841 u114 114),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z2259,Z7294,Z2259,Z2259⟩,Z3708,(R (R Z5132 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5297 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1346 28),Z6795,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2719,Z7680,Z2719,Z2719⟩,(R Z4749 u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z5532 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1825,Z6923,Z1825,Z1825⟩,(R u57 (R u43 Z3030 43) 57),Z4885⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5704 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7105,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3472,(R Z5020 u78 78)⟩,⟨⟨Z982,(R Z5861 u114 114),Z982,Z982⟩,⟨(R Z2318 u46 46),Z7375,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3756,(R Z5179 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5419 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z6832 u99 99),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u62 Z2787 62),Z7796,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4776 u86 86)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5571 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1871,Z6988,Z1871,Z1871⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4904 u78 78) u86 86)⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5746 u51 51) u115 115),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7159,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3550,(R Z5054 u78 78)⟩,⟨⟨Z1015,Z6717,Z1015,Z1015⟩,⟨(R u79 Z2443 79),(R Z7471 u99 99),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3806,(R Z5215 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z6867 u99 99),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2899 u64 64),Z7844,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4812⟩,⟨⟨(R u28 Z558 28),(R Z5662 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1925,(R Z7046 u99 99),Z1925,Z1925⟩,Z3335,(R (R (R Z4931 u78 78) u86 86) u114 114)⟩,⟨⟨(R u65 Z854 65),(R (R Z5782 u51 51) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z2243 43),Z7221,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3609,(R Z5090 u100 100)⟩,⟨⟨Z1080,Z6742,Z1080,Z1080⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3863,(R (R Z5248 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5272 u51 51) u86 86) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1205,Z6774,Z1205,Z1205⟩,⟨Z2682,Z7599,Z2682,Z2682⟩,(R (R (R Z4403 u51 51) u93 93) u115 115)⟩,⟨⟨(R u7 Z339 7),(R (R Z5500 u51 51) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1760 u100 100),Z6896,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u57 Z2948 57) u58 58),Z4860⟩,⟨⟨(R Z598 u92 92),(R Z5692 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u7 Z1995 7),(R Z7075 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428,(R (R (R (R Z4997 u51 51) u78 78) u100 100) u115 115)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u115 115),(R (R Z5846 u51 51) u115 115),(R (R (R Z968 u67 67) u87 87) u115 115),(R (R (R Z968 u67 67) u87 87) u115 115)⟩,⟨Z2280,Z7304,Z2280,Z2280⟩,Z3715,Z5138⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5301 u86 86) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1381,Z6803,Z1381,Z1381⟩,⟨Z2744,Z7724,Z2744,Z2744⟩,(R Z4756 u100 100)⟩,⟨⟨Z440,(R Z5544 u93 93),Z440,Z440⟩,⟨Z1829,Z6932,Z1829,Z1829⟩,(R u121 Z3048 121),(R (R (R Z4889 u51 51) u114 114) u115 115)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5711 u114 114),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7138 u99 99),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3501,(R (R (R Z5037 u51 51) u78 78) u115 115)⟩,⟨⟨(R u28 Z987 28),(R (R Z5867 u51 51) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7390,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3762,(R (R Z5183 u51 51) u115 115)⟩⟩,⟨⟨⟨Z162,(R (R Z5425 u93 93) u114 114),Z162,Z162⟩,⟨Z1461,Z6851,Z1461,Z1461⟩,⟨Z2825,(R Z7801 u99 99),Z2825,Z2825⟩,(R Z4780 u86 86)⟩,⟨⟨(R Z514 u15 15),(R (R Z5576 u93 93) u114 114),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1893,Z7012,Z1893,Z1893⟩,(R Z3232 u64 64),(R Z4911 u78 78)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5765,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2177,Z7167,Z2177,Z2177⟩,Z3569,(R (R Z5061 u86 86) u100 100)⟩,⟨⟨(R Z1021 u92 92),(R Z6724 u99 99),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2463,Z7487,Z2463,Z2463⟩,Z3828,(R Z5219 u86 86)⟩⟩,⟨⟨⟨Z267,Z5466,Z267,Z267⟩,⟨(R u96 Z1640 96),Z6876,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2911,(R (R Z4820 u93 93) u114 114)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5667 u51 51) u100 100) u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1949 u46 46),Z7050,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3355,(R (R Z4936 u78 78) u86 86)⟩,⟨⟨Z877,Z5820,Z877,Z877⟩,⟨(R u43 Z2247 43),Z7244,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3642,(R (R Z5097 u51 51) u115 115)⟩,⟨⟨Z1089,Z6746,Z1089,Z1089⟩,⟨(R (R Z2556 u114 114) u115 115),Z7537,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3874,(R (R (R (R Z5253 u51 51) u86 86) u100 100) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5285 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6785,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2686,Z7625,Z2686,Z2686⟩,(R Z4736 u78 78)⟩,⟨⟨(R u7 Z343 7),(R (R Z5522 u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u43 Z1770 43),Z6900,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z2961 121),Z4865⟩,⟨⟨(R Z621 u15 15),(R (R Z5696 u100 100) u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z2041,Z7084,Z2041,Z2041⟩,Z3446,(R (R Z5001 u78 78) u100 100)⟩,⟨⟨Z973,Z5852,Z973,Z973⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7325 u99 99),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3722,Z5150⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5305 u51 51) u86 86) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1389 u92 92),Z6813,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7769 u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4764⟩,⟨⟨(R u26 Z459 26),(R Z5549 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1834,(R Z6939 u99 99),Z1834,Z1834⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4894 u51 51) u115 115)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5716,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u121 Z2126 121),Z7147,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517,(R (R Z5044 u78 78) u114 114)⟩,⟨⟨Z999,Z6031,Z999,Z999⟩,⟨Z2404,Z7409,Z2404,Z2404⟩,Z3778,Z5188⟩⟩,⟨⟨⟨Z166,(R Z5430 u93 93),Z166,Z166⟩,⟨Z1553,Z6857,Z1553,Z1553⟩,⟨(R (R Z2872 u103 103) u115 115),Z7813,(R (R Z2872 u103 103) u115 115),(R (R Z2872 u103 103) u115 115)⟩,(R Z4801 u100 100)⟩,⟨⟨Z547,(R Z5584 u93 93),Z547,Z547⟩,⟨Z1903,Z7029,Z1903,Z1903⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4916 u51 51) u78 78) u115 115)⟩,⟨⟨(R u1 Z823 1),Z5773,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7179,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3583,(R Z5066 u86 86)⟩,⟨⟨Z1044,Z6732,Z1044,Z1044⟩,⟨(R (R Z2480 u46 46) u64 64),Z7496,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3837,(R (R Z5227 u86 86) u93 93)⟩⟩,⟨⟨⟨Z271,(R Z5482 u114 114),Z271,Z271⟩,⟨(R u65 Z1692 65),Z6882,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2926 u118 118) u128 128),(R Z4839 u100 100)⟩,⟨⟨Z574,(R Z5671 u100 100),Z574,Z574⟩,⟨Z1957,Z7056,Z1957,Z1957⟩,Z3375,(R (R (R Z4961 u51 51) u78 78) u115 115)⟩,⟨⟨Z887,(R Z5827 u114 114),Z887,Z887⟩,⟨(R u43 Z2251 43),Z7267,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3658,(R (R Z5109 u93 93) u114 114)⟩,⟨⟨(R u7 Z1135 7),Z6755,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2576,(R Z7549 u99 99),Z2576,Z2576⟩,Z3878,(R (R Z5257 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5263 u51 51) u86 86) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),Z6761,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2586 u58 58),Z7562,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3883⟩,⟨⟨(R u7 Z305 7),Z5491,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1723,Z6887,Z1723,Z1723⟩,(R u57 Z2940 57),(R Z4847 u100 100)⟩,⟨⟨Z583,(R Z5684 u100 100),Z583,Z583⟩,⟨(R (R Z1975 u110 110) u118 118),Z7064,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3390,(R (R (R Z4973 u78 78) u93 93) u114 114)⟩,⟨⟨Z938,Z5837,Z938,Z938⟩,⟨Z2256,Z7285,Z2256,Z2256⟩,Z3677,(R Z5127 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5293 u51 51) u86 86) u115 115),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6791,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7641,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,(R (R Z4745 u78 78) u114 114)⟩,⟨⟨(R u1 Z398 1),(R (R Z5529 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1822,Z6912,Z1822,Z1822⟩,(R u57 Z3019 57),Z4882⟩,⟨⟨Z657,(R (R (R Z5701 u51 51) u100 100) u115 115),Z657,Z657⟩,⟨Z2070,Z7092,Z2070,Z2070⟩,Z3469,(R (R (R Z5016 u51 51) u78 78) u115 115)⟩,⟨⟨(R u28 Z979 28),(R Z5857 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2295,Z7366,Z2295,Z2295⟩,Z3737,(R Z5172 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5310 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z6824,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u62 Z2781 62),Z7789,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4772 u86 86) u100 100)⟩,⟨⟨(R Z488 u78 78),(R (R Z5566 u93 93) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1839,Z6976,Z1839,Z1839⟩,(R u62 (R u57 Z3125 57) 62),Z4901⟩,⟨⟨Z771,(R Z5741 u114 114),Z771,Z771⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7154 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3545,(R (R (R Z5049 u51 51) u78 78) u115 115)⟩,⟨⟨Z1008,Z6683,Z1008,Z1008⟩,⟨Z2430,Z7463,Z2430,Z2430⟩,Z3801,(R Z5211 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R (R Z5448 u100 100) u114 114),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6864 u99 99),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2878,(R Z7832 u99 99),Z2878,Z2878⟩,(R (R Z4808 u51 51) u115 115)⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5658 u51 51) u100 100) u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1922 u69 69),Z7038,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3321,(R (R (R Z4925 u78 78) u86 86) u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5779 u51 51) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z2210 43),Z7202,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3594,(R Z5071 u86 86)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z6737,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7509,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3860,(R (R Z5233 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5267 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1182,Z6768,Z1182,Z1182⟩,⟨Z2679,(R Z7581 u99 99),Z2679,Z2679⟩,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R u7 Z336 7),(R Z5496 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1743,Z6892,Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4853 u114 114)⟩,⟨⟨(R Z595 u92 92),(R (R (R Z5688 u51 51) u100 100) u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u7 Z1986 7),Z7069,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨Z945,(R Z5842 u114 114),Z945,Z945⟩,⟨Z2261,Z7298,Z2261,Z2261⟩,Z3710,(R (R (R Z5133 u51 51) u100 100) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5298 u51 51) u86 86) u114 114) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1347 28),Z6798,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2735,Z7682,Z2735,Z2735⟩,(R Z4751 u86 86)⟩,⟨⟨(R u65 Z421 65),(R (R Z5536 u93 93) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1826,Z6924,Z1826,Z1826⟩,(R u57 Z3031 57),Z4886⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5705 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7111 u99 99),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3489,(R (R (R Z5031 u51 51) u78 78) u115 115)⟩,⟨⟨(R u28 Z984 28),(R Z5862 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2320 u46 46),(R Z7378 u99 99),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3759,(R Z5180 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5421 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z6833,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u62 Z2789 62),(R Z7798 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4777 u86 86)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R (R Z5572 u51 51) u93 93) u114 114) u115 115),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1873,Z6990,Z1873,Z1873⟩,(R u62 Z3181 62),(R Z4906 u78 78)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5750,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2164,Z7161,Z2164,Z2164⟩,Z3563,(R Z5056 u78 78)⟩,⟨⟨(R Z1017 u92 92),Z6719,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z7472 u99 99),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3823,(R (R Z5216 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u79 Z1598 79),Z6869,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2900 u64 64),Z7846,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨Z559,(R Z5664 u100 100),Z559,Z559⟩,⟨Z1928,Z7047,Z1928,Z1928⟩,Z3337,(R (R (R (R Z4932 u51 51) u78 78) u86 86) u115 115)⟩,⟨⟨(R u65 Z856 65),Z5788,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z2244 43),Z7223,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3611,Z5092⟩,⟨⟨Z1082,Z6743,Z1082,Z1082⟩,⟨(R u57 Z2512 57),Z7520,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866,(R (R Z5250 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5274 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1207 u32 32),Z6775,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2683,Z7604,Z2683,Z2683⟩,(R (R (R Z4675 u51 51) u114 114) u115 115)⟩,⟨⟨(R u7 Z340 7),(R (R Z5501 u51 51) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6897,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2955 121),Z4861⟩,⟨⟨Z599,(R (R (R (R Z5693 u51 51) u100 100) u114 114) u115 115),Z599,Z599⟩,⟨(R u7 Z1996 7),Z7078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3441,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z5848,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨Z2281,Z7305,Z2281,Z2281⟩,Z3716,(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5302 u86 86) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1384,Z6804,Z1384,Z1384⟩,⟨Z2761,Z7727,Z2761,Z2761⟩,Z4758⟩,⟨⟨(R u26 Z452 26),(R (R Z5545 u93 93) u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1830,Z6933,Z1830,Z1830⟩,(R u121 Z3057 121),(R Z4891 u114 114)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5712 u51 51) u115 115),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u121 Z2115 121),Z7141,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,(R Z5038 u78 78)⟩,⟨⟨Z989,(R (R Z5868 u51 51) u115 115),Z989,Z989⟩,⟨(R (R Z2346 u110 110) u125 125),Z7392,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3763,(R (R Z5184 u51 51) u115 115)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5426 u51 51) u93 93) u115 115),Z163,Z163⟩,⟨(R Z1469 u30 30),Z6853,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2827,Z7808,Z2827,Z2827⟩,(R Z4781 u86 86)⟩,⟨⟨(R u79 Z525 79),(R (R (R Z5579 u51 51) u93 93) u115 115),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1894,Z7014,Z1894,Z1894⟩,(R Z3233 u64 64),(R Z4913 u78 78)⟩,⟨⟨(R u96 Z803 96),(R Z5768 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7168,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3570,(R Z5062 u86 86)⟩,⟨⟨(R Z1022 u92 92),Z6725,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7488,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3829,(R Z5221 u86 86)⟩⟩,⟨⟨⟨Z268,(R (R Z5468 u51 51) u115 115),Z268,Z268⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6878,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2914,(R (R (R Z4821 u51 51) u93 93) u115 115)⟩,⟨⟨Z564,(R Z5668 u100 100),Z564,Z564⟩,⟨(R Z1950 u46 46),Z7051,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3357,(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R u26 Z879 26),Z5821,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u43 Z2248 43),Z7259,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3645,Z5099⟩,⟨⟨Z1092,Z6748,Z1092,Z1092⟩,⟨Z2563,Z7542,Z2563,Z2563⟩,Z3875,(R (R Z5254 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5287 u51 51) u86 86) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6786 u99 99),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2690 u51 51),Z7627,(R Z2690 u51 51),(R Z2690 u51 51)⟩,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R u7 Z344 7),(R (R Z5524 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1788 u51 51),Z6904,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u121 Z2962 121),Z4866⟩,⟨⟨(R Z623 u15 15),(R (R Z5697 u100 100) u114 114),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z2042,Z7087,Z2042,Z2042⟩,Z3452,(R (R Z5006 u78 78) u114 114)⟩,⟨⟨(R u28 Z975 28),(R (R (R Z5853 u51 51) u114 114) u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7328,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3727,(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5306 u51 51) u86 86) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1390 u92 92),Z6815,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7771,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4766⟩,⟨⟨Z462,(R Z5550 u93 93),Z462,Z462⟩,⟨Z1835,Z6944,Z1835,Z1835⟩,Z3105,(R (R Z4895 u51 51) u115 115)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5736,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,Z3521,(R (R Z5045 u78 78) u114 114)⟩,⟨⟨Z1000,Z6047,Z1000,Z1000⟩,⟨(R u43 Z2407 43),Z7420,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3780,Z5190⟩⟩,⟨⟨⟨Z181,(R Z5443 u100 100),Z181,Z181⟩,⟨Z1564,Z6858,Z1564,Z1564⟩,⟨(R (R (R Z2874 u87 87) u103 103) u115 115),(R Z7823 u99 99),(R (R (R Z2874 u87 87) u103 103) u115 115),(R (R (R Z2874 u87 87) u103 103) u115 115)⟩,Z4802⟩,⟨⟨(R u28 Z549 28),(R Z5586 u93 93),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1905,Z7031,Z1905,Z1905⟩,(R (R Z3260 u125 125) u128 128),(R Z4919 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5774 u51 51) u114 114) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z2194 43),(R Z7181 u99 99),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3585,(R (R Z5067 u86 86) u114 114)⟩,⟨⟨Z1049,Z6733,Z1049,Z1049⟩,⟨Z2485,Z7498,Z2485,Z2485⟩,Z3840,(R (R Z5228 u86 86) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R Z5483 u51 51) u115 115),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R u65 Z1694 65),Z6883,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2928 u118 118) u128 128),(R Z4842 u100 100)⟩,⟨⟨Z576,(R Z5680 u100 100),Z576,Z576⟩,⟨Z1963,Z7059,Z1963,Z1963⟩,Z3382,(R Z4965 u78 78)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5829 u51 51) u115 115),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u43 Z2252 43),Z7270,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3663,(R (R (R Z5110 u51 51) u93 93) u115 115)⟩,⟨⟨(R u7 Z1137 7),Z6756,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2581 u58 58),(R Z7550 u99 99),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3879,(R Z5258 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5264 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),Z6762,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2666,Z7564,Z2666,Z2666⟩,Z3885⟩,⟨⟨(R u7 Z306 7),Z5492,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1724,Z6888,Z1724,Z1724⟩,(R u57 Z2942 57),(R Z4848 u100 100)⟩,⟨⟨Z587,(R Z5685 u100 100),Z587,Z587⟩,⟨(R (R Z1976 u110 110) u118 118),Z7065,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3412,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R Z940 u51 51),(R (R (R Z5838 u51 51) u114 114) u115 115),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z2257,Z7291,Z2257,Z2257⟩,Z3696,(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5295 u86 86),Z35,Z35⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z6793,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z7668 u99 99),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,(R (R (R Z4746 u51 51) u78 78) u115 115)⟩,⟨⟨(R u1 Z404 1),(R (R Z5530 u93 93) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1823,Z6918,Z1823,Z1823⟩,(R u57 (R u43 Z3021 43) 57),(R Z4883 u114 114)⟩,⟨⟨Z663,(R Z5702 u100 100),Z663,Z663⟩,⟨(R (R Z2077 u100 100) u103 103),Z7095,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3470,(R Z5018 u78 78)⟩,⟨⟨Z980,(R Z5858 u114 114),Z980,Z980⟩,⟨Z2310,(R Z7370 u99 99),Z2310,Z2310⟩,Z3739,(R (R Z5173 u51 51) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5311 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6826,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u62 Z2783 62),Z7791,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4773 u86 86)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5567 u51 51) u93 93) u115 115),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1840,Z6978,Z1840,Z1840⟩,(R u62 (R u57 Z3129 57) 62),Z4902⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5742 u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z2160 u58 58),(R Z7155 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3547,(R (R (R Z5050 u51 51) u78 78) u115 115)⟩,⟨⟨Z1009,Z6695,Z1009,Z1009⟩,⟨(R u79 Z2431 79),Z7466,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3803,(R Z5212 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5449 u51 51) u100 100) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z6865 u99 99),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2885,Z7842,Z2885,Z2885⟩,Z4810⟩,⟨⟨(R u28 Z556 28),(R Z5660 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7041,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3326,(R (R Z4926 u78 78) u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z5780 u51 51) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z2212 43),Z7206,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3595,(R Z5072 u86 86)⟩,⟨⟨Z1077,Z6739,Z1077,Z1077⟩,⟨(R (R Z2504 u110 110) u128 128),Z7510,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3861,(R (R Z5234 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5270 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1195,Z6770,Z1195,Z1195⟩,⟨Z2680,Z7584,Z2680,Z2680⟩,(R (R (R Z4235 u51 51) u86 86) u115 115)⟩,⟨⟨(R u7 Z337 7),(R Z5498 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1756,Z6893,Z1756,Z1756⟩,(R u57 Z2946 57),(R (R Z4854 u51 51) u115 115)⟩,⟨⟨(R Z596 u92 92),(R Z5690 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u7 Z1987 7),Z7073,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3425,(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5844 u51 51) u115 115),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2262,Z7299,Z2262,Z2262⟩,Z3712,(R Z5136 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5299 u86 86) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1349 28),(R Z6799 u99 99),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2740,Z7687,Z2740,Z2740⟩,Z4753⟩,⟨⟨(R u65 Z422 65),(R Z5541 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1827,(R Z6925 u99 99),Z1827,Z1827⟩,(R u57 (R u43 Z3034 43) 57),Z4887⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5706 u100 100),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7114,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3498,(R Z5033 u78 78)⟩,⟨⟨(R u28 Z985 28),(R (R Z5864 u51 51) u115 115),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7381 u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3760,(R Z5181 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5423 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1414 28),Z6836,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2790 62),(R Z7799 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨Z493,(R (R Z5573 u93 93) u114 114),Z493,Z493⟩,⟨Z1876,(R Z7009 u99 99),Z1876,Z1876⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z4907 u78 78) u93 93)⟩,⟨⟨(R Z784 u32 32),Z5752,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2166,Z7164,Z2166,Z2166⟩,Z3566,(R Z5058 u86 86)⟩,⟨⟨(R Z1018 u92 92),Z6720,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2454,Z7480,Z2454,Z2454⟩,Z3826,(R (R (R Z5217 u51 51) u86 86) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5458 u114 114),Z247,Z247⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6874,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2904 u64 64),Z7849,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4818 u93 93)⟩,⟨⟨(R u28 Z560 28),(R Z5665 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1931,Z7048,Z1931,Z1931⟩,Z3351,(R (R Z4934 u78 78) u86 86)⟩,⟨⟨Z864,(R Z5817 u114 114),Z864,Z864⟩,⟨(R u43 Z2245 43),Z7225,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3613,Z5095⟩,⟨⟨Z1083,Z6744,Z1083,Z1083⟩,⟨(R u121 Z2550 121),(R Z7532 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868,(R (R Z5251 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5275 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1226 96),Z6776,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2684,Z7607,Z2684,Z2684⟩,(R Z4733 u78 78)⟩,⟨⟨(R u7 Z341 7),(R (R Z5502 u51 51) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6898,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2956 121),(R Z4862 u114 114)⟩,⟨⟨Z609,(R (R Z5694 u100 100) u114 114),Z609,Z609⟩,⟨(R u7 Z1997 7),Z7080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨Z970,Z5850,Z970,Z970⟩,⟨Z2284,Z7309,Z2284,Z2284⟩,Z3718,(R (R Z5143 u51 51) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5303 u51 51) u86 86) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1386,Z6807,Z1386,Z1386⟩,⟨(R (R Z2766 u118 118) u125 125),Z7730,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4762 u114 114)⟩,⟨⟨Z453,(R (R (R Z5546 u51 51) u93 93) u115 115),Z453,Z453⟩,⟨Z1831,Z6937,Z1831,Z1831⟩,Z3071,(R Z4892 u114 114)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5714,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u121 Z2117 121),Z7142,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,(R Z5040 u78 78)⟩,⟨⟨(R u28 Z990 28),Z5869,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2401,Z7396,Z2401,Z2401⟩,Z3775,(R (R Z5185 u51 51) u115 115)⟩⟩,⟨⟨⟨Z164,(R Z5427 u93 93),Z164,Z164⟩,⟨(R Z1470 u30 30),Z6854,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2833,Z7809,Z2833,Z2833⟩,(R Z4782 u86 86)⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z5582 u93 93),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1897,(R Z7017 u99 99),Z1897,Z1897⟩,(R Z3234 u64 64),(R Z4914 u78 78)⟩,⟨⟨Z811,(R (R Z5769 u51 51) u115 115),Z811,Z811⟩,⟨(R (R Z2185 u110 110) u122 122),Z7170,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3581,(R Z5063 u86 86)⟩,⟨⟨Z1024,Z6726,Z1024,Z1024⟩,⟨(R (R Z2477 u46 46) u64 64),Z7490,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830,(R (R (R Z5223 u86 86) u93 93) u100 100)⟩⟩,⟨⟨⟨Z269,Z5471,Z269,Z269⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6879,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2923,(R Z4824 u93 93)⟩,⟨⟨(R u28 Z565 28),(R Z5669 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1951,Z7054,Z1951,Z1951⟩,Z3372,(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5823 u51 51) u114 114) u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u43 Z2249 43),(R Z7265 u99 99),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3649,Z5100⟩,⟨⟨(R Z1101 u30 30),Z6749,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2567,Z7544,Z2567,Z2567⟩,Z3876,(R (R Z5255 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5289 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6788,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2710,Z7630,Z2710,Z2710⟩,(R (R Z4739 u78 78) u100 100)⟩,⟨⟨Z387,(R (R Z5525 u93 93) u100 100),Z387,Z387⟩,⟨Z1819,Z6908,Z1819,Z1819⟩,(R u121 Z2963 121),Z4876⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z5698 u51 51) u100 100) u115 115),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z2044,(R Z7088 u99 99),Z2044,Z2044⟩,Z3454,(R (R (R Z5007 u51 51) u78 78) u115 115)⟩,⟨⟨Z976,(R (R (R Z5854 u51 51) u114 114) u115 115),Z976,Z976⟩,⟨(R Z2291 u107 107),Z7340,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3729,(R (R Z5152 u51 51) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5307 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1391 u92 92),Z6816,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2774 62),Z7774,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4767⟩,⟨⟨Z470,(R (R Z5560 u93 93) u114 114),Z470,Z470⟩,⟨Z1836,Z6955,Z1836,Z1836⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4896 u51 51) u115 115)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5738 u51 51) u114 114) u115 115),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z2145,Z7149,Z2145,Z2145⟩,Z3522,(R (R Z5046 u78 78) u114 114)⟩,⟨⟨Z1002,Z6095,Z1002,Z1002⟩,⟨Z2409,Z7431,Z2409,Z2409⟩,Z3782,Z5192⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5444 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1566,Z6860,Z1566,Z1566⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7824 u99 99),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,Z4805⟩,⟨⟨Z551,(R Z5653 u100 100),Z551,Z551⟩,⟨(R (R Z1919 u69 69) u103 103),Z7034,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R Z3261 u125 125) u128 128),(R Z4920 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5776 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z2198 43),Z7184,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3589,(R (R (R Z5068 u51 51) u86 86) u115 115)⟩,⟨⟨(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),Z6734,(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93)⟩,⟨Z2489,Z7499,Z2489,Z2489⟩,Z3854,(R (R (R Z5229 u86 86) u93 93) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5488 u114 114),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z577,(R (R Z5681 u100 100) u114 114),Z577,Z577⟩,⟨(R (R Z1971 u110 110) u118 118),Z7060,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3385,(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R (R Z5830 u51 51) u115 115),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z2253,(R Z7273 u99 99),Z2253,Z2253⟩,Z3672,(R Z5111 u93 93)⟩,⟨⟨(R u7 Z1139 7),(R Z6757 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2582 u58 58),Z7558,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3880,(R Z5260 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5265 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),Z6765,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2677,Z7565,Z2677,Z2677⟩,(R Z3973 u78 78)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5494 u51 51) u114 114) u115 115),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,(R u57 Z2943 57),Z4849⟩,⟨⟨Z590,(R Z5686 u100 100),Z590,Z590⟩,⟨(R u7 Z1981 7),Z7066,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3413,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R Z941 u51 51),(R Z5840 u114 114),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z2258,Z7293,Z2258,Z2258⟩,Z3707,(R Z5130 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5296 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z6794,Z1341,Z1341⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7672 u99 99),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4748 u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R Z5531 u93 93) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1824,Z6919,Z1824,Z1824⟩,(R u57 Z3022 57),(R (R Z4884 u51 51) u115 115)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5703 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7103,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3471,(R Z5019 u78 78)⟩,⟨⟨(R u28 Z981 28),(R Z5860 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2316 u46 46),Z7372,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3750,(R (R (R Z5178 u51 51) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5312 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z6827,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u62 Z2786 62),Z7793,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4774 u86 86)⟩,⟨⟨(R Z490 u90 90),(R Z5570 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1844,Z6980,Z1844,Z1844⟩,(R u62 (R u57 Z3130 57) 62),Z4903⟩,⟨⟨(R Z780 u15 15),(R (R Z5745 u51 51) u115 115),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7156 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3548,(R Z5052 u78 78)⟩,⟨⟨Z1012,Z6713,Z1012,Z1012⟩,⟨(R u79 Z2437 79),(R Z7469 u99 99),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3805,(R Z5214 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5451 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1586 96),(R Z6866 u99 99),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2888,Z7843,Z2888,Z2888⟩,Z4811⟩,⟨⟨Z557,(R Z5661 u100 100),Z557,Z557⟩,⟨Z1924,Z7044,Z1924,Z1924⟩,Z3328,(R (R Z4930 u78 78) u86 86)⟩,⟨⟨(R u65 Z853 65),(R (R Z5781 u51 51) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2242,Z7212,Z2242,Z2242⟩,Z3606,(R Z5088 u93 93)⟩,⟨⟨Z1079,(R Z6741 u99 99),Z1079,Z1079⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7515 u99 99),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3862,(R (R Z5247 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5271 u86 86) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1203 u32 32),(R Z6772 u99 99),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2681,(R Z7598 u99 99),Z2681,Z2681⟩,(R (R Z4349 u51 51) u115 115)⟩,⟨⟨(R u7 Z338 7),(R (R Z5499 u51 51) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6894 u99 99),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2947 57),Z4856⟩,⟨⟨(R Z597 u92 92),(R Z5691 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u7 Z1990 7),Z7074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3427,(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨(R (R (R Z966 u67 67) u87 87) u115 115),(R (R Z5845 u51 51) u115 115),(R (R (R Z966 u67 67) u87 87) u115 115),(R (R (R Z966 u67 67) u87 87) u115 115)⟩,⟨Z2268,(R Z7300 u99 99),Z2268,Z2268⟩,Z3713,(R Z5137 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5300 u86 86) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z6801,Z1358,Z1358⟩,⟨Z2741,Z7708,Z2741,Z2741⟩,(R Z4754 u93 93)⟩,⟨⟨(R u65 Z430 65),(R Z5543 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1828,Z6930,Z1828,Z1828⟩,(R u121 Z3045 121),Z4888⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5707 u100 100),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u57 Z2089 57),Z7124,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,(R Z5035 u78 78)⟩,⟨⟨Z986,(R (R Z5866 u51 51) u115 115),Z986,Z986⟩,⟨(R (R Z2344 u110 110) u125 125),Z7387,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3761,(R Z5182 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5424 u93 93),Z141,Z141⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z6849 u99 99),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2792 62),(R Z7800 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4779 u51 51) u86 86) u115 115)⟩,⟨⟨(R u43 Z503 43),(R (R Z5574 u93 93) u114 114),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1879,Z7011,Z1879,Z1879⟩,Z3211,(R (R Z4909 u78 78) u100 100)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5763 u51 51) u115 115),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2171,Z7165,Z2171,Z2171⟩,Z3568,(R (R Z5059 u86 86) u93 93)⟩,⟨⟨(R Z1020 u92 92),Z6723,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2461,Z7481,Z2461,Z2461⟩,Z3827,(R Z5218 u86 86)⟩⟩,⟨⟨⟨Z264,(R (R Z5459 u51 51) u115 115),Z264,Z264⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6875,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2910,Z7852,Z2910,Z2910⟩,(R Z4819 u93 93)⟩,⟨⟨(R u28 Z562 28),(R (R Z5666 u100 100) u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1937,Z7049,Z1937,Z1937⟩,Z3353,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R u26 Z875 26),(R (R Z5818 u51 51) u115 115),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u43 Z2246 43),(R Z7241 u99 99),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3620,(R Z5096 u114 114)⟩,⟨⟨Z1088,Z6745,Z1088,Z1088⟩,⟨(R u121 Z2551 121),Z7536,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3873,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5276 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1231 u72 72) u86 86) u87 87),Z6777,(R (R (R Z1231 u72 72) u86 86) u87 87),(R (R (R Z1231 u72 72) u86 86) u87 87)⟩,⟨Z2685,(R Z7613 u99 99),Z2685,Z2685⟩,(R (R Z4734 u78 78) u86 86)⟩,⟨⟨(R u7 Z342 7),Z5507,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6899,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2957 121),(R (R Z4863 u51 51) u115 115)⟩,⟨⟨(R Z620 u15 15),(R (R Z5695 u100 100) u114 114),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z2030,Z7082,Z2030,Z2030⟩,Z3445,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u28 Z972 28),Z5851,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2287,Z7317,Z2287,Z2287⟩,Z3719,Z5147⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5304 u51 51) u86 86) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1388 u92 92),(R Z6811 u99 99),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7731,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4763 u51 51) u115 115)⟩,⟨⟨(R u26 Z456 26),(R Z5547 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1832,Z6938,Z1832,Z1832⟩,(R u28 Z3091 28),(R Z4893 u114 114)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5715,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u121 Z2119 121),Z7143,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506,(R (R (R (R Z5042 u51 51) u78 78) u114 114) u115 115)⟩,⟨⟨Z997,Z5871,Z997,Z997⟩,⟨(R u43 Z2402 43),Z7408,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3776,(R (R Z5186 u51 51) u115 115)⟩⟩,⟨⟨⟨Z165,(R Z5428 u93 93),Z165,Z165⟩,⟨(R Z1472 u30 30),(R Z6856 u99 99),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2853,Z7810,Z2853,Z2853⟩,(R Z4783 u86 86)⟩,⟨⟨Z546,(R Z5583 u93 93),Z546,Z546⟩,⟨Z1902,(R Z7020 u99 99),Z1902,Z1902⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4915 u78 78) u114 114)⟩,⟨⟨(R u1 Z814 1),Z5772,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7175,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3582,(R Z5065 u86 86)⟩,⟨⟨Z1032,Z6731,Z1032,Z1032⟩,⟨(R Z2479 u64 64),(R Z7494 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3833,(R (R Z5225 u86 86) u93 93)⟩⟩,⟨⟨⟨Z270,Z5472,Z270,Z270⟩,⟨(R u1 Z1672 1),Z6881,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2925 u118 118) u128 128),(R Z4838 u100 100)⟩,⟨⟨(R u28 Z566 28),(R Z5670 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1954,Z7055,Z1954,Z1954⟩,Z3373,(R Z4959 u78 78)⟩,⟨⟨(R u26 Z884 26),(R Z5825 u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u43 Z2250 43),Z7266,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3656,(R (R Z5103 u93 93) u100 100)⟩,⟨⟨(R u7 Z1132 7),Z6753,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2570,(R Z7547 u99 99),Z2570,Z2570⟩,Z3877,(R (R Z5256 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5290 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z6789,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7636 u99 99),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,(R Z4741 u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1820,Z6909,Z1820,Z1820⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4877 u114 114)⟩,⟨⟨Z653,(R (R (R Z5699 u51 51) u100 100) u115 115),Z653,Z653⟩,⟨Z2047,Z7090,Z2047,Z2047⟩,Z3456,(R Z5013 u78 78)⟩,⟨⟨Z977,(R (R (R Z5855 u51 51) u114 114) u115 115),Z977,Z977⟩,⟨(R (R Z2292 u100 100) u107 107),Z7341,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3733,Z5156⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5308 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1392 u92 92),Z6818,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2777 62),(R Z7777 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4769 u86 86)⟩,⟨⟨Z481,(R Z5564 u93 93),Z481,Z481⟩,⟨Z1837,Z6957,Z1837,Z1837⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4897 u51 51) u115 115)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5739 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z2151,(R Z7152 u99 99),Z2151,Z2151⟩,Z3531,(R (R (R Z5047 u51 51) u78 78) u115 115)⟩,⟨⟨Z1003,Z6155,Z1003,Z1003⟩,⟨(R u43 Z2413 43),Z7458,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3783,(R (R Z5208 u86 86) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5446 u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1568,Z6861,Z1568,Z1568⟩,⟨(R (R (R Z2876 u87 87) u103 103) u115 115),(R Z7825 u99 99),(R (R (R Z2876 u87 87) u103 103) u115 115),(R (R (R Z2876 u87 87) u103 103) u115 115)⟩,Z4806⟩,⟨⟨(R u28 Z552 28),(R Z5656 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7036,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3317,(R (R Z4922 u78 78) u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z5777 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z2207 43),Z7194,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3591,(R Z5069 u86 86)⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z6735,(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨Z2498,(R Z7505 u99 99),Z2498,Z2498⟩,Z3858,(R (R (R (R Z5230 u51 51) u86 86) u93 93) u115 115)⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R Z5489 u51 51) u115 115),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2938 57),(R (R (R Z4844 u51 51) u100 100) u115 115)⟩,⟨⟨Z579,(R (R (R Z5682 u51 51) u100 100) u115 115),Z579,Z579⟩,⟨(R Z1973 u118 118),(R Z7061 u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3386,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5831 u51 51) u115 115),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2254,(R Z7276 u99 99),Z2254,Z2254⟩,Z3674,(R Z5113 u93 93)⟩,⟨⟨(R u7 Z1141 7),Z6759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2584 u58 58),Z7559,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3881,(R Z5261 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19560 ok19560)
