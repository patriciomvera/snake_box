import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s40908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 819740897712701468) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 8265060181606887161914) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564941984) (lf 936830092259754004) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 112155286732840) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362699792520) (lf 747674511809495052) (lf 114362699792520) (lf 114362699792520)) (node (lf 811059) (lf 936833390794637338) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 116557292929076) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 6510223439) (lf 936823494653018120) (lf 6510223439) (lf 6510223439)) (node (lf 3293449) (lf 891806189405896746) (lf 3293449) (lf 3293449))) (node (node (lf 101165137297544) (lf 1116998269764829248) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 981896874993221684) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 101164465553420) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 114355115524164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 8264961085922410414108) (lf 35736342732817) (lf 35736342732817)) (node (lf 6644342851) (lf 8265042170506912530496) (lf 6644342851) (lf 6644342851)) (node (lf 16577781959) (lf 792716003695263766) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 94560953106439) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745468587) (lf 900822184887795752) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 1071957877122252832) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 8265042159511796252716) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 6493920523659648335884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3277077) (lf 855780692129726512) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558611) (lf 981896874993221643) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844155546) (lf 7527109351664846848054) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 8781587004781436207116) (lf 999920078253801626) (lf 999920078253801626)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 1654954) (lf 1071939182068957206) (lf 1654954) (lf 1654954))) (node (node (lf 647215) (lf 123151745089547) (lf 647215) (lf 647215)) (node (lf 1351139264859291660) (lf 1035937872303685672) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912724082829) (lf 5903651732698609958920) (lf 114912724082829) (lf 114912724082829)) (node (lf 25502318700) (lf 765703202024013862) (lf 25502318700) (lf 25502318700))) (node (node (lf 10182981059645553156114) (lf 864793392096739386) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (node (lf 3473693) (lf 936853188446388286) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 1008926169741606923) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362592287) (lf 8486403093894271664182) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034719) (lf 828750302298767380) (lf 53332690034719) (lf 53332690034719)) (lf 3260743))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 12013887651) (lf 9150620974244193681436) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 8486484170782192386124) (lf 1646665) (lf 1646665)) (node (lf 7449976881) (lf 8191120065332397817882) (lf 7449976881) (lf 7449976881))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 765686709349597192) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 1116994971229945914) (lf 1302679) (lf 1302679)) (node (lf 105015777091735) (lf 1035930175722176564) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 7453232280287582666764) (lf 16577716423) (lf 16577716423)) (node (lf 3457321) (lf 891817184522174526) (lf 3457321) (lf 3457321))) (node (node (lf 121506572181645) (lf 837755296490520604) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144030826654) (lf 9150620988537844842550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 855785094202769428) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)))) (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 918820090991247388) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 8265096210403906191418) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 6272586621870053474326) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 918820090991050763) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 126450682724392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500821782538) (lf 909811794976522266) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023603) (lf 8781650062872800903194) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 123151745187847) (lf 14027071633) (lf 14027071633)) (node (lf 26941189365801) (lf 8043618180232095678508) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436448785) (lf 891787498916200456) (lf 5436448785) (lf 5436448785)) (node (lf 3244301) (lf 1071950177185234986) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 918844280247222283) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814563866) (lf 981901273039798324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 7453340366678639755276) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 8191291226307494019142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808796176) (lf 7379535384781250838556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 8043699256020504772672) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 855766398478565398) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 3489988619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082649251) (lf 1008908577555300392) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551710789) (lf 5903624711100845686792) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023655) (lf 891800691847757856) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 900819985864507403) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 8265060173910305767468) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 7305577262904345001996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227927) (lf 7674737344151785357360) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 1117004866834595916) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 8486340043499488362550) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 5682272796012252938260) (lf 14832853205) (lf 14832853205)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 9150485866255372320796) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 9150503904843137646664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315497005) (lf 7674566195271317061658) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 1008918473160097832) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968260748) (lf 693629115311538184) (lf 114362968260748) (lf 114362968260748)) (node (lf 17181671612) (lf 855785095410728998) (lf 17181671612) (lf 17181671612))) (node (node (lf 14295474325) (lf 918836583665713163) (lf 14295474325) (lf 14295474325)) (node (lf 837769598262853778) (lf 918834384642424884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308436063486623812) (lf 7674539165976971395084) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211553) (lf 111063023042628) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305586188) (lf 1117012563684425818) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 8265060179407863906358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087583) (lf 720657310145576980) (lf 6376087583) (lf 6376087583)) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 864785690750451752) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 9150621000632472748108) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317522370608) (lf 8191147086930162090010) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7674638242969750470664) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 936839987864404006) (lf 3318163) (lf 3318163))) (node (node (lf 10805764245) (lf 918839882200645643) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 954868679756480564) (lf 135802505322647) (lf 135802505322647)) (node (lf 122059885166742) (lf 828755799320117260) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260715) (lf 891817185730150462) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939724) (lf 954848888546983964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 8043645209526441345082) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315872) (lf 936849887495585812) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 1035913683047710748) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 8486484160886587736122) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 7674566193072293806102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 162730472685576) (lf 900819985864507432) (lf 162730472685576) (lf 162730472685576)) (node (lf 13893214411) (lf 101166881873968) (lf 13893214411) (lf 13893214411)) (node (lf 958549) (lf 8781397864592202580000) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 126452897726516) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 7379562415175108132908) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 8191291192222633558024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 1008916274136809479) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 1008926169741606964) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 936825693676273676) (lf 122610379350171) (lf 122610379350171)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 10805829789) (lf 8264979100320919928860) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 8043735284817523802176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 82469278220310) (lf 1892553) (lf 1892553))) (node (node (lf 385041) (lf 105557411561483) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 954868679756480552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 7305577260705321746440) (lf 59928820162573) (lf 59928820162573)) (node (lf 1693419988264583256) (lf 7674737335355692335136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190509587) (lf 981884783385329718) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 8191020978444014092300) (lf 1745107) (lf 1745107)) (node (lf 3162395) (lf 909823887658270768) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 981901276328181844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 7674521155976508391444) (lf 15101305037) (lf 15101305037)) (lf 3178821))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 9150539933640156676168) (lf 13490512067) (lf 13490512067)) (node (lf 909391) (lf 828753601236353050) (lf 909391) (lf 909391))) (node (node (lf 1433739) (lf 837764092583575563) (lf 1433739) (lf 1433739)) (node (lf 12685025453) (lf 1035944469373550632) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 720650713075810312) (lf 1695823) (lf 1695823)) (node (lf 210014640652350) (lf 936849888703545382) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 981886979388424199) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1035927976698888244) (lf 1499191) (lf 1499191)) (node (lf 14765695186) (lf 828750301761896460) (lf 14765695186) (lf 14765695186)) (node (lf 3162407) (lf 108863999901766) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 1117015861950873696) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372719) (lf 8265096208204882935862) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 7674593213570546450452) (lf 123710025195679) (lf 123710025195679)) (lf 3375437))) (node (node (node (lf 13490004101) (lf 85771235426332) (lf 13490004101) (lf 13490004101)) (node (lf 56628540137507) (lf 981879282806915112) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 8486511196778003169364) (lf 44535120437257) (lf 44535120437257)) (node (lf 974965) (lf 101165405241370) (lf 974965) (lf 974965))) (node (node (lf 5435957257) (lf 102263641554996) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 6863008545114027376684) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 101164197117960) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 828759099868315690) (lf 3482023) (lf 3482023))) (node (node (lf 12416458903) (lf 954868683447631936) (lf 12416458903) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 1116998268757737524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 8191120057635816423436) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3440941) (lf 8191291221909447508030) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 1116978477548240924) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 7527172404258653405242) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212065) (lf 855765298966937620) (lf 123710025212065) (lf 123710025212065)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 7379517370382741323804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602263833815416992) (lf 9150620990736868098106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012120989734) (lf 7674593214670058078230) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 112711552868493) (lf 1116978477548142599) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1008906378532012072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 5682227753418909384712) (lf 13893198019) (lf 13893198019)) (node (lf 8121147495) (lf 101165807730720) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 136348770959412) (lf 5570256915) (lf 5570256915)) (node (lf 4362477609) (lf 8265006130714777223212) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 5682263784414951669772) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 1035937872303685643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1117015860944044084) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 8191264172823892541452) (lf 122610245001371) (lf 122610245001371)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 15100813471) (lf 7822284264148849655836) (lf 15100813471) (lf 15100813471)) (node (lf 11953832472922519257092) (lf 8265123235300205346880) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040681643) (lf 909809594007109654) (lf 16040681643) (lf 16040681643))) (node (node (lf 385035) (lf 112159514787880) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 918844280247222312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12249124497688531386380) (lf 5903633718300100444168) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17249018103) (lf 8191291205416773091360) (lf 17249018103) (lf 17249018103))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 8486484153190006341676) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 5903651734897633214476) (lf 1794259) (lf 1794259)) (node (lf 3326235) (lf 1071953475720118320) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 1035944469373550603) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 9150449851752004452406) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832738461) (lf 693635711039127572) (lf 14832738461) (lf 14832738461)) (lf 3342661))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 8486484144393913319452) (lf 1400995) (lf 1400995)) (node (lf 13893165251) (lf 9150593976835685220424) (lf 13893165251) (lf 13893165251)) (node (lf 16040911055) (lf 7010528444612839030810) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 954857684640038923) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 1035951066443415592) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 17249018049) (lf 855775194571587622) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030385236402182) (lf 1008908577555300363) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11437512780695877238806) (lf 918836583665713204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14765695124) (lf 7674566187574735667212) (lf 14765695124) (lf 14765695124)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084410014100092207262) (lf 8486484158687564480566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 792714902841458708) (lf 14967070879) (lf 14967070879)) (lf 3490125))) (node (node (node (lf 106507) (lf 819740897712504843) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 100059182432296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 9150593986731289870426) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 855768597501820954) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 105562444922932) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 7305766411889671651336) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 101166478983210) (lf 3178761) (lf 3178761))) (node (node (lf 12416360585) (lf 1008911876090232843) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 1008916274136809524) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 7674638245168773726220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 936857579513495620) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 8486403096093294919738) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890896033) (lf 81369766592532) (lf 123709890896033) (lf 123709890896033)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 837755296490618908) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 8486421110491804434490) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005126304) (lf 8191291198819703324692) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1269899) (lf 864776894657298439) (lf 1269899) (lf 1269899)) (node (lf 819750800901554310) (lf 116553870114856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 909808496441638932) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 8191291202118238208026) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 116553870114827) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 7084387488397454164012) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 74772696825864) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 909820589123387434) (lf 3326217) (lf 3326217))) (node (node (lf 101165808402568) (lf 1116998268757737483) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 909828289194442764) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473717) (lf 999913472794427460) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 53328528777233) (lf 8486322014807327686684) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 8781442895090918227990) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 94567060045864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 918836583665713192) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 630578720528236552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 7674701306558673305632) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 864791193341919286) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8486403088396713525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 828743704692031500) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326229) (lf 891809487940780080) (lf 3326229) (lf 3326229))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 120407060603027) (lf 120407060603027)) (node (lf 846779546229620890) (lf 7822257256844736544822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 999876089399148556) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 7822320292945868685340) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 9150620994035402981440) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973564586) (lf 828750302701420570) (lf 15973564586) (lf 15973564586))) (node (node (lf 81605370723245044590002182) (lf 123154631229480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351139265060642828) (lf 1117002666804314152) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 121509793849485) (lf 7010456377123196321800) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105565) (lf 828759099599880230) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 864793387331960843) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 837769590141796404) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 693631312992616460) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 104465953390654) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1008926172627337306) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 9150485880549023481910) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338127) (lf 720657308803399700) (lf 6510338127) (lf 6510338127)) (lf 3293511))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 1417379) (lf 94561490010152) (lf 1417379) (lf 1417379)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449747505) (lf 828759098794573850) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187857) (lf 1035922479140667403) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 900814488306352172) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 891803991590617126) (lf 3195139) (lf 3195139))) (node (node (lf 1499287) (lf 1116994970222805003) (lf 1499287) (lf 1499287)) (node (lf 101717107859607) (lf 1116994970222805044) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 7674593209172499939340) (lf 14966907031) (lf 14966907031)) (node (lf 3162411) (lf 936853181466968126) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 864776894657396764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 860289795624386718) (lf 7379562422871689527354) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 101165002424340) (lf 53332689952801) (lf 53332689952801)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3244383) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 954848888547082268) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 8486457139288823463994) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 7010456384819777716246) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 954848891969896476) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 136347495333928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 101165808132128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 828753601639006240) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 123154362794036) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 8264979109117012951084) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223433) (lf 8191246156226359771144) (lf 6510223433) (lf 6510223433)) (node (lf 3260685) (lf 855785096081817648) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397651) (lf 954873077803057159) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 1008922871206674484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 7674701295563557027852) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408183) (lf 999907975236354118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884652048) (lf 7527109337371195686940) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 8265060184905422045248) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 9328558120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452195) (lf 1116994970222805032) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 936836688792551456) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 900819990360948790) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 8486421102795223040044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 7453151215494289850380) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3277079) (lf 891809489148756016) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 1117004865827602443) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 5903633724897170210836) (lf 14832853197) (lf 14832853197)) (lf 3506497))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 15101075617) (lf 7822338307344378200092) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106405347334) (lf 8043735289215570313288) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 720660608680460314) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 136347495235595) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 1117004865827602472) (lf 12684992683) (lf 12684992683)) (node (lf 990906280989769868) (lf 720650711733633032) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986864191) (lf 101166210383910) (lf 7986864191) (lf 7986864191))) (node (node (lf 14295408773) (lf 954865384644313146) (lf 14295408773) (lf 14295408773)) (node (lf 169332575739954) (lf 954863182198259764) (lf 169332575739954) (lf 169332575739954)) (node (lf 12544308436063486623764) (lf 693631314334793740) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244321) (lf 114361557975108) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 8486421108292781178934) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 8191075026037589147668) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 9060024331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724216359) (lf 900814488306286632) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 8265123246295321624660) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657385143260282928) (lf 855785094605422618) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 792708307113869320) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 954868679756480519) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 981890277923356724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104726) (lf 7010528436916257636364) (lf 135254830104726) (lf 135254830104726)) (node (lf 3309867) (lf 7674755366246876266558) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 981870486713860124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028256) (lf 8265006138411358617658) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457250336) (lf 101165002588180) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 1116978477548339228) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 9150566947541339553850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012121219142) (lf 720658409657204758) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95117487743109) (lf 1008892084880637959) (lf 95117487743109) (lf 95117487743109)) (node (lf 1333091880732508168) (lf 918834384642424872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 120410282221763) (lf 96764875702320) (lf 120410282221763) (lf 120410282221763)) (node (lf 958517) (lf 828759099197227040) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 126450682724363) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 7527136367765052981292) (lf 3288703017) (lf 3288703017)) (node (lf 114912858317001) (lf 8781587002582412951560) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 1008916276754251848) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 1035947767908483124) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 76971720081420) (lf 121510733373595) (lf 121510733373595)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 9150422815860589019164) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336097181701) (lf 8265096213702441074752) (lf 42336097181701) (lf 42336097181701)) (node (lf 16711999689) (lf 7674737329858134196246) (lf 16711999689) (lf 16711999689))) (node (node (lf 647185) (lf 105562444922920) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 981890277923356712) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7674512142180183867400) (lf 59928551661581) (lf 59928551661581)) (node (lf 206716307161204) (lf 891800693055733792) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122323) (lf 981884780365135883) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 8486457131592242069548) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 936845485422542896) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 1008922873824018516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787617948) (lf 8043645207327418089526) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101304989) (lf 675621313871790100) (lf 15101304989) (lf 15101304989)) (lf 3195205))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 3422904355) (lf 8486457122796149047324) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 8486484168583169130568) (lf 127007083520195) (lf 127007083520195)) (node (lf 909359) (lf 7674593216869081333786) (lf 909359) (lf 909359))) (node (node (lf 1695883) (lf 864785695515344940) (lf 1695883) (lf 1695883)) (node (lf 11879686285) (lf 1117009263874179112) (lf 11879686285) (lf 11879686285)) (node (lf 5436465227) (lf 828753600028393480) (lf 5436465227) (lf 5436465227)) (node (lf 210014640521278) (lf 101166210547750) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256632915856606773254) (lf 981886979388424203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960574963860) (lf 720652910756888588) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230805) (lf 1117015860944044043) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691372703) (lf 8486457137089800208438) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 747678907909849108) (lf 15101321423) (lf 15101321423)) (lf 3391821))) (node (node (node (lf 13490069641) (lf 774704900767711243) (lf 13490069641) (lf 13490069641)) (node (lf 56628540203047) (lf 1008900880973791272) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 9150593983432754987092) (lf 48933166948361) (lf 48933166948361)) (node (lf 958563) (lf 999900282681540634) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 102258474123275) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 7084369473998944649260) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 891813890416492552) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 12416376969) (lf 981890277923356683) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 918844280247222324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 8781415867995595816972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 8781587032269226901566) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 774704901304713244) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 7822320309438543102010) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490641) (lf 8191210134026410508308) (lf 141302345490641) (lf 141302345490641)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 747680007421476886) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 1116978478555529244) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 1035927976698888232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 5903588682303826657288) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 909828290536620064) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 837769595309211702) (lf 10134659219) (lf 10134659219)) (node (lf 3288670225) (lf 8486367059599694495788) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 5903624713299868942348) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178773) (lf 855780690787549232) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 1117002667811340360) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816351084699) (lf 1117019159478976564) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 8781559983183671934988) (lf 120410684874907) (lf 120410684874907)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 8043645193033766928412) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868501719538221060) (lf 8486484164185122619456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1949898) (lf 936831191771381782) (lf 1949898) (lf 1949898))) (node (node (lf 647179) (lf 116553870016523) (lf 647179) (lf 647179)) (node (lf 1351139265060642858) (lf 954873077803057192) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 12249124496039062568972) (lf 7305586267904576503816) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130745) (lf 8781587015776552484896) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801122309) (lf 1035927976698888203) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 6125012663782550487052) (lf 1728707) (lf 1728707)) (node (lf 3375389) (lf 104465953226814) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 7527172402059630149686) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3162439))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 15503777987) (lf 8265096220299510841420) (lf 15503777987) (lf 15503777987)) (node (lf 16040911023) (lf 7453250302382673575962) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 981879282806915079) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1117015860944044072) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 747672310840082440) (lf 5302214727) (lf 5302214727)) (node (lf 17248821441) (lf 891803990382641190) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 1008908580441292858) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 954865381221548084) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 720652912099065868) (lf 14967005383) (lf 14967005383)) (node (lf 3326247) (lf 1071971072872398928) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 774704900767809564) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144299327662) (lf 9150566945342316298294) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708908190) (lf 7305703368091958116372) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539277))) (node (node (node (lf 221195) (lf 837755296490422279) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 102258474123304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 9150621008329054142554) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 109960223064116) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8043600165833586163756) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 7674701293364533772296) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 999900283755282474) (lf 3211529) (lf 3211529))) (node (node (lf 12416458889) (lf 1035933476472012864) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 1035937872303685684) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346960968) (lf 792710506137124876) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3309873) (lf 108857557303364) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 9150485882748046737466) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 7674737328758622568468) (lf 141302345375905) (lf 141302345375905)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 864776894657495068) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 9150503897146556252218) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 8781587009179482718228) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1400971) (lf 864776894657298443) (lf 1400971) (lf 1400971)) (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 909809595953266710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 999883785980543002) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940553) (lf 119852807651339) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 7379535393577343860780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 999873890375729160) (lf 5436448841) (lf 5436448841)) (node (lf 3178765) (lf 936842186887659562) (lf 3178765) (lf 3178765))) (node (node (lf 101165808386184) (lf 1116998270033264704) (lf 101165808386184) (lf 101165808386184)) (node (lf 1414164371814629418) (lf 1035940071326974004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 122052099637316) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 9150404801462079504412) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 9150485886046581620800) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 101165136805910) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 94560953106443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234467) (lf 954865381221548072) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162635) (lf 5534689829625983565832) (lf 59928820162635) (lf 59928820162635)) (node (lf 2040055) (lf 855771896036704288) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 900819985864507399) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 7010429357724455305228) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162391) (lf 936845484885573680) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 1008918473160097803) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 8043618185729653817398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 1071933684510818316) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 8265042150715703230492) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027628456416746422278) (lf 8043699260418551283784) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 893005) (lf 720660607338283034) (lf 893005) (lf 893005))) (node (node (lf 1187979) (lf 126452897726504) (lf 1187979) (lf 1187979)) (node (lf 11879686315) (lf 954875276826345512) (lf 11879686315) (lf 11879686315)) (node (lf 121510062301325) (lf 7305604282303086018568) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105533) (lf 792724799788285990) (lf 2105533) (lf 2105533))) (node (node (lf 14295408787) (lf 864793392365174842) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 864791188308672564) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 7305604284502109274124) (lf 48933972369429) (lf 48933972369429)) (node (lf 3522845) (lf 1071961177267748926) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 1035947767908483083) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228341815) (lf 7822338321638029361206) (lf 4228341815) (lf 4228341815)) (node (lf 6510338079) (lf 7305631310497920057364) (lf 6510338079) (lf 6510338079)) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 3473791) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417349) (lf 819749693805658152) (lf 1417349) (lf 1417349)) (node (lf 48933166964805) (lf 8486511192379956658252) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315529777) (lf 7674638252865355120666) (lf 7315529777) (lf 7315529777))) (node (node (lf 1140957193) (lf 1116987273641295879) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 918828887084269612) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 792708305771692040) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 900825483422728244) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 747674509863337996) (lf 16577716375) (lf 16577716375)) (node (lf 3195179) (lf 104459510775870) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 900805692213231644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 891813891221798932) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 981870486713958428) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 9150539925943575281722) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 693636811892932630) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 954848888546885643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 837769590141796392) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 909815093511405600) (lf 113813212455107) (lf 113813212455107)) (node (lf 16510501042) (lf 7674593220167616217120) (lf 16510501042) (lf 16510501042))) (node (node (lf 7674638256168252833928) (lf 123151745187851) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719401) (lf 8486340038001930223660) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 909801897425715208) (lf 5436416017) (lf 5436416017)) (node (lf 3326221) (lf 101166881472560) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442067) (lf 954873081225707592) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834533905444192282) (lf 1035944469373550644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 855760900920426508) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424567) (lf 999913472794493008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 7822257242551085383708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 115462278529219) (lf 8486421113790339317824) (lf 115462278529219) (lf 115462278529219)) (node (lf 1108016365720617126) (lf 891795194289618966) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139275) (lf 100064618266664) (lf 139275) (lf 139275)) (node (lf 12550791339) (lf 900825483422728232) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710733) (lf 7010429355525432049672) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023607) (lf 87966836359200) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 9150503889449974857772) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 8191246178216592326704) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 981901276059746388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 828744804740546580) (lf 14832853149) (lf 14832853149)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 8486421093999130017820) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 8265096218100487585864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909415) (lf 8191075029336124031002) (lf 909415) (lf 909415))) (node (node (lf 1695889) (lf 94561490010123) (lf 1695889) (lf 1695889)) (node (lf 11611234445) (lf 981901273039798312) (lf 11611234445) (lf 11611234445)) (node (lf 120960038027404) (lf 7305631303900850290696) (lf 120960038027404) (lf 120960038027404)) (node (lf 7449862207) (lf 891813892429758502) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 981884780365135924) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 8191048000041778364428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277089) (lf 12348751940) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 1035951066443415563) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 9150503894947532996662) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 828753600833699860) (lf 15101321435) (lf 15101321435)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 918828887084204072) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 8486484175180238897236) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317522141232) (lf 909828290133966874) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2214731785) (lf 100064618266676) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1035922479140732972) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 8781442887394336833544) (lf 16040730831) (lf 16040730831)) (node (lf 3416479) (lf 999890383050309670) (lf 3416479) (lf 3416479))) (node (node (lf 12416376981) (lf 954868683179196480) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254024700054) (lf 7453250294686092181516) (lf 135254024700054) (lf 135254024700054)) (node (lf 3375405) (lf 909831584239665214) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615890572) (lf 1008892084880736284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441187619047604256) (lf 8486367067296275890234) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401054597152) (lf 7305766418486741418004) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 6863008536317934354460) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 8486511182484352008250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219110) (lf 8191075027137100775446) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293082253) (lf 1008892084880637963) (lf 95118293082253) (lf 95118293082253)) (node (lf 162730942472200) (lf 954863182198259752) (lf 162730942472200) (lf 162730942472200)) (node (lf 13758980291) (lf 114361558278224) (lf 13758980291) (lf 13758980291)) (node (lf 2023543) (lf 7674638256163890004000) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 7822284272944942678060) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 999873890375893000) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 101166881636400) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1008916274136809483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 8191246158425383026700) (lf 122610245066955) (lf 122610245066955)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 7379562406379015110684) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734143692805) (lf 8486457142587358347328) (lf 46734143692805) (lf 46734143692805)) (node (lf 2040009) (lf 891795195497594902) (lf 2040009) (lf 2040009))) (node (node (lf 90119) (lf 109960223064104) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 1035933474257109032) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 666607517547266056) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1693419988264583256) (lf 909815091565248544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465157) (lf 1008906381149601846) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 8191291214212866113584) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 828747003763834900) (lf 14832804045) (lf 14832804045)) (lf 3227973))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 13893181639) (lf 9150566955237920948296) (lf 13893181639) (lf 13893181639)) (node (lf 7449927759) (lf 747682206444732442) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302663) (lf 864785690750451723) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 1008926169741606952) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 747672309497905160) (lf 5436465223) (lf 5436465223)) (node (lf 210014103650366) (lf 999900283486847014) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1252017190627065862) (lf 1008908577555300359) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11437512784544503578662) (lf 864793387331960884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295908500) (lf 7305631306099873546252) (lf 14295908500) (lf 14295908500)) (node (lf 3227943) (lf 111063023157322) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 1117019160485757030) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 9150539923744552026166) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321375) (lf 765693306419363860) (lf 15101321375) (lf 15101321375)) (lf 3440973))) (node (node (node (lf 900799099506311300) (lf 85765396856843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 1035922479140667432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 9150621005030519259220) (lf 48933703852041) (lf 48933703852041)) (node (lf 958547) (lf 855768596159643674) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 102263909990452) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 7379517379178834346028) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 936849886690279432) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 792726998811541546) (lf 3547567) (lf 3547567))) (node (node (lf 10805747849) (lf 981890281211904064) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 954873077803057204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 828759097855049740) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 999903577189843006) (lf 3506477) (lf 3506477))) (node (node (lf 4228128799) (lf 6715389547731715719196) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 8043681238323460374586) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 891794094777991188) (lf 123710025113761) (lf 123710025113761)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 7822239228152575868956) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 765694405930991638) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 1116978477548142603) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702001000833034) (lf 1116992771199516712) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698504387) (lf 630578719186059272) (lf 14698504387) (lf 14698504387)) (node (lf 974951) (lf 936849888300892192) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 837769590141796363) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 9150449846254446313516) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 6124985642184786214924) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 7305766433879904206896) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 1117002668079775816) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221098) (lf 7084387493895012302902) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 936825694213242892) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 8265006121918684200988) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 9150566950839874437184) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1949866) (lf 8191291199919214952470) (lf 1949866) (lf 1949866))) (node (node (lf 385055) (lf 119852807553035) (lf 385055) (lf 385055)) (node (lf 11068532859376786292748) (lf 981894675969933352) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531337228) (lf 7674521149379438624776) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17249018041) (lf 1071944679627096096) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836931262867980292) (lf 1116992772206690358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 8486511174787770613804) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 6272586616372495335436) (lf 1728659) (lf 1728659)) (node (lf 3391773) (lf 891817192172601406) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 1117009263874179083) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592311) (lf 7822320307239519846454) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034767) (lf 7674539170375017906196) (lf 53332690034767) (lf 53332690034767)) (lf 3211591))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 131407076245678) (lf 7674611231267590848538) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1117019159478976552) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 8781397851398063046664) (lf 6375989323) (lf 6375989323)) (node (lf 141303889002688) (lf 936839987327434790) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1237139) (lf 1035930177937129530) (lf 1237139) (lf 1237139)) (node (lf 101717107957927) (lf 981886979388424244) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 8781370831999322030092) (lf 14967005335) (lf 14967005335)) (node (lf 3408169) (lf 122058139484248) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682637) (lf 85765396955164) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299327646) (lf 8486511180285328752694) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 7674638249566820237332) (lf 1843297) (lf 1843297)) (lf 3178833))) (node (node (node (lf 352267) (lf 837755301658050588) (lf 352267) (lf 352267)) (node (lf 100617059360931) (lf 105557411659816) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512009) (lf 9150621011627589025888) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 936833390257668122) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 109955995041803) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 5436465229) (lf 855758701897170952) (lf 5436465229) (lf 5436465229)) (node (lf 3227913) (lf 7453340383171314171946) (lf 3227913) (lf 3227913))) (node (node (lf 87970997764232) (lf 1035933474257109003) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711688377) (lf 1117002666804314164) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956297300) (lf 8191147079233580695564) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3375413) (lf 999907975236206660) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 7822338323837052616762) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 8191246162823429537812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 900805692213329948) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 8043735281518988918842) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430625952) (lf 999880487445659668) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1663115) (lf 900805696441352220) (lf 1663115) (lf 1663115)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175202411205714526218) (lf 765696606900404250) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 1071941381092212762) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 119856096297012) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 7674737322161552801800) (lf 6510223437) (lf 6510223437)) (node (lf 3195149) (lf 8191291210914331230250) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 918844280247222279) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 1117004865827602484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 101164465717260) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 936857580050448454) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 53330676293649) (lf 7084387479601361141788) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 7822338327135587500096) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7674701301061115166742) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 3489988615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 981886979388424232) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 8191210140623480274976) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 8043699245025388494892) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322190992) (lf 666609715228344332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211543) (lf 96762929381424) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 1035940071326973963) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559227) (lf 8264979114614571089974) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 8781650055176219508748) (lf 15101305051) (lf 15101305051)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 8486403079600620503068) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 8486421118188385828936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 7305631313796454940698) (lf 892973) (lf 892973))) (node (node (lf 1187975) (lf 126450682626059) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 981896874993221672) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960239378634) (lf 7674539163777948139528) (lf 120960239378634) (lf 120960239378634)) (node (lf 1810621) (lf 8781442903887011250214) (lf 1810621) (lf 1810621))) (node (node (lf 10537312389) (lf 900822189115768890) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 900819985864507444) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 7453178237092054122508) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 108863999754308) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 1117012562409111563) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228309039) (lf 8043699250522946633782) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 7674566191972782178324) (lf 6376087631) (lf 6376087631)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 11544051844) (lf 837764092583575592) (lf 11544051844) (lf 11544051844)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370640) (lf 792718202718519322) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 954857684640104492) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 909818390100131878) (lf 3260675) (lf 3260675))) (node (node (lf 12282224791) (lf 900825487919087680) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 918839882200645684) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830104774) (lf 8191102043237306908684) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244331) (lf 7674737351848366751806) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939732) (lf 918820090991149084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315920) (lf 909828289731313684) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 1008892084880834588) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 8265123232001670463546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 56631493189671) (lf 8191048005539336503318) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000833945388945089052676) (lf 981870486713761803) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 162730942472230) (lf 864791188308672552) (lf 162730942472230) (lf 162730942472230)) (node (lf 120410416455883) (lf 101166210785318) (lf 120410416455883) (lf 120410416455883)) (node (lf 991349) (lf 747685504979615776) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 123154631229492) (lf 1204243) (lf 1204243)) (node (lf 4362477615) (lf 9150422824656682041388) (lf 4362477615) (lf 4362477615)) (node (lf 6510223377) (lf 936823495189987336) (lf 6510223377) (lf 6510223377)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 981894678989979720) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 1117009263874179124) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 891789696731480076) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522871) (lf 1071971067906162768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516225552) (lf 8043618171436002656284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734143692867) (lf 9150503900445091135552) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040039) (lf 936831191234412566) (lf 2040039) (lf 2040039))) (node (node (lf 253969) (lf 102258474024971) (lf 253969) (lf 253969)) (node (lf 12550758563) (lf 918839882200645672) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 666607516205088776) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 999887084515262496) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 954863182198259723) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 8043735273822407524396) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 666609716570521612) (lf 6107603027) (lf 6107603027)) (node (lf 3326231) (lf 8781541988576371720240) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 981901273039798283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 7010438369321756573716) (lf 15101305045) (lf 15101305045)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 8486457146985404858440) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449927759) (lf 6272640667264605274138) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 819749693805658123) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1008922871206674472) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960239378572) (lf 7674566185375712411656) (lf 120960239378572) (lf 120960239378572)) (node (lf 210014640652382) (lf 909828290939273254) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 954848892909928580) (lf 954865384912748602) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169332575739924) (lf 1008906378532012084) (lf 169332575739924) (lf 169332575739924)) (node (lf 12544308436063486509076) (lf 8781343810401557757964) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326241) (lf 936857586492899398) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 1035951068926492768) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 8043735279319965663286) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 7010510426915794632724) (lf 123710025195727) (lf 123710025195727)) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 85764591550475) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 9150566961834990714964) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317387923504) (lf 936849887898239002) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 3288473609) (lf 100059182432267) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 1071947978161979430) (lf 3449251) (lf 3449251))) (node (node (lf 10805764233) (lf 954868679756480523) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 1035933474257109044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830006422) (lf 765688908372852748) (lf 135254830006422) (lf 135254830006422)) (node (lf 3391789) (lf 936853182003937342) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 1035913683047612444) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 7674701299961603538964) (lf 123710025212113) (lf 123710025212113)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 7084369465202851627036) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 9150593969139103825978) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208400238163494748198) (lf 828753600967917590) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479126669) (lf 1035913683047514123) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 981884780365135912) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 5460866824533992112136) (lf 14698520779) (lf 14698520779)) (node (lf 991351) (lf 855785095008075808) (lf 991351) (lf 991351))) (node (node (lf 5570224147) (lf 136347495333899) (lf 5570224147) (lf 5570224147)) (node (lf 3288702993) (lf 8043645201829859950636) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573321) (lf 5534689831825006821388) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293455) (lf 999900284157935664) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1035937872303685639) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 1035951066443415604) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 909804096448970764) (lf 122610245066907) (lf 122610245066907)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 7527136358968959959068) (lf 12953329823) (lf 12953329823)) (node (lf 97926090784102505085681668) (lf 9150539929242110165056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16644882632) (lf 8191246163922941165590) (lf 16644882632) (lf 16644882632))) (node (node (lf 253963) (lf 109960491499560) (lf 253963) (lf 253963)) (node (lf 59926672416811) (lf 1116998268757737512) (lf 59926672416811) (lf 59926672416811)) (node (lf 12248998395249496195084) (lf 8191020976244990836744) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307144792) (lf 936836689329520672) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46731190509573) (lf 1008906378532012043) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187619) (lf 8265123224305089069100) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 675616915825278988) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 999895880608448560) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 1035944471588290644) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 8486367065097252634678) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 7010456383720266088468) (lf 14832803997) (lf 14832803997)) (lf 3260741))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 1368227) (lf 8265123215508996046876) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 8486511190180933402696) (lf 15503794375) (lf 15503794375)) (node (lf 7449927727) (lf 828755800259641370) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 918828887084204043) (lf 1433735) (lf 1433735)) (node (lf 12684992653) (lf 1117012562409111592) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (node (lf 17249018081) (lf 1071957877524906022) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252030384766599174) (lf 1008908580172857402) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11437512784544503578646) (lf 900822184887795764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960574963860) (lf 7453205258689818394636) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260711) (lf 114361558040656) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 1117019159478976523) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 8265123229802647207990) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070927) (lf 828759098391920660) (lf 14967070927) (lf 14967070927)) (lf 3457357))) (node (node (node (lf 1138699) (lf 819740903148535836) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095304) (lf 8486511200076538052698) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 958515) (lf 7674701303260138422298) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 105557411659787) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 7527091331768779194412) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 101164197281800) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 909828291207708714) (lf 3383707) (lf 3383707))) (node (node (lf 12416458901) (lf 1008911878707740736) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 981894675969933364) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 792710504794947596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 1071961172301512766) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 8265042167208377647162) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 936830091722784788) (lf 141302345490593) (lf 141302345490593)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 8043600157037493141532) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 8043681241621995257920) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 828759098526138390) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 1116978478823964700) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 864793387331960872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 7305541231908302716936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974903) (lf 101165807894560) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 864791193073483830) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 7822320301741961707564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 6272559594774731063308) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227925) (lf 7453340386469849055280) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 954875276826345483) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 7379535399074901999670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 8191291194421656813580) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 12953329821) (lf 8486367050803601473564) (lf 12953329821) (lf 12953329821)) (node (lf 11953868503918762827780) (lf 8486511185782886891584) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15973564586) (lf 999881586957287446) (lf 15973564586) (lf 15973564586))) (node (node (lf 647199) (lf 123154362794024) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 1008916274136809512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301387) (lf 675614716802023432) (lf 121510062301387) (lf 121510062301387)) (node (lf 140754200477880) (lf 828755801064947750) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182981046450943836164) (lf 1116992771199516683) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 828747003226963980) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 909831590682116158) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 1117009265149542484) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 8265042165009354391606) (lf 4362592303) (lf 4362592303)) (node (lf 6510338139) (lf 693635712381304852) (lf 6510338139) (lf 6510338139)) (lf 3227975))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 8265123241897275113548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976913) (lf 765696604954247194) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695919) (lf 1008900883591462956) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 819749693805723692) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7305676339897124077576) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 91265371242534) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 1035930175722176523) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1008908577555300404) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 828753600296828940) (lf 14161600663) (lf 14161600663)) (node (lf 3424553) (lf 130854232637528) (lf 3424553) (lf 3424553))) (node (node (lf 103914386137229) (lf 819740897712603164) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299262110) (lf 9150593966940080570422) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 792714904183635988) (lf 53332690018385) (lf 53332690018385)) (lf 3211601))) (node (node (node (lf 614411) (lf 837755296490422283) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 109955995041832) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399305) (lf 666609718516678668) (lf 14027399305) (lf 14027399305)) (node (lf 811091) (lf 909811793030365210) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 112155286732811) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8486322023603420708908) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 891787497708224520) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260681) (lf 8191210146121038413866) (lf 3260681) (lf 3260681))) (node (node (lf 101165808402580) (lf 1035933476740448320) (lf 101165808402580) (lf 101165808402580)) (node (lf 136352328261814) (lf 954875276826345524) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297288) (lf 855785093665898508) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3391797) (lf 111056580591684) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 8043699252721969889338) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976714698912) (lf 7674755343157132083220) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p40908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca2890c70f018541a68348276906f214c41b8684a1370eec546507381da0a3416f875980a6426c407875904ea00440029072a137014c380872d2135447e02981588f3b209c3ce511d8192036c196511b878a250a88cc2b30649445e3948734a107005c06190830dc51dae407876aa22b037c29447b590761ed2889c25905b11f163d087c48ea31d440615111809e0b34887c25904cd1c4638880c2a21b437c1f7510b81fa0c92847c257211d442602980e5011a01ac883c6fd0e110a661c18298a0bf017c82f5105841e0bd41ef510380fa0a62880d0d721ff0a3c87ec7611089435e34790d6a1f70c441f750f9820e101c87250f787760fa287ac67d0da513fe2e384ff0bcd43ce097817ca1e321843c9c8530f2543be02980ed03e608a40a990ed8e521d2a3b4c8270ed143ae17f83dea1d3041c19650e78fca1e8438650e585e60cb2865c3350776432a871c5bf20a142b604080fd05a642b2870c24b0c0d437e42087a6a1bb1acc86dc6c1107e214c42850d98f061d864188760a0bf0bcc82f50d78d2e1aca83ad0750ecd435643087fd90a61ff2869c69b0d6543462dd856aa06b0c641f44791a06a1e42420c84310811c5e38b80c28fd3214c3f450cf8d260cd41a650cd866a0e1a865c38720730fa481c8790a1930cd41a550c786760f141c3471d8e3a213437d50c589da0382861c4f90bb51bae07c86eaa16f1a4c19a90b6a183015c38a87570186195413d50bf85361d9606190830ec91d8e42587628eab20ec3aa50bd8e961bf641d86fca163015c14690b0a17701540aa415b80aa056a85cc0f7018542de1a59025070d42d642f8790a16703741f150b1807a01a2383c84d0e0d3ede34286c11f6e20d2857d0550da52176347905520891bde37b885d0da542b602780a2a14301f402b825121420a6c3a990ab909a1d92849c05721411d46387884b0e091bae040804701451ba63e280c30dd61c62370c7510eb21b8437486f90f86424a854c7130185424e849806ca14f107406184470e26429641d87bea147176c2b350a184a209da84fc611213b108c226509b80d2000c0a9509980963f7284bc087212b139c07046e58dca030a394c83b0e511b96394883b0e25056e06187130dca1ca40ad477b8dd21dea849c007088d1c964258724a0f3015483c509180d2419606190650df1423e17f805f06be0a0a846c8270e6d422e0fc8152a1130bfc1b8508790961d42399c84d0e651eee42587baa10b030c38986e50f7e1112841c84d0e2142061fd83dea0ff1b8483ec747045541ee0798229018641943a341b1810606c283cc11520ef030c38990758dca1ca40aa472b8e56209c3ab507382a601a4838c72510961be2837c74920db213438e506b8dd21d62834c75901861ba438b41b5810606d2833c25104e906d609181b4a0cb212c38750638192418606583e2a0bf095c141482f8cd21bc6378882ea0bb1a5c368905b9f4a1ac282cc021006a099a82bc6d120ab217437b884f909e1b027d3c08303690f7634b8fa687b70f7406d83daa0a71ab41bb816306820dba828c5790a16402a3c7c5b50aa11bd637a878ea04b40943c8504984be1a32809c3af0b72404a35ac68f20921ad2827c16306e1413604b84cea097063c0e15049876a16ec823c83d0dee2174822c6970da5410e2dd90418a16179a81fc83f0eff214c3bf46ef90821bbc3d383e8a05b1b042f5902d10a10de635386d906f21afa81ec67b0da51bce40c86f30f560faa35ac6970d6940ee7f58036a0731bdc3d146ed8ffa1bb443090378d3e1b4a81ac6f70f460faa819c3eb06ae40c63d1878990be1e22817c5e70fd240b64298814a05714c4814c5b70292154a3c0c78107d61bbc3d3502790ba409642f877ca0470d347f6c6c11fda1e02810c3eb0f4a40163768851200920e641c86848fd7210c3f547fb8ff6217c39d501f9006206c3cc501d90be1fea80dc7fb10be20f280cc6ef0f1a0d5a80bc73f202b210c3c050138486025c0f4501185f60ac2807c5ab092e131a806c6cf0cce217442f8828a0171ac4804c5e70a57210442188168a431484066852aa00f1a7c1de8354a00b1914360500384b6400612c83a29fff096416582b09f9f109c7e74ffd87520e8a7fdc0c9019a176a7fcc3ad0d913fde03086a908bd3fd63e08ff3904e1caa7f8c45f0c421a327f7c20b0bb53fb642188549fd7096c34645698d5215a403084ef08bd3fa627c80e09fcf16c42654fe58b7e17aa403c84b100d3f8e2d884ce9fc3031c06a824c9fbf2c741d48bee9fbb016c23f80749fb717d47ecc4eb0a513f5e02d810300e93f56083832a9fa7041c203832c9fa30bdc32e4fcf810e13bc24f456f8ade1a1c2b445f98bf617e43644fcd8be617bc3644fcb89d614a406485da9f8b13a47e24fc9841617d427585da9f8f016c274847b08bd3f1623d85289f871b041f4885110a61e927e0c5b91f7f0ec43644fbd8b721b227ddc5871f731b043fd8fb790be213a7dac25d05613ece15d8fb18d821dcc41888569f5f16c43644fad824204ac0f34fab8a2e147c0704fa98d1e1a5c316864b1f4f1acc3688fa5907a3e8e42f885c9f4304ac0d74f9f8d1e1a6c35a4f9d8a6a14dc01b4f9b8c8e0c543374f9986760edc1c24f9784ba0be41454f958c8a12d27c9c3150c8e0aea358c68f0d613e46282850b18cd) (q (ReplayFast.packedGroup 6 0x1896312868ca40316dc36451ff88521a328fec7c50889103617a83f523e9076e0ee81db080b103420286c883b7076c2fc832d065e037c0508526a3f713a422f51f98a6215428fbc52f0b0d47d6085832ca3e7135c3e451f180ba084c07051ef88021b228f6c06b23d7441c04751e9a0620fa28ecc3df07c20eac8ec51e785ee0c928f2c2f7065145ae02e916aa3c70bd487451e18bea09328efc5b50d9147761c182e70e621d8c8ed8011053d476e1c181fb0329476619f83a2a3af0fd417a832ca3ab0f3c07051d385ea085c8af51d1842e3fa28e7c5310f1d47362f28510a39710742225179842601748bc51c98456023c8e3c7070e91471627c919e9fd30c0c7f451c38e3e1c228e0c731032d46fe19a8384a37b12bc0474fdd820a3f728ddc03b00d146e637c91b78e4a46428dac34b0efe1e941f451b38bca08aa8d8d0bb0e5609ea00bcff3002d46be2748522a35b0b5c36441e181fe078426280a487f30fe436451ab86760e1c8d4d0b5109d46963e487190df21f148d251a788ea01ba8d2c06d000e1112876c5e1045643b485d507d8f9241f28d1c547027d46868018266a33f0c0c32e519da176445c0cb5135a26a1c6a8cdc02704cd466612890870ec609d414f835107020f6239bc1950e6e0a7a8cbc6fd00d9465620e8446a32717e4126519183f2045485d518f8f5a1b028c6c30307bd462e3ee8510a3133fcc85d5187811a460c38451858dfa01ba8c1c6fd00d1460639490baa2e71b048b1c7ad07d545860fe87c8a29f01a4838908aa2770c0c1f051358e4a42ea898d0550d9d44b642a91219032179a884c47d22cd430629784310a9142863568374a13b1ca40a94373a0ce1d5c7f9908a86d70dac34483728ea301e43a8506980ae41a283fc2ed21813fc60308ff0a0e7136c8a746e180b21b822b4c5690ad53e56173907e853301f414c485f81e244ea42dc2eb2269216626e909c90af01e4884485383e645ca428c06122c52136030916082ab07cc0aa484b83e641ca421c4d5225920ee03c913090730b94850483180a2099a036c05300d901a6029806880d7014c035406f80a601ba0cac07b032909d602b8274812301e4048429b80fa0a6a0cbc07b032d066603d819888930164224444780b2111a046c0790119121e03f8486888b0164222444d80b21132225c059089509ee02b827a84ef015c13b427980ae09e20abc05502ad056602a815882a701540a9448580fe1212244c07f0911023e03c808e904f141c7ca434d8d260d321a7c693069d153e348854e8a9b1a442a6454b8d22152a1a5c69306950a7e03e829e891701fc24546b38d1e1aca35bc68f0d6d15263488548853b01f414e4825908620e2411c84310451e36421878c8ebf210c3af481b90a621423e9c8530fa51dbe429876e8e7b214c39e47f590761fd238fc83b0e3d1f2642591208dbf212c36f47af90961f223d6c7af0f591e6e3d7879a8f0f1ebc3c347778f5e1dda3a2c7af0e89206640d88189007206c40147ed90361fb23ecc81b0fb11d0e40d8742903f20c441247d790621f5a3e3c8310f8d1a1642f86849023217c40f47a18f4220423fcc7a10ff11f963d087e48f731e843dc480d904e20323fbc8270fed1d36413874c8dc7213437147b3909a1eca360c85b0d81215642c86c090a32144360483590ae1b02373c8550d811a1641a8684802f1b9c00b46e38dc6005a36fc6df002d45fe1c181fb05ce0f22833c05720cd422e08a8055211542c60f890b0a1931a4c864517d8d4a1afa808c08520213ffe0428ffe9f8b04147e24fdb82123f6a24fc087093d02ae04080aa814f0204053428380be0a0a145c05f05150a1e02f8286850b017c142428980be0a22158c08505613ed60428fb488bf018422f40a581020292051c081014502a604080a880eb016c03a4fa181063e820d7c083035d06b604181ac8367020c0d9517b80963f5a84cc10521313e5e02f8f96a2f30c0c86250b180f6044c0dc81948ee720c43b941e581de42c20f1c1e50d8e078a8bbc2e101e60f9c18f507f80fa07ec1c1907f032945d636d83ad1f5d42e6065865ca0eb045402a9074a0ff1cdc14f480f8bb61da629c85a28e6f1da439b479f8212149220bc80f0f3d103e20b86c5081d1f3e3d087ce8e63212c398470f81e601fc85c85e520fe1c3a8b9c11102a545c6085916f86ee0cb28b6c0830422457a8b5c20701c145a60b0856c8e2b115c2b640c381861c54413880d0b95459e02d804b00e9459638a80c2a173134c85c516388fa01d28b0c10b09d203828afc10b22bb13ac07047518ea202428adca15077a289a8acc2f706591c864138720a2af0f9c114515594d20eec533515383fe44da3dfc07d02b51c4e061871310761efc89451518f761be28a7c05300fe1ba4895514d8f5e1eb41f7514b894214928a4d0ed045d419e1729066a28f042c8a151458f7a1f2e42687caa287021417880e0a24f014c893513f80a644fa8a0c0c30e1e1c4c425883b0df21efc89fc06b000e111289ec05f05e6038289dc4710a2144d60fd807b226944e606f8328a26f0d4c3ac5135822a44ce1a9815aa13f030c389883b0f7e427a898c03b012144be066832ca257134c0298423225544b6029912b88d6111a894c05308d6112a893c00700d51c6638c80c282ab014c0aa51258236053a891c0c901b6) (ReplayFast.packedGroup 6 0x4a1c4028f7f8e8a071a781c6070c0210648e984129227266448988e391c61b22489c5af096e26e2471c4bb025e01e403e8913069e1e0c3be8773216a49044718d938c8e0b02463d23f0a9d1f5634988348977266495389b90976273492587d50ae612dc0e089d700fe01f46c98431134e3dfc78184cd0d920b2436c8f3112fa0c644634f7f93324a9c4dc84b7097627342b9924b0faa364c2858431134e07044eb80791efe133c36484e70db225f4294810903da356c11288969eff02842608897246e38026c9c999254e26e425d89cd0ae601fc03c8f7f1b26142c7c084c10a41493e41a86f10cdd492e4cc92a71372238c348807900fa191c921d24b10691f6e1998787069512ee4cc92a7137212dc0e089d70dae1b2425d924f0fab01ec03c92410762497225dc1c113ae1b5c4cc92a7137212dc03f807b0faa48cc4e286c909761f6c4d3523f8fda21523edc6a50a72173490685670926123c22f44bb896e07044eb86d700f601fc03c843109761f443ed90b50e8a48fc44b85cd038a086c30047d5a54e26e425b81c113ae1b5c402879b10021dcc92144b7896e273492b85b10b4e16cc3ff89a7138a225c3f584310a5e48dc2a644b780f601fc03c8573255248cc92c89c5112e16ac4d38503086212dc3ea87eb246e153a954c07f00f220043eb92a9138a16ac4d38503086212da954c7fd102a15cc820c5bf20814a9e03d807f00f2491c4e2926d0b6a16bc4d389cd0a064a1c40087d724e14a8e2df85e8a48f16a4299855292bf1a3c40d41c18382435c41f883d0ffa3e8c4af89cd24ae4a144d39247138a14e4951524780f601fc919858d137214b42ab523fa47e491a952c3bb07114a1686b88410d1e49e632286e692bf435c41f87d312be269c934c6452475257e86b883f0d1e206c927807f21ae20fc3fe807b03824a144dc9233138a16ac42388190fd21e4c39e807d24824a9c44b80a1254a49a493c895ea54f01ec03c9237038d4a962d580a1034a07aa951c5ab0d2e125c2ce9299a53218ea942c07b00fe4a1494389c50b52155a950c1630d5a15c294fc6ad06dd4a762988554a5371b6c2fe52998c9616ec3675297866649be1de8356a4db14c42a9486d8b9a167a0e0c12f00f601e493681c1038e225c489886d12be48fc49dc795202a433a436c86d00ee01ec03c807d0c8a191c4d3926f11c507060e089c5025e01ec03f873f12761cea945c6ad02c60dba936c1c1138a04bc347807b00fe213c373893ba03a40542c6868324d9070629c928b03822734097893aa52b0a9c7fe493b8d1e21543a185a70d1e01ec03c884f038e42d444b923f12be24ec0d2885d0b76167a945c539038227342d385cd0b3a191424b89a692770ed42d383ab034a0e7c19f86c912761b6c1de897ca47f01ec03e923ea507091c2095277876a0e7a0e0c1c1137215d40978817025e4a0c0e089b90aea4a3c94089c50bce16ec93b883f0e7a1e4c3f4854b0d064a2a949c5ab092e1672945c07b00f201f40e3838b112e257c2d6928aa4ef070493b89b8a5231d0c42a528fa50214e44e241c18a620702944c8150bcd0706097807b00fe01e40e08149112e071c39f873b1082407435b85e10b164a22946c6ad02c615aa945c1a50b3d0706941812f00f601e494581c10292225a945c745103a3f94944c9c50b521542941d283137214c43c78507134d4a1e2df858aa50b01ec03f852d0a6616344e2528389f604bc2ba9281138a141c80789a6a50301ec03f923324ff14bc93ec7ff24f71fac2a552798d060e2a93bc5750d6d49d617d83de902f205440b87e91082152c33d86b0a4e7141c938c645097149be05082a70c8234f424a826504c6068401b526d869a244a935c495006d49a62ba854b025e07b4267821b09f617b2933c1a524cb14e42cf5243a486191c47192410d91490e03d807900fa1b2492088e3057e0c54921897ca48301ec03e83a92481498e1d486c8a4c3437c1f54235848a08d4070525f862a0afa92ec7991226225c3a1925b8272071a92bc07b00fe169c2d79256a4b301ec03f85b70b5a495e4e29233137149561da83eaa4a742d439d5251854e18f2927c64711c54936401858ca4971dcc1605249909e0cd485a838aa48f0eac4af5245854e0e72921c3a72483257c91fc913247b0cd41c5523b80fe01e491d50dba1b61ac291dc507097148e603d8079044a071291ad2350ffd48de09c8912a46b2104358438d86760f141c652338a5e1632918c0570f86429483590a9001a09da917c07f09be1f22916c08101f603828e3c01d04cd404e2dc9013075e038404081e89cf716ac2d14e2b8452471c0464e0f9c1e07e47154e0f9c1e382c1008e7a9c1f07fc0fd82031c1d478608491e09c5707f40fd8e2aa457111c8a8806ca2bb082c084915c90b3015442c8ff502a5214e020805501ce48a442987250e0948a60df808ca44f0b841f383c8a44b0b841f38717082e0f22911c0e90956010c048522181d212ac0218750a43f16cc0f6521d807e119c223921ba2a201aa90cd2171e5611cc791521788ce11b47935215808e0292909c5d70a721672302c20d024606b22ffc6050d8617fa908c08d238e08aa907c1ff06a6054a906c5390b4e17342ce520b823a08140e581aca41303ac02184af0121481e0d681b102561672902c32901be1492901c10b0651))) (q (ReplayFast.packedGroup 6 0x77c0514e47837e470a6aad4131c8e06f46aa5413837e06e46a254118d2e1b3aa07c4970c7550361a982eb0dc9502e05084cea8131ba4226540787764112a02c3ab07bd500e2118484a0f307e483c4cc181ae03541f883e0994f20fc64dc77f0695326664c8ca9192e06ec6534c999932326c0de8cc0993306fc0dc8c98a387023c8e1813ea8034fd467953ff802a001491553cf87564f3a9fec03f00d610e43d986faa7f7249c13788b4a7f301849fc8df588d611c46fa53f980c2016c9fbccb108c632ba9fac46b08e23d1a9f9c6f90f7611128dac33323694fc63bf87a527df0c641f7521d883a4872890c06100be016c234847519ad247e18c891e9067448441953e781b20354030805d27cd4fb61da8374a7d71a949f4c06100ba14c42b653e78ada14e42ed53e5a3ea3cda9f1c7b3086d4f8696580d901aa018402e85db0d4a14e42b653dd8d3a4f729efcf0310254f5e9eb86d2a7bb179c40993db9f464f6632686cea7af448443353d5877a40dc9e9c3e927a31eb4434524b8762492a9e7c5ad034a079a9e6c0d7018e0cb29e5c3a708294f262d686c8a78f1fbc86753c5807e119c42b53c381b2031c294513f8dfe1f04235913ea44f07d491346e18dc209da9e0d03107d54efe094811f03cd4ef620e84650889465e28891970fc14eee3da87cca77313dc22f53b78c464bfa9dac113037a065a9d9c2e301d242a22cbc5971f4d4ec682482829f7b0eac7de53af8b0a06629d6c53b0d194eae2cc8fcea7530b9413d53a783fe054a9d2c5ab091e484a9d1c1f9022a06e48ce53a181f201d29cfc3b103d2487c9cec11d1f4d495e1d39256a737017402d9399849605f2016c05f050a00b407053978b121fec0e25395874e1b229c9c6990d614e46298938f8d5a1a329c6c6db1ff14e2e356856aa67319ec33e9338a71316cc301538784124af29c2c1e903ce013405348978c82225c31d5383892e13329c0c2a10c7912f641a87d709794dfe361849109954df62df8586a6f70ec405082d8a6f30ef41f553778d2620ba9bac69326894dce6698ecb08ce3b329b8c69326d94dbe3bf834ca6db1b9c9b5d0150695387e70f8ec306a63c2a9b4c5050ccd4d9e04380830b5a16829b2d2c10bd14d8e125817ea6c3092c20c535f9f461b429aec5b909954d6e32e8642a6b3192c3685357903620fc35b53559b8236d40dd8d22a6a71b6c3645351869a1e1c42486b0a69f1a5c86e534d8b5e1b229a5c33306994cf61d7808101064cf238ac6a90e294d262d7926ca68f1a3c1e283dc9eff3dfc36053459fda43229a1c83f26831dfc864533f8d36437634790dca67b16cc12381e8a67714bc2a54dab810e020c2d493369b5336a468b81bb1b554ce62a5834d0fdf1e1c3f753378a66168a99ac01b005a099a999c5bb206d4cc641a86f10ccd20be4178834a65f0b6406880c506594cb641a86f10cd5406680c8862a657191442a53298f0e4c4a993c6f510914c9619a9022a64716fc2c45107807601ac883883aa64308fc20950338d360cec1db9032a63f06fc0dc8d48a63b021c0428640a6370c1c33553198de220d293dd27b0dcd48fe91f8548a62f1a3c86d53158d4a1b6435f531390921aca988c1b903763492987c1bd1ab54c366f58e71037a361a985c2f904ba0a12984d07102a54c1e17992fea60b1dfc1a7530384c21a32980c7fd102a17a297fc25705094bf60858526864b041c2038324a5f7184422552f980fe13743e452f785d6080c85452f581d203cc64d4eafa5ea177c2f28eaea5eb3e142f18eaca5e703f416480a6a5e3083c1cc81aca5df1a7436852ed820e082407052eb820e4ba610580e0a5cf3d342388f56a5cb13a429252e385e20b14970c25905614b7e2978588a5bb14ec96dc5610d194b2e02e92caa5b34af4070808307454b5e25384a31a4d4b5618a8fc2a5a719a4968c6f110894b3e21184db08da486e90d8444a59b15fc3fc8702a59701842b752c9821203ec69652c78b0a1212962c25105354ab69568e66a5874af431e52c19032215295fc0f109a641da8d1c04523454af604282fb01c14aee078847500d54ae62a3857a8e3b11cc2a3871d00d54ade08881151a314ad617a83e08e3b1c7409f52b382523e9a958c7a507d541de02a9076a55f094488152ad8cc63a1a8c0c111037a06560fc91810e6a0652955c6ab0d194aa619183ad01320b62953c0df019a0a1400f8074a46f13bc91b46e583e61b940ac528f841e0e6417d83d8a5030e64808525d876a0a5c1ce432f81fa029a193c32f01960c9a92cd0150f4d495e1e5833f07393e961e28f9f1f4a1b4a925c5b9014207b24e6c9cd0831490627c8fd09fff19343344f039f461b3a4ebc24b0b5e3c0a4e6d1d30c0d271624e85a49373206443349a78b6618024ccc5af0aa112de08e81ac838312dc0e0863513ad25f617d83e0922714cc2a8489785fa3ffa2a7c691106912ee07f8526896f07044eb8999097604bc25b86c30dae273448989b90ae64a044e28897102a1fa42a78431134e125c26691110c81225e0e089d7096e1b5c4e68913137212ec09789990ae64a044e2850b251e1b644be86c300f217b42f382250b76225c2cf859d039e1a946ce856709ce48de213845e922712dc471c6c323f112de25d812f133201ec03f80791226273447184b7137216dc2d48897138a) (q (ReplayFast.packedGroup 6 0x125431d5439807a03bc034543784260f8288bc64d0da2218c3c6882306aa1a0430a4199a22e0662a1ac07b022a07e484146e980f601640fe86e92779482620e84d524121c248528444a86716e40f65431851a0b7c848542f88c63442a16c1cd014950ae0e681ae8a9314bc2a4505ba0b61b3a7c5c0411f1550a60979348a5834b042f6519b8b3206ba8a9c7cb090d38ae0f9942a9a030d449474ccd837e148e0738e2a864b3fd42264027864a148c236846708d63e04013812f00ba016c8cd817c936706fc0dc8d4a8a470c9402d942908d211946808027285204bc666915308c203640638523282e4f844d985730aee2742a14c027025e017402d942902f950ae0799076a8530c9402d919b2855506e1f785ed10321eaaa09c46319e14f961da9422a43307cc90bc1112175483e10090ba9b1f437c35b4cdf8402054a192ccdf064a01848cd8d8ea3df0c541f7519ba826454e2fa92caa26b0a3416f91529c5b0b446624d8f9c5a363a879c1ff283d33e602e817c99bf33340134cc58032466a65dd20d035d0c96030805b004e33cc1928d08911706fc44549ad859a028a371c07d04a21b8a445c0e7011d0c9602d8061064a151c67f432580b6018402e812f01aa00948f78325193e222c66281af039a05f2445c05b00c204bc8f78325193e031c00c8cbb014a028c666888b19be018402e856f282e26b40c7894b07521b2420585f71fc1337e030805b098a50b2445d4171115333602d805d21e532ee02d806100ba32ec08881f921761c9c83681b7027e011467f432580b6018402e8cbb02220c9466281f9226a470a192c04100b6018402e8cbb0222017c66b80d701aa00940d78fa7036e04fc38d871f0e4a1c2490790bb19f202bc0f98399011a333466f82b3056a0c9467351ef80c20174923856f0b9a4f844d9c9b30af226ea8e1c041037a04fa849c71f0e693e2e0df91c89c8f01040738e469f0b036406b865c9997332c667846319993d861a9884a9e5b1aa42b84f018b961e843974ee5a79a3b8e20491ee9dbf1e842e546138c9a184a754c64d077a4bba71ac0d5004a3e9c1d581ae9c631e1c1a74dfd8d1633063448570996f32dc67984731e8d32de236846519e1009e013890b8b764b2a451c6b3207e0d322f9c0ef051a0b7c200c7c920ee1be40018068804f035c65b890b004e17cc451846b08ce11b46fe8cc108023d5c7e98606880311ac233846d1bfa17cc02e805b0d9238d40c180d7080137f67c285ef1f01330601388a308da11ac65b890b0be63304a0d8f56998332dc4858027114637f4236846700be017471a8ead1e9a38c476f921701da07cc425828d05be44dc1a88cc11ec938de12890689c6b17d40bb8f5c9bfb17cc36448a3804e01844518dfd1c5b11cc23a8f789bfb01846c7cf8708e23dea689c2e52125228e01380611146242c6fe85f51d6603b402f8ee31ea217bc2f98d1301ae3dec01f8e2d00d20a346c74e2d80ba018471a85f51d6607cc076805f1dc6035c06a86ff0e9a08bc1f291f51e56212c1f3835107c23da2451c90b004e37f42fa805d00b6060c0138473121632dc6fe85f50bde17cc06b80611d52228c6c7d21923de47d2451c06100ba38b402f8edb10960d441a98f6111460fc436448a381ae03541ec86c900c20ea41c791c311463c0415a8d8e9c670a5c7cc4dfd80c23e2c2398f7c8be7035c03086db1bfa38cc71b85f323ea3cb271bc061279a3ca423a8f2a9c671b6c06b846b08da38cc2f993cd1e6538ce9f28f8c9bfb017c6fe846b08ce11b47198f850db6035c06a805d0bee17cc75b8e3b10960d441a983e11edd38ce77685f31dd137f6030805f1c663b942f98dfc9c670b7c1468e3301de454c36b9423119138ce030805d1c6a38dc23a85f31c65009e030805b004e50a4684942d9a0e11bc67f542980b650a4a15cd0f08c6340aa14c05b284f11a42328d00a847411c86b541b82ee181a013c90b196e009c96551c3818e00648e14401880247d2013c0250032009c4188fcd076250660a793f98a622662469c5cd035d228e469831911454fa606b80c706514f0e0d2833f073d4486754846b1d55242e48591211a264f844e8846101b2031c02d89b30aee4f0c681846328454f0e68993e113a226cc2bb912108ce11aca0d51219a264f844e8846101b2031c030805b121626cc2bb8d091ef611c4a0c4e078cfa0d32485cd1327c227449f4890b0d5a435c49a883f0efe4d2a6fec06100be3b8c8908ee0996f32dc0308dfd27f237ea6fec061196e37f4a139412996f32dc2308e072786119c2358df69c0f32dc233846d08d6381c6fb942780b60174a12c5f502f932de02d8cb7284e11849e19424a84f017402d817d0bea509665a846919654f6e3e090a51fe642a400590ba9a2717749ed850b08c20364063806100b6344c2948d06a84714a46874d13a7b6118406c80c70a52344aa0ec89b044a2602689c50b27c2036406b805f00b633646878579283a2754308865d1a2550862cc85daa83f0bac89b53dba7b611b4233850b2837118406c80c70a523e029edd3e1283e506c2bc857313aa26ec9f489150d2a1ab449e934b27b61df2a0dc50b08c2506aa0fc50b08c24f84a0d941d8af215cc4dd86a927d1506e06c80c700c250662948f86a82f16d49365009a0121adaa0ac4671e95504e23093c2a387) (ReplayFast.packedGroup 6 0x566e18883e8a92352445be8b990ae62e3aa48d59b292215e45ba559b96f215dc5c555998af23072acbcbd10aee2efa011c0830046563aacad58b0739564e2838666ab2308240f353578d1e4d5aac7c39f07420214ac5558d810602141d04ea7ab1a3dc42f28ea6ab1b17842ef8ea29d4b3a947b785e31ee9562e1a28347006d5626041808103d54afe03f92bea0471a4c81155878a163e6aac2ca9d06322ee2ac1c4cd01fe14a2ac0c31507d155fe09f906f045555f6283912caaf7409c1a64eaf9d5e1622abcc331069555de3178c76aaeb4f4c3685573a5a6435aab8c64d0ccd55bea7583bd27a555b67f58266a93b04e4a4e556b8af24d5aab4c81b2acf1e941f755658a0e022c25c55638b7e4f62a71c53129c53e2602680a29f073e0c7c484671a215586a6686b6aabf08942f4555d825e49b2aadcbdb077a30f2aacc09d099d52be34794aeaaaf140c2f355559da20a3467a54bd844a52f2aa9c33f2721554609781c6a95f436c373867d295d553e19f83d5073955361129378aa9701442ab5277a08a061c93b55498d261f6aaa3c3bd1f85551619f86a70d19550e349881a8ddf1bbc3595541867e0e92a9fc3bd236954f62158566a09b16e4826553b8f0e54ea91fc52f247d54ee33e834aaa730894a6a4811902220f292ac21b24a954de34c8b50aa6b15d45cb55338d2e436aa98c59b0d1948fe348923eaa5f04447155509aa123e7aa96c6a908ae159aa95c04f015551f62d683ab28f954a671886c08fb71f6c360552789e60382a92c3a7067e0f2c1cf55238aea548609c9470aa3f009c493551d809e0292a8dc333069554661129172aa2f0ef48b955158aea51c2a47c4e70bf951c699c948e99834a84660856707c251c2a6ac3bd29a9544e42a8fed069a1fb4341854caa230ed41f4550f830e499286dc69321b5524e09c927a994f329c86b5163a2c621a2660d493041e084c66083a2a9270e741d08689292554367fe950b873a083c0d755098666329aa83c09f05b1541603c807b1a9e3514317807b00f2070498586111a75540e354868caa030cc4a6b54ff81ba0f82295c5e90a561ac24cdc027133553f60138964a96308941de94b0a9f70bec10783dea5131ff494454f9820a01d2a7bc0311f4d53d6097834ca9e7146c07054f18dae1b22a77c53b006d443688686b0a9db058c2b754eb8d3e0ef436854e984620382a73c6a90c59539609c903ea9c71a942b35025a04a46fa992c693264940fe867903f21ad53867dc9232a9bf4f64a30d46110c55376326905ca9b7083409181aea91f1ac441f877f0fd2523aa6cc1090a51535e65386b6a9ab1e049a554d38a3217f2703c81b0dce20fc80a8e070d65534694881c8a99f04e41a753d98d3a4f621b7c3d706dd3c5e7898e930bc63c5aa66d305107d532e297937ca03714bc9be86972035530609c94c0a99300dc1a394c78a7a1a32a62c1650a7a04b2a61c5bf28455306112934b297f49641f754bd87de437c35954bba5ce33da91ac697246952e680e8812a96f40543ff501ba0361aca1f6d18f07d952d691e94b3a04a4322823d0470d6152c69308f9ea9331a7c1de9498a95f40541a654ad8d1e1a445c754ab8c9a4bbaa54c20501c1529e40d883f21ad1b9602a86e4a94b0ddc1b548fb804e23eaa51c5730aea2922a50c319249d527e352868c910f009c443498d804e2632a4ec2250385526e34e949984de445aa4bc205049952561e290c721e21b42a47c54b1d5f1a0c1a64eab8d2204e47bf4dcb9d56177c2f28eaf0a8e372a755d48f1f0617847555493841a15c2a48c5730aea2df2a47c5471c0617846e352c1844a4b028cbc0f1232d4e7e2d9939e9f4b1a7c7d2521181ce4842876c1f721d91ba627086e89f17039c7c546138d3a184a89fc0f1227d523629c928ca76701e49d952f780ae4bdaa3fc0ed045521661008858a0e703c48394fe981023fa28e1c11323851b8e02b86e2a75f07f49d753838b564e0a4d3c241134d4bee27192faa37b03ac8de52e582164b92976c2f525d9065608a8194a4530104914429985ce0a6242bc03b10ad0f7634783dca8bb16b4a3f425f84be5172a20c4d3288150861089420a91708448cd488b8082222aa05c5b92815522617b8fd2a5eb03bc97a5487877a40daa42c2172275499e2d69266a3c3082c8f048518206214241dc0e51075165e1088596a9071b5c8be53a1808e4e8298ac37d2629078602681e09f6b0be47da54818c221b82a3fc1a50b4151f60d2947b8b3e1a2c1d1547980f601f491e547789f251d617e80e0a8e7141c2f3523ba4761f5c3ea54718d120e72a37c24b0c0151b6097834ea8d701ec03f852d0a6616344e0546990821aca9c4c2472711519e12b8282a8cb3ec415f5463867e0db2a30c84121ad517e1798288a2834504000800f243551761ae8286a8b7095c1435459a3fe47eaa2bc49f0c81515633792d10d6d514e07786e0a8a31a2c1b8544fa0e201aaa26c41d08914ffe07f80a88dc34ffc370544b89f2512610b85daa75309449d4530f80a2053a4d9c9b3261e392a2a9c5af0aa5511e08581070bfd5116081832ca30f00ec8c345978256165a7f4c05b01f23fa2a21c04708fe4e8290ac0f9242912de10884b6a0b71a5c82d5441883e128c242543f8c3a4ee28c3c0e5230d50f6095859b1f4d50862789420a877)))) (q (q (ReplayFast.packedGroup 6 0x25947878946a73f16cc1d88235006e51ec0d1809503d100a63558087093e00a49b5c42b26d608d40708095273d51ee2d9947b01c149c62829270a8f7067c2e88037289b15042cf536b8baa059c2b8486d8c8213cc1168ef10232099413180d710da4daa9dfc645249d4dae24f8fcf08564aae3568f9582c615b2436c5b3010e127401b81a30a8221b2787c3bb07b93bc6050937b092e0bdc19680c9048a4e7a08cc22d076216cc36494f10c820acc13182650231183e5e6860f17551a163498c2f17de19149a2460f877619147e14339968a0f145aa411989e6021c08c849d06721a1c2a0803700be018406b80270cba18c44cd8927128e17ee1e28fa8867312742d984f3010e0ce432d861b0d1a0d249df802504690ce62d984f3010e197406b8037034621b208cc37f07b613cc32581b71f9e127c019842b06921a3434a861b28b619747e8863701b611847d385fb1e1a3c3c7788c911d863c2c73190a304a20a647ca87670672044c08c90a5069a51343be860f0d09428e7788ec31e16398c1c18b6114f63c0e1378b428bf716cc78184fb0bf6079c09790a3069e1e0c3be87870de23e8c42486670d661914ac294eb185d428eb1886b3108a20f43788fa30cce19145a494eb16cd3c0e2d982410bfe079c2dd812f21460d3c781877ca1475184b184ef98c8a4372116c3b1054e18f4b10822d034a16b4a3d83a10606085c8ec4cc18a16141c622422d845a0a9c31e864109e656bc24f842b255600a46608fcf2c42021c24183b11df216dc851862f0cb6186c8da868d066255ecb0e83a1030e589cb04923326d61ffab04cbd5186e31cc62e86452c11589e5a98b71171e2e641de86ecaaf70ec4b1380e107420584b1450a3876219748cf80cb2c4e0e8277cc22d2c420a9c31e864109e656bc24f842b25563f3c1d886c91df21b74344862f0cba036c851422d854e18f432084f32b5e127c21592ab00523304b1080870906192c1d885b329e23be4198822d05a60bdc1968235243e07a40978187236a511c2dd858b0ffe200c80a8867069a1b3c34f8b52845b5884ad78cc1054e190431e84f3093e10ac95583b10b6653c477c868900523f3c043848305660b6404a822caab755ec368482f863220ba8dad55b187a2e5456b8bdb063246d2116c37f0bba192cb1583a1030e067407082db0cb658bcb1983a1039e0e041168f0d1de2375c14e85470ece1fd42be5633ab0a1a7c2b385bb0d9e43542c5563196e20c64545562faab631ec56b949b17b556beb1082a70c82021c31e83b1014216e4132937b092a0bdc131832d018e041c01b81a103d13306b1082a70c7a1904279864b093e10ac9558cc12b5e0bdc19694470b765186a309410ab5f0a9c31e864109e6127c21592ab076233040148fcf010e0b6404a95ae9df30ec47fe839d033a44ea116c3811e2a3be4116829d2c5b1d8c3a3562b860647448cf82350bfe18c429255afab5e196c31880e1046a14942ea85feab5f192c34b919f0d660e7441e86891f4656bc2b3422d836e0e847a181cd1d3e0f9c07981f504594aae15383b1067e4aac8cf839cac5347442b84cc1854e190431e84f3093e588421580291f9e58a41d880c90196176c66056298d5e5884153863d0c8213cc04386dd24c6589c7fe86890d5e0ec436e92632c4e0e8418191d1286e15c2b13c3b1033a075c070962585ee0b62b10c2a70c7a190427980872c3e588434496232c4a589cb1182a70c8218f4279961f2c421a2434583b1010e3f3c24f802923aa0e84a108566ac4f588c15386410c7a13ccb0f80a10b724dec7e886310a52133a8eac3cd23a95896b0f83b1034a16b4a3d83a127ce4742b11c5b32719588604383b11ffa0e740ce81a5079a0384014849f1f7a0ff49bd561f8762025419182d8ac3b032c06483e0ac3716eca435619877a0fa2b0bc5b30dae090430356158a5e49f42c455c1ab82213ab09d3d10da158463e587dea0ab0ef482a94aaac1f2184368560d8a32181ab05c51d0a2a0382b04c5bf0d3e521c1de8861215e1ff433a8588ac0f06941cf56058d06162293bc83f107a1ff47d192770b11580e8e78b66a08f1a5c8235601a0562e22933c3ab034a499c2ec897cabff1dbc3d246ed8b7e1bb499155fda1ce1442afdd01d25bd57e6ae0877ca6bf4d7c41455f7877a2f5aafac09d286557ce34890aeabe3061c0f355ef8cf616229efc81b0f4a47ba2f4d3df0bd157b638887cb288157aea4395e9a04e546aaf3c69f215d579634990af0cfa408aaf1c37b0d7d5786ae9866e9f370c547cd95dfaba60fa2aeed2590699576e1378614abb3113c21654f38a2653ca99bc5b7034a4cdaaebc56b0ada13d42ed55d58a0a12d2ae9c6f10f51574606e8526ab9f0c6458855a78c8e1934ad355cd8a76114421655cb862a0c4c55955c9a512161aae3c3130cd151561899454ab8b41b43de55c3862a20ba996c3152659570680e8588ab7f10c428185732b7b40bc2a455bb863229c24bec3a312fa0e7aadcc3150cd156de18893d4ab6b206c43086d4ab670ccc81146df8dbe1ec421c55b18b7615baad7c5bb282156b617884149f733ee496f50a182c64282991c52f264556ae3239316aab316e4aac55a98d3e1b42ad3c3132ae5569618982baab471a7c88b55a197be15cc5e1559f86661a6c1aa559d8dba3ef2accd5991865) (q (ReplayFast.packedGroup 6 0x1b224e5c6a50d5a24f419986a913aa4b2c2dd83e50d2a009400c814f036e08fc464826f19b6272c1ac86f510d24f6266dc9d501b2035c02f805b0cba193466e49cb804e275406c80d700be272c32e864d1d21274602f805d00b6386c66d8e8f139703b40f982290e961bf4394806b000642ea4c9c93d01ae0354030805f12c20f8c86783c50efa373c6f68fa30c224bba4bbd2d10d65237ea759621200d22fe46f88be92af0cec1db835491bf237c0138631132524d61d4924491bf3e1446f89d1004e18d44c948df92ee5b9446f89ca8b1f163c31d48df8d321acc41e8fa300be017432694ab076a33b446f83c5294a24d246fc8df24a2255a676c3130c8e55ca4bbd6e512ee0c6406380d7065a272c763826d27c2274431b869908c21acc422883d0de23e8c6764e2386ea1a2c2b64ced80c2017402d93d90c9a52ac7978e2319da19b40ff84e12c693b1e4e589770632031c06b832d00be193476356e580c2017ca7356e38c52593289fc4d5227d55ee050957aa7131b6c9c44fe9842e3fa24d3c6d7134d4b9623c92e4a453039c91456a58b4e5a92a26c5ad28995b862d48912abc71a9c36b95e2a32703fc8c950d38d1e434aa06c0572819275e36d89d6a44b07d491241db81fe076a8ccc2e523314f6e02a93daadbf11c401f806a8eaf1d5c37f8069000a09da90dd13f08d63fcc0aa80130006486ab6ec07b20f152fea5f90ce918f1a4446356db86323f0ab6cc139219d5b5e08490c4a02f405c8675261a4c21acab6ac2f725d55776aee9670ada716fc81b462d8c7a3ed431656d18102021c26656cf8106021c2d156cd82ca15b4b3a856aad975944b2d56c982c64a34b63c68b253d476634386890259008e1d58083010a033c06891d900455aceac580370286068429e96b2ad8b03e405355a18b5a5682b61c3bb16ad5b06356856c8c4f189c34656bf875e091c90f56bd8a5e1532b5dc5bb0c015686a3d85a3242608440705597ab2e5682b5cd2750412083c0f456b7840a3e9ab5ac0370342563ab59c15d02595ac619f904ead5f4fb437756ad8d5a4eb2b55cb8b0a922e4293bc5bf24ed5aa61338257209d5a9e4c680270aea264ab52c5cd24c95a8e19a9698ad43173430054c78d52531ab4fc083010a0e8aa7bd4f705615a762ed94212d37085c1cf4af1877a0eec578569987760e1ab4bc5bb2ca95a56b289692a89b068ca2656938a724e3ab48c80f0b415a3e0979560ad1b0bc4b45c2f70c795a2617882b0a37b010c8de5687841e3e9a8e3c031238d5a167738d0d051a3cc25f9cbf317ee15dc6044bf38aea2fcab41c5e10d9a177c75d5681a176002c3e456698856127aacbd5970af259a23c0c781069559fe67b8f15051a3b4ab3ec64b0c79160e3c988370b060e1aa56c693295959ee0b1904f253e0bfc1425679839a073c0c256779cce0f9c725567589ea117ab39c69f252d59c61dd83eaacdf127431d4f2999d23c942338f28acdb0454715566b833e167aa97c07f09be54bab34cbbd177e15d45e156498d565944346562fac5e5922b33c3bb173d599601e806aacc71924161564f83e641da84dd64f21362a3ab30c31105712fce2bc8bf286e330dc1dd8c0c824f0dc4093868cacbf085c2b7565d819603241ef565b8d5a531ab2ccb210aea2c7ab28c3412ca13c3e02f80d71e1d595e5928b3f0ae62cd2b2ac53928f5594e59f85bf167500a6014863caca30d0c01b564f877a0f1454f564d86020a12b25c6cf0daa1a7460c83bb188517ce02b85f2ac932fbc1e28bb89d2f3d042f28e96ac8f0eec36990f1071108c60cd81430462078ab22c6ad0a7a0d0c346564383da07ac1188fa6ac83058410c504f8d5a413aa6bc33529ad4d76050935cac7f058c1b5563d8d5a1a2c1b6563b8c8a49263499248ab4356845ea56398aea2e8aaccd599184a30dc2b98c40ab3356642bb8575184158aea75962b0da158de1dd8384ac6b03c48a0c059228158ce5f383c5176158be1de962b87762eaab14c3bb070a43c436a5627987a16fc62056218f1a218ab04c5b329e157a63228bfcab7f047c090868cab5f04ac34655858b72133aa74c23d29d155ee2dc84cca8f716b42ce539f8a7610b29b5c37b06d94d0e86483bb204946d619a8333174d428e9a190d69e2f57a4a7546b984de401a08cc31927a900a6014864109e60ec408c862f0c36187436e86c90b5a16e424f842b0d72176c10a856c8d7308b41d886dd0d9216e432085ad093e00cc131842b0d1a0d240b1857082331904279865d04ca098c014864109e6021c1d880d70196036c17b8301060604642d6849d0d9200dc36e85410c6a1ae4a1f868d024a15b208cc3b105b24dec2938641090608b424f85db006610ac08c864126f63f3c9504ef18b7e5722436c3bb29551a1628293be8c1f16fcadf41199f4e098c1a4868d0d2a1a949bd86dd06fe46b42db81dd02321a4c43691b50d0a3bc478b8ec30c1e406e56d826f18f93bc618c958515b616fcaf5486d8d6620fc3bf90c92a362e9c5d2901b174504661bf90a32c62046418c8a87150a406c541411996da2dac80d8b6880531904279822d1de2046413282630c9621b432e86310c3a00a2787c05d01aa0f7c1b54029876216cca7880870052266c787849d273d3c3e4cd86ab010e4dac24f49658f0e19143604029810e00a424e939f004e) (ReplayFast.packedGroup 6 0x8e42ff57a58472180293ec52f24fa161abd1c3bb077a2e9abd0c5db2d220382bcfc1290359599e1de9666af3b1924160579b8a62540abccc5070bd9370e09c9022936726cc6e156d18b6a5b42bcbc69720ad39167229486ad23034c067808701065a42b4fc3a72d3d5e5680f858ca5ab191c96a55dd866a5772ab4c2252ad15e4e8528fe0af230214041833f1ff936ee6aa8dbaa6b7034c0688087010a4d6abc7c1bb04555e368528446af17108c26d844caf13533486b5787806a00cc1a45785806614fc73d970b0b395e0ea558a3e891f123c2e7859c835700cc153834724a219047fe84f30356127ab09c3bb2c2659c2bc0c3bb12db25b4b38577f860618f2bbec4f3233d5dee1fb9484aef304440ab57778ac61202bbac69b26534ca4a8d5773ae2201aabb8c0ed00d55dbe3dd87f0aa4b0694a92576da2a23f82bb5c2470c01495e1539256aed316ec2b357678e0e222abb2c1f71f152916626813914895d8e3dd87b0aec307fc90b575f81e25b7abaec2390baa1802930c69b24c15d6e3259410aeb3182c00b575781fa07b2748c0451d215d563558374aea71a7c1e29056abb71a84aed50d9a1b20a3aba8c11d29155d3e17f93b0ae9b39ec25b859c85470a8c7fe40ab809a02aaba5c2ff06be4ec2ba4c5050cdd3c9e2388f26ad975b2c01b56d589f25b52a2ec49728b94c9e1e2869b12ba4c9c86b574789f213c431d569b84225a6aba2c5392cd12576137895cae8707e40f881fd1c295d0618c8a6eae7f14c4955573d8b7e5042abfc11103e655fab9dc5a70b6606bab9cc6c705b14eee20f8487277610e2b62c0472d895cde298928cae6b0f1419d8384ae5f0dec0b18180aa6354c41d14e43854e0e841ce8129291619026a8d72f1c863542b99c5b70aad5cc6326869d20195b5e04282fd2dad5cbe0df8d50ae5b2fb41e28bb6a903138ca4055ef8d4209bc4ab50399f320edc81c53d18b7e3e8c80e95ef0d9d39169e893789b8b17f408486009aa71a4440d4d439a8606f40dc8d529a87350c0df8e449b7736ec6944dc39a5e36fc0dd8dc89b7336e40dd8dc29b7737140dd8dba9aa335440dc8d3e9c8706f4721497792ee19baab6c04b2ad95cae323924e8ef31d343bc5729851a1d5ab93c289050a0d94824572585620bf431d572380760232b90c115032d0aae32d82ab0c795c7e1d781e8a6074c0c158571d84ba5c6e30f8284ae33172c08797178b0206bab8ad30320215c4ea1f863cae231bfc3fb857aae1f00ec035570d86760e1ab85c21103595c2603e807b1a7945260f9914902a55c1e3dc870cae0b0ec4b045703820a11fc29493a10a42139c26657018dae181a8d9c0f523653a967538ea4adff097417c8282adfb11ec03a5069801e005483453d3a9560c649e956fb85ee44bc7e851cd88d24732b7cc4e509b2179ab77c05500ae0d6200bc3592dde015400b56f7892e39eab7ac6510b861b3ab79c3010511523e2e7948f0b395bc60b18182addf0d541ac81ff21755bb614b863eadd713c424f56e98d161a242b556e78b96065c3998808adcb19349a356358a5212442665607893a1672a52c53d0ad9514e1bb823f081d12ee26084baa83b407c2c453fb81de03dc66353e185be514a80cc69f203240da84ac2050106042484a508184124202977c1cf035d499e1009216a48b13849de51ed89aa4ef2803c08505f203827f0c4db084611127c2c11303e2065a797c473095647b2763c5e103ee51fa38ec12329150ffe01e871c87e70ffc1f986c89d2310742328ded8a8e10da4e5c0ff09ce13040528021093d26ee283902c92db272c3d2496181de01b2485c6ff00d5100e352840312163f84356805d00b60dfc0c1490b917e242c4b08575080626ec815896c937722fc48589610aea1ab496585bb137657ac8158900937740ac49649619216100c34488bf01b2035402e805b1bda24544dd821b0bc250740be92cb025e176c3569267127a2584a438e8fa04e433a4ddc915080637b4747889b0d5a24f4a6a840b027226ea747c4031bda1a2406c80d5259616ec2ed86ad24ce24f44b08e1ba90e4f44b38490b8806242c6f693e101ae0354356893d07c20ef41bf8f429bdb1a944c04dcf876e4332485c90b0d2a1ac441e8fa308061aa46e793d912f5373e35680d5080622fc34a86b1108e206441e8fa30d120364030805d2abe411ca4388770ade0eec2ed9267123533760d28cdb87560e7a4e8c4830c75272e3c990cc936f017c02e94a4932704e49a54117822e04442a5495d86760d522c7c187218d14ae06a8025272a1b241d781ac8807100c205c0d901aa4b2cb7085da88071ab435288bf01b2035496585bb0bb6100c4768915120215d434a868900ba016c01280190a56411c10d83b5078a05f420588f08807036406a92cb0bb616ec35486ad0d2a1a2445f805d00b6009400c8993080624e44db85750a56411c10d83b5078a05f44ae840b829e0e9cb034403804e100c96585bb0d5a0f94344806100ba016c012801902fa04bc0a781b7075e102c2ba881713a2179c27d848127f5102ea11903f076a581c4a54403a596017402d8025003208fc0a78181080616ec20594610c96163c364452b8aea14aa4c9c0d901aa4b2c2ed86a51376272c35286ad0d522754965868900ba016c0be818107ee100c205823f113604e44c9839f0b22))) (q (ReplayFast.packedGroup 6 0x34642d28d310b0a31121d2d7d506ba3474175827304da3494bfe83a4afab349c83f8d2d06ba347402b81ef007e5b7cbea86f904de1c943e4807b001634640a9820d1a2d5ed603e807f1a3e5ec631c8d2a90b7118c8e5436586ca058468b43659a5e41fc69684d506ba34741b28d1b300208141048c971a323494078885a86cb41fc696846909aa0d7468e805703de03d42f283650e5e1ca43e287e50ff2111497d85110afe003c32290a905be55ca1b2c35d1a3a5ec41b297b4ae371384c208d28a0ff41fca27d099192d41fe83f8d250412084c1078d1b1a2e4adca278ff302a9513e83f8d25042e34c41098d17041e4adc1048d1b01da513cb8d8d293082346403d835d1a3a015c0f797f722c9610627284dd1a66612469557f786ba347406d82e505be6102b8dd07f1a4a083c68c807b0412346c07682171a62084c68b835d1a3a07bc06d84e10be641e469082e53052347aa27c4611a4e00fca27920ea0ff0d7468e81ef01b60bac83f8d17041a08541038d191a62346c03d80ed2e363484c23984b0e8e5fdac25c35d1a3a015c0f792f90f9234ac27284e11a6634a423c9849884e50fac23c3e523e95c6e83f8d17040e346c07682151a620d7468e81ef051a0f9cb8d97f7845e1784697571ba0fe345c1038d1b01da083468c807b042a34c41ae8d1d05d6015c0f787490e8e42ac3e497f72e3634cac21c647266141fe1ae8d1d06a607bc0ac835d1a3a0d4c0f780dd01b61cb47f9906b30860a346908d2324063f4c1628d1b1a3e03b403e8251275241fc3068fd11a65610e1ae8d1d06a607bc06d941f20ce03bcc20cd1f1a4260a61629202affb41c403757d586ba347402b81ef212201ec68c820d041e5f52bfbc0b301820d7468e81ef09ca34c410a82172fab44dc69257b586a63492b8dc0b301820d7468e81ef09ba34ac89b820d1a3218e468f82512f6945fe07980ef22e3346cc008c9686cb07bc109820f06ca345a1d2c213041e610468b435d81b6519cbfe835d07491b96bfb8d24874b610c68d82091a4a082c69882572e361b346994365a56e42ea1aed847300205fc1ae8365074a47fcc0f43a5b00205fc68b984706a2346cbd887270e5a1ccc20b856f1a52611c1ae835f06a2600468d917104224adc1d2825d26165c6c30686e51a650e961088d191a4a347c1d2838322fe476c11285d5155145c68b88d172f9e5f528b8d8472faa6124306861f0c4634cc69486e589c6349c1a898011a36036cc258d2d08fe60a469286e501e6348c8b88d20b097138c20e80f508c61b942238d250f82083c10b8ff3256e337c698584981b64bfabfcc4e31a655f5606d92ff192e183430f86231a6634a427197f91a2e081c68d80ed2fa95fe630f8d330c4634a42718c97308e34a4699860d03de0d440ac872f0f8a112c2268067001e004c0ad82ef05d25fe4692571b81b65c6ab2fc2132cbd611e06d94668dcb07bc17784e327b61b9403e9845801e347c226860d2615610e64b80ed01b64edc97f8d290c1a187c69984e32fa961068458d18b07f1b34698583d858a0ca2c1dc35105055fe6bfc8d1eb0730b841778d211a66042c276913cb06f1834894583589e234c28b7c10305e645bc6915833820e45aac18c4d3305f107c243582d89aa1f8485293bcb05718e468f582985fe0414c008d1b03e601d4693801f083a0a143068325864a0562c13c1ff00aa0d4c8d890a902b61d54008827aa363002c00691b0afd3042c69684d509ae5fa4694511fa0e2447ab2dc2ff006204a4346965b0d520a2ac12d08f1a455f36be68d26b047004413b5821820a459ab40c7e10fba1ca4b40581f88fa188c953845eb03b016c08180e0b0370e04c0cc1b70359605e0fa82e10f91605603e82e72151604e0b88d22a28f0b7c1728d21228e347abc9d7ff01ea134c96b8d2f239a5e4c3f0571d85b60b7416f82e31a3e3474b8e8d32b023198c690580f87ea348ac06c4d91a65602e3318d2cb01343a4c03c4071a456016078806cb0071fe42bf580182f6348abffc4691a5d5ff61b18d22aff7138c22557f9adfe5fde1af8d229c6f01f471b57f586a25fce68f928f1a315fc61468c972fdf198c84c8d2cafdb03dc176828d08d65202bf2c1f32fc95fae68b97e98ac634c2bf3cd1b021a07d48e88d24afcb158c68b5137a26e345abf1c3ab28655f86ba78d22afbf0f9c69257dda14a112abedcd2302e65f6664b97d788da34baba7d74f2fa15f4e3318d32ae9f07bc0f881f703ea34646988d250aba1594be9974f1a395f4e2b18d2902e6325c2ae85652fa634cc18183e3072e1a32be9c4e30c225f4cbead21d1a4d5f4e07697d182e2346abe7c1731a455f36308841d09c61132be5c61b0d193e06acd92590695340ebe58d0308d63e02be5c46308ce343a9aacd5126a95cb6b9683bd07762ea2581caf115e60f1458145618ab6158482457c98c525bca70ace110bbe3852b1cd62f2f920eecbd183bd2c715f26b1985752f8f2ed41e28beaaf8b03b411457a987525ea2be1c57516da15d409c8a3caf8330dc520813916e15efe58a8b190aea2c72bded651253d5eee0b08180acd716b4b3557b98b72131abdbd7b71bfe12ac69657b7895e128c69557b587060a7abd9c02108bd5ec60f98158a20f039488357af809a053abd6d07727b65eae0098444af533ff4107839caf4f) (q (ReplayFast.packedGroup 6 0x42760ab8ff30dfe503464b909d1a3a1ce469084791a5a3b7e8bf85a48e7300c41038edf05e61ce284ed40d192e055c7f986ff0e5a41ac230812d213a4ebc69080b31dbd50360ab872f0fca1184c00847b1a3634b46938d2f0bca5034b8c8d211dbe41e4c0653af88f21694696509d851a2584002827482af057468b810f02ad3b7e0ae8d1700aa04b408780331dbe0bcc17a82f11a3a349468f81ff00fa427485483a51a5a11e422f860d274e1cae39593a89dbf057468b812d021e00cc012802b040e0384c0e80e3020e325c68d81f302a6056c7f9807b00021bfc68c806b025204ac3e7c4611fe11ce61ae8d330c520a12206c40d1a4518ae012802b040e038c1d280e109da34b21b4c62b0d190c8e0188284825b591409682db00620a0a096cd1d05ca347c1758d2506460e64019802b004a0074ac5803106d234c429e94c90aca04b21b4cd1d05ca347c1768d330c7234ac1758d2506460e6468c838105be34840158369004a4bb468d91471a5a030405e810f0bc616149d78edf0e710c8e68e82df1a42081c01582db06d20bac692802501c20b9468f803120220c8cb2283d886d3009468e91471a5a0b7c69082eb1a4a0bb469980b105b6043c10384f91a621f3c1f1908107be0d441a18d1b07ca0fd42f1812706d2452468b47cf85da34cc2798d2b09ee34a421184f91a620b9468f82eb1a4a03040878381073234642c293af0e721f3c245514785da34cc10384ed228d5f46101974f06c23492bc6c4610bbe135c1d287e50f4214442508fcf0b02349c85385caa43b48dc64b85df09ae0e9469396df214e1be438188070fca172c42f858109423f3a853c06108c2177c1d281fd03ee080c68c8d1b1a4a020cb6f87030fca503427792ed1a42115c2778663233e34ca421c0530bbe135c1d287c90fba217ca0684a11f9e1604061425d84ba18f21aec4d909c6137c6968d291a56021c426400383fe000c88f83a506ba01aa001c1ff00aa0e9400080070006054c3978729260e1f1430688431a5218a469984d905de42a27e9c0571a3e01f437c87c91a461b8e69281ff1a2e07d4be842998df21eec37d8461081a11e46928d291a4e0bac20e90a71a3e0944371810f05320bdc69984e30c22111a14cd0a71a3e103469286ff0e9a1be43b1820723ea480c7e983e50566346c881829903ea0e0468c98190451429e178982892c30a344b046e98c9a178c0fb85bb1a52107426a8461074a081c22387c1101a34bc2e586530d9a160485386e91a4a01f468c8d1f0ade0e640da51719a4e34a420e84d500b2021c23083a5040e13c48b88d332fbe346c90e805b0206607489e914305ea347468f8d250c2207d4bc69814a43b021c8b88d331a52349c64b921d0c1a184468e930b0c79487626a83a524395f7e69484d51a4e0e941039801020e325c89e8d1d0c2248728b8cd291a4e0bdc8b898091a3545c610384f105ee607464b84d5074a45c4306921ca2e3135402c83a50c72471468f8d2500fa07d41739170ae331e843e28d272e3247b4694571988c217941d297191a62135c0fb97d58a221284bea8fceae335f4c23085e504360e9427d8061060e11f464b810d1a4e5b7c37f87030e9a1f94a0680872fce4744bef822ea81b0e9427d8d2b2f6e134c288507989ee081c17b90788e1f01fc26b83a509ee600468d8207281a3494181870f1a4241e698e981c8e1f015c03f81f709ae17941d2820705be1c3c38c907920ee06dc3d097191a315f562c085caa3c71b3469250c585ee431287cc41d09c6119430684470f8a1c0c01f97711a3643e468e91e32fe2348287cc03f083a138c232860d088e1f1438190f91a4203bc03550f988ca00fcbb890f91a35478e3258d231fa60bc431e47138e26080c0fb8d251a36603c8f1471389c60ba403e97fd0e261844bea471380fa0ba42718059074a1c4abfec059074a1c643e29836a14f0e9402c98011a36349c0fb8463214d5f96174829aa483183492097d5a60e3472920c60d0c224904699560fa61634729edd3db0889418683080211fba261e01088511a425c74c008d1b01e6109c695807f1a4e34b426497b709a634bc2f2846f0a22261c3ee97e50f914186b3a906120ff188c68e506189ea158c68b855b2cea183402d8207213234b483f83a50c3a3fc469982ed2dba609c68c8d250096020c1cb80752c92418283fd0991a5a1364a1f8d3286cb41ac9d44207840e41fc6968d2f08de349a1aec4711a4d081e697835d1a3a41fc696820709ae34c410b8d25042a345c1a9820b1a36084495b83a50bca61048a44207a0fe34b41d2835d1a3a07bc1b282071a365f54bfe8d250426083c10b8d17256e34c42f18d2f20ee42ec176872f0fca1fe4288857f0af619146a986972c1d5ff683f8d2d074a0d94bea82071a360d7468e805703de0bac8b2874d2ffa345c10a8d310bc608bcc20c0c901b60f941f3832d1a415ff61ae8d1d20fe34b41d297f785d6609abead07f1a5a0e941ae8d1d00f602e468c820d041e345cc138d24a2e342a4899c6fd2dbd311685486fd0b4b5b7c6934207a0fe34b41d2835d1a3a07bc10382050412345c68c92b71a4a01ec1759132874b03c407a917086cb18341b28d29074a325c23e98011a360d94694907f1a5a0d7468e80dd08be48dc2148d2b099201fc96b81611a2e5034692820f042e) (ReplayFast.packedGroup 6 0xe0411785dd02b5030668d8c971a42043c26880c11a3a055e30f865c8183043c05980bf0182081c4258f6106a23494a4283e307ca0e040ab92b71a32056c2ee822f238a1d34306972882b702fca258581033205520abc005072e04b469584db1a52156c96d412da8425afca45410f86020c0c68e8f611a490016103802b004a00cc0ae8d17000a34a43ab8d19021e134427184e109b613546998d311a5634b42cc849f1f92508468d960b06020bdc1818d1d1a42349484c8f61192d043e3ab8d1902ba345c096810f004a00ac10381571a620a2c1918d332f6a13e4070815b1a5a4b248b68d1b1c5634820adc15b06ca346a0adc0051a52056c68e97ff005600941918d3302ae34c4b6a8d2106d2600464b93e10c1a057468b812d00aa0a2c1b397b5234a07fc8e28d2486d30c8c699815b1a3a055c698802500560d9468d98012daa325c1468d2086cb0a2c1918d332f6a055c698836702ba345c096810f2c9d0c8e0ab8d3105160d9c3ab8d19000a34a40ae8d17025a043c012802b040e0c8c690916d1a5a0d9468d81f32436325cc0e84f11a5601fc83b43658516055c69883231a42057468b815b1a3a0d9c09680051a5218448344323800a34a40ad8d1d0c22055c698828b06ce057468b812d004a00acbf887cf03e6346cc00915d192e5fb4696428b82b634740028d2902ba345c0968323051634cc30898271a4a0bd417d8d211a3e5fc4689875b0f8a5f32191c0df02b634740ab8d31000a34a40ae8d17021e02bc1d2917f1a5a34841b482f705e2054c6998d1f0e5a18441b2428b82b634740ae8d17025a043c18182fd1a4a347c0ff83530f7d056e0ad82f91a3e01f409682f31a4245fc0ae8d1705fe34940ff885882b7055c69887571a3204ac094815d1a2e04b4087803106ce0c8c69986272f6a0a2c1a8815b03fe596c6924323889a0014694815d1a2e043c018862b192e11ac191860d08961f047f9828306a24e9c372462b80620a0c8b79810889b055c698836702ba345c012802b040e34b48ae84eb1a3603840f98105192e0014694812d2fae45021b3c0250056081c07183a501c213ac6964157806218ac68e872b05fe60ec3158d1d0e560bfc0ae8d170402001469487571a3204ac094812d021e00c466f872f0f8a055c0ad800f089a183414583670d19055e01881568e5718ac68e80310e563cb48bf8d2105e6055e0ab860d05093cb66928f2d000a34a4087815d1a2e1cac66f872f0f8a1ca43158d1d04021d5c68c812900aa04b4018815b302a003c68f844d05f2183494f828a9e5b0014694810f02ba345c3958cdf0e5e1f14394862b1a3a080402a812d1e5a056cc0a98449e5b1d5c68c812b22fe348417997270c1a055a395c62b1a3a0d440ae80050b761d5c68c812b00623cb4143462b82ba345c315835320fe3492315d0611a420014694862b1a661844395815d1a2e0804096810f02ae46c40ad507fa0c234840028d290c5634cc308872b040e0d448c48d228e57057468b810f05e20bd468f8d2506a61cac66f5069b04e349469183f521d118ae8308d2102ba345c100812d021e0bdc3159068a0c3057468b8201025a043c8bf90611a6641a6bda9076a0c345fc0ae8d1704020014694812d1c6f1844bf887ce90b3043c83b47cfa46241a4226475782ba061c8ec800529491ce68958d2a82af0014694815d1a2e043c012802b040e038c1d280e11a5a13ac2738d3110b234aa002d061192e055c306800506a2057468b812d00660094015907f1a3a0d4c6928d230e7202bc10081f303f234c468d8d1909ea0fdc094812b251e4bb468f8d2104a20a3413b90870df21f3c037473982ba345c002907f1a3a348c1a98d2520c2325c39c81570c1a0d4409682071c6e1d5c690918987ea0f823abc15d1a2e418464b81570c1a04b4087917f051a46243ab4e3785ea0bec6908d1f22fe0a3471b507f8c46055a830c15708ae0574019801d20c201d40668ff70a7a15aa39cd07f0e72349283fc157000a0d440ae8d1706a6347431496ff0c791ce639c8c9709a20094015820720fe038495e977ea0ff11f408290611a5a135c69847398e72055c002815d1a2e188c30e8d1d1a660d4c14684d91a4a34842068d2c8e7302cc05f81570c1a057468b812d021e42ec7f9875720fd0da60ae8d17004a00ac103873882af00cc0ab845f06d211e46964739a3a6042c692913d06a634721b4c15702ba345c012802b06d234c439c81f303fe346c69292ed1a42427633191c51a651ce60ae8739192e0e9468b810f2176242e7f986ff0b491ce6019815708fa117a1b4c3a50066055c22f815d1a2e080426b836908fa325a1b4c03302ae117c230815d1a2e04b408790bb20ee3fcc000890a84f70e6468f415782ba345c096810f09a213d427784e91a6234ac696820100fe0e9483b400582ba345c096810f000a134427a84ef09d234c46958d2d040201fc1d2815a800b007484e80051a5a055ca7c8c9682af09ec690917f0066427422f860d025a055c7f9972920fd09ee0028d2d004a00ac103810b218a450c31e40058066427422f860d025a0e941b48d311a5e418464b93af02ae11d4690872d1fe61ce483586ff1a3a01ac002827aa75f055c7f986ff1dbd0da61d28033213a117c306853d02ba345c096810f0402135c0ad807b2362346468e812906d1))))) (q (q (q (ReplayFast.packedGroup 6 0x138c22a86e9192e014c22390a5081a0c941968d251a360bc40768278864b34a41fd812d1a66138c22a840d1a4634940b88d271a2e10741a981ff06490fee14c8d2908aa081c69687131a56112c68f8085228644f468e884d00ba345c3748c9707f641cc17587ce87f707cc0ff83fa889734a422a86e9192e34b43898d2b22561f0c8358ee30896347417293a90e7241cc7e9c3512fc2345a225c2970e260a64103844b0c853b8e3898d2b1a5234b47718fc9a1ca3472771c4550dd2325c89587bd21560944172907322b2348c69986e32fca0bd488c47139a5234b426a86e9192e11ac1d2829908aa014c389884d1a3e0cb469182f51a4a1b8cbee9814909b081c9e691428e270a641038087227a347469484550e2634cc17b80e100ba345cc15873989aa1ba464b83a500a6348c1fa8d250dc60d4cc0a875527511c4e26a86e9192e11ac1d2845500a60bb4691840707ea346c69281f51dbe347c7e99815214a449c22342999a52037c196913909a211543748c9705323474c038d1b01da213469687131a6613e427987391a6234ac852807f25ee1f3ec078d248e271ba464b82ed1a460b141fa8d1f0dc61c4c83987ce909b1ba464b98071a3603b426880df01b2034c0298207025a457c27391471a6634c469581f700fe427a39cc6e9192e04b427987391a590a66983861f1a66213414c8d2c909b1ba464b97471a621c4c68f80032dfd210e7718d2287f70fec69244559f923474306845522b234cc3088d29108648dc4268d2d25ca13a41b284cc909b11548ac8d331f9234743088d290c1a210c91b8d2b0dd2325c69384fb09be00fc23897b72775210e2308fc91a3a11548ac8d3305da11e46968d271086081c03091430dd2325c01f8d2d074a3f2468e84d9109a021c07082f51fa601aa426cd2d09b20e943748c971a565edc20f848722661f32421c4f509de34c4695807f108511567e48d1d0c1a1ba464b845523ca0ca469982db05ea0bc43088d291a4e00fc4269049a46e1902426c6e9192e118423c8d2d074a13647e98323aee20c8a22acfc91a3a1ba464b8053040e0c844268d2d074a41248348d2900c2349c01f84551a3e01f41728251108634c427a80e10106021c68c8d2b0ac6134c20f94351a2d210e6938d2f08c21ba464b90a710851156030820708aa450a834cfc91a3a0c844268d2d056613549209069058a347a834cd31074a1ba464b805300fa0b94128980f1a4a080c85f50499f923474190860d209234a43088d33058a3f44830c4f30c8141263068207209213d483084f71a654186698980f23c54126030904901c121363068207025a34cc3088d2909d2213423c9049805e117a7e4c60d260d3d86824828487f70fec68d4f2d80ea4a9cbd94ee59a423b7e178983c9c5b0b8c854498786520accbf247cfb06a34aa387c7cf03591ba684c8d2d2f9e345c7168d330dd234a423e861d287e48dc01a89871a565b8c6988d1d0e1e34ba374c6e91a425c74be78d17213234b4c008d1b074a34bc67cc4d503e611a467c800f2f5938b637497ef1a4133e62348cf88dd34c7471686e91a6538b684c8d2d3002346c10390791c5a34a4bc98d2a8dd3040c8b38d27213234b4c008d1b08fa34a437497931a6245c46954e2d89e60bdcc0e4cf983e64f6a66fc4d508c6465242ccd291a3a0b7c02c83a509a2198c69984f309f234ac698807f08465ffc84281f71a36600464b8fe10f8a1c0c03745618ac213dc12e45618eae081c0164287840e13d414382f30eae00b2143cd210ac6158468b8edf0df21c94143828506a20bfc0ac81ff1a491f3e1c092268f7f11cc6974757a8be042c69680039a460d441b1835f1a2e000c69246e5851a45fc8c2462b8c3a34ca313c703051a0b7c8bf92372f1a34c42b18369213a34921b4cd1703fe44da0abc4e31a5e0b8c8bf846d02ae347c03e83691a3a5fc4a4043699a5e11b4847945b1a4a0d8c68b81ff2f59055e171917f02ae4c2cbf88d1c8533139c31d42799a3e07d4c0a415788da5204b07412d8c5634bc30e8d290c1a189c0828c97053234842768d2306d2055c68e828d05be346c8bf864b09f631fc226806f27c21be4380812d210e1dec3728d3104f20f941f38351290a3492315c62709da42e20abc0cb02ad189e6978d23053234843139099192e0da468d917f09f6113403787010ef618ac67c84ed040e1cae98e80e08dcb610c18f462b8c9631fc18182fd1a4a347c8bb82b72661189e276820708963474146944e86d313b410398010212325c1b4828d1a3a112e180861f00590da6697917f06d2189c68f86f9089634741b3c30106cd189ec008c9700de11362398d268897081c843906702e2345c1a98d2506060fdc8cc4369b002325c10396d700c2009c694806f22a23f84bd843678c3e4bfa14cc4ed02160bdc1b3829906ca348c77191f48533187c68e9099192e1184693803f1a46522468d80ed05325dc21b3c4ed1fa10d9629285b10a510c8ec038d1a84bb188c12e828485173e9c68c415b83ee4be2096c4e11a5211e4b8d410f82164312060cd1b192e03040878d2100c234a426d8d2b1a46031c2688e2d1dca3f3425f852681834c7410380c105ee457a087c10f016602fc002820700be018468e8d2910963d8414684db004e0d446928d2b00de521437f83e5025a0f8c3a692b71a32) (q (ReplayFast.packedGroup 6 0x325c005890b02a5056e1628326825b058c096802d0dd2325c0ad8d1d0eae1aa413c415b805a04b40838d1b051634a42b18d3103ee042c69684d71a5e17943748c9708ea511c13b80e300a6056c14c8457157e2efc4ca826a85332b645ee81c104d709ac3e4415b805a04b40838d1b021634b41458d291a5e17942b194471a6209dc07186e9192e014c306921d1a56056c136827315310a2e13b87bb005a04b4083810b1a5a038c3748c9708d6135497d8fe11a6634ac31c8d1f05ca4504ba7818484f309dc3dd802d025a042c69680cb0dd2325c3ab860d2762157c69497e9225109de37c802d025a042c696815781c61ba42d28c96825b34bc3748c97089a055c69485631a6234bc3748c971a4204b468e828d005a038c372874b0fc209dc69684d70bbe144496b86631a4e34ac699828b0c3a189a13bc1571a52158c6988d2f1a4200b407181091a3607dc2f0822f1a460f941f38d2506c258720abcd21025a347416f86e9192e0a340ab86f90f76421c13c829906c609dc00a844885331ba40169813021909e637497d882af1ba464b8d21025a3474146802d01c65f6c037412d82c601b601680cb28cd00b60368d29053200b427a82f31a6100b60968d2d00da34a403086e9192e09e40168d1d051a45fc10383a51a4a4af468f81570c1a344c84386f907f7469c6974157874a349414c812d1a5a09e40ab8d17040242746984157825a34b40ab806d1a5200b468e827922fe1ba464b85631a5e34c423a85df243a1b9469587e125ae14421d2c29900da0fec69442998532347c042812d1a5a01b4694806104f2081c1d280e105fa5f4a1d2c27900da34a40968d2d09ee5f4a14cc12d1a5a055c13c802d1a3a0b7c3748c97051a45fc029807d21521bf4693828b807e11c4c02412d825a1ba464b8279005a3474146917f1a4e00fc14591830f990a2e1d2806d1a5213a4145860d08be106c14c8d2b02ae452c243428b853234ac0368d2909d2081c03083a5088e103495e8d1f005a3474128815704f20b7c3748c97051a0014689875321561f2c14f83810a4a1284244858103220a2a223c279005a347416f917f053234ac03f86e9192e014c0ab828d1a4e00fc848440d9a4a0fee0ff82032fd50e9603684791a510a660368d2905320d9623c92368533183469982991a4a01b4694815704f245fc0168d1d05be609c1d2429980da34a427480610dd2325c13c802d1a3a0a3410392bd1a3e11e491b860d1a26349c843803f0df21efc4b04157840e01b469480610532134413c802d1a3a0b7c8bf86e9192e0a340ab83692586349214cc2991a6209e40168d1d05be45fc3748c97051a055c1b48d2500da34a4030931d23a10a6613c802d1a3a0b7c8bf86e9192e0a340ab83691a4a01b46948061040e135c27284dd1a5a34cc6958303212d055e0368d290ac634c426b84e5053234b2036c06d017e055a036c02d1a3a01b4696836304f20b7c3748c97051a45fcbeb86e086c7184414cc12d1a65055e13c802d1a3a0b7c8bf81571a66138c71b415780da04b4696406d888209e40168d1d05be1ba464b828d22fe081cbf6885908d6135469986e10c1a01b468f808505fa038402e8d17053221ac0ab429983fe0d8c692406d805a34743748c9704f20a3416f84d522fe11ac370860d2fda34cc220885904a201b4692830305320d8c68b91f10106021c68c8d2b08461b943b387cd053e064424543638402471469842f98b2206ba14cc02d1a3a01f426a86e9192e11ac13c82df051a45fc0abc053234901b60168d1d04a201f426a86e9192e11ac13c82df051a45fc02991a509aa1ba464b846b04f200b468e82df051a01b413a875b210e1be44b0800723f901b60ff8fd2805b09e401683011a66602c01683011a6609e43748c97053201b469184791a5234bc69390f902ad01b623083011a6645fc3748c9708f234a469384e3083a00fc9f9806c853300b417c8301053234a431192370c850a663748c97053200b41808d3304f2055c6914299805a0c0469984e304f245fc3748c970c1a349c01f841d08ce0a6491543238906190a14cc6e9192e348c69390f91a5d00b602f827922fe1ba464b8053040e0a6469690971a5601fc0168d2909b6108c0968d231a664bfc847946706c60b8c3068d251a2e07fca0442f386ca348a14cc27925fe097630f97d2805b0974311820709ee00b213cc6e9192e348413c82991a3a0bcc311856085330a646968d2104f2018410383fb064613642698d331a560bdc04380e086470fec690827900c2081c1918d3305ee1caa1d2cd170ac660fa191cd2108aa3b9468f82e5053234b41d286e9192e014c206807d21521d549d487170ed6094419182f5053e0f14692440d9a4634848eb86e287f73b9468f825105ca1ba464b8d23053234b41d28d2104f2014c06f84d109ea13dc6988d3306460d96be882011a2d0c8e03e87170ed6261a14ccd21040e09e427483231a3a0a6403091431a3e094423c852906ca04b46998455064e0acc1fd875321565f921fdc32727520d441688d2329e20dfa191c2f30c4600b214cc27909d211e4206427988aa34a414c83fb025a34cc13c8323081b0d9442143239a4e10743748c971a4e00fc23084e3088e1f143818322864b0d949c6852884f33f2469486e9192e349c2338d2907f6349c20e812d1a66) (ReplayFast.packedGroup 6 0x20a47d186d10d9e53ac1da85bb2d922be242ec69310362174a9987a50bc20faa37bc697066a4324a6b87810efa178437b4d19808610dcb83808e8cf319e468bd3590c79338e80c886110d21dfc3c987ad19c6433a689c69f077a0ccc349881b0d8242bc811878b0f4a1e6c2df929719c759c49d19698992f30dc63fc37b22f914ae181821718fe325c671852b07c6069442c944a8a570c0c10b8c7f192e338c1d781ed023a0f2cb4385990b2e14ac04191c50c3a5f2c1a08147085a00da295c303042e31fc64b852b218606941f186ad27cd14ae67186db0606085c63f852b192d338e63f8303042e0f7c1d58c97034a512c27c948507323f34320958519c5342626a921a9a0307cc1154ce38d5a59a49d58f94992f07a4b8f940498ff16b42d9944a988b14cc24b974d0aad081e12e9383009e0b341034ad98c3e5bca4cad045130f21844b0c7930ffa58141c3490b835a06cc108859c90d703ec05448598db64e52426c3772641210e2bd87f10fea1eec3a58445017e02cc11547cf89c21784222976f0af51f363de86fb088a02cc03547c39f9e12043dfc4e7093d1dee26e85e10b951dae25184a922591d9e2398ec7217a5dc23add1b320de468a1ffc11307fd1d5e26e92c68eab07a402681e68ea7014402781ea8e73014ca184713824253ba387c5d30bfe13a42b7470187520a9c0d5822d2a191ba6948904a8dcb04740d746e3823a08140d746e1809a02922f4c5bf0bd1190e6318649167518aea5c85868c4f16fc98085888be700d415882fd287516966718f1308e23c322c8c6931f851586359831921fd0dbe0af833f06dd122e35990fd0521121e36184ce88ab0ec40f3444d8a76116c2b6444b8d8a1b1cbae444980a2012c0c044478baa15ba206d5df0cd110062d7860687f709242ff43f7967e141c59643f5810e017c1809526874b021c27892e886d314647f14363874e104a1aed64d0c790bce36d83af25050a6668184711a110a2e1d783a703590a1e324808b24850a0e813903684f704548ce4277877a566a13ac2a70c81097624b8640840f028c07f900e82af0eac90041558d223ee20a9c4d704061f22096c11d25dd04360798e2c81830ebc20a406d81ea47ca016d0610cb9003604083ab013a5ad2002c4910c75000e00280031a3a0b7c17582e51a42349468f8d2307ea056a001c005005a03143748c97040e609469282e130723484696800320bd0016096802d01c61ba464b800504ba003403692c909ae13640ab8d311a6634741b48d232ef63492006c2751a421ba464b828d001a3472036c0050dd209d4016810d00da34ac68d80c11a5204b468b8c97001a34740a986f90e4a421c23c92370c1a608c0aa406d825a345c37484df09ba01b20a9c1531a4d0036006800484eb00140608d29005a0334065820706ba34cc30e8fd084bb001405f812d1a2e00b407186e9192e0d440068d1d04ba349c88f96de84d70a343ac425d825a345c01686e9192e34b4964810b1a36212c6904157818234a43748c9709ae13646988d330c520a1a060c12d1a2e00b437484d509c6138469692c900db34cc0608d30801b095c01680cb050a4edc30f97f91a510016002800d304a3472006c00d000a04b468b802d01c61ba464b805318fe01b4690815707ca097437c86ff0e0209d43a6877b1a360c7c0f997c50c8e1f2403d8f7e84bb003401680e30dd2325c034826b0002097213ac3f71a45055e0368d21001a00140968d17005a032c3748c97040e055c12e81f9040207cc68c8d311a364b2413586f9210e09d469497ed1a6652141a883df20ce09ea13ac02d025a345c0f98d1b2592080469880050cc618ac84e426b805a04b468b81f31a364b2407186e907f6325a12ec06d1a4204b468b86e90be6325a0abc12d1a2e00b407186e9192e01f403d80b71a3e3464680875880db0034002812d1a2e00b407186e9192e041c68d81f30eb2348c1a883f500da01f403d97f280db04b468b802d020e346c0f980e30dd2325c0298400801b00140968d17005a038c3748c9700a60a346908d230216041c1fa8d2d1a3607cc03687c90df20032036c12d1a2e00b40838d1b03e601f403d97f504d500360ab802c800b04b468b802d01c61ba464b80531a4a07fc0028d21021634b40368d1d06a609da002c0050dd2325c006828d04ba095c68e400d805a038c3748c9700a604b468b8d2503fe003485487550e5201b468e835304ea00449d3406d800a01b213cc0cb0505054e3748c97007e054a006c0051a4a04b468b802d019601f4000800d1a3e096412e81530df2421c13a94671a3909d61a9827484bb00b406586e9192e0a341418d1c82a700b407186e900d2325a002cd2504f23474693828b001600041a8812d1a2e07fc01680e30dd2325c0028d21021634b4238930900d50016145807b1a3201f468f800b06a204b468b81ff005a1ba464b8005040e09749648d1b07ce054c877872d036e105c387425d84ba4c2a145c351025a345c0ff802d01c6032c3748c9700a61f248548747214a1ca41458d27276e4bfc694860d19bd0a2e0968d1703fe00b407186e9192e014c00282071a5a4b240858d1b1a42422c1f392251a32606cbe2427986a204b468b8d2503fe00b407186e9192e014ca0f828d1a42042c6968277988a09ae016810b1a5a04b468b80e30dd2))) (q (ReplayFast.packedGroup 6 0xec41d492650c0a4e2a900c2652ca1445e1128ce2a02f5e7cb494f87a0f253aa671cf870d6d2f2680b8fd28b1f5b8432283b107520eb436386c51792163c671922716b22ff451581392a7253549048c0099c714e45f293a5092e4a4cb7b8ec70bb25e7ca81458f97920eb436383b12dc219142c78ce3078a309c5b38a37222e04e42dd82838506433a671c3b1040d15a62b4859c8b1f1b1c5e4858f0b020edc88b85bb076e0cec6719486a22f4994818c187216d163e5e483b70d8e0ea41d8864520624804504858f044a16ec9bc92650f4a061c88b5201979214e490050318a7240c4900c69f25265bdc12e85bb030e4802818c6c70d8a2e0cb5285cd0bfa40c430284790add478e094890a97930eb41d483b10c8a5b845e491e3244f125c44b51e3975e2f145a48a1b23c62e825e4c6c70d8a081c5d78bc51692286c5d08bc902721734300821b2bb9478e09c91e2a44b18142b5521da06e431c90dc5bb2a1d163ea4390bf10c22e0c3c9858f2d49482610d96a0a4030a5cb2351fd88ea441a175cb87149e301461791e318cd0b9e17582e71d7d15a629c92650c0a15a28cac6890ad940c629c86c70d8a40c2747ce8f280d40c62e69195206147ce0dc9670a3e3548451351e78776411a8f1c2252bb9476620193e6a3af3fc42b6490b9216168a8e2c1290365469e1e29036a34b142c2828c5e828b05140a580369ef707c47bd519d8c8e56e28ccc5b129a51d9e01f876699f303d467c449389265e12721c3a91c8546562d3948ea313136ca015185894660c2830c6db20c1421636d908487f7147c1fd485b89aa216a8c1c10b23cd123e2d3848ea1030394b87500785ea420225dc4e709753e160dc8f84805f017c803401b805e006a371c1cb0dc545fe03c9708836b08340da5177a822592a8b8c463241145be278969ca2db0eacb5a41278686049a8afc64726594576213953c8047191ca2a401b8036008a8a8c5b12c19453631d864109ee51d28a3c0cd1d8d44f63478693172944e69da9093238544de07d942ca077014481d4f7b81ce5e3a7bcc5b1098d341e15a97229a07083c95e42f9842204740e982f899ff1a1ca2842998532340c236942685330a6467f847308de341a67fcf7908ea33fa14cc2991ef544cea008f4ea25716bc894c6d70bf9449e84c8f5685130bfc144476b8a5e215491f88030ed6161a88fc22528351b7e30586dea233193499851178f265c32880c3c529b943f6350895ca1f30e6ca83958aa1df16fc9eb50e58ee60b0a862c6631d4121361d7884ca183192ca3050bf844a391285ed30b073942e63229592939b1a041aa42f38db616cc1d789cd05e5429e0c795c0a13f4b4c359509d825e57c2848c64d07b941fe34b86b320fe2122843c647269d42162d9976aa0ff1eb4b0c50798cc20fa2839c577218141be32386e6a0d31a6435950618b5e51ba7c3d0df2ce10a6614c8f86a0bf191cad250319b8a14942fe4fd38272070a7e4cb7b16ca2d1ca4c8a7e9f7316ac24984cc9f2b1aa42b64f7fab42126c0708f0d8bb259aa772c08b1f620b0a771c6a52e8a1a32092c12506913b1e3208e978c7638de17e865c9c5b4d7c3334d2f80fa42fa696ce971e8534ae8e3930e9a4b5e1c8ff4d2386321e9487b4d1d9d7e0e0c7644d1b8632453258fc3192ad1239e348927a884b346c2128d2b1a4a2c7c1bd88e6993740c41aa4b1f8c5e239c0b1863516464f4c1da83bb2d8e551458248e78c6a2bd41de862f27a62c8a38ccaed29322b7a212cd1b084a15d458f87190c622ccc5378d23220209bc57c482387960cfc945450f8a0e4efa212caef0bba1094bdf8b352cae1c6434885dd0a1e19145968631168229dc193882316020dfca2d826f1d85208e53b86ad02c6208c86487830efe1d843d2875d052a0fbc1a08063043620c40be482382c61ab4587833f0eba1dfc1a781392b3a27fa3aec75d0f4a0a3c1f4826927d9143e927881b0bca559a212c5dd2cae18c45a08aef166a1774b2b87191a361a7432688e716020ccc53b826f222e0f1c212850f0cda20b4414878d10463e8c1ac861927b2054422095b08e33346c68e8d2d0aea177469797bf0e322c04473c16306ee23ac473905908925944b5447199a36347469685dd0aea595c53b831b061a10962ba85dd193616ecb2987190a722cb432284252a5a2d0264dc57515de15d464d86311681326e19993d911cb326c43047198b7634a4b2944258d3e29dc47288e90bba09bc326871927b24034430886309f6141c28083f70ffa208c30c95db201e109433f8b3b088a161c699d1530f791c66326826f0d3e17142e185df0e32199c3e2882d10461864aed8425088934c619d88369a5f34742ba8d1b1a5a0c6453b4d2d9a4a0c64695c63514d534a629c92929a4f177c9ec4d25a62a18d45884d219046576a68eca6f2e820c6c1868b15262a29bc68d8b351a3a2ccc5738d2115f2348e59986990d6620f47d1864d28c25cf42dd948d165d348659a86990d6620f43c48fa3108a207c13783332b3e0d640ff864d166a1a6446c86192dea5eb268ecd1b0c622c7a68dc5dd08c215cc2bc9657262a2c54ba085730bba15e423096570a16347468d862f166534761bd862f1a39347e33786f10f0534765378af916661a84137864d0cda20b43af8823052611b430c4d1ba62a2c5434e864d0cda) (q (ReplayFast.packedGroup 6 0x1cb46c393f90bea1cb41d886c51d66356a18fc0f3063e1de41174d5b83060614668c15d2f5d1cb675685f51ab617742fa8ead19a237240f880ed1d5e0b5c69b91910e5a1ca4835874b045e45dc1d483ad07ce3634165908f07b635bc6b28351051a419a75ac72923213abe0b68eb49b93018c1d883a9075a04bc01e817d02c6158c1ed8d5b037203b46e4874b0e921bf4399806b2162344c7b484671ec9344e1dd8d129ab70b5c6ad4dc983e206e4a3f4cd19d5e17742fa8ead1b92044c1d483ad0e961d243948733232233440dc908d02c605cc1ed8ca319fa0b3c8ed8ce0a11b0ec43628cbf1d6634da757c5dd0bea3ab46e4908d19a207c40dc822b01e63abc0b98d3705aa3882668ccd102e6384a846cead0bea07e409781870bba42346ad89b3045603cc8bbc2d11af54236097815102fa0ec43628eb3a42a45449d04dc99d664644394874b1b913ad616b80029b933ad475981f922ee05e46e4908d01e608aa8bbc2d7194542360c382d713653ad6757817900060b546ef4eaf99460b546754ead8bea4fe42ee811705663abc75681bb03e23dec908874b008200ec39491911d673acc0b68179197d3ace6d9817319693ab604485f5030e3ad44d9908d02e6158c6688eb310ae119c756508d8bea42640be4eb582da05e47098cd123221c9c7f987070dfe20ec84084a11d5a12ac2338eb51f9e3aca757d08d1d5d422635690892f7942361d882b302ba3a7c0dd81f1242200e4020814f1bd53abe71291910e521d2c7bd8e9e9a270f1450b491381ca46ea44cc1fb03f238a242ece4b1c1a39fc733952f1d0d070e0e1873f0e76405480e8eae8ce3086cb5d43ed8cc243da19ec3bb0f265a641c4833d05350d963f4933a85d74f1c99d4227a95a1b9c80a9357044d045e36286c70752045c1d896a50c0a173490685390ad617f42b786a906c9087e1de83bb1685045e1f6821f0d5a1a5408b83ad07520ec417582b3113252b448986711a2645dc42e4d13948228cc6898a2490bb21742ba935690bb217451c46718d8e206c42787a5216a48248bb90af0b7649940c38671219a4d5c2ba8be6922752b4489908d241354648bbd62f2c724d5a846ca13244a15d4505491396e24d5c2ba8b6891330ea408b821f0d521ab444c8b99172e2d7cb728b4e9133087c35683a907620bac8da88991462370c6044899843e1ab41d491b5022e0ec417586a91132370c52f8a5d14424c9c4f64899843e1ab408b86a918e631c45e89327159d087e9209297043e0fb63638912843f1b1c29c859f022e0eb41d882eb056652b43739015043e089e9418fde843f0eb41d483b105d6045c2dd94ad044e087c52a837107da56d210fc3ad07520ec429c82eb022e16ec1598581043e089ca56881b10c2521c2b9889917562fec0b18715183219348bb4899a95a206c4309487077656d4857869d07da298451294a302c61c521f6d4ad044a40b433183ec844f52b4373901518e62e6460b96d914bd087ea56884f216a48249539291077656d4857867b0cfa0e14174821f18e62e64a498a5e843f01ec40d881526ca557cb7c821f044e226452a916524f642347c252a7a95a1b9c94fd01525054a5e175934ea4830bac9a79240a51f501c87896a2a4830ea41d89241096e16ec0c38117075a0bac159928ea5230eec42790af216a19f4b4c528fa48e4a3a904cc171fbe28cc5b1822524114a3ea56881b0dce213c42a8861202a42d43a1928f182e3f7c5198b63293a3032947d283077643d687a9698a5075f048678b70a4830ec41d48605246314e42b55225a6ae284a7e1d1a9218d19c63388bab2c5e4332338d0c71fbe5534519458f876e5c3208bc3b10752045c35285392d4a173491241178d8e0ea41d8858f23f20bac1d681170ce22d545018b5b16be354c11287a507de0c6453d4671875a0ea41d882eb0b1e045c36286711f861a4c1d486c50d8e47e417586c10f5a0eb45f38c09044a4de463f8ba2a437193485c4fc38d8a045c33888c7827219de34995288ce331fcaa48a14822f1b143638116831730ac2188c20822f47e49ba818b141e21d45058a0507761a446a991731f86213c42a878b10c242d43f68c7f14020ceca43869f29d63e641ab85c30bc20ba408b8e2a8317231c33886911aa61e2c3d28861109e42d41dd90f72ce208944868c7f169e0ceca439753218e1a7c7cc835709ca0ba40c58e2a8ce32e2c1dd82252ce245cc3d287a30ce219dc3c98fa30da6486cb4c48c796ce2db45b485030c6a2d92281cd53102a1a4421885030ae6231c2f681bf097948ae51a85731479489e1129670a4131a4c9b251d78d221a4c5b4458f87520ec42c750179e823c2c3318f448b1f163c9d286c709261a9429c85690bb25bdc302979f23ad15a629c856894971a443498a828b1f1a9492042eb8d8a163c63f92090b9a16ec1d483b12dc219141d6901714960bac34b92272456309c2ba8c2aa45748ac359522797fa15d46004a4b85d648c49138c2717fa445c52552319856479c6005227a44e548c91852418a725bdc3028497248215b280bc3a90762163c90485d9202d490e1dd93d2a4831b1c23c84c6a46328ac51b8a09149e0cd491850178a72405cb7b52318d2e479c9a88bfd027228aa175ca4f18ba2e1c09c82eaa45720f47d19406a44f2d9c5ac91e7170d482629c86c70b1e) (ReplayFast.packedGroup 6 0x6340178fdf16aa4fe48f88be6860b04e493e402f875a0ea41d88117089600bc36286c70bfa181c2e98249031231fc113818d0e5616ec9fc826b20b6192c9c042c79f9e59a42b6426b992e2dc461e97c105d5089e0b186ad00be018406b856d07be1a2c850418d88961b14363802f0bfa181c0c483ad0752045c1d881b1044e4fe41688163043616ec425817b04d60f7c0c6426b8312089c42586c70d8a00bc303817b089617f41d683a9022e0ec40d893f905a2058c1a8821b0b76226413582c724ea0eec1ad426b889600bc36386c50bfa16ec303821b0312058c11383ad0752045c1d893f905a2212c0bd885311325a2c16d86c70d8a181c0bd844b0362058c1a88305231a0d6c1dc8cb504d60e0c6ea8e1d19c23c144a08ec084d738346648e5527f609aa65ace6707063bd21adce791ede37c47148f2119fa250476c43058d8a1b1c2fe855b0d5a0c141ad868c928303c401e828d229d226608b83a9076206c417f818c90a703440c481630d5a15b4b22868b0a76214c850827d04ca00da429c44b07520eb493a977e9097112c36286c7005e17f430385d3049206249fc82d102c61ab40c0884b06be11262b696c705fe33fa1afc35f0042114403a435f82c611241af484b84921caa113c189044e0dce9fc82d086bf0344b28908885a30ec4b22930e844f06240b186c518fe0d4408b83a90d8e00bc30385fd0b760ec422581b1075a0acc9a4822706be0dcc32582d11c763a048c082d71b390dce1b9905b16c61d6609c8c0c86e7416c51942d185a20ea41d683731cce38840ca81bd1af60b3c31e43738cc619947438f771c824d5c1b8819502722d8a1afd00707be49d416d82ff06060d7c9568e8086bf044c1af8e3b1e663c14774831906e50d7e1af8e210cc639021afc07b03f2464439390ab06be136483b80f71d8a4abc77a435f9e124abc777422782c636fc6d98e0123223fcc4258cb502f637aa0c4c6c70d8a00bc3038249043617f42e985bb0752045c1d8844b03620eb415983db044e520c0bb817102f64d240c4835f0eb236fc65a8db31c0246447f9884b8dfe5d7c6fc47599c8a1cb65a18a1502722e8a1afc5bb031b06341dd96711cf23dbc7148cfd0f4a1e8c03d8113113203c43c98fa30daa1b4c26c867d20ee0ba41c2418d877637c20c4c1b10312063450b8b4517662ec409c82ea831b0f1473c8f6f19fa0f1419d901923223fcc37f975f1ec906260d88be7144e25044a28b5517d204e40708dbf196a36cc700927d05b606340c492be844f1b1422583db0d8e181c10d85fd0b7606c4113872d144e2e745aa8fdf06661a6c1af90468e5b39145a18bab0d2e416c886866121b5089e10d82271c36089c8f383bb144a2f6c0c78e78844f089c5dc8a17168a1a5c823833506bf4d440978139269258ca113c22702ee4d241e28fa52f8237c2113c3c51e8507ee689915a805f0b4401741e58e4e42ac14d4039829e0602017c3a9022e0ec422581b103ca00e40b18e0d0d8a31fc1a88e6727f217741d686c7056639c40fd802f0e5a33248d6835f1a9607fc0ac87270e0e20ec322822686bf39c473c835f1caa0a3454f90b714f91cb60bd81791c9636fc0798111229107ee17082df1cf20d7c72a402f8752045c1d8844b0362079401c81631c1a0d4436386c5056600bc664817b02f2180472596771b7e214c73c8d4b13963fa442e402f8752045c1d8844b0362079401c81631c1a0d4473383ad01de00bc73c835f1caa212c1468e4b0eb247841008e84805f0ea408b83b1089606c40f2803902c6383402a86ad06a20eb41da81ff2cee056412491e10e524b2c742856f2dd213a41ba83f5005e39fc72f84dd302900e61d481170762112c0d881e51cce17741d683db1cf20b8473880392cee09248f0817702e205ec9658e850ade383c6df8e0d19920fd490b805501de39fc394807f09ba42a201cc2b303f61cb4664817302f63f740bc8e0d1c9600e402381ff1a9626cc908472d851a3954165831fa8ce0c0431e41fb85c207ec725817702e205ec6df8e0d199250e4838976083f707d418f41e58d8e1b14396860103ca07ec0b882d11e2907ee0f286c50d8e1cb4bd292cb1b8a177408b856f07ea0b4479b8f3103f638820f2c6c50d8e1cb4bd292cb0c02371408b83a9075a0794651856f09d20fd49c386409947058c1ed4779890619020fdc1fd03f5079616b81e483f7161426e8f012321079636286c70e5a5e9496586011b8a177408b81e51eea07f40fd8e290ade46441fa872f1eda1e842c284dd0b9507ee0b88f4283cb1b14363872d2f4a18046e28187022e0ec41d483ad03ca03a40fd96c90ef2328c71281691eba4c342c28d13145d328e17096dd09ba3d723bcc6c503f61b1c3968601030e0acc651816902de1de467b8f4d261a4f147a847798e5a4b2c08b86c50d8e5e946e2877899471b14363872d2f4a4b2c6e281170ade1de67aa83f58d8a34320fdc0e905c207ec18386c50d8e1cb4bd292cb0c0237142ee811702e205ec2b784e90ef2328c1fa8cbf1a1b425c2138fcf23320a8431e865b23f532feb428e391a1a43cc7734ca39c7e345489a8eec8ef300bc12b96e30c790fd603d858509ba030cb6e8053197d07961708da31b0e05dc0b8817b000634dc651919101de3fccb6e86ff09ba13940f28d971b4a0fd46b2472d9d5a)))) (q (q (ReplayFast.packedGroup 6 0x43d2498c335126228745e7818f2d32361e3cc879b100621a46b7d03d0b1124c62a28139143e277c4988fa3203a42d436a8587237e192c24196ec92631e8c476c31921ed0b3e1d48189075a0f6c09a811707621b1c3628df30baa06c46db88ed174a28545d1852f12361e8c1f5821b2622181c4e582cf0c81246e7d1901d0daa26542c348ed826a06241d888ed19fa2802476c3a903120eb41ed8117076237cc2ea81b11b6e04d40c78b4d2bba0b5c988435b831204d408b83b107520eb400c80251c6a0f6c6b793eb029e361c43b891b11da24c449683bb06b5361e012801927d6053c96585bb00ba016c722821b02f935be96585bb031204d46c38d6f1b0e365e02e805b030135be02e805b075204bc6b781831b1b086c7224d87875a06241bf4d6f923623b4747893c9ab70c644f84d37831e31bc09c8b949a2b0fac86f90d69a270eecaee83eb0f4a1e8c39e8fa3208a34365ca904b142533f6867877d0efe3e8c3d286d521ee1984af24ce18776063c825873b1f4642d487a4cc9852e18f265fd02727b132b654193d31719328e31a8a2886e706342b742d1884e5c4a113c55b08f24b747f84189a63a058c1d683a908960b4411386c70d8a062430385d306e605f408280e10d8e1b14303810502c61ab408b82a10c820b1c8a8916688930ec42b6853d261d09260198021029d062622583a9075a089c124844b075a0b442e980e102c60ea435684490ada1a2c9c0918d03111126168855b08960ec41d685d302c6478435681170d1a453435682c7084e594404f8fe285a3045c22582d10d8e1b142fe8dc5259606341fa856e86bf1ab422442d18d5a0ec41d483ad0896058c65693f90072328c34596e90ada174c16880e106be060201cc019004a016c01c4cb582c605fcb788049029d32b636386c50492181c08296f099474a2c875904e9793191481149458d2e228a09ad3f9026906360b88600826b0ea41d6818d17ce045c61883b11472063c09a86c70d8a180422581b1128a15bc0b18171194658cc7354945875a063409a86c50d8e17f46e292cb022e25c422583f587ea45320c6c117026a1b1c36286010bfa4b2c6e2844b031a1a94a4181710ade070eb74847923fe0fd4a1f863a831b0eb41d483b1022e00bc09a818d0d8e1b14300821b0566070c4a28bc91fbe2dc4be0904b0e7e4054b6c4bc98aee2f8c5b28853831e04e45e4435b831e04e46db41c3875a0ec408b81350d8e1b14300821b1b8a17f415991990a2e070c0b1931d22d6214c1ad952d2cd2261632d863a86b71b14363802f0bfa0eb428b83a90762045c0c68ec709065d147e785670d2a1acc297883f107a1dfc3fe8fa30b1a0d6c5138d132f050d6e0c783b883871b1436385fd0a2e15bc22b8fcf1d8d063636386c50c0217f451d8be916d60cd40c68c3d0aee307c8cc8984831b04e45f486a5290631fc0bb817102f60f6c5d996d90ade15ac1e2878508f214b465687ed183e11cc2a64135875a00bc0e186c518fe04d408b83b106b6063461e8a3b18622dac2bb8335183e14644c2cc290c8a370a0c6c35b0b760ec41d6818d0d0614bc51c818f130a162c24183ad0d8a070c63f8c3706b616ec44c838b0f3621a42589410930b0eb45b486c5038631fc61b835b0b7626120c6c35b0d8a070c63f85bb07620eb40c68c3716d228e40c78589130b2014401879b10ce48f4a088967852e59f20c6c35b0d8a070c63f94ad075a0ea42ea822702c61ab40c68134928b29042bb8a34831b17542dd802f07620eb40c689450aee29044c2818f214e16243228803185e219cb05938127b2196c621494587620eb44b38a35184a063c85385890c8a200c60d88672c165d6c9c0418d822e174c2ea8519058e4c740c68faa86b71b140e18c7f075a0ea401785d5044e058c35681350ba6045c1598fdf128a2f9c2bb8be30a320d6c7d541c3822e0ea42dd83b1075a070c5138b9d17d22f9c1dc869f0a5e1df47d1901d0b0e1b3c4cac4830963192c31d41c38962070c5a28bb3176204e40c782838a5e57e486741c3878a070c6188b69031e42da0e1c3c503862dac09c82828387063c29781c292831a5c425c3330272228a1c1ceb50e9504d636283ad07520e0c3638607043616ec08b83b10566212c429948302ee05c40bd8135144e2d545f48be7077204e4297877d0f0a40743a187ed0b0e07242a68483011212ac7f38be4826b0acc1d683b1022e00bc36386c50c0e086c1d485d507b606c42dd85dd026a12c651d8a17140a28e429794b32e6a22642c384b10ffd2266241857d852e1902258d0152191070ea0e970c826b070cb198c3116d215f444c818f0fee04d473b8cc30dfe4aea0e1c4b1168a2ecc09c81c289630f1444c854502722dac0c78155272e39dc66184b123f922666db8def1b5e32b48c8847530061cba429cfdf14822dc461e8c371772063c7e99253218d212e2dd83b107520eb486b9423107e07ecb19877f07720f14a728b4487732e744c98b5487071b1c36286070436045c2dd83b1075a0acc63f83b927ca0e0a395c18f13290ee67ef8a4116e230f4be081c3831e070a1c1c6c70d8a181c2ea85d304920eb41d48227263a03841c180e10542190424a863d06024804850438382c61ab408b835b858e0636150864083130c04850402f87620ea41d686c50566112c0c48c7f044e) (q (ReplayFast.packedGroup 6 0x115c5cb83dd21ae345432b883f04421d9419e42e98262058c1c383ad005e0d6c0e1811707620ea43138b8b16da283c5c8818f0776338c8f386b720ba086c2dd883f1092192c94687930ffa1eb429e92a5246643dc0d982e909060c1c42e462786b6070c08b83b1075a189c5b586f5a22e2832313c3ad022e070c1ad83870b820ec43138a05031e1b7e91a93228c4f0f0c0e145c197120f0c5b4413186b604c41d88a01070e2d2c08b8b4d075a00bc5a28b4f044a070c0c785750a5e189a1fad65127210e1e363955c86b704bc363926d005e045c1d683b106b6070c19a86af07ea30cc6188a39031e0e1cacc8631186a1a64359883f0f261ff41c5854591324a1a1fac3ad07620d6c01797c3070d0d6e1fa81390d8e04bc1ad8559038643243c3877f10921e94913802f0c6241a46384449844a4fba210c3bb1a290fd61c381c307761bdc34b81c3077600bc1d8812f0d8e49b419a868f14a2151486b883f107a1e4c41b8fa308920e121e1c5bf23cd0d6e1ad8387a9ae070a1adc6c7025e49b40e1802f022e0ec41ad8a450aee31ac528818f070e43343c987a507d20c6456743878776070a1adc6c7025e49b408b83b1038615d42bc8a4318960b3e112832284ab19942f641c3825e1b1c93683a904aa0ec4501802f16be04c439681c30d8e0eb40c4868f059e1b9c96088410a164e4c5ab863116c10b3e1d488f511e219141678b5884ab0ea41d881310e5a070c12a813910fa22049ab864514560b3eb22826504c649ac44b425587520ec436383ad0312070c1d483b1145a00bc6048225154a363c9f741c387520ec4098812f0d8e49b4396802f059e058c4a7894b0d5a045cb2282cb04ca098c44b863d006e13cc24a82c6826300bc1d883a90262070c12a82cf8aea28c409c8b5e84ab070c36383ad07520ec40988189005e095409c94b116bd09561d483b12a12280a0e1c6c707520ec4098812f038649b451641c38d8e1a6c097926d0d6604c401783a9075a0ec436381891812089442487ad26f106260978a2716aa04e49368be682631a6c347802f022e0ec41d6833b0312070cbe1825508c24c5c3588645107e20f43f48789059e5bbc0988139026e2dac47b852f0a9218c469884210dbe2dba12ac3ad076200bc0c481c32f86045c19d869b0d1e1ac441f883d108e1e4c3f4878910325bbc1678131027204dc5b68b6b11ee2d940c7852f0a924144285970d071634c421085bd0b8217b41e182550446420a167c3b1075a542450241c3805e045c1d683b1031204bc1d486c724da0d446198c31147258cc2df872a83130edc19d869b075a0acc0c487931f325c340e183eb20661e9c8c8878d0e4e0d54855822785ca4b120e1c33b0d360edc35781c306ae1bd498941c384360d44097815106fe05fa0c4c69b107e1aca09acb8b0b7e2e22017c11707620ea41d6802f026a06240e18227059e0e1c1ad83f48cf30edc93046718b7636322c1c4f3093d0fd60979349076e1b1436383db089606c41fa8b9514262e3c0c785471ce90fd6a5683b706761a7c1fa96712f0239143d287a31a6e1e4c7d18a5b1f32160c224c2970cf10fd61db833b0bba086c30085bb290e4f5480c886101e607cc90c87930e525c343a58d3704550e1e1138135059e0edc19d86c50d8e0ea40c481c3022e0ec41c383f5069a1df43bf8fa30f1242d43d28f992e1a51e434f95dd2c56521cb3990f709ca0ba4b3643f5972a284c0c790c70f321e6c3a188691a1a19c4a434387844e04d4167835b8d8a1b1c34d83b724c21acc10d883d0c023e8c2dd9406859f1b14363811706b60e1c22582cf0b7617f46e2860102d215bc98e83f4859f1b1436383a9026a070c11382cf08920ef4a11444996c653549a5821b0efa18047d1961a870f04d411383bd03860ea416783ad03120f6c1bf8de0859f0ea409a81c3044e0ec4097934906e60ef416785bb28450dce5b1875914650b3e36386c50c02086c93042278386062409a802f022e0ec41d48227059e04bc9a4872c859f045c0c483b1005e04d40e1822707522eac167884921ad0b3e1d48e311685089e1dd82270b760dcc1678e8f144a2f6c0c78d872d450b3e1dd8373025e4d241674373969a28043958b52859f0b3c09c837317aa06e494742cf866a28944729406844f0eec36286c70c02086c113812f26920b3c1b98d1514490dce09c8bcf0647063cbc042cf825e4d24a5686c70d8a180410d8b53169615dc5a3919920422d22113c3bb2bba2d345008b53031e412c34b873b1f46407485a86d1070e4a943258683052e0c8c2c641e58f4a40d20e1d4830d4a0d6c08b86c70d8a07942dd85fd1b8a0dcc0c6844b038507969fc83a9026a0ec41598227077a521c34f93d510c2218c3c9878d059e0cec4ab8f99218e406416f825103ca4642167d48710c21dfc9ea8319154a27844c98a7a844f062409a83b10752089c1dd8b430e5a0b3c1dd93d90c5e2ea2167cfa30efa0d3a113c3a903120eb41ed813529061a9401785dd022e0ec436386c512620b3c225816d02ee05e40d8870f0c02181c6618ba516862e8c297891b0efa0d3419882270891330e3578cfd1985338618c8a9699872d345008b4b031e14bc6708e0b1986162410e81590ffe1cbc3f587f90a9a11cc2bf49318e5a24c45a68a011696063c29785891b472014401879b10ce) (ReplayFast.packedGroup 6 0x1b1c1d68131002e47e464b86c7075a0ea41d88255002e06248fc8be7031e30d409a8bb10d42064c86687950f1a25745584193802e0eb436383a923f258ca0c4d1f91471005e01783ad076204d41d480170ae606240c981910c6a48aa0c9c63517c506460c788532db21784afd877c8313150c098802f022e0ec41d682b31fbe29040c7962725be4a7c3ff4017826a0954098811707620ea41d682b3002e06247ef818f1481062615983ad07520ec408b813104aa04d400b86c50d8e06240c78c7f142e28fc4f1826f05d604ec3508193066a01ec29786930c6a28d428582830a9210bc0c8881b1f6e1e2cbac41918d8a0eb41d8811704aa04d401782b30d8e0ea40c48131002e063c63f8a3f142e14bc31a8a350a16278c13782eb0276220c0c88645146e0b5c26684cf090612443ac82cb28b657242948ec11aca3b142de80e305ba1d42141c7e9102a09ae2df85e6831331fc0c440178a861b1c36282e90f16005c63f826b1fbd005e297869303120cd41758139027604cc2df8a3f142e221496f86a10ffe278c412826f0c16182400b4189944e06241dc87ef267504d6017811707620ea41d686c7050647e409a8b6916d62db43c7863516ca142c2b9837325124b7a1b9c5bf16d504d636383a907620a0c8fc802f022e0eb440b86c5026a31fc53c8a87150a29ec112818f0ded04d63628c7f063221f409a87a507de0fa411283b7169d04d63c9813517222d3c0c7858e826b0c6411283ef0f56206431a83730a161bd42f5857302690dce5bb818f06e521f65af8b5b044a18d45ab885d8ae61bd241bc2970711205e1d483b11406095450882830d8a277418c8c7f14021f9e1db91e92bdd1e461db93c12bdd1e3e5b58a05031e2d521b9ca07044a2d5c5b286f7168d0a0e0178117076204c41d483ad0d8e0a0c5b18a13172a063c5b88b99044a0dcc40a85eb09f6141c5c391cf171e14bc9cb8089099d0dce5b18a13172a063c5b88b99044a1cf43fe8d0d25be04bc9368b8e850700bc0988117172a16fc5cc4255826200bc08b862f05062e645ca85bf026218bc1d4828316c6095408b8b95031e0eb45b8802f173208941b9896125610e1e10881b086e72d8c1dd8b70850700bc09883b1022e18bc12a83ad05660dcc7ef8c3d031e0e1cbe08c372c4e0a0a1c3c3ad026218bc15983731fbe095408b8c3d031e00bc62083870c8a473c6174765a03e4a1a1c3c3ad05663f7c3499249109e0a5cb3e93d086e712a41b9802f0262045c317825507520e1c60b8c13181a08943b287a507de0c6455547658fd24cec2b9863117f50e1e867877d0efe42d43d296a3031e489c63c4373805e04c41d881170c5e09541d486c7025e04e43b28225070e0dcc69b97808ecb49b4639472b87765b6a37bc3b70f22163a1b2c3b719c10956098802f07621b141b2825518fe297a12ac6310d8a0eb41d881310d8e09541b286f70d26221c395889f1492142c6ad9645249e1914527826505ae1334131926a8eb35a348fa472b8d8a31fc1b246f798fe284a37ac3190a16506a1b2c3b1005e04c41b2862f14bd0d961d881310c5e28941d88131075a0ea412a8a33076e356c81c83e9052e1ea4318863d0de22924325850b0cd909563178a4084430d9441f413184420954098903e8dd3141c33746df82c605fc65a80310a7a047c38a967a8b831df485a96a284ab17042988221075200bc12a81310cf219143c78c008cf31a3c70345c184420ea4017825502623024a388bf3075218c460a84ada99a41a2252c69b067b0ccc4514255867a0ec41d484a90262088412a8575145a12946058699154a0c64a5e44a5875212a40988221005e0cf412a863117e509561d883a928e228b41128254867b12a41d4822102620eb4a8a8be684ab09541f7910d0f4a19f49b74255844a52bc35b884710320952110c131005e045c1d483ad0d8e088419e8b5f16aa2d7425291f916b512961128575102e4a8a19ec02f022e1abc098833d172212a45c584ad0fce20f499d94910c621292256c6c7022e00bc09883ad04420cf45b684a917222e2c297818f0d1e407485a92330b12163c24185bb169e170441f873d1036071c04484ad099a2e0a2e0c6790b8253b233cc6af29221ada2e0c457094b41a45cb433d8442045c1d883ad0d5e04c42528b6b044a0cf42e085bb1a251706b9b867916990cf61108117075a12945b58225005e0cf467144a584420eb4098818f094a08942df84a916d215d4b0a44a98d8e47e2252c18f0d1e412c374873f0e761d143a187eb203a20743d583c3244e2da42df858b0bd61294b0143c38aea4cea110c02f07621b1c50782210aea47e450542218762045c506802f141e0ea450183ad04410d6e0809166838747140d8820f251504c61ad8131005e1abc1c39491022e0ec40e183ad09520f0c2e08b8a89532dac37a8b90878700bc357838706b604c4a4883b1075a070c2548a050786283a254c02f0d5e0e1c1ad81312922070c363818f0dbe4d5c35b883f0fd21ff42a492330952120c5c182d709991b7e0e1818f005e1abc1c3835b0262524436f42e98ffa4c8a110c3c3140904c60988387005e045c1d8835b075a070c15982e904420cf2313c67d0d650cf65c8857517110886110857516d2282c1dd81350e5508865b6890d141e24240c783bb0e5616ec2e485c729da))) (q (ReplayFast.packedGroup 6 0xe43bf87a5018d00e646288ad11921d7401c80d506f627544ae805f00ba0cc41ba83b527a5232601c80d506f622b41a58914915b23143ae80d512ba23244888319115a329a464c95d118a0c6483488490f5a035402f805d018f031c1f448c58eba00e406a837b11922314030805d0ade16eca6f40c7876a031c1ba475d8c621d72063c68b018d24063259250916b0ed4850475d92ba00e406a88fb06f6266c01388b500c2017431b83190d5622b41a5877f0eba1a2c7ca48ad80be0174198867d2d5d035601380d5124e009c45a895d259616ec08c44a58c6a0dfa06ac63501a90cb6201806100ba4f9c2b74149815e01aa06bc14f02f903561bf8038818f018402e96c08073036406380d70072018402f805d1b2e04bc48084030ada33fc252892c818f0354063805d00b6365c0c18149049903669fc80d881af016c02e81831b2e035c48a821b025e25744b094d51279036602e805b01b100e62a1805d00b64b2c0c180390482476206cc183048200e206bc05f00ba035c67f95451e1d035e45680d701aa0f844ae80d9018e18bc196865d077a009c4bd48adaa3e18cc06b80d90cba031c1968981127222b4326891f1e3126064ae863301ae03541f080d90cba031c1968461077a25ee030805f00b63c2c7a28f3d19de3b2418c830f063a52024b0c05f2d623c3a4aed4fd259616ec4ae8635130125764ae94df12f52576030805f2182539a4a7c2a7252a0e8419f8217227649421cdc68d07364c0a4a5c63b0c820bf4981493186760cd45a7491b8b6e1562486c64526d123d6024807491cb23940de81bb1b8d239600181b91ab1228e6ce81bf1d6d226e04194a884f30ee413c487d8c8a4dd213cc257009621f413c8075018a016c44d8880913f12bc0218463083a337c21cd7630871226e025887d04ae058c13c400faf5a003c9ed489780f201fc6a345958b2a13c4b34488387520e72440c6ad0ada1a2c429487d8c6221be12b835c90bb134c253851121ce02422abcf9d0aad214eb5696ca904b151c3e74817828a155221dc547008a10ea3c8c5bb0f22178470a47919c76178c709478f8d1a1d462a087508f1709042d984548ea314fc01b46f7a18a3a4a37acf5f0cc63c5235cc15103e65d0c1008e4c8c170824126460994ee0c5455b435da6160d7209ad1f501be04d20c6c5a70dae14e4a4186a50b9a06342b545c1930a3b1a2dec27509e6494227fc2a50c7912a61d482a705b10ee623e981f0c4600d479680cb05090dce042947686cb01ec8b04325841e0e5cbcf432382164794276832522b10ba6072948085af032406e8528859f0e9c1ce42cb8aee15d4590427984f201d2141c1a70bb249920f1c14303c5095627c863a83930f6cac5897c83273fd48c84069807a03b4034418b80fa0b748544135821614a2098d189228a3f8208bd163295503a6322884e805f061c4b64017802e03a41d483b1026200bc51993750269005e074802f02620ec43228a4f04ca0954530889b113e0ea4519801704c6225c4f88495006e0b2cb228a24805f00bc098811701d2005c09a83a90326305c363818b23f231ca0c5c18b18f1064e098811701d2005c09a83a9044a064c14181c927e22b5a141c283031e005c112813101d20ea455593f1026a533c0c94283826a064c00b82250262045c07483a91fa61cfc39d9015203a4c8c0e4d6d91825064e2548017044a04c408b80e9026a0ea46378323181903a600b813504aa0ea436386c5056647e40c9828305ae089407481c918162a9463f8ba306661a8413783bd19360faa0e4c135002e064c14182cf05ad03a61128853027214bc112869305d21e143c3877f0e861fb436087a503923f4c99d854d07de022407481870ae6010c259917d0122441c384872923220d940bb817102f632921b2c36502da05e465c43659b5205cc65442e9827208949a58c7f151a18d442e8b9e85af005c1d886c50752095463f82d705d218d450c42e985d20d941658ca286cb18d452342e98c6a279216bc6c518fe0a0c00b819307621b1c1d4825523f204d416b89e110de27a44f789df066a0edc2b982e90d420bac3c587a5102a255c1ab813307d20fac13984ff1c550b5e3628c7f0506005c0c983b10d8e0ea412a91f905ae15cc174881520810ba63628c7f07620ea409a877f2682546c50a42d794a628b41658a1c8507005c08b83b10d8a0ea412a8283145e29644f58c7f143e0b2e1db95ef0f1a1e9c81a428383261b1c1d4825523f2005c08b8283180e31b456682250d8a31fc3c88bce8507064c00b8225022e1b141d48135027231fc14194bf2db21dfc3d2836507d50a0e5d28aa7063253020c9c117005e0ec436286c7075209548fc8017026a064c63b8c0f15aa295c63596d90efa1e24af78c7f17ad064e36286c723f2064c5188c09182a04e463f91b5174e0d343be8aa90f121ae20c9c6c50326297463f8a2113da57bc3c5877f2a35064e362818f031631c463f8bd11b9e1e54567878d2bdd062e0c785c12db1005e09a8131005e045c1d883a9075a1b1c00b8beb187228f4620818f23f230cc31a96d9027214bc3be8785203a1d0c3f6923324b615342418089099a062a00bc017022e0eb436286c707520ec412a8131187a47e46188be9187628ec09a8ab318fe2ecc35096d90efa1e241e2895c8313259c99840178d8a) (q (ReplayFast.packedGroup 6 0x3b0624d92129d6b01247eb4ce9892a1902672d31d189515a62ec856899af335c672847308ea3c92672cce908de339266bccd719d53ace04596629d6311cc64c4c4ba98e312c01b4eafa46e4ee431d4df59bea37dc2338dfa9d5b11c42358f229d1f4fdc6594e878416430a742c50b0a0a2b2273fc0970a5139ee624850718b1395610483e2863f5bfc18f4d059a0a334a685c5af271932de65b8e549a0b3b342358ed099b33414a178d0a85fb0bf4158402d805a18f266bcf271e653356239846d1e8d017602e8cd919aa118c66b405d80ba11c42358eda80bb01747704ca1807a00ec0014c9f993a32842318c9e99cf33942318ce69cf303b41174e7582164812738d1331ce2505467a4e559caa3d32738d3f5282539ae06f90b2906720cc3374e678212149a72accf708ce3d42408c8110d65393611a87549c975a8c8f990ce9c83191c86e40398aee00e271fc12f253938e61e294aa9c6b0214040932e9c63141c32290b92f3251cc33796f905c607dc83d401984c6099400c4e2ba742334a714c2cd0991389607a907c9c435b4470ec2630289386e330934e9c2b0a5cb9a40238a16008a709c26f16dd383e1468f0a9c1703d4abf4df381ca382a683c0e51a0d378605c8df29a1303d46f04a1581da3422200c6db0801017e107805e892716ac249489780f6225a1c9c39314291ce607787389c1b0154b404e0b80863cba703c1fd2dcd37e6347956a945b14e4516477b83ee1dea622c5ab188937ce05b91b09be303ccc0b406d83ee01b26f0c4d523990b2e16596569bab1924ab24dcf8d4a45726e4d50522fd2756ac689d48597596416585791661371622d939e9b7f0c5487b432f85a60cba6dbc6db21c136ce29c85cd2a5936be5438575150536a609792469b3b092c0c24d9782d615ba6c7c1850236060a6c6c20f2275156602885589b0f0ef453c4d65835235942d0868b2d3535960d485a288af115c6b2868b02c25a6c2b74d858d3654da6c0d53517193596354845722d1356607f951c9a8f1a5c3684d37830e0224b8f4d038ea2069c73d44cb8132132a595c04f00a207b24c7c98f03d914f629e8d0291f7191c3228b2a88270bcc209860111f6181a698c163284a4a321fcc0cb01be149a1f8c3f107f1344e5af83bb16d934361e9815f06d5340e35696cc99fb083c8c64ce3aa3a0b6266fc5bf18a50d6e0c0835b02fd220606680dd04990356097888101a9330e19f8cc2998b169c3644cc3a17a428265cd6c71ec132d629c8f0c995308cc2094285a0a60a12652c17f03060124a7c4ca382fe060c0a380748803092c2004c9b8a661a3264bc3d507ae03820a2c5b50aa216d429a81450ab128a6514822517ed31c634b85bf201531b67c582c2910349549e7416582ca22021e5c6491dc90d8e1e5836298d7432492c90f6989714eca814c418dea3d5a4c3c3c52da616fc0c78986986316c43034c0f87622ea605085b903d12e7e0c78fc296ef0c64b0c42f38db64d82123c247267a0bcc8424b218cb2196c0704acdacce2eb4b3383c517c5296652c8acd094e128c6c04acd9e9212bc6c14a599b0a3d4c2558f4a948b0ec405096428c4b18949dc4557841e564200cc0190aad0dce00c83729137006444d4881803222023c7c0190f1d1d4600c875090a7006442948178032205a1fac01907e9290e00c903a828b00640a241c98032072251ec019229928b600c8f7e944f006468142f380320bca50ac01921f10e9600c83a48e270064389400d80320032503c019212d043e00c810e94070064b2449ef80325e824ebc0192991275600c9594936f006484a49a9803245b24cdc0192d65263e00c94e8931b0064b4a4981803247524bdc0192c15258600c965092bb0064a79494f8032562a4a3c019228524f600c92ea9273006495e492d80324b62493c01913ad247e00c922c846b006411a49158032404a488c01923a123ee00c91d281c3006407048f180323eaa01bc019006d232600c8f9c917f481c2d0488787d20a5c183937a90ef0a5ca5a46f38f061dcc82f46b58e6a1c7c09e46b1831e022c0e3440b802e1b22201c3a9129d0cf600c83ab034a4cdc24e958e865b5a3488542e989f2203a15fc0190ea2581c01b414f862a29aa06cd1ef2ba6467206bc297057d018637985ec80bf0e640d840398d624b44486401980724c5400c405d88ce3b7202dc2ed05d1009e20e8436804b1a2c8ca4019804a266c01c80270db6016c1258019075e16cc364402780b6009401c806100be017401396a701ae249c1bb89b719fe1ad495040d7917e2634b5380270072018402e8f9f107e1dfc47d84032a42221c1d791d910ee15c42968539131e432493b894680b7102c012803901b2016c1bb869b2a3d016e01c80d926920ddc097802711f60cf44934025829e0cb200cc05d00b6009400c80d690ef018402e8dfc8ebb3e8c8d3414f8072053c1bb80d8829f1d740a78877007223162d983af26a5053e6628039075a06dc36d8025003223149a6814e918b4e6c01c475d918a16ec01c908520c21d72462c0390db6092c9cd9151025e2314869883f107a1dfc7d1869b0072411436783b5078a192c9a588f1074e49449f48414918b24544d48333179122b62338eb08ebb00e40128019029e4e6a06ac3ab2785031e2c0849e8073035435680d512ba017c02e88c50632) (ReplayFast.packedGroup 6 0x5844a20435d907e20f43fe8fa321c909f6985827d06b9036606c8ac321ae211c40c884b157e47c44eb8abd254615d48e78aba93af39fc10340d98c5e3a645608e9f0d3a1934750917d1e021b0c36c916723f22ab406c96fb1576584c2a38aa11b8212a411691b090974fe442594830c6d212ea418ac310961a5c8a681632de21acc6528103107a3a742ff8e931f4616ec331941090972aeca418ac30d2e2a444eb824714fe212c4f249d795221aa4a418ac30d2e22dc6458aad077a38cc55091f315724b54535827504ca098c24a89d6a3e72ab454886452a2d47c655f8ab90a42141c74e51e989a6128c42f51e7820a03e426444e18e4a1eec27097ab241d479625f86c8a3c30c641898b14a3b70c644fb42bb86220aea897c0df225d47665568117158147569d6849ea3a723242aa40d9955a0364535446b993223942358dba89db13b432e51d19d9a138476a51cd80ae0b928ddc263133346ec4cc51c5a61e0d6a7dcc6590c793e0e27885da85cb09441728d2e948b00cc0508fb9148923964728e4911ca4c7c6de4cd999b23e0a7bec0ef27f9336666c846b08e23df28ddc265119140be2df902f267546c66c797ae8aa316bc4648550a2d70d0ca6242f3848e0bca435c6eb10d645aa8d6c64715dd1b7e347935710361b7a8ccc5391295465609c927f21cd37e63238df8a31f0ba4103518d8a1644628c3c6470c9a461a8c4c647230f4c64ae34b758d221a4c5ba518189de28f28bbc64d2019326e353803106ba049a485c5330b52326c485954b12c1187e7da861ea2db12747b082bea2d702ac0c242f3a7f20bca6d1c3bb0b7e439c0c78da2a2d331d409c8a60a2c704e45695161966a04e44ff4d3787762a8265cd6350a410dae3538cb906d50b0e3c1877d0ee642d41618d3721993a3e0c78b949beb37d4747515d89225ee20a6c14d2e6532a624c95d88a2b124428a84c687a70ebc1e98ca8885b116c24a842ca2b71254abd514fa6be4672807c3af047e42727eac33f126939fe9c1910d1cfe403a4a5c49712950cae1958fd52ead009ebb18026a29b058cb7888f502fd45269d09167020a133a8a2c143131d450e16684cc891f16c4b67848f01c144ee3458852a26b1254bdc51338efe1e4c7184fe79fce18ec320809706e53d867b0863aa243125401b42e987560ba215fc5ad289a0afa88bc4952b99146e28d904ca21b124487a863aa1f306840a181e6a1eb124427697b888a712546e2444f88a6113a879d43b0c7a0abc01b509d828e57d2174c5b9092e503ca2e81a51aca0ba2718d0cf213a4332681c84710322114378883f0fa649a471849a99a0626a219ec33d029a491a873c18f26453cc61538f309a070abc4ea44cb8b56438487384970926261431d825d054a00dc6818b2112ba132a875c7af2315439e04f9382a1cb5cf44ca937ca1c3125c13a50df854e24d42de92a913010f0e1e1932303724a8a86dc2a724a2196c79850c5907e21243bf87930f5a392a85ec0170765088611086b69d6b1a3c8c74d278b023f3a36fc8611056349cab84285850a58fa179c24b02c61b7c6528eb51b6e1b1c1794f278b5a3c9a485c533121542de98e8a3c9a070074681453d806614f2859c6452af9263eac4898e948b16e45224d03819e340a15fd07b057d170606f85c08727020c1c950978aee548284ac333066a2a32847c64926e90d8e1bb8362a11b193448646e986261ba2844c5792aad4216bc393aca0f7020c04385a0a0e31b6ca37506b87624f2242ec0eb10b9419e32386451625416e2988816a0ab244431e437584fe0dd236fc37704961b7a823d5bf261d3ad61258163208e3ad40c1482386ee208a825cc4b006e1a2c22d8570a08f092c822c16302fd4106347979684fb09f4016503d964218f281dd3472073259cb9a50338a1631c27ebc16b1fad209e42286f1107e1f4c4135027849617fa810c6470c8a2bda80fcae5269d404e32286e8a017257c41f5007a1ca1e0a7efc6450c8e2ca2572c6450c8e2b927ebcfa51f2922fe24b940f0b5609d476384f901ba22fa7e9d08714d53ede323933e9f5729b49a74827904e265485c4fa58c3a3f3c31d4ee79dce2b327cfc6452db53e7636481ed04821b727c8c6db19893e2e2bb85489eff191c3228b068c130324ae84407880e18227bbd237277218fa203c319080d0aee15d95ff2b350af618982bc9edb191c7b6432f809e0cba203c31316390c8619084071eeb23c43034f6d8626427a794c6470c8a2cb2536c6470c8a29b2756c6472b85339e7948ead19cd3da64bd8fe699970a9c6654db9884a2cfa6a1cd431b72000a7b2c63d010a59bc01b4f6189f23b1a7aec50b27753d56bd197c69e5f57dc61c4ccb87463cbc37248ad9996448423888ac9c6759c4b0987a50c961e4c719863c9e934e9424b8ec68c071b143014f31873a0f84797c39d041e0e8a5f2cf2f078a0ef45f24f2f97420eec5d7488191025362796c4591d8d3c9e9b38f258ea2167a791c1a50b5a14fc24e85a29e1f037ca7f4f0d8a76527a784c68b085917ce2f98ce89e0b0ad48c34f018196033432e4eef855a33a2776c64520a9113e213844f1d8d3b9eb178577174758cc1dd83bd17453b96b9286409cf73e4473d490b806616a424e890a8c3f187c31e4ee1892616acb48803685630ac40164edba6b6214a76cd4490add)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6e15a85958c723afa14ec6fb0e0e1be43b185951dae041466981091d1603fc6af810b1d86032431c8ebf05ba341c15a81b703760a7472883811b1e06b2312cecf2eda3b3423c8ecf2eda3b342ca8ed7173600cc08f81210c492e6e76786ff0e9a1bec383810519a6042474580ff1abe042c76180c91736310c2ee8f7b28fe39440db8cba97372e6c7654c43820a04247698e8b03062afc2b185e11da93066a108e5097c33f845e4c6391d9d2e6e18992228b2b3b4c765810b1d860b8c0828cd300a603fc6af803b00f2042474580e308e65dc437c85951daa13940fb87c88b2b038c085810501fe357c0848e8b1d96334c01d84732ee21bfc3a686fb0e0e1bf40298ec3019a032c5cd8e51037607c46f98d07011e023411493b31d9e3afc25082b307ce138c2ca92e11d923b341ca8427175311e47f84b9b8df61c1c37c8ecb02163b0c171810519a6014c07f8d5f007601e40848e8b01c62e6c6f887c91d9207cc70b8123012212ac76785990e3a06d40db8d0707323afa048c091011e0ad40db92f11d7d2e6e06480cb018a138c26f8ecd1d9e4eac2cc897b1ff515960828109030a048c06285650aba111420d8a42968300840198035287618f431d8f652dfe3f3ca7348378d420ef432695748843125c7494403834a0a9c20143078762435c21083bb107e212410d87930f5a2ea41f48307030e20dc9bd4a61876e00ba522c6a726d5276618a953e90ef0ec44ec8a4510ee56fc1218b410b720ec436486a50db929161168a45076216e45a086c90486298436e4b41a63a16e41d886c9048602842fc802926fe0a8411a4a61876216e405081eb263a43940958129293d090e1d8824313b3492c5d4811d10ef4c748ad90e4848716e4202824304664dec150957b140e502a1e8c22d21b50adeb6c877d203a42d4919889924790a165cd83d1050a0adc60c89d910ee191486d8c6890ef21dc14291690ced21de1e8887713b2387243bc3d1050a0adc60c83a910ed221eb468ce2909b191c33b4403880651f231fd44b22de18fa142cb9b056e306442683b507560a1462183bd19862f82426c693056e30641428c4325aa08b45a043fd8d26191407491730d8242d410d884c805f00bc09790cf0efa1dfc85a87a5110e46fa017c5b901420ec492581eb043600ba15bcb9b050a310c530830721924d0c3bf9015052e1e9415b8c7d179231a42d883fd26f60c545a04a61850a31ac62142b7850a310c9138a6121920a1462183bb17361a4c3be87870efe42d43d291bf21ee0a5c36082b700522d025e4cb9b15bb1a4c93c43fd850a310c1dd8b9b14c22b7486795dd0efa089485a83fd18f92b76097926d22d126b63489512909b1e1c71843fda19a061c0c796a518f50a161e88285183221344ae83d1050a30641fe8393875a24d4153925104ea33a41d084f31fa20e4a4aec3ad10ef0a9c928827509e63c047e88ce2909b0f44142822d18310ff61428c1907a20f34194c2a700590a16194828517c21a7c1e283fd0de7415c360864b0f36385431e43fd87fa29841e883ad050a2f843228c69117e31ec4c38c8b18f90ff65cd83fd205631d21fec3d107fa31ec1428be1078a1a7c34989d90de631a432295f320ae16ec325944d2cde4392379c49726ba503c2e084ec87fb0a145f083c507fa31f4b6988610f261ff4b9a889929950ff6b1183d087a7191c18990072a350f465a08add06263a74194c69317350b0e80a951a850b0ca4361882318321bcc5cd8335047e0ebc56e828528a60ed41618b412062079c0f4812f01422f2463442c3866a0d2c189864705850a16b46832907fa0ddc14243298de621341e88377047e0ebc20c83d3104630645cd8637065221f4634432993b22574a05904d06511bce3798c690c8a208c60c937517351bce5308823183227645cd86f32c8a081c8728c7b19d2063c43b46f394c2208c60c8b41173643243be901d0be6276437982970c8209742418c7b031e26b42c68c750a5a0fd62da954b07e91bce56e882318321bcc8644e1b87ba435c42487ad1c360fa292ac0ed20f9494e98e8b208a771b5c8be92530dae14ec2ff5253a46a17fa920c3bd152148d60b8856e9a1f3ba4799828d1a1d0c0618092fea45b289409c8bd48a7750fc8be86a50a7648ae0b8856aa44b1664b755213a7b231a2906d16115dd482612180e0a40f3d842ce4b2b9656099a902c6af240340aca4851ff842e24e28fec6472b8d437e360953b21b9409681290cea1b709941d490e1054e494413a8ce913aa253cbbe929521be5ea486d8fa1140547ce19f837b251547c634f83552c4240da8d8c31321b309bc86c951aa29b4b5492e8fb28d0f0c64a9f43758d161a1c1ba4e4b8f5a1e1c3cd8e4aa1eb5b0c5b250e584ca098c01b50bf846e5902092c25b02493f9e55690bf13c901be076806e9e6303eca8e4e238d5a388a750c56d0ade14e47fd4e9f98f62f6c1378ad680b73b246778f3d1afe016c7a24d658ab63fc2174cd6505d13a763238e99a312259c7d94d65875616b424b945d1aca3f347f34e938c8217049704e7f8b7e063c36788610f261ff4b02838a935b04e40c790cf296e48ca264c6311d8e190431d80cd0a2643d4264804f135938ce7d195629b830ea492882a704ca33a44ea894f06063cc2652c31918d5322e36d8fae9583191c7d9484ba3d2) (q (ReplayFast.packedGroup 6 0x1f7c16985d71ca20474108948b031606ba2ebced100de175c669819308fa3b323efc1f31da23b4c0db91b30e921c1c8de8d5f039e0e0c72845d782a2086c253c063030511a60db82d28327064c42d42d3800e128425786e11abd01be01384a71da652440978027094e3b4c2eb806f0c8e0b2a037c2b308d23b2c7698cd308e619148838d5f00de020416990e51d86106c7be406f894e01bc31b45d7a04656cc198904f2b2d129e25386af1da63b2c003917d0db23f64768846f08d2334cbaf86f90dfe1eec39287f710b615fc76685e50ac63a2c70b820b232209340e58e50894f1abc003917d0d4a1b0c36286d9094e12de47a8cd2894f3b547698ecb000e00fc23984a71d1612dc2ef8ed119720b5c0ec9192896f3b4c76a8ecb007e11cc2538e8b0afe05a43f88e1724621c942eb44a78bc24b34bb8406f823e531a013c02719a6129c7688ed300de385c63485431d965b84baf86f90e4a12dc2f287de896f5c44baf4027804e11a600388f4861305ac669406f82d6334c76984a71da211d41848ecd004e150c2b18ed50bbe15ec0b481630fea1fdc5bc8e8b177e1d2c37f81f700de1a1c73c43099da6129c7688309096e14c476984a71da211a422080271c2e15bc2b685bb0d5a20ec66981751d16179467c8b79177e0f1c19991f0907744fc50a8ff30fbf3a2c2ebd1910dc6394225bced3094e3b4423484d50882001c6d587df1c2e15bc2ec85d701c20b6c67c8e8b02ea334c07891412dba07fc7288ec9039612dc1e694968fbf3b4c2538ed106130c242f2870d82d23a2a184ced3094e3b4423485430af605ac3fb913f19a5009e2989029094e0c2476691cf08c23b442a180070dc2357c0138eca8c4b464470b402790b6010c25780268613473c2308ed10a86001c23e8cd31d965b84815803f2ebe3f3c37086fb1d9e29643d983088b2b5d7c251841f27c61bea253d1cf0a42129c76784611d96107c2a191f903c2357c02184ab086e1ec43dc87bb0e063f848408ecd0acb11ec66944a7a39e0d9600384e70a4d0c2620f8436856b4644728410b88da041e21184db27e64202080c1751d1503fe42d8ecc812302443d840fb895e3462061c4af2bfa46f201dc6e30b021664a208ece800f3b2c0038d5f01fa3b0c06180fa800f3b2c08580c5019a001c065803b1d1624f4761810119a631d407f8ed12102441c37c82b50f5e3afc3318ed70c724614767403b9d9604046698ed3007631d4bb887030fca1bec38380ff1da2179400380c9095e46f48f4888b12250406769800718ea03fc76880e3019203e40808d5f1d16179476584af020e06dc0df81bb1b9a394431286e503173b3c2c084d321d65102083c0f91abe03fc7688ecb095e3b4c0808e8b0bca31d407191bd0e161c343a687e50a2202fc8d941038ac6385a07dc0f919a63b3463a80e3007e01ac37c80ff1da202463dd885a800f03fc7688ed5000e177c769400781fe3b4476a84d718ea024476680071abe040c7458101020e334c761803b01f63b3c253899110ba0c248cb40fb8202334c0838ec301f603fc76884d718ea038c08585110fbe1c1c5cd883a821703fc63d8ed0820701e402c80ff1da2135c63a80e3020601b465d410381f603fc76884d718ea042c66981031d860b7475f818b0fc242945f0418b98ea03fc76880e30a22129c5e4410b81fe3b4426b8c7501c6042c3f08c7c821731d437e908081f73b5c0858ec30206041c02c865319a63a2c03c80ff1da231d403686f92101001e0488ecd1daa001c76780f919a603fc7688ecb017b47a43ef87cb2309001e07d8e8b03ee03f4761805901fe3b4426b80e3000e1bf40c586630b29001e07d8e8b03ee03f4761805901fe3b4426b80e30cc63b5c31c8ebf0316001c85280bc800f03ec74580f919a631d40039770817b31d407f8ed109ae1112048c3651daa02442b28ecf017a334c0818ec305c60b742cac5951dad02f62b28ecf017a03fc76884d718ea038c68386f90e06201c3f297d49a0f31d4840456581fe3b4426b85650fbe1f2c07f8ed1230a3b2a2b2cc7501fe3b44071851109463b2a048c09106cb357c07e8ec3018703fc76886631dae1874780409181fe3b4476a84d718ea038c03c80911c2e015410080c2812301e407f8ed11daa135c07180cd019603142b28e8b020260cc66980531a0e0d940a98e511d92048c669803b1d8631d407f8ed101c6420437d870718f60242683cc7501fe3b440718cbb8fba31f62888c7b895e3b2a4c8ccd30076014c761807901fe3b4426b8c7501c6032c253885d0a220acc15a87dd1d7e0d940a992e11ca20e6476445659daa07dc03c80ff1da2135c63a80e31322030e3e480c30fba160428884a1094e15924c8c21b18ea03fc0298cd300e617fc4c84c7581fe3b447698c6988de3b2a489cdcd0c4a3b3a2b2cfcf1d9d0a763d79184821703fc3318ed08213198c76141059da23b342318eca81ff042c0828cd301fe357c08489130076038c03582292cfd0426082810919a63b4c114c4731d95042637c87bb02123a2c11480bf03ee07c40f98ed51ca2385c2b285631d9908a637f874d0df61c1c37c8731020a334c0848e8b01fe357c0858ec301c6032c14e8dcd037e48a41148d0705660f9c75f92e104b23b241c0928121623942312c1b70376394408e919a853b0a743124c43a20e) (ReplayFast.packedGroup 6 0x3b2c0138dcd1da646f4384871f01d6151c8d1801301f5062e03c80271b9a001c088820120ee485c16d872711361c1c4458e8a82b3536cbf181b48263385c096c0271b9a48643938707111612ac7654121804e37340dc81131da6468c7654101800e281c27380271b9a1cd485881011d86251c17a8d1c820307c40038a0701fe010c76482fb0c7903fe17b83031d86010c764406f87fe3b2a026c21b004e05fa024d1b70e35010e079915680773b2c92295c52345009e01d80431c2e009c9fc811b261d010e0218ecd009200cc08f8121009a3b442748ba8809b01346698049023a394476591b92ebd01360218ecd0092013423e80431d9a009c0ba85ff023e00cc00e802b0062312cb3a404d8092047c019801d005600c40218ecd18963f1a024cecb1da6001c024846108e612da024c1510076009c02684a719a60124a0c404d809a394476980270bba46443978ff30ff21bfc2bd8543031600ec84097af1abd0136026803b0dc65b84987404d809a05440218ecd004e001c2ff818300925bf2026c08302a201540218ecd1d9600ec00384f50422522c37280e11d9e160416d807f009a3a2c0c181f3009201d423d8ed109a603d4af6404d9d96009c2ee85f502ea3b444258cd2807f00fcbb84043804e4fe401d80431abe01346688e16809b0544003803b0086357c7c484411d96009c2b785cd0baa005c0968fcd1ca2064c7684043888200ec01385dd009a3b440218e170ade17342ea85f50dca3a2c0808e508087010c01380890b6201bc266404381fe3b3c26d800700761b846af8ecb0956010c20e8ed308ca10e48e540ff800e00ec3708d5f009a3b4422080270bba01bc70b80ff23a217d474581012ea23942080c3831ef501be7698ecb08ca00ec0b58cd321021be43dd92451daa1c7403740ff80763b4c765846523961f047f991911ca2023e08e930e809b3b4c76584650076009c2ee84d505a603acc16851080773b4c013803b1abe04c4765808f1da2076474581cf1ca207c42ee81b701ea08ac3a586fd2ebe334c3a787e5214a1d1c23785ff009a03fc0808fcf0a22128c767404d9d96023c768803b1abe076474581cf1ca207c401385dd036e03d4115874b0dfa5d7c66987490e661604b90804c820313642698ed702023b3a098cecb011e3b4401d8d5f03b23a2c0e78e5103e2009c2ee81b701ea08ac3a586fd2ebe334c3a787e50e8e128476985ff1ef211bc28884d91dae04067f486391d92477475f408f9d9600ec6af81d91d16073c72881f1004e06dc2ee808f19a600fc076822b0e961bf403580b388e63b4a047c03b1abe073c72881df036e009c003808f09d211ec0b58e170a4a04542ee84c11d9e3f3476a858509ba381a047c03b1abe077c0138fcd1b2d00ee01d8eca809b05ac70b403b80760394073810119a500ee769803b1c2e0134184806f9ca2009c2ee847321021bfc3a68f7b0e19013601d8e17036e009c0e581d11d160134766846500de12bc768816b19a61d9c7e68ed480df010c1b28308809b072c745803b1c2e010c0db80270bba0134250808f0e161d3411581f7026101360e58e8b008606dc01385dd009a023c382870b0f5e1d3411580bf03ee3b549d5982f1d9d013625784ab1da201bc767403b804e091c02181b7009a1f04385803b237a023c7668ed1094212ac7678fcf0b0201bc72881f904f501be27481b7000e4eac0e58ed51d161d9c2b28524809b06dc01385dd1fe61d348c88d011ca2072c745403b883a119402185dd23da49142228fe11da23b5405f84e31d9e17d476b8e8b24220acc8c18b9b1d85009e037846100763b2c0268027036e056425084c11abe010c1b28cd308f605ac7668e170166023c38487050e5213848c88c191da902ce037803b08c2009c0db8159094201342608d5f1d96010c1b28cd308f63b34769816b1c2e02cc07393bd1d161f040e58ff305690d9684080e523d5056601d83650099009e026803b000e009c26086e0804f009c669806f08fe00ea013cd5f004e0474728806f08c2420437c872502361892013c027261d01360268ed28263158c76a404d826205ac6698ecf007601bc23084791d9a0564767806f007611e476684db1d96001c098816b19a600fc029807f08c2020402681b703b2073c7458e5101da5dc43b381f10df23b543e484eb042a0f1e16d80e0809b0134013912502633b3c765803b00de11840038e1708f211fc7698ecd19a600fc1e381071fc2357c3e087c50dc23fcc38184a123225dc40988e511d161604102812c878f3b2c01f806f08c206dc6f98d5f03b2073c7458e5123725dc20acc1071abd030e3dd8725088a004c85d403b9d963b4c768806f08c200ec76a85df09ae175c74580c31c2e05ac669975f0ece1c0c0db87e505a6217a061c1f701ea135c2ef84690b9616040618e51022a4644876872f036e1f9416985108187047406182d3035e144410787e11c1a3b2439483c702b1030e0db81cf0186357a234c0f5101a1e843f1874f0a2211a468045d79da200ec76a84d71da6177c0b48e170bae080472886e30b02172c0ba880b19a61bf4baf45d79da205a470b91911fe61bfcbaf818b82ea334a01dc18b1d1605d4037818b1d16175c70b8ed119a65d7c37c87250f5e00ec15a418b80de062c70b85d782d65dda0c5ced11da6179407a806f08c2))) (q (ReplayFast.packedGroup 6 0x373401d8ecd1d96128c05f84a31d2100ee003808112223b5c10b84f501c20bd40844015a742357a009c0271b9a06fc009400fa41e1cbc3e291ca80173b2c03681b70076109c27780490016394400a8ed503fa009c6e68113001e357c76991a30e361c943989267032e385c2c0849f09823b443ad809080db003c6af8049008e005476a800b1ca23b4c0138dcd000e02942608ed11d9611bc2ef85470af6009c6e681130fe61fc483687252346499c0dc80a28077003c6af8049008e3b4c0138dcd000e3b3401d80a509421304768806d1d9500ee00a8ed51da63b340138dcd0016394408981b70075012600a8ed5001e357c2418cd301f602240778ed11d8613041974015804e37340078d5f1da6005425084c11da23b2c0248cd32ebe1bec3d98e911d9a02a62b18180809300540078d5f1d96130476884a11da6009c6e6804900da3b32051ce17012305bc7454049800e442200ac4f1004e37340058e510226003c6af8ed3000e3b2c00a80a9014e5b140db802119a6468c1ff849f0e3602bc2c091c0802b003c6af804f1d96009c6e6800b1ca2044c0078d5f1da6001c05281b723461c6c0248e8b03ba0052037c16f19a501260138dcd1da6002c728811323461c7c0f8875b1da2012410a804c802b06dc7288087004e001c22a83a50542005475f406d81223a4200ad1dd20aa3b22005c00f1abe021c003800b1daa13c42cc821101c200540db948b0362007409480a3126a24449c0401580de3b44769800f1abe002c76a84f10b323b2c23780271b9a151c0228211000e021c070806d1c2e04448d1871b0e461d8c3dd87b923da3b347e784a1086e00540728387039a3a2c2f28e0a81cb0b6c1c082ad053e3afa036c00b1daa003c6af80270e3a07340c2800f1abe002c76a871d039a3a2c0ea8599036a13c47658211000e021c070806f1da23b4c023806d0942039415690551351039623780271b9a151c022841b084e10dc76680bf8f6a1f84684406d801e357c769806f1da2002c76a871d039a3a2c2f285991d9611bc0138dcd0a8e5bac9d5841b10863b32005c06f1da2003c6af8ed3004e37342ef80bf01ca073474581f701ea08ac3a5872924ce385c1068ecb01ea177c0fb822b0e961c7c3a380870906009c6e6800708de468c004800b03960f1c03640e5817e003c6af848300de3b4404480471da6177c2dd80271b9a48542618ecb282e151c52885ff253605bc51c89e91c2e0c641238ec310a23b3205fc00f1abe120c0378ed101123b4c2ef84d7004e37340db921509423b2c022854708de02fc28887e10f6a10fa05fc06f1da2003c6af81b701ee42b4761408999a603c407d406f801e357c2418007098201bc76a80890b2602fc0db921527fe334c07d80ef01da3b0c745840505aa17e4a4b40bf8112166c003800f1abe01bc76a84c11da602fcb358205242a3a2c66987671d9502fe003800f1abe1304503951d0112001c0078d5f00de3b542608ed3010e120c0e6944d1d1607dc05f80e519a603b407d40e585b6011cb62803705660a8412784ff1d7e0a6cb1680fe817f17840138dcd0836109c7658ecd0a8e11944214089800e003c6af806f1daa13042738ed3004e37344e58fcf093e07347658ecd08363a2c2a384650f9d01be2608599042248944e58033004207547d380a724a23f34861400f9da6009c6e68007011201040078e8b01ce06fc0e880131daa01bc7288211140e3b2c2a380bf1c2e55fc2ee9420817f166438e8159036a0eac90f83f880df003c74581d11daa009c6e681bf0026013410a80490e3e0482024c74b0201003e241800f04023b546698ed3004e0124728806f002606dc38e818080df17d4a10404981ca009c6e681bd00dd003e76980271b9a001c00784271d96151c075847b1f8e077c0b78e17017e394402491c2817f021c10289b7017e40f415696b681d7003c76584ef0112009c6e68ed1002612bc0db81bd1ca208140b78e17035e03ac76a93ab0b320da42ed40eb81d6135c0c541af884e13bc7fb80bf291648c40d740bfa46e021c018801d0252312a007cecb1d9a3b4c05f816f1c2e009c6e68465048e003c15acfdb1da902fe7698461001e13ec76580bf04f705bc70b40bf9d9a10740138dcd0436323c123827b277a02fc90b87270f6610ea13dc54700821ef43e087b30fee10dc2bd84b32059091e9338ff52489003e7668ed3004e3734768801301d606dc0de8e5102de385c007827b1daa177c123427b8b3213c47f7400f89aa001c2ee82471daa16641d285f70be20e1c16d800f03fe1b241c88ec8848f135427087dd0fe21444942857e83a3120c10080271b9a0104769800701ce07dc0df85e12392004c11584a10e963b2c85292451d9a11ec0e841df804e3734769800703a23b2c2a384a1084e13bc7fb848303be3b5491885290bba08040b797651d15080666980e501f5077e2c080271b9a158c2cc8e171ca207e489c41d189de149207dced31d9e009c6e68cd3007a03ec76884750bbe01ac37f87f725723b2a0e5c7bb1d9e13bc2798ecd1dae1934bfd40fb9da6334c00384e701f6149c0138dcd007a001c25084c1097e357c765847306ca06dc0df81bd1d163944a4b840507e63b0c7648c430d9a3b5a07dccd30bba3b4c0138dcd007a3b2c23985472ee5004e7688ecb002611bc76940139da2) (q (ReplayFast.packedGroup 6 0x1ab4b9f93911fd62d7c198834b20b61e1c22d884920d23052096c83718290486bba8ba6821f1b647aa40458c9a55ca020cca10082000c6578cb322e232c2020c041008a3272085c5bf22590426360924f0f5a13ec1f7821b2e01041e2d89262820b199c998882d0ce63482081c56f2dd21874a2c41019c961b0207fc72d069d03ee09c89ac81ef16bc30040f58272375a078cf0921c903ae82c91fa81cf2f4ca8d8b8c81cb48b45a940c38d8e0e741d083472e7502fe7a18f3d08da33ba05ec69d2ae902ce2d8840a816341648879456815f063c15b40a9879e4f2a005c00b0147383c67740918552553a044c981059d0206590925080df1a443498b4a80db09d413182650356127401b406b86ee0bca034c52f06b9018e28e904c80ab1a644088614807f1b5c7d740279716009c59889b5007e316c43b805521b6302202ac05518663294567403f807e1914567805518660c64349881b10565d2431a8c4c80ab4c5401f404986fa001a01fcc73007e2f44bba8b8a807f31cc01f8c33009230241dd8e1a809b0f7486b88490f5a41e2024c0271662010e7ea83b512020f7201fc027166200fc92b8c08807f31cc8518b8a804f010c01f8c331046009c604404397a2191caa48b8a807f2b3c18a8b8b0057191c3498e98804f191c9ba8b8a802b0ef4aba4013862a0c4c53e4011805600c40b2400982ba5292003cecb1da6001c23080271b9a004c669803d0022002c76785470b2a11e476840078026334c76580b31d9600440048e8b00163b3c0038015094212ac6af803f094646bc768403f894209047984015804e37347658ed30a8e004c0c0815d2f76002c76780151daa137420f8cd3007a002474584370f621ee43d78703090a1d5c84085811ca250ac6af40158026004401380a880273b4c0098ed100163b3c0138dcd1d96011420f846f0946151c21b829d0f61004e0048e8b04f63b4c765801108f600540058ecf083e12ac0138dcd0a8e011421e80271b9a002474587b10e4a499c15a401180123a2c008816f1d9a334c009846d1da5004e0138dcd007e004c0058ecf1d9a002474581071fc2357c3e287032cca03bc0ed8ec2807f04140048e8b1da2004401f80f100dd00fe0058ecf1d9a3f843e2870300123a2c00880271b9a5994037401380123a2c008800b1d9e3b3421180271b9a001c0b78cd3007a3b4c085846d1abe1f343d98ecb1d221284a8e401180163b3c7668011007e3f842308013000e459a01fc00b1d9e108c26d8d328027385c766800b1d9e009c6e68cd3007a00fc0098fe0807f009c6e680111c2e04440058ecf1d9a108c26d84611a0a00fc76a920f22a61c9a01fc0091fb63a2a008c0271b9a385c0058ecf1d9a136c2508ecb0956357c0088cd326e601148e580138f821f147f987030292485a008c0271b9a04440058ecf09b600247458047242a44dc0db8e511da607e423291a301861c6a004c0091d95003e12d83488013004400780131abe002476885e300163b3c05e8e2a802300240078ed10bc603d40058ecf09ba009c6e684611d96011420f84a30a221f843da8ded1da5003e007800b1d9e3b2c20f800909ba07dc03f80271b9a3b4c2a3803f19a60044728804d041a01242328ecd1f8a3b4c765800b1d9e009c6e680090022394403f84dd03ee003c01f8cd3009a010c2c094db036a0eac10d9443243d01260048ed30016001c3e790b71d99010e76580091da6009c6e685470bc2010c3f8804908c215ea024ced300861fc40138dcd00163b3c0048ecb09ba151c2f0841f000e1dec2bd880908ca1f2c766848509d2452a021c00b1d9e0024403877a8023044c0dc85852346424c7c2400f801e086c0138184801f002c7678ecb083e00240138dcd001e118423d8ecd104a3b4a007c00f1c2e00448bd8ec28023001c17082dd05c63b2475f8ed7010a45e2007c00b1d9e3b2c0138dcd001248640088cd3025a357c9d080271b9a04440058ecf09ba118423d800f1d9900467f986ff0e521d2c05882db004e37347658045001207dc003806300d601a49b9846109d214a42ee8011045d00ee7de852080230f9418591f51d85002676a800b1d9e002426d8ecd0ac60132004cecb1da600241148cd31daa002c76784651d9a01246af8563026100260048ed700763b2476a821b004e001c036805500220b9c021837280ab3b5402c8ecd00aa040a036ced50436009c07a80e701e63b446af8ec30102043c021c21502fd004601d8ec91da607d40058ecf00fe42a43da80431d950026765803b1d920bbc0fa8ed300163b3c03f80271b9a151c01f8cd30022015400480591c2e3b340368d5f0092022425084a3242a3b4448d847b131502260058ecf083e009c6e68045086e1ec43db87af0e42121409f8581036e06e4a6d8e5080db12ac723401180163b3c03f8ed300763b240fa82ef007e334c0138dcd002201246af80e709565d9c388404988c24e82008c00b1d9e01fc769803b1d9207d4177803f19a6004407a80e71da2510c6af404380163b3c20f802708763732008c00b1d9e01fc0fa82ef007e334c20f80271b9a151c02290a90e2248bc38f87b521561d1c21b84a10956357c02392152d8a06dc159804323463b0c00892f32fca3afa01fc05308e603b4832803e8077086c01381852132004c6af8ed31da23b540058ecf004e) (ReplayFast.packedGroup 6 0x476411e808081e704b40799315155903ce09682470bba29fc0db95e32056269c5488abb0b7617341998e4527aa521c55e901901e621842978d010ffa0e0c2c4424784a62a440968c7f14fe238c55d812d04a62a443538243155a27941238abf044a04e4aee8aa1067e0dec0b1836f2516413c06c824d076a3a8431191d884a7094c55d8243155a27941238abf044a04b435285311fce4de42dd87a70ad61e340a8967314fd094e1218aad13ca091c55f822526f21e943bf899314fd091e1218aad13ca04b4af18a91248229fc19982471576264c6e1824f8efa1dfc7d187a51f0d091e53f8243155a04b4af1924115221b5c2d7942929aa4d2c10d877d0c023e8c9994243a62a04b653f8ac3025a089c55c4237867e01b4380422f8d1e437a096cac3025a29fc11783ad116e21dc4f28c8b157e548c55d8019025e436c81f8aa0845f29ac8438ac2825b2b0c7e98a7f1586435c556812d13ca431455088b707a104b643b8a6b158604b43238aad0d2e22dc86b89772ae608bc42484fb0c962a843d6955928760eaca8889a8845f2ab486b88490f5a0c1c09690f68457309418a8b248453191c3228b2510ee3122100c3ab0739077e0ef8bbb04022f0c113d0d710822b72100c6450d2618bc5e08201177e141c88c42019522080450c86450d2616cc3178bc10d3a193488c913109f616ec89442018c8a24a44928693269e206c3738bc31056218480a862f1782193488c94ab27b219a485c84fb0a1213f417085bb04060c645df916522561e745de96d90791077e548892b03be18bc5e0864d04022bd498a8bad27a63704b3342018d2646220efc1df1786435c41f88410efe28644958693069e04bc09c8bbd003241bc57a41df952221dc57a81dd862600aa0edc697037905a629886db269203dc0b4856a83972f741de8c3e8357406c5ef4197a12e009a024c01500922e5c98a8196809300540d58b9906f206ac5cc8015063e2a1c5a7826f009106ae0d5884520d106ae54381ab0262072c5cc8197172e062c9938b4e8357072c5cc8197172e00540c58b4f0d36207c0d69251045a192c543826f20d2576c41e86810f120d541da839312b9065e5cc818b169e06b448790d3107e1e4c0cb82750b7a0f44036849f0c6206aa0cbc13120762d3a0c5cb99002a06b492b818b032e2e5a0c5c015035a183434c818a83974c5400ac1cb169e1a7c00a81311262344c5b681db035a0acc1008f99052e18f432581dd023220e48f841d1831e5e54952401583b62e5c0d692510c9600545c1864503be41040e841df96da0ef40ef41fd920253aa00acb6d035a243c0e58b4f0d3e2a1c18c8b77002a1e94325879307a218f470a81308397076c5cb81cb03fa0742100cb6d0f261e9481a8a8683fb386c5b641dda9d621843c9858f03fa3e64431878d077a255c1ab9075044d076e5b681ad0566242434e81dd1732435c41f883d10921e4c7d187890f5a076c5a794eb290e192c32a8201026259c487b8f9912ae07dc07982e4840349440d641dd96da077475494ab03bf072c5a741dd83b6219437888630f1a2db40d6890f169e0ef431a8b79211a2e0c1e8813121fa2a1a0edcb6d150e4f4c0e5c1ad076a3f5468941bf8d4219340df41ad83962db40ed8b97035a2e64575869d0c9a453c0df83b51a2647cc5a741db835a07463178b98839706b498a8b98837f0ef48a741bd8d6620fc422876f0de206be7c98967233906b60d68b970d322bac3268f6d150d06b657586470d2e1acc41f88450fd21d84378863116f22a1c1898977052a5d2423a8471170604fc8e796aa83571a5c5bc86b3108a1bc40d58b83121a192c5a041ab969e243c1e8943b063e04c430e861b0bf5065e9a7890f0c8a2e0c2298193ac8a43920c5c6b3107e1e4c4af8131121e19145c1824304ca3d241318a0f17223b6c0c7833112c20e2c14b8ce8830314cc9239383188a073cb7b416f8d821e6c9489699254a171c1298d2e829f1b14361832a82931a4c3238854827f09748889382825b053c556412195522fac18c8b5f00222e9c0908c170c5e04b2098c0f5026218d460b4131802204fa093c139004d00460088c170c6a03d2008c01117d6049c5af80f512b619e43238645161630041319645222e099401b41278262049c9428c00824f06dc07a895512b2049c31888771d6a30545858699062a47bc377909f12ee07d4177864f1c4904c60978b5f0d2628c409c8149004d00465af8693002204c40978149a82e300432290de82632d7c8e78c010c8a19e2008cb5f004e04c41bb8011027228c411f904480230ddc07a8163030205fc6d6807108fe11f411b823f1bc637a46f28011035a064c6da413186ee1ab407a895b00a25914318886f261e34340b1904f19fe575c1a0916d12c103d6098802701ea305c5f98b5f2a4228c4a9981278c8a191c6008877161503d607a8b0b0c8e2aa41898131004e1a4474c40f58c5e05245548c15063205bc1f28131004e256c5af886f000e09bc5d386a7024e43940c58521026a21dc518930f01e9062e5fb818b1e2616942829167180212548f3418ba2f60b148248e7082df0dec5af90d9174d05963229118826305940988c16803316d400c416582922d7c3498bf7239e3004322881b10562aa40acc3192e91052698a8bea826304c409fcba72eea2d7a098c53112b6)))) (q (q (ReplayFast.packedGroup 6 0x2d603f819f000201e40b78d57241602dc05a41a380f601f44d28121004e19149528691235105be10d81a3000205bc0cfd421016905be2d683b103da01fc03c807700fa35b415280b90297051c01b40b9804237148b640b78b3201e403f807d000235b415085ad1d820ec44c740b58a72067c2d68001076201dc05a8a2d016e4e0205ac5ad1d8214e400081a300ee032ca3d849d0b5a0ec44c78147057e444c27f80b51fa102de9299207093618e47e882d8816b1a8c521409b865649a202dc94328f223da000c0a1056602b405a80b7017201ec03f807d000208b402d8979134a27040908645254a05bc3cc86752499016e03d807f00f201f42224001800216b402d809b014201ec03e8403012a052c21d82cd1cb910ee03d807d0a16141c4c48949254a1e6c43494ab0c6607020a5c0a10296141c1b9c3bb1291052e1d8807b27921af4737409b89761da204ac07b00fa25a44a18645249223da02dc001013602844d28645080616b402d897900ee01ec03e8121254a1e6c434886d0382127404a8f270ea216ec50191a7126d025603d807d054a321c360405b92f201dc03d807f1912168c2d085410a7e16ec0a592910241000602d8001033e025404d863b0c820a941b982be8003016c0e681cf01420acc0db807b00fe01e403e843b036a0004222c43f0fa249cc4b4894913421d94952443f80f601f485a843f12e64a944a9443fa03a10f603d807f250d00060568001016a02dc05c807b00fe25e44d289c1024219140b78691191a3214abf8c82887709d402dd4210136028402d82bf0936096c771405ba842028402d9421087306d47e786a51bfa15c48ea80dd2879016e050805b013601dc0d08dcf006d106eb82841a886f359c6d386111b29106e0c0841a883f070403d807900fa34f444b8fb50c7234ec6a7861108f2351220dc41f11ee233420d93f91205107e20f9608885b01e403e812c883f0eac4d385bb2bc601ec03e841f11aa108e46888cf0d3e591a20fc07b00fa52d420ec943123a56dc457441b8d22104603c807d025a191c7d844098f2e10163b9812c87b304b4aff91ee83034c5448b840511d201e403e8181074e258ca3c87970ee6364a0c0c3d9113a060436d807b00fe01e43648f910b5e271c4de92330ff6496a202c3d903021b6c1d68d0b137a331444e807b00fe01e44e39233100a1d141ffd25b122d0f664628180861351e448b418183020c2498a8917138e01ec03f92870ffe201480a879b28f2258c411951b127d0d0e49d947886134c544e94181a62a245c0c0889d00f601f41848877045a26acb1d89628613060444e891711d20c24465432b8fb24caa184c07b00f201f41e9893f2a4a52d44b14181922e01ec03c869303020c243608eab0e8a26f4194cda9038d0c2632388e883030ca44de818106121f42194c07b00f2496c39d8309a16a51e44b182a3a1c20aa20c0c9d300fe01e493989ab21c2060204ec5b92f72133c04e83f2853b48e443a41e1865601220d5ce8f16c505d61de8ea480175b848e7800b00b700d4151400ba53a005c8fc800b263a1b0cb7093f92056473c042905b08a20a74318830705420b14194817702da3b6420a400ba63a5b848e7853100160a8c40b400ba53a0d0c8fc86c322fa04bc29893f92dc240ac8e78085002e1144005817508fe05ac13c87150ada001c344869519960f6c184962f1a5a06aa005d3f9239e114494e95cd053a0d0c8fc86c322fa04bc29896e12056021400b848103c218241fc92fd05b212a41ec86392f0e5e6c3468f970d2a0c24b17800b00b50c2686e86b3107e1dfc1a780490c8a2d641848b848687021425242a3854a0f1a123c2470829052e01b894f054502169c883410686052c0428087006e109cb9f408582964e441a083430c82021401b939f08b2116c74b43f3810e44820a5c14b25390f1e31e85830c810e961a580488727012c24043879a223bac1468f34870726041cf437d81964452144cf0316c1097e7cb825f0512220a1bcc3c529350dbe29c8fa086cb350c75889b28153448c0544329875a0ca401692e30832395420840bf86263aca02dc0bf00b50cbe29b853521c90cae86781308643036418995ce8617432409843098d3a193430683090b7e4f6443087930ffa0c2c50d818f0a8a39fa185d735052e005c18343098c1a2f1c71c801710c21e4cb9a8297060f18f40168f01110d0bde67489d51b1a18f217ac50b27b90bce43b820685cf0c6480942e58d1e0b76161927885ab06448ca42d3a02a2104313834a859f191caa442b7878a56a215acf0d1d5d0aa698e806c821f1b5c0874089ad3e022214fc37b20890a7629a8ca8853714c4216427b8b621452129c3ab21f1047e08f930e80335b4400c40058cb20012126c6a92095091e204832084871914374423d8c8a5752096c64724bd03ce323935681b3090c55680f301b20ed4096837b25160cfc69b40f381e6090c55640f3a482036606c80f31521036606c8aa1025a4c54556824714fe1a4c63f86c30d8a0ff496a8ab9005e29aa079c0d9154204b498a8aad048e29fc34992d52a9229ac322802f157103660969315155a03645488a7f0d2622dc96a8a6b2a9219141e88ab881b303cc0969315048e1a941bd816306de5ac406c821b2de2328c1dc8ea081b329fc3498aad25aa29ac12388b701b2) (q (ReplayFast.packedGroup 6 0x5b4a05bc3bd126500ce01980b7029a0e640a5942106f65b220a5c07f00f2067c05b8033029a0e640a582ad016a00041d5807f03ae0734364814f06f63cfc74d83e71e21053603d8079029a0dec69f414d829a00cc19f86a7275a02dc1578077006e052c023972e829b052c01981a122d5052e01980b7055e01dc19f86a7275a56fc0a540b780660dec19f83ab0746068403e833f0d4e4eb403c8d6900ee013c01b82572d61026e019809b0d4e0dec05b409b8066000417480b500ee053404d802711c224dc3488fdf062a551a04dc19b119a235c349809a829b069479183ab0a660cf40a68cb50391066e03f807900fa066c323812d0eea1f6493987d511fd066e03c807d080902d6000803311aa25e405a897305d225a4324923b11ed02d64bc8001016a235205bc33f075601dc03d807f00f216b466e81a507ae0f547368d3f0746126c48f82af0eaa1e3a05ac8f700f601fc04ac14910064a1a019c12b012a00cc05a837b00f601fc03e8e6d1dee53ec1dd8f3e816b02543538033000201fc03c807d11a202d41da80b706f6360c77b81cd1f6a3a6c1b683e704c25a2478840b780f601fc03e88972222396a05ac07b00fe02d41bd8e6c816b01fc03e80b5220a53ec7798311115d02d603f837b1e7d0256019800100fe01e403e83db012a02d4468891d077a3bf46c483151e3e0bc488540b5800200cc04a807b00f201f495287970ee602dc09680b4816f16ec03d807d254a1e6440187970ee601fc21688e1250e595446e409580f601fc4a1897912420f1486387990f36200c4349287206e5a5c4b9403380f600cc2dd8095016e250c49090c721e2469a05bc001006616ec04a80b5016e107205ac07b00fa108a04ac0330b76000403d812b012a234446697810686086c09780b48257250c03d807d0255025600080951f6a00cca10807b03361e9418a83e9076a0dec5228e6304c25a220cdc079015b01f43b7812c812b01ec03e80950256250a04ac033284201ec03e8095015a0f6c48e83bd1cb102b603d807d06f6395a04ac5bb00f601f4b2383bb0d3a1a7c72c83db042e0f7c17f8e571c9e0d846f08e08806701f405680950066250c0b783db123a0ef477f416f86f63bea095d4b511ed00ce03e8095015a00cc03c8d71039e0734095829f07b624841e28efe8257000404a803300f201f40568d71039e073405a80b7877602da05ac07b00fa235446896470d3e0a7c4674095800201ec03e809511c2235446885bf254a23743cb87d724d2125c46b409580f201f404a8131128616fc4a9812d0eea1f649348497129102560008095016a16fc03d807d07121e5c3eb80b712e6125c05dd26912d102de03d807d07121e5c3b98079025902d60568033016e02ec05a81cf039a0a7a05dc0b702de02d205bc3bd223502d649083bb123902b60198001015a07540eb86c90c7202ea056c0010c7202b405a80791b4e367c33183271af902d605686390066139c25d80791b4e00047da819b016e148405a8528816f01e43198479086e0702056c001006602b409580b703370b5c319864d038102dea1e8639016e50f41fc86a5073502dea0780b6825704ac056800100660c9c000809529f601e40cd85df0cc635ea0cdc0790d9a362a095c0010c7200cc0ea81d70d9202ee35e81cd039e59e40bf96c5281e06d2056c0010c7200cc04a80bb039a12ec05685e30bc23e3a05dc001012a18e403c80bb1b42177c6d240bb80661a9403c8001012a18e405d8d5d136e08141fc943d281e06d42b540bb8c7201e42f08da4816b032ca0794f6815b3aec2ef8ebc806700cc31c800100f601e40568d4d1d1212ec741832d0cc639a2056c0ad00f601e405d84bb1a72352c2f080b48177000427384bb29b218cc20f40ad800201ec03c80ad1a9202d41968e65017639240ec8dbd123639f47408547084a0c544b740bb80f6178474040b580020252056c001012a178c28380b5015a25a42df940f12e502d646b940f0b7e2372056c07900fa0f62019c00100f601e403e917f1cc212ec72e8e5f0bbe00ca04ac07b00f201f4019c9790242238420492a4800304ac0008033112e01e403f807d1ada08b404a8d892cba289a04ac07f006601e40008095016a366a04ac12b012a08b40008033112e06d40d1807f00f233f46c4856f00fe01e444b81b51a6a01f46b68e37015a02ec03f80790c1a18a4bfb8d60816b068c05a412b812a08b40008033112e03747d3812b016f4acca4f4033834608b404a803301be037427983df058e124421c4033834608b404a8001033602dc1d8917f2c4a0cac9bd911d00650cae21c917e80673e9c019811d21d2492c24f40b7800245fc11683b1016e441416c40b78002068c05b419b8d4a08b404a8639033649d416392b3287a1a32163c1a3000201ec03c832a8337068c116863900020ec403d8079058e16e4b5c819b065735346a786cd1a81066e1d8943b09fe000403b8205033650cc0288036858f068c11680951f9e10e40008dc88347025400086a503460374108820b042a225c60782c68347025411680011f061a9444b92b30b2e1a320cfc37b1b0505be03c807d06f635a205bc07900fa35cc6b886cd1ad502d63668d98812b100c43b902b0b5a00041d8807b00f201f404a81a3016a07a469e96b91a820dcc44b807b00f2141c24d8e671a91) (ReplayFast.packedGroup 6 0x1dfc3b78077016e2364481951b28f224bc11b894c816f01e403e979c8067000401986b30d2e0002050d4791205016e3fe879300f601fc02180a128f2016a050c7fd0f262534a3c8042813701ec03c887924b624ba02dd23312a5010e03d807f00b500ce0218033016e20fc1d6883d1f461f4c03b809b0c9602ec47782b711e608b405a83d111fe028431888fc817702dc41f80bb0efe01dc1e8806d2af21c0205dc79328f21dfca8d891c816b0a9c1e88306813702dc41f8793025620fc05a879328f21f4c39e807b00f2191404d80bb24b6071c0979251129200644a6412b80f601f44779251071a23ca04dd251013502ee928887e816f02dc467883f0efe546c46640b78c8e02d6805800080b7240c91989048067010c41f876f00f201f402d88a9016a00cc46640b5907e1ff43e9807b00fe01e405a804924e64a1c47f82f3120902d61d680010db63ebc94288fe80b720fc411879328f21dbc45780b511a2191c02d40b5816a19340e086ab0f2651e43fe87d30e7a01dc03d807f00f2026c43f925b129a342c4858131250e254a05ac79328f222bc00087d30e7a01ec03c8ced11a2026c43f925b010a253204dc877118a2524934813080b701e403e82bc8087010c46a864700f201f404a883f0ede0b02021c05b0002010c0954095a1ae000202dc8f7124201e403e805b11aa191c16187710581016e490800100ee0b0c3ca805b1b820b944b440338c8e0af2000c033030222c4019818111ee0004490809b11aa01e41e94001812a000403d8079016a071c09781c504360a7a05ac181006623dc3a18181013600cc0a488d48067026c01988a50002026c01980b7016a238205bc0950066026caf188cf114a0c6404a88370c5e0702019c00100f201f401980b7044a230405d84050e8102ee000807b00f202ec45d925b115102ee000807b00f255449a440b7862a0004ab3807b00f21cf40e2403380660c4403c807d05721dcc3d480b704ee23ba05bc0010136025403c807d025a1dd43a192390066578c0d64001800221d40008181110a1a4c04d841110e502d691c82250e861eac9f7409b816e026c04a818100f601fc05a80bb12f227040a58027029a1cfc39d878d203a162c2c6946b0b7619ec34186a5010a15ac49b815124dd053605b80bb013602d40a5802700f601e40e3812f029a51ac2aa414d816e02ec05a807b00f2026c0e3812f00921a4c0a58027203a006407489a48297270403d807f00f248cc402874524b6012205dc0b50136060403d807f00f2052c4b980bb246620143a2925b11ed052e05a807b00fe01e403e814d029605bc1dd92a503a21e643c9852d0e861e940e3812f0aa640d445d416f812a1b5c00080170d923ebc2d7894d054e18bc183414b829a01ec03f86912466201480e8745002e03a40a5414d812a1b5c04d807b00f222f40a689af02de16c44d086451d5624120b7c09b24c6254c48281390685053604d80950dae16bc931862f12a6490c0e0414b812a01ec03c803f0296496c47f414b812a1b5c364803f0b5e267a05dc0950dae06040a5896e816b000405b8895029a200c05d80b4829b025436b809b0002223c03d807f246622340a5c5af081502d60008879030222143cc886703fa02d205dd5e3012902de04d80950002060403d807f00fa177405b8885111e005c94385bf0296201443c879b016a0cfc15389350c7e05ba05bc09b00f601fc0c080b724721cec80e9287120a10fc39f90150136000403b90db00ee546c11b8932816f026c0c0807b00fe01e447b8973250e200440287d70e8a496c0e3896f025e505c05d409b812a00040cd814d030202dc4b492690c8a1f5c04d414d80f601f405b814d24721cec85a92a50e821f5c04a800100fe01e4939814f033718bc45f414f855225220a6c2a3000221d400080b710fe02d43cd88690a72025435287970fae1e5480a807700fe01e40a686c310da49cc0e088890996124cb7b868d0ad25e7a0a6c095000231fca8d8878816f0254000818100f601e405b888512f21b5c2d39263128623dca3c87990e86496c194896e816f0a8c04a80b7031a04c205bc07b00fa4a943c987a5077602540c69035118102d6000818100f601f443f92a51109028603f807924e1026e3ea88f6812b02540c089830002227403d807900fa026c4748647025a1dd43b98743038e04bc923854f1379026e04a818113060a8c4b183090f26348c4654095800222740c0898300f601e44e380952472274c0e3812f01364d244de409b8002227403d807907fe025603d807f0e76407491989bd087a4fe44e940018002026c4e381811306025447480a10eda407403d807f082219d42c640a1800202544748181085a260a04ac22d000206044c1807f00f2258c1848799100602d44e383bb012a26ac0508497281e362467e8896812b000404a8309216a4fe44de869101d102d604a800100f601fc91993f91379025600089d3122e026c4e3843d100a1e6c04a947912c502560008095045a23a204dc18100020254474809b0806258a04dc001122e01ec03e94b4812b000448b80010302260c019c693082100060c0841b006602d4000809511c224dc02483bd06663e044604095800202d404d8033012a23744998905016e0ccc7c088bc812b052c03d807f119e0254477414b877a01ec03f928721aa))) (q (ReplayFast.packedGroup 6 0xed47ea90f4834721b4725886881e342ac881407b80f6421c03d822b045203c434b80d921ae21243d6883f0efe0d2c0d1833110462c442b08269a06a09a445a422b845203c403d81fd84ca435c41f877f263a098c20440f180f608a457186372c8a099486b8841263a1a3c13190e510a6116c078849503f908a603d81df21a63edc41e8fa3107e1e4c420807b0d1e5dd4571822916ae40e415b4229a63a0f440fed27916e501ee5be8283149208a403d937517f501ee1418a49045a07f41158b250506292411481fd184a1a4c360937525aa3ecc3c38bfb076a0a5c03d834a85070a0c0fe8c25194a0362141cbfb05061a4c0fe8c2501b20b5458f8c5885ab0b545928283133a099413188c70aa2314216ac0d903fa309418a802a850710443238b2483fb0a0c5fd81fd164a191c9ba8b7c850707f45928647083d07f620e828318b20b545fd8a49271a45d42d781fc85ab0a0c62c8b7d083a29243498d0b18a25b6480a927922ea3122141c41d14922df41418c510272105c5fd82d5264a315420d86450a7217649498c48882f2df420888232b662f0a141cb7d0d2602145e1828317f610443ed4283810a2f0c2ee8b7d083a29243498381130e315416e84170b520994624828304c63b8220ec41d17f608a420fcb7d0d26208c3ed8bc2883b2df41149374882f2fec5be8a49082e106e29c864518925bdcbcf95031e91105e19a90231b8604bc9238c508823267432283d118910ffe357837f000e0ffc19443099b0a0c2419481bd15be09bc531440b8d5e18da204c34b0662214a1ebc5e707ae47da202c64516fd095e2bb825688070f4402143ff85825dd450b8bb7027212b21fcd509204254ca1ecd06f15cd0f5e2808f5c874b3a1406c439b8c8a26ea1c6d3a122f65ce20f1c1e3256656ba1b9d10f078d07b60f4939d03d90db6185804886cf2b948648f7e868731b433b433da0f63c92196d3392ae90cae02490c902410ca61548a7c86432d4c1378a8a83bf077c5a343178d1e1adc41f82f3200a2e12184d08715d90b963249548858f546c92c90fa857b098c19f979104ca214a14ec29d184e19140e0934f186d0a7614e81c1186e2da44b883d121462f9a14ecb15038230dc86b883f108a1dbc3788ab10297052c8fe41c1838218bc61a41c18c9a183416382bd038230dc1728c9b04fa2da414e8be712e20c2443e8c2710ee099445f8163209e4c3c4b0817f2dd23a1ca1d4309abc60b1a172c2c703820dec61b42bd962a0a745f38ab123fa0af4415429d853a2c5455891d7230d0b861d594f0853b0b1c19f81c1186e1a9c4b8829c83830b1c1a8896b21ae0f7442283b50de20b941c0833f038224d458a41c1a9be080c32380452ae20b8418b84d703820f22172cbe721462da2163c2e5186a0b1c60e8309184e191484686f10faa2da2184c2e5186a0c2458a8bb1156246c45b4430992e20f441728c3517622f9c1bc8ab085d30eac4d442e596d218bc61b977517610b1e1608635186d0b065d8977516d10af63bf90c916d10aee32393748573408c34188e68553384c5a2429f9782291c5bd8c4f18ae530461141b58d5e06d4b58429d87520a9c2de827507a254c48ea42938c8a4c5a13bd0d710921eb4542831921ee3f545ae42578af2009a0e0c41703810806323822e83fb31445be8c4902721914ad9882303bd0006000925483b3000483e41d780021ce2086c0010219054e000815283ab000484141d1800241da0e6c00122c9071e0008710838b000485441c180021c5a0dac1b50c4609e465b41b583822c9432386ab1046036419383210c5e30940e2864b1992191c7c982bb0ee20ed43af81b4838b103478c83b506ce518a0e0c82301b20c8441190d7107e2114424876f0ec21eb40e083b5206a0f74588814b8c96052c31e41c18d5606d6a318269051d068e57190a31609067e2d385cd20e1066e349850b03030c4cb95416f965e27f409c8944829f1acc41f877f219228bc0958c06829b0c54560414b852e417a0a4d77515f504b6ae595bb162d04ae09c978881ab48dc7968eae8177005c05a40b78c8e08949ef40ad8196196c22f85251dde17ca050c4810c6d026e5ed8ad723622cea04ac049236a0e9203fd163151501f634f949480f70cc410040798d221b02036cb871426022c57740338b861954a30401580ae014c1494001800220fc04a4001812a01b4000873d00660f949fc801520560a72036c06d0f2651e4000877f2a36021448e4077929e400401b406d80021dfc019834f025e0d2c341806d0ede01e403e924700ee2374b3088bc80ef1ff403d807f0b1901b63bf800100b70d3c1a5812f06620064021c2a90e0100063c980770002010c02d899f01420f444a6405b800201fc03d87fd2466010c3c9805b11fe2684a3c814e80b721dc03b83d1040e016a021c09b008601b204dc76f006601e403e88d905720c4445d406d91ae233403f807b0ffa48cc46e87930e7a01e4a3c925b11a20ba4439404380f202b4019400190921eb405d800100fe01ec3fe92330f261dfc3b7873d006601e405b88dd119a546ca3c925b069e233c46880d510e5000625087930efe1cf400080432a3651e404d822d1239010e3fe8793006601dc03e88ef00863e6403688f2800312840008793006601dc03d807d046e4a944794001844e000205dc4a10f26) (q (ReplayFast.packedGroup 6 0x2a9c01f83190a16447c2b98e21180d0366349822501b2206c3d28449154d0486024814f0312048461c8a570346431463b90d70c5e31e20c4c18907ea06cc56a80492a36053c61c877f0f4a3cbc81a41b383660fd4163814f0822106c1678b170c5e02ea20dc333044a0ef43c04411829e2dac204ca85077a526c3178b9287eb0b1c0d98189029e2d345d98bd7152e11243d287a90efe1bc41fa94cf179d0fd631a805b007e561c57d42c7836606240a783f5058e2d345d98bd717b6548c2248bcf0f4a3ad43bf864700b62bea163c3f503660b1c0a7840918721a1c0244409a1a621243d6814f2eea11245b542c787ea053c0d98c3d172a31e4112831908920b1ca6087a5167631bc3bf805a87eb06cc0c4814f07ea2dac61e977517650fd654b8ad715aa0b561de82251a2906ce0a78a3b0312287c506868713d506260c482d514b6295c0d98fd513fa27ac5068635033600fa0d9c3b505aa2834349814f147606cc96a89fc836722440d942d5829e062419f82d507ea25d42018b1687eb062416a83f5166e270c0d943f583120b5419f83f52f22100a1fac225167647cc1da81170c5e2ce216ac14f05aa2e540248b6b044a47bc3d486f10c6a561c01f42d5829e1a4c1fa8647103620ac16a8c390c6a00fc0cd8ab285ab191c05b82d52aed0fd661e80b718f1062615e818883670cfc2014189829e1a3c0c48a0d00922ba405b8b6a8313421c59b89fd2a46554c597414f83124c540d9814f21ae20fc3bf808507ea012452b80272db2208c09843f580d6062219dd31d0a620fd20a7c18910460cec0c48085262a06cc34b814e86774c540d9818921ae210489e890724f241bc5c08ae92c8a099419d803f222e439219dd6450d2e118482886370b76098c0b1824c836706cc5ca840918260cd419d83ad14b627240c48377124e31bc6e1864522ea318a0d9cc79172a102460983350676296c0c48351010a1ab463781392db2370c3be86451f46318cb228265208e06cc1bb81631b5a36d484587270f96106cb7a84110912192c6f3841d89fe0fca20dc69d26720a142b984178c6200fa208c3770da25bd41da848920a60fcc6f344099046062219dcb3b0c8e44f43739015172a062486488231825062698a8189172a2f6c89e833b16760e1632387da86774c540c4833b18c619145ca8bdb066644f49b6433ba62a06245ed8a5b172a006434f833a803304bc09c801918dd0cee98a8189172a2f6c19989c907a2304c1e2833b052e18f4325955a86770f148128b94831310240c486970822241c5a68b8906aa45d4024857507a21adc5ae883f06760f143c9905d12ce0e12208c69706aa10240c48697263a0f440a7440983121a5c7108355a1ba19145c09775178d06260c48647262a44f4a53418983122ba457d89fd12822cba170c6470c8a2c9a0c4c18905c200fc1aa977500922ba432386df080318c45c943558d2e390457d42e18d2e0b84bba8bd715f615e4ad542e1809237e4574418985c200fc0c48a0d2eea287a170c5af239e156420085170161062698a913d05c22bec8e7864703122f1a170d315227a5dd45748647239e2e040c4c50503120a1a14fc3c506a90a0e5ff87e718c108ae30c86170d9a273210ec031055e0d14801825d2a150426237803e81eb0a84b4682d881b30eec8b9407b876a061c376403f80f64c54115807b01ea00fc61180d9077a0422086c5b305c1036601f80f500f60364084d5e31781036601f8c2301b2313c141899701ea177403d86af0d3e04245238139132653543be87850efe08747d187ed0f4a063436986d107d2314c2e3933b021a1fd42bf4109850603d403d89a70b7657aa06cc07b01ea16bc141803f0d26036418c81dd02122c8c3228e21188d0a0e01f822b16f503d607a828300f6238c63f4283807e08ac62780f516f62dd406c82831646191c15d83131f66231c5fc8297148e0eacaa7802c8507098c06c807b01ea0dec01f822b16f64c54b3d8c23067e32945fc40f581ea08ae317807a83bf3c5c330953e81eb00fc5e080f503be00fc03d86d916f600fc5e08c23077a313c34892d5164655243228c4710ee036418c829e81eb01ec98a803f178203d40efd1cf188e1914aa48b7a81eb00fc5e08c23077a315c627869125aa2c8c06c83191f920a7caf5906b19bd00fe141860d03be191406c822b045200fc43b8c1b24862fc201fc28303be0364115860d0452102432280f5002e00fa07ac60d082203d49e9441198362f8c51a8f49183e02bc8e78c1c81eb177430683bb14522fc49f78f490f4638cc5fa403f80f610449e983bb01ea00fc5f8441180f6308401f8c1a88132d9487a93d284534c741d4822d0169077e115864d0d3a08a4349905704521a4c0ef864d0d3a0a0c1da8409159a44c42dd85bf08220eeca468bf48823523460f4409926a0cc49b8422981b20a0c30682291f91077e115864d0d3a0a0c306807b01b21024b8280bb03be104411441df81b22b34a4d81de882301ec34990572bc62b3205dd31d0175102606c822b0c9a308418c937700910a0e306807b05061a7432680d9230e47f406a88291f461b3c2dd94e316e90a0e14180d900f619341f2860d06324f4c19383b5077a0eec57a8b050d4e0deca3183011e310b5632695b8850708ac5b28b110d26461c06c422ba62a01ea114cb6527a6) (ReplayFast.packedGroup 6 0xfcaf180490a162e042908c950d090046008809b83be5522008c0110d26000400c809b15f621dc5e38645103620ac31a803f02b22a5a04dc0010032191c04d9617134e18bc27d85bb2e622f6204dc00117ae18d401f819b152d004600095e30022026c046803f003221dc0958c5f0d262b5418c86848257023401f801910ee1484660800106f6006443b80010c5e08a40958c6110fa3042095c69307ca19348c68f5b0c8a5bec56383191e25026e1f28b37000200641bd902b025a0c9c2128f1480b71a4c8c3401180b60042046c6350001004632383150d26000431a862f007e02341da809b077600440cd8aa68137000431a803f0c5e006413e95452c7a1af47de91a5249d023632383151f361034285864d18ed016eaf1800080470c44349914c8003016c0008023152e1a6c9948a848047016c0008023011a2ecc869883f0efe008ca8d8b6a811b0c6402d80010032435c41f884510921dbc37887ad21ee02345d2822d035e2bea046c31920fe016a000c0190002016c86b883f0efe08b4046802316d643245f4408d80b6435c41f877f01360c64046409b950a4324553408d80b6435c42487ad07d20ed400c887704ee016c86b883f0efe0d2c864867d1df22ffa000c05b21ae21243d6883f0efe008c096812b162e29c49f783e9076a000400c821b15d20d2c864833116120eac1ce82af213a099a000c05b21ae21243d68023162e0fa49f781f511b621143788761003206dc59382e105ce19bc334829509fa0bbc0004023811a026c2008022811b026c542805b0c9a026c04686971eda2ba204dc12b00b6023404d81488047026c00c88c5011a016c011812b02932c2441181488257421c02d4023807e016c00c9205035a2a140118ae88137016c046809b21ae2114378883f0ede2a140a58ae88137428c02d408d80b6006443b82b30d2e06dc11688c521ae20fc422883d108e1f4c3788fa31032026c09590a312a22ffc09886452172141c80988272dea192c329864d063618ec6088631090600fc25c9089086602342e28707038d04ae42286f1003221dc0248b810a0e209c3229571172618c401f84312c01026e02d8a8521462a9a030d0d7107e1e4c81d405b80c200641168b951826016c43e8c6280c3026c609801902562314030412b9676016c3218c6318f244f441a86f104862b5a090d02b0031026e59d809b227a016c631803f0a0a060456b409b8c62016c058829716760a1489e8b95029a30f4411809a816319041e38499004202c202dc01910ee2cec32389c900b618c456b82850a360484189864d0cd220ac416877f0ebe0a3c74f81b1182643245ca405b803221dc59d89c9221a04ac609805b02de30f436e806303622f6c4ec8b9483630eac19f8c97073a336c156819d01c105be00c812b18260eac01f88771676191c645882318f22f6c5ca850b15ae0c4c68f951a825700fc00c8877167604ac1d78c8b18f2142c5ca864715ae0c4c68f90c88257006443b8061967601845ca41218a264572030cc3d062a31aa02dcfbd003304840308a5b02de00640d88061024204ac52d816f00321a4c0d986c11c96304c373901518c6016c59d831507950876282803e836704840308a5b02de00648e781b1918e31ba0c4c6c50439018603095e3031205bc34980190362206c415862f1ffe2f620d8c12b00c2578c670818982de0064aa4416f825604840308b952bc6053e2048b4c8257053c559814f00c2048461e95e317662dac36b862f187646c458b8333147600641bc8dc317d20a742d792628033018400c812b2bc6053c317812d0c8e2bec58b8837167104ae0908647167500660908061029e04ac36b8a5b187a2e544e4864518c60f4400c8c13219e0eec3bf87a5206a2b5a095c12100c204ac083816f0c8a318a0b7c12b0752053c3178e35016904ae0908061029e04ac61e8be92bc62ecc3178ab306f230ea095c12b0242018432280b318c504ae0308645025602cc563412b80c218bcaf1831902560a0c5e3412b81660182090c16f024206cc86b908713fa06c41da83bb1faa28ba090c1b321ae21040c481210d1e431409589b1180e0cfc201906f165d04ae095818883670624090814f147604ac14e416f831204840a7816f14760b044a08bb282df062409081b302de287c5e78afb0c8e231a0b7c18902425524199864702dd06ce0a7931d0d2e06cc1de83bb174a37041aa41b38d6606c6347883f107a212440d8fa30f5a41e46a34189829e2dac483934f0c8e01343228ae907762e041e88b5c82431a5c0a7812116d61acc41f88450ede1bc40c48e21035e2ba20c4c69702421acc420868f24f22e02090c1211c420484131822700c2268c4cc4121a39e0b841174061824201840a78b6b1476062461e9523053a1a5c0a78ef9239e30a20c4c14f031201840908be9147642f45b586a505762c5c31a803f0a1621f461491cf04ca070482381390ae638046f5888105ae3f7435e81b106ca131436440d99a362072030c12101b22834112818916ba0eec0308d151729018606c8a0d03122d74090922707761ea43788a0d044a2a1431a803f0a16561c03082e715d215cc5c08e2117110366090818901b228bc65289ea81b3089406c82c718260b54a918ba5010a301a06cc693016e089406c864503660b1e19a83bb0f0106ce5848bff0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c00c85b1000a133442c86390692539c6b290708033096412586db007e06cc31d801910b24b8406f86010b9a127a00cc6db118a177436385a7082a3e9424f87bf2dd6017c26888ad00ba339c2358cd900ae4bd416f80188367092c36d861d0c360bf49e583b51f51067e82c80ad0c7a19047dc865b0366067c24f41b384961b6c98e8c8b089607d2056c63102b200fc00981b30aee435c42487ad108a1d84357837f03c202b431e861d19aa32dc14a93a103fa4782056c159007e004c2bb90d710921eb4357837f04b244440fe910f1062478402580ad19ad07f60ac803f0aee0b0400986af09523b9c81a41e1807e0c9c16281e105a219020d9c6af06fe004c318803f063e06cca5d87592cfd0786b469445196d076e1fc8ae483b340cc1b6408da66a41644c6404d80160562009c04d011a0a8c046804d002605be00085bf21824942093c5750d6e211c40c883f0ffa1fa41e140f38b5a0694048408da69e29b49a7804d0026177486b91cf0c8e02348c78000809b049c02680f302de535c026801313c2548c552416f824e013471f9560824f01340098579007e049c11791cf001629b2093c0130aea049c02640f3809a004c81580f30aea049a079c0f310ee1adc9ab883f0efe013432390c914cd03ce009902b009a03cc2ba8aa510fa2b12079c04d0d6e20fc3bf90c915461914a99404d809a473c0794121a066275c00040f3a50a2a02026c0130bba36bc34b804d05262a02026c04d13ba004c2ee8daf10ee03cc531404d94f62a0c0098575009a4d5c3228a810c6200fc285900918e216ec030cd2900010136544869921ba19145408a830d321acc41f87fd0c8e004c53190e700730bcc000401380260214030803921ae20fc3bf88410d1e04840b7978914f62a0c6a9927920de2a045319175009905be00990d7107e00e40b789dd2a86191c0fe89da82df00e400990d7107e1dfc03081210d1e05bc53d881b00d6013653e83bb009905be0308139024f428c5524121809227b409381e080c301848e7806121ae2104347812124f22a02090d0d7107e1dfc420868f069e04bc93c8ac91172154c1978a6d1035018601c90d710821a3c030812110e21b9c32383d113b5048601c89dd044e279a030c01300c24c7411b8faa80c3018498e83d10242435c41f877f04020d3c09c8a6e80c3208c009403980722314030822d00c221dc86b88410d1e49e454090a31545048653e81db14c501860308faa81230eac3a991a080c300e400980610756048428c95590c62099c88780908243004c01c8061067e0eac00d840b271e5914b56824102c64274387803706ea018c64b4091812200b2030c68f21ae2104373864714d2455402640398d5e012401c80612b3a428c098406180c229cc0248ac90c9208ba030c03921ae20fc3bf822d065500e6009804921ae20fc3bf88230615004e009803914f2018453d4039a12a329a009c12100261a3c01c804911862a64161927907a22b2201cd17502de00e2090c01302420e9c6458faa82df089c540977515250486347804914e60e1454c4039950229e434d88ab2376588c54192510176192c3188039007d004e0ec80130d5e0dfc0908a7902de428c546416fa63a0f441138a9282430acc1de909101360c7c003883907ba192c176816e80270764090801314f22a6453289df0c8e0bd49fc8a9485eb04e433c40138d1e5dd453180130c8e551a090c12103b329f4bba8a8e8243076434b812083b3076453180130c8e1a3caa341d9836e0b0c43187a7077a54fca4394eb2b020fac18e830f09ca07dc45081d884bb300c8648b84813336cc000401d854a0972008c01d092e1d440088f690132123a170c64b05c10bbe2ce800085db1a6c7cc94690f290b86a07800085ab10c401f42c78f5a01e214cd3cf00010a0e3d287a30ffa3e8c6b7427785c60bb4147418d831a000211ec3190479090e349882e847b578481a42398532120401f41f592f630c20e3c62b0bd5070664b9010837b0cfc0214185830a1abc01f9127037a3d3423186371ea218842af95010d1906f6b47835a836745ec357803f21323d3431b8f5708c63d4430e86f4830b00fc67b92e703665a3c056c03f196e13a46ce8185048208e42fc879f263a42f44bd8017055a02b431e41b3807e32dc67b92e709d21adca6c883f030a04bc98241a79f4a03520cdc431047905be9288a7a82b30564025816f04ce4c7446486af0c6e3874b708fd723a505be12c803502b218f40b783c70b6a45220b7c25b0d5e14ccbe5863682b3473c9fc86af007e148414c96e11f4a18da0a7c5b110b105362d58000825b06b4a8d8197144104ae8388ae082432a3c0de8a64811b29bc0348a72803307dc0ec40118ba2069c19e4001825a0044000812b176600640468c39134e585c31785bb09f61a7c61d970522ee191c58b408d825a004400c85dd011a04842908877162e00fc559819b16d50486046803f000204b40088121038215cc285812b17662acc3178c3b04de052618f8ee8825b4c54000412b80024c5400880012bc630e41bd812b18761a9c046803f0032142c8158163038215cc17a864d1eae16ec0818f5e825718bc0004011802200040a78011011a00fc00095e30092142c1bd83e500322a1418c812b10ee2ba419386471922493a095c01100022a1418c837b011a) (q (ReplayFast.packedGroup 6 0x16486b883f0f2621043479645002e3b6c872833101820c1c93c829716b258dc5b340c1a22e18da02cc01900b2361400a8013024e000409580bb05122d645b08b4320d20304422883d0ec2207c37887890522537c18d830d211a040a095c059003236140958012824f016400c8d850026049c095c12b1df22e12095d3271df22d22093c0150546006402c945b00261abc1448b5916c2001c834837f108a0eb43788f9101ff486c024405980b2005400c88be80b3473c00a801900261abc98e831f00b245d41e8837f21ae001c42483ff05121eb447640598002473c00c804900b22844505806920d1016602491cf000200540b781270032004c5a58b5b264e2e3202ad51b219203fa00ac05502a600541f280130032435c42286f1107e1dbc420868f1e92473c00083d9029601a457681ad29be16c42dd812a80ab054c00a83e50026006486b88450de2207c3b0883f0efe1dbc7a480012146052cbba834b0d02015457f88231619015684894df0c9a184c10185c700aa016413683c90f3a073418d8295227e19b20a9c697002a004c86b88450de220fc3b7901f2146052cbba8ef9160e208c57b40158026006486b883f0ede2114378814b10921eb49a78645002a419c47d89f927de0c64a6f864d0892086c2dd866d165204fe27d85fe802b4d3c32280130032435c41f876f108a1bc40a5877f1e9200048e7812d08c21324241801515c22c54a6789f6802b21243d688450ec220fc3fe8013003240d49f78319077e005414a80ed027e193436691f7166504fe41e8fa3108a1bc4a30973d0cda171c0a9918a825b1abc00c863682430c4c18c8b1a8207171c11585c92281038ead380df86322bca060c26f21fe41a205cd559226a0ba2028d31d0196036c156903c80831a342de82752cd20ea413a82a72a61006698e80192c8a18c402080512d5a5a4c87283c71f4a09648878831009653b40b1974704721e7c0be40518082006498e868b00a22584046c45b2555014619f90d7107e1dfc347826506ce206a020c0190082023400f8265009e012c0288fe3012a1a2c69840958d564c7434680950a3a1aac0b3855f12f640f459082ad0c59025628e8005263a18c435580952eaa0a04311844712f5025698e81c10c7a2444081408d80320104b22931d011a0d044b083f31b89023698e86310b624524355868d18960964155863d0c3a08e44bd81672cbe0dd2020c0190082023413280952d260cfc056d0d7107e1dfc1b3895e812b0104046804b04ca008400f80190c621aac0008fa5078e0254aa982fd0c590256290803f1ce2435c41f87e900260ddc1938ce723c241cc0348319185502360208019012a41640468372812b4c74318803f21ae211c40c883f0efe591415e808504c643941b682572276116c82192a080830064b22804104ca017430e826300cb591498e803707e64e7a02ec41d0c75010600c80050c621aac02081b52332187c827963f02c61a2ca2497151bfa187431e4041803218c401f805d04ae435c41f877f0d560104345833f12960764000404180ca006402e83772d2600040208005263a18c401f86af2b3a0254850862304f208e204ac25721ae21143b0883f0fd21dfc00983b5192e038ca61942307ba009c0248197112617242e3827704423e2c21a842f069604cc19b81d480cb0064b4980010d561a3429690d7107e1dfc1ae836c80830064b228631000a14a402080cb29b2608435580650c3a18f412c92e110620cfc346855f02f9019600c8631027e3f2ca76405d85360cea020d31d08a6439200cc0130d5e0c7c318803f02b2006412b804106fe0614024850b224e0174090852080bb39c4aaa861d0b4a056c31e4041803218c401f815904ae1adc41f877f263a010402e8065040e0f4400090330129019602e804104ca098c15983e50032004c318803f02b2095c35b8847103221143e3883f0efe0c7c29080ad0882188430e81a719ca411c31e92511eca444416280950252142c23b85e70bda019410d81f711ca148c6b1828d1af102b600c86310a42010413282630d52339411c93a122f612a4004c0090691017e4518e0080bb01041d6826504c608b411f805d22220b1402f80dd2e8e39ac15f80c10d8607b202fc041003201741509111047e0eb402f86a900820174888823f045a09941318ce5069208c40f1405f84ca098c98e85ad057e45140f490e5284202e202ec877045a4c7431e86411f72587c32d861b210a28b424f4041803218c401f815904ae1adc41f87fd0082001409f800100ba08fc80785b9221e099c8a4863d0c82096c155861d09065f2c29685870b1a16ec0c3971f122a12ec0b0821907e239c202ec631007e056400c8041027e000434b90e304ae1adc41f877f025901063188159003200fc12b81db26ad006631880ad118a0064b46917b215a01040cf920325c23f8c42c85a71f4a08e2020d17b0db645d47fc82c50b4e18f47d283230471006618f863102b2004c056824b0db623141f2801922ea3fe41d685a7082a3e9402e86590cb6186c823804105b20e346ac823880830acc01f9111054e418c1f191670a4a07bc020405d856600fc31d863d24a24e048888e6b20c60f8c24f91670a4a07bc12480419bea22b402e8ce7008233341468c9e80330c7c3188159015a23148e390591a56067c12c9111221e) (ReplayFast.packedGroup 6 0x1240519175035607041dd93f9035a0aac91984830c820a5c1c487930f4a081c87b42ab87762014401879b10ce4a94b4c82970cfa345a008c5b1092e3d24249898500210a8612d820307a221dc132805d000216ac24b801d1e921d443b491e30541040e2dd8102838f0c4c03441c38a0e078a02ec2ab0366070c0e38085295a01740d641c390ee078c0e1902b03590aae34f82bd10ee078c283822d036a0f1487785dd0556480215ec0a3038e261c0da42ab801618c4a5681ad04520176297805d10ee078c0e1c60f007e16fc0e194cb090618ec325806510ca1bc485c41c39006219c032d3d9056101760da85bf0bba160405181ab214e261c8738da30c8a06cc40181c106ee078c43382652c8a070c73993d900ba512c136861d20a601920e3c1c705560702158c63104d90aae2df8203054e208cb3e81b30d3e1b3c43286f107a242e40f141c78b7e177405183a907ca089436e82ab23be078c283839b0cea0a9c3bc81c6855716fc10194ad07360f440f142a18a72540a008c01d002200da14dc19f078a049a14acd2508bd0a4e692967485230cd4199812a851b261c09342898f4a0fb2003c00706410a160038db880db001c03640e5800e039203fc00700fd06ae00381aa8503001c9064277800e48b2136c00705090976003921284b7001c8d64257800e4582124c0071cf509160038f288463001c203422f800e356a115c00707ed089e003962e8443001cbe04219800e0dc2103c0072c61080e00389188403001c4df41ff800e15fa0fec00717dd07de0038c5c83eb001c5e641ed800e2cb20f1c007170d07860038c2e83b7001c63341d9800e27c20eac007149d07460038a5e839b001c4ff41c1800e2dc20dac00716c506ce0038b52835b001c5c741a7800e2ee20cfc00717a9065e0038ada830b001c59a416f800e2cfa0acc0071639054e00388ea8297001c5ef4133800e3012096c007161d04ae0038baa824f001c60640ff800e2c02079c007148103be0038a3281cf001c55540e3800e2b2a058c00715dd02b60038a768147001c5094069800e2a2a031c007156d01660038a9c809b001c5124045800e2b4a019c00714a9006622c848d273d00561cc94fa80275134000400780c6004c003803300b2435c41e8fa3108a1bc400c8b8d16b6005443b8b7f080a1934a6f886d2ae242e42dd829d09f64e240244013802600ce02680628027001c00a806310ee016400c80132146302c0198131118a57a4022829c8067006486b88450de2001c02c801500c621dc8518bfd2436302a003c00721ae20f47d1883f00c6005443b80590032231401981270c8a257a019d0d7107e1dfc00a8063118a00a416685b307621abca368f9c800f001c86b883f00c61dfc02c801506da098c132931d00d2000415f85bb28c2192cb37898c800f018c0038015118a0f9434b887700b206dc00986b3015a122c02980b1006601242ba8d03169244045ac4033800e1a5c00986b3002a018c43b80ad091602c44228761051e0c34077883d0f121bc441f877f118a016486481310146567c199934b06b204cc0ff803303a102c641f877f00c6005443b8059003202c2056c0190d2e004c35988450de220fc3bf8063000e0054462887700b202b4058c25d0c8a550c0318015118a150c00c8d81009201a418b8000815b09bc05190c901fe2d22051c13124362e82003c0190d5e18dc23080070026018c00a86af06fe435c422876100520b3416282b3036e0c6414a88571ae9001e00c886f0d5e0dfc0038013014609bc02c82a921462e72051c0630032005443786af06fe001c01482cd058a01641ed80132e5a028c6bf863708fe11f479d8f41113e3cf2022c3190089018e00a80b1118a018c86b883f0ffa1dfc02c842100023a4c24180ad01c64324a6581ac81c7532c09840ad802a02c4462801900c6435c41e8fa3107e1dfc02c8421000202b48e7802701ce1934b9e40b18d5e02b400c832700b20f6c18f801306fe001c18480b11e160484bba80e2816302b402c801900262c0cad3972c815b006402c806308423a4c24880150d5e02b400f9559056218dc23c80db0a32176ca7640ad80b2006403185f304fa4c744b0910f0c7a00b418190a080c702b402cc015025a01641d585b3045a4c7407990590122067403180b1055e0ab48878b2b11e2012c12283930f8628f2031c5b3045a0244462931d07564434031851906d206c4aac911105ed016609686af002a4c7402c8fbd222e443428d86dd0143260480782e880b3016409686af002a08b400c80b1055a4164887804b0f8618ec76384ed09ee028202cc015045a03ca00ac12d002a4c740a591bb0256006405d805902a61a5c34786b305a620fc3bf90c9069e04e493c8bfc82a7005400c80bb0256016434790d7107e21043bf90c924f228aa0a5c015001604ac02c80150032004c05d814b21ae20fc422877f0de2432409895230aea21ec51582e71a05052e00a8019017604ac02c90d7045e20fc9a095e8825704b400a931d239e445c87283d100b2435c41f877f2c8a0152081c5bf00c1016602c90d7107a3e8c41f8793002a0064357931d04ca040c41183ad04c6591489d8edb21ca0cc40608307052e4a145c28a0916b24f641c585bb030e063c4e28000824f2e145ac886d16cd040e00a80190176098c3578265263a))) (q (ReplayFast.packedGroup 6 0x19140ff8b9f024d0496045806b02e617bc18b4123817e16ec46280e5295a1b6c125915103ee191414d95e6811701c4a148083262a06b436d824b22a207dc02288c50066022c7fc828080d7022404186db04964544a14931500e223140198201025e4d8c6ce921526aa048cb9d828b00d502fe04186db04964544a14931500e22314019812f06ee0d8c9b18d9d0c0a48546a84089825e02241bb815f26c50226a148083262a01c446286db04964544072818900e250a404193150112049c4628033295a1b6c125915103ee19145cf80a9846e4e32044c8c501064c54a148071035a52b436d824b22a207dc1b182dd01c901c6a1488c501064c5436d824b05c60d8c07280bf050201c4051951b202a45440ea8649024901c60419315118a092c17180bf0d2204e410180a900e20854044815d1b6e174c03981fe80e323140418691017e4c5417181390152080c12583a7025e4e64039807105e236dc2e981ff042246820ffc0e1074e1b6c1e681fe85e3020c0388fdc81534c5410183a704961b6c0a285ff0c0202a41da88f103ff56b4061415d81064c5409c8203017e2314171831b049602246db8215025e17742b1815d2e7626cc64c88e51aaa07fc3fb913e811308541d386db0a2e147c4788981082a0bc404483a1068e234a18dc6db04964544462812f06350b8e46280830db6092c8a880bf025e0b8c18dc6eb27fe4e642ff83178ac608e2171c8c501061a4405f931528520b8c09c86db0496454418b837701ca0c6c98a81b5040e061c7e1431b825e26cc2a38d42862f092c462812f26c621ac302935485c750a44628083262a1b6c1259151017e0a0405181d5211e03ba05fd315002202fc98a88c522ea04e40ea8645024b1a4437340bf8272405498a9429118a092c36d90c92a3603bc1b180e48117022c09c80bf07a61dc4072901506c643240934083a852231498a807f295a04bc04180a3024a0ddc0728333062e16c40ea821d064203bc322869f078a1b9c998924f23561e34171865106365b741ab4321918a4c54a14808300660c5c2d881d505aa0874322832124a20a9c32586410cce120c41587d309690c864629429262a04bc041812506ee039419080a2862f0c5c9a94321859e0a0218bd429118a4c5404180a3074e0eb407782bb0501049612586db1b3a049436398210c0d049636d917b0831020e462824b025e04949b18d9d27424d5404181230c0a08341d3973b00d5049698a863706ee092c09786db062e16c48a4814f0c024e64092855d2a050c5e4629429262a039403f8323064204e4008831703c601b4a9582d51b2239d46bb4321918a50a407294ad064206b2191d429295a23141898281002204e4190d51b12ca07da0ecc2bd20e101fe03f81d8862f08740f1430f9eb2161473742efac3a3c3c29442e589ce031a0c4c1ad033e061417281f680630b340a68ee505a20bbc018970a828b03dc0e081450b6241c20a2c011031201b40f180f7038213ec103884f097a3e8ca55826d20c205120c4c0f7204e07020a2c1e3035a18c416a413f840e19ba07bc01101624b5400880b1062a081c07b806d062e519414b83b50642086c1dd83bd036a06cc19f839d0d8a1b1c30040f7802202c418a80f7030e0c5c2d880a3040e1b0442787ad1f460c3c0c781b5027e59f414b9465037647ba09fd4eb22be06cc27d833f25aa47bc1da821b0c060e7a07bc317002202c410380f70d821eb48f7821b05c204fc8af40f7802202c418a820710361e9407b90f7036903de18b83210436080c19181ad028a062407b4323802202c418b83210436081c427901d2466120c2ff84fb0962457a190c011040e206c3d291ef01610c5e02480a3002202dc058430f829a0b3416941ff88c207fa01fc443007d0c36286803e8617119c01f430988da00fa17ec471007d019e033803e85ef11cc01f42f58a1600fa179c465007d0bb623a803e85cf15cc01f42d98b02176a000c59f00010b4e2d0800085a3168c00042cd892e0002162c49b000106a60d480008587127400042c18b9e000215ec5cd000106960d28000855714fc00042a38a820002150c5ad0001096e2d48000846f169c00041ab8a7200020cdc3a7070505a698e840281034c7404041298d521132035c6db0825017698e90f2803b4c741e840118022007403581e3040e080c15382a3080659f411b80010d1218c40d9805d007e1a7c02485051c5a403499883bd0b7652b40b481c080d708a400ec06b036a081c09494ad0336169c9c6801c833700440f18129035a52b410380490336028c281803f0a0e18c488c826c833704a4035801103c616b4a568207109e42d440d8861036a066c0d983c52439066e10394ad0092206c430948d0b7642cc9ec82b1292104a6b70806b800201ac02e82bc80d706b400881e3040e153c3eb806b0c96193431d826d0906066c20b406ba95a081c000881b10c2017402481b5056e06cc035801d83821cac034401184ca21dc10183d10022012402e80010b56125c00e8f491dc21da40948ce4802321dc10183d1036a0994051820722ea00440e0800103560eec15593f9295a06b44279233216a120c2be8388840f080c15f81b704b619140f183d104ca0a84103801100910afe051825b0c8a21dc0f14207840e000215ed3f90091081e0da85810c8a096c0f182a110ee) (q (ReplayFast.packedGroup 6 0x52b41cd81e300e2208c34f81b2812f01241038007295a213c7d18855103206b495185bf012d021600394ad038203dc2dd81ad0146081c05886c11aa61eb43bb8861290e06cc05b831525aa47bc0c583b5057a05540c381bb01ae5502036c2f502dd002e17a8048800f4a748fc800b0b6e05b408d85b504b616bc00380b902d614840b082392e2e349c2b180be801702e400385b504b616bc29886370d523e54094856b2b7e290c693845d05f2033c0624007a7f218c405c826d253a04bc00591cf010a40ac05580070d2603841a74007848a024403480b1000e01b4189924f063e3202070c0b90016473c1228fec81a7012450281751401034610582d8818b0b6412d880e817318bc8fc86c30c6a1a948be8531010a4a740b6856b0ada0a4cb3a923704ea4162032c1ad00ca0b52053c8350fae375444c8286814303bc09c8126808355e4020409da3ee162c0c78032812b19140f0407b8c8a04ca028c0510c8a16e4028807b001a06dc09982bf010f0cd40f083bb048a00a414b91bf2c521e4c1444051801a01440e0937503f9014615085b30b6e52b4427807b010e02547d1800d00a20eec098876b012f019417340958b6e52b403d800d0542049c14e83bb00a102460e18048810f00342dc81e326ea04ca028c84f1f4642bc33d805080f716cc15085bf0b72076c00681310c8a4dd4024406385aa0492028cfbb132a1b52011c1312996049a00cc55b0471003698e802300c6003488b851b221a0282006c023118a00340438005036e006415f80692922012418985bf05ea20ca00cc0050c8e001401188c500c616e400c800d00a2021c04e807b05ea025a031c023118a0144043800d013a0014116824500c609240488095012f0b3c0a540958d220b9c085409183c65244069804880f7061c34894e1090618ec325933080c708b41228023118a0144043800d013a1a440318059032e1a7c2df863104da1934898406380a2001403181f5059e078a031c22d048a003404e8691263200141898023118a0144809814b059e012202ec21d0cdd008e00280230c8e01440d395490381008e002864700a2003404e8691000a0eac360878700ba01640d99579004501761168231001a0274348954680a308b44118231000a01440e0802b00c50146006809d014e0012006d1cf045a014446285b70032021c0d0931d0b6e14c4aa59059001901460ab93f90db9003601b82af0c7a190427980c6800b02e4116807b07560c9c11881590b66054c82c8005129e0cfc3a980ff06fe0e5c04a4005845a01ec06885b3001a00140ce8090800b08b406281ed00f60eac05c80050b66054c02883d5271e25ecaac823503623eb42ff80970a560172028c05107c1003611680b9064e08c40ac800d01fe0dfc04ac3bd1e15003611680c503da01ec82c80d10b66428413f800d012a133a068c22d075602e40ac8231015a09b49e98837076a330c07f40c5845a191406280ff2a9202c2062c33f0c8a08b405c8159015a0c6403d85b3075602c434986c10b221eb41da83ef073a086c1578b2a8173231403dc0d109f608b4043902b030a031441180ff02de054c11585b9017201ec00c40d1845a05bc04385bf018a40ac0c280d103da16e400c818725be1ff440a84250bcd03461168087205606140b780d101a716fcade93dd05620b52068c22d20560a12062c6dd045a3ef40688157013a1a44062864b02b903167de80c501a308b412240c5810e055c04e852f0d2208b44e8816f0b7e3eea053c3ab067e1a4418a92d5076a0e7414b8ac0813b01141168185062600ac0d64087834a021a00cc22d0756400c98e809d019a08fc3aa93850032266a04ec22d04060eac043931d031207a43aa80c50976027404b80f9018e109c11c409d8756400c053819b068e0272062c3ab263a080c0c48755010e031416c83cf042a0ba40948ec6818b080c1d5931d0312079c3aa9003018a1c4c32083950d1a1aa476340c587564c74101818903d2079c3aa80c501fa400c1cf840f068e05b41268ec6818b4c7410180e1130242fa043c2a10246021c06280cf01a2034c00d808b118a27ba091c3ab05421b240ff81232006057c100868b05460e7c1d1803705f63932100c3ab0542057c80180010bee0802091c2a10582048a0ffc3ab05421b2410181ff058a0954045420387560ab4bbf83a083ff0a840af83ab200607fc100c75504a600da0ffc6dd031308cc904415f85560b0c168415d84564cc2092c2e7247d048e0d5800081eb078418c80e2817f1484124830f1ea5022e0d282a105a5020eb1183ad22ea18dc04580a9017e356498e8fcd01ea020c47840bf802209b403590270b7632fc1a7408b8ba618dc28b90268113037406680d32301020e11d80c92c460eb48ba80830db60c1c31d80c7089e3b7c20a82130add020e71b830680e70914051806d29a101c6170913080d750a4041931500e2080436d824b22a2022405f806b02460e9c0398f75079a091c0c44073a85204bc041931500e20804125808901164e6403981250246174c0ff4123a852020c98a807102460496041812f01164e6403988c528524c5405f80e5011252b403886db049645440fb8033040217fc300851702ba08da045c8c52852020c98a80bf01ca0224a5680710db6092c8a881f7006608040458237024a0fec2ff851702bb) (ReplayFast.packedGroup 6 0x49c40d886100f209b49ec85bb0482058ca76870f010a349c76340798a9e1bc407383190c620172032c05100220ec402a802907760ff202ac029001a0014015805103c604cc0f683bb07623efc36e8055043644cc3d2903501c501561dd896d2bba061c097878a80530034002801302b207f40e09325025e01447df86dd0f16061c924829700510036159807f001a070415d81fc801b003402a801300560c542c883bb02661a4c00983150b220eec40d882b01ce01748c382b080ab00340da81ad1b7e1eb40098078805700aca56805500ca070405883bb25a90196015805980264dd202ad4ad0056004c9a28010805721dc00681fd025a0c540da802b01cd00be0068055002600bcaa4819e805f004c02a829100f6089c01780652a9203fc7c0805880cb1a4c03281a6805f089c03d80550d26004c01781a70d3e01e482b879b0c9633248df402f844e01ec02a8081010600bc0fa4083876201441fe40818026552203dc05500265524095405580aa00340da40658d3e1bca02ac011038206cca5683b725aa02c2021c07f03f9010610b82d8804701340324013a63a01042ee804300f6098c01c820710ee099400e80130106030401b9645010e132424180550efa40740408022810f17741739597051a00ca041c87704ca17743188ce505ce1a2c0198127130e565c0468a0280f7004c0218041263a19140fb82e70c6209b411480e300f60de40fa964502c6081c04181ab2556113c8724083866a06442df81d504ba021c11f886106ee1dfca7a817e8027010c0208645010607dc00986450b7e081c0488133045a09d40ea84830609024632282eb219204ec3be8785203a1fb440c83d70a91004e322808303ee010c02085dd0c8e4c7404982650122081c03d833521921df43c28789103202542f385ed0b86171404f90e5002659140ea809d00e207d411191cd26720a7a04fc2c3273e18ec320845b08b238da04ad31d04ca024403d8645040e43243be8fa30492197c15b81f52c8a439416195cc812716ec0418043263a191404982c3012902760389025078a064c0fa409584ca439404882072c8a01ec86481f50eba1df2049c1ab0b76191404181f7008601042ee82750c7619047b0807b0c960a5c318950304920cc42f3881510261e4c7d1838b0d9e081c0c3933905a20a840384083808600e4021820710ee0074041878500d9020e0418041103209aa041c043040e21dc00e84fb00da1e143f680930106120c71486408127049c050933a8107010c00e8207008221dc036877d203a02062df809c80db4324050834e808701042ee8647050a081c323807f025a0cd4036834b0efa3e8c1368041048a3a4c34e864d00864f6416685e30bd101b63238185048a01042ee8631059601b404182cd1dca19041308080810714bc77884831d25010e08193dc8083191c020800d008605bc46282070c8e0564096823118d5010e006864510ee024c03d962303c200a41dd8297008646fc103404383c21e4c0524041840e025404f83ad263a010400e8c8b0156009a020c095013e19140fb809303aa02a4057808302661aa4020804324a209d43be868b0c3a120c80e976923ed027e323809e812b191c04a809f848a061410381cd00fe04b40578031835600c204ac207263a01340538095013e02ae0e88131012f025c057814c814f013432281f700f607540f096d90efe02963d280f521ed027e02680950b62027c07780f3045e31aa04fc04d263a025c0fe80a519d2027c87240a5a63a025c13282a522860fcc04fc1df2c8a04aa04bc2652db202bc3be82cd216a190414b82a5247a061c0af82d1054600da04ac04d053a00cc0938219066a011418c903521961e940c78793059a15f4b1b409182d2024413a40938c8a076a040c1ab2a0500861538883068a0d1c928827509e60ea41d0931d012602040d48021013e0fca010c0a50042031a040c2a711060d1c928827509e60ea41d080812e2e3f441668ce281270a9c441834707520e8413a80c901265c5c048c2c3129d01360088007003a06f40268091033e077c14e409180221a4c3739015003a010c3448040809b013498e822d00221a4c1d482a7003a02d431e80950c36192c0208f17202a49e40fa404d845a0044463804c810b06ac15e938a80ff0034039c073010a191c0328007046200ac03f8676810b0214039c82300e50216003806504ae01cc19f834f02b21e0c3bf87610f4a02b41188269051d01ce0328007010a01cc0e6818501fe05644c99549077a093a026d549009901ce039884d00c902160398065000e21340c280ff269656cc34f877d0f0a09147d187ed029e0184142933a80c30184166929880e701940038257059e0392038c1f702720752032c071000e06b40518207016252b442a884f10323e8c032804900e64f64136863105ce002c2f34073840e52b441a86f10bc616fc0398207038e19aa039c207295a0b8405381e280cb081c00394ad106a1bc4038821b010a1b6c03980650b7605142ff83b50d9a13ec98d93ca80e708dc0ec406580d61b6c10394ad109e3e8c37387eb074e06b4b5e8faf00ca078a038c085074e001ca5680710db601ac7d7807280e302140588097009201c41038007295a215440c80ab0bda040c04840ab8b7606ac00394ad035a0b9ca96826d230e01a2038c007040e)))) (q (q (ReplayFast.packedGroup 6 0x21843fe86a50ad614b42c44015800a00841078015030e0ed42ee805106f60f6c78783e10702069416d82ff0b7e010437682831c0638f47758f07168a29e4bbc959b04a203c4393401b80020014192820f0d4a0dbc3464001801e01a40008059004200142ee805106f6587430583db07023c3c1da801b008e28044ee804f032a1e4480c8e3d2b6e0cc48ff8ffd13e5013e00286a5076a014474086ed05ce06acba58090808f08941f58e491c221eac04188191fc9006e002802100a20dec1ed83b511f229f45a28a0511ca05f49d080470dd60ea4a4d8b6f08ae04a40e44001800a00840db800f00d21774028837b07b63c3c1c080010b7e01040434001804200141bd83db00360eac2ee82a10aae07ac4be868b0002013c047400f800a008403485dd00a2003c0b6837b07b60214046807b0286051c1d5801b0542023c0458001085601da047c00500423c3c10b880f0d4a06ac2b68427039101ee0028021011a021403d800f00a20dec1ed838102ee05b4034805905ce024c10b808f0bc21e440418e4881270014010805106f60f6c1c083b507c20bfc048c02103561c5404889dd14224f4c5024091800a0084028837b0126020c72480911ca5024e0108e111c3202461128328810707e4041408d800a0084042800f00a20dec1ed83811e1e05dc0b680690bba16fc0468041011f001471e8eb91d0606540dd8d9f0d4a56fcbd7408d8042001403485bf001e01441bd8f0f2c3a06dc047808d1271023e0028021001e01441bd83db075606dc03485bf010a0e04787817702da17741d1868b0d125d2c04683e105b20b6c71e86b91d063bac783811504a21cda046c00500420214007805106f60f6c1c0816d042e021e71e81951d0502160028021001e01441bd8f0f2c3a0f6c0bc80690bba0e441cb8015041e24b495a82ff011e06dc0d281cf0b7e0b646888d9f1e6a0e1c7828f0680f70014010800f00a20dec1ed838102ee05b4097806900f638ec75b81f301063a0408e81a5261d020e8c88115033101fe0108cad053901ee8178b4b00ba1a7c877400f800a0084097806900a20dec0b68177001e01ec02e807f1c7640bc0418b4506a63ba4b7f8085023e220c6954085875606941d0408380423adc1de83e7044a3ccc50083ab034a0a841d081e9055a0b2488540818042361c53e407f800a01441bd807b00ba0064034407b80a205e47b78cfb00d60bdc7b140198c6a0b9a007c00500a205dc034837b00ca3dbc7538179000a1aecadf800f00321a3203cc02102b501a6002805100d20122036c00500a201a61bd80050c5e0014010961700b201a4036869100f22a245b780731f3e2e1203cc02100d201b403c949b14f901e6002961700b201a4036869100e63bb49e98a8080e7001436b85b1186219c42fe406d80422d1453c93d316a101a6002961700b21a4436b83b500ca01a453c806d0c662d448c38adf07521b2472182a72f4e030a036c0052c2e29e4348807116a2461c56f806d24a101c6317800480d3001403283bd0c5e01a2036ce430a7501a6002802116de585c02c8a7d0d2201a4010800500a21b5c194806b2c2e0164083825f16ce0b5476e406b8c6a0012034d18715c10196010821f06710176010829d077a2d2a02cc02f141501460028635000a18bc7ab805119ea0bdc7a5405180a248dc8a3910880ab13dc32e40519e9e3d5c1798f4a809b0014317863b0b823d84276853a808b16c47f184c7274248dc11c40438c8a0172018c21d17090036322800c805f00bc018403385ea447a018c021000a00ac14e8319006220dc019862f171900ce0108687053900c600280210c6a0a740378031004e1b5c3178bd3230e4f4c3268af9174620bc0838645178900c6010829d0632089422482f50a1e1eac5e28819020617aa015c02b152a00be002863506f6058c317853d238900ae0108005053a18bc568864d1e2e2a0a014c18d0009008ea41800480434c540024013ab061482008d1e5210a0b92006c21d2941002e67b8f4d06163d42002c007002200340588069062652b40099187103609b44158005027e18c40054005800a2314002806b001a00440588021295a01a48c3826d00261b043a2881b10561b9c3f581b5062606b4051802303c604fc01896bd267618c40844023862601743588098804301fc008c011001b0164010802301420032010c005104600a4011869300261b043c38021004e07444c9814a8043008c3498013103620ac002807f10460a9c01582772cfa1a7c898905702060ed403880210a0e4c6c254402b8d26004c360878700fe0d34198816880530014035800c80470164011822d000a0034097823f249604cc002802906ee4112014c69305ba04aa011c07f004601640ee812c8047004c9ba80e6801b1a4c0099528800b00340148023000a08840099325008500a60118005001a088400993250051003600280230d26004c006804d0d821e1c036400d800a004c0119375001a231c03980ee801b00ac0068023000a00cc3498013009a06143608591016e0f2c3d6877707820d0c1f7400d801a049a015c3190089008e0d681c1000a004405880131aa61e946df8023036900a602681fc801b0a740028033002652b408081ac800b00340028013005204b49ba80b080530154a568029001a0014015802f00a2004c7df86dd00ca) (q (ReplayFast.packedGroup 6 0x146028803714f10146038809f019e014204fc00700e201ac525809f10ee0e9401b8a9b02ca2a4a04fc07100a300dc0288a9b13be068c05d8a8c80bb1a4c1c2805c81232d441de808c810f001c1de883707d20b1c5c64077816a59cca43815121a101d617a821d013d01a605c810680a300dc0584009817e0022025c02f13f500de0618008805b001c050402596a204e45114023abd6044200fc10f14ea0c5403b4013a2ce4cd482c91c7009600b401b400b81ea03f2004c00b063e0022005c01f00124bfc04382790026002a00fc01302c60d7a009c0090c4609f2004c00902c2002406e80db0026021c32e806908fa597c06286c300465c0c07a801f202e310402886c50ade0094068969b0dee1794080401380d2031436180232e06004c08e93a1090d01a6004802300d2021c16b807500a101a6034800901ba036c32e80c50d8a0244064816101e2060c10582052dd20e7c0728f44819300240b0864d1512002407a80db01e22a6caa486611c3d02461048213030501a60358012803f597c0b38e228027002407a80c900460b5c08d805122ce01a2004c06b018a1b0c011800900ea01440388013001704240054009823e03149d0801f22ce1b140388f01019a032c88986c300465c0c24380b5095218ec0489745246e58fc004868c803f031436180232e06012c00f8266823f008c03580f300a245ec03a411d874a1484028411ba2ce59fa009c4e9246e004a08ac2f501fd044e17a80ac81a302d42b6856f01a206aa084c10919e60bdc7a3410985e60c24678407580d233dc17e8f4c80d304241768cf0806b02e406285ff246a01d405c85ff0d161a249158068803f007c01a80711d5d01d6038810280e701d44f6807313bd01d69e98a5d00e6288a015c0a1005e294c9e9802a803f00b400f8075047104460508139015500b60388259019600b205bc02f14a5022605c91fb2cea17f200ac0070029000e02880c3000e01ac028800302f208e40888071016e05b4823811301120a52089c1b700a205e41c083ab0d92074c0898115032a3a0417b8cc6822b32f417b8e3a822738bc1c081b70756065436481d31cf9044605f80508043008417740df8042037a087c0210241043601091da800b0434002410b80420aa2081c2b500090406087800481ff00840e540fd80424ad207cc021225d03de010906681eb008488e40f3804204d2078c36b000903be0108f0e81db00847aa40e780422f92072c0212135038e010875881c300840fd40d980425cb206bc0211605034e01096fa819f5c1400240c7a9e20012062d17d0009030e1bd8004818300841d940bf8d7a001205cc6d7000902de35d8004816b1a9400240b180422a3a057c021142d02b60108c3e8157008451f40a980422eba053c021116502960108922814700844bf40a180420a7204fc021185502760108aae8133008461640958042278a049c02113ed024601083de811f00841ed408d80422dba045c02114f9021e3198004810b00845db408380422bca040c021168901ee010832680ef008455a40698d7e001202fc02115c101760108a6880b3008458d405780422c6202ac0211625014e0108bb4809f00845ce404780422a7a020c02116a900f60108bec8007001431a800500a238046fb82f31bf60bdc65983b91ba200f46ee82df2742000c02b86bb008205ec03a81731b8e032c6d881f3008e10a42138dff009e381430e8054809f137c91082b32ad9011e0028e011bee0bdc6598075019a0bcc6fd862f08bd01067008df705ee012c659403d9bee380417b917b1965006e00280210c8a28dc5d789930c5e1df461682291f462f94a554019ac2e001200ac021002a003c14e869300325524a508a94803300543228647007a006400d403d80420a740ef800e803700bc50e4019978a21dc57c4015800a0dec028400f800a01441bd800180d20054000805d0032003c01083bd00ca020418c8f33223e0c9c1168a00801f00640108b451c760d4c0a4400180d200040078def002a389c7b7811100d60b9c02c8b4b036e050438d87252432499c2f589b9206d00560288171002a06dc000800f00d2177400d803d00ba006c028817300320c5c7c6403d80a237bc7518f71042a05cc67d805301da00f40238e7703e2044c020813d05b21c6c38f84d109ea13e427887bb038a3d9c7b98f6b0cae5e2a023cf6f0ac650847b392cf1ed5010608986b51f09006e2dd85bf0532019475240158042000400780690bba01440b8805902e6011c06481ef042a08340698ea5009e170c00a80410035013e75c8e0303723a0a023c047009e017c0408077044a03642f5407780a205c403b8dcb1f1901de0108b450d3e01440b880190bce3adc700881303723e8c74086cf0e3a12c200cc0190009017e00280191edd013e0108a0514021a7c1de93d71bde151c7b140478042170c2e285bb0bba01440b880d31d4a005400d804101fa23941b7805f05ce5a0ca968f0080830084366804122b23e3a020c02122b25a0a00ac6cd002a2b64b414015800a16fc2dd8f8f0d4a06acbe4856680030054000401b8042006c2f082251a1e29f200dce951b8e3a34667813703ad0056010805106c25874a1b83031e1e084c49c863c80030014007806900a2000400d801506f600840028187076a17741ed8f0f169606942df80412da6) (ReplayFast.packedGroup 5 0x28403580110c1a00dc3268029105621849ec85bb00660b9c0298035002e13ec3338faf003500ce00380a5014204e415c8645015208a404b804e806300bc01b80ae805f0004008800f005e00dc349803110ee01ac30693d3001a08a407340318c1a4f4c11480e0805f003c000806b063200a43d2882b206a11240218009002200dc306822901da02cc0734029800e06dc01781392609004e30a86190cfe152c179854c80230004007805b006e001c008804b001e00c4049813900d602d4041826f13261e143f6831f208e374c212805700525af400982f7195500c60088031021a00dc41b89f4806300dc003806b00620c64a4c8afd084a00ca018c0312932037a018c0070022012c007813900d602d403d860d0d2652640068af704f64164823845f1bbe376c1798dd88023000401b8031002200ec18880de80770024326800f006202f4008805b15e2090c7de902080630044326800f0d2600dc8c480828023003c8d8800900d6003ca4d864d066609bc46f835101ae3ef402a80f7043a0412007c00100d6001c01d8071002200fc0078045006100fe0038049002300dc01d807100820c640088091008e2bb4114803e8093012417a800e807f038c0478f2080771834008804106321934035803b260e0c0479c403b80820c6400880511d8a001c00880410632193479c860d0076012406a8f2b007e0134bbe8f210c723bd4649918707824734033830d19d6426403640518c1a034c03c863c807700dc003804100d6526400485dd00220c6417a93d3223e003c032803b140100460088071008200dc38c803700e2011c0038041006e06fc0379186802300dc038804100222d449e9822900c90046003807100d601041de807f05ce012400b8041063201c40358009016a55bc08c864b0b7618ec11486c9006a004411b40478082191c188808716a10106020805f0c8e022c038808d06263ffc416875f0082017c045831300e20a3c01b810a8083022c038808d045201041bc80370101004e0358012803b0b9c2f3400180a2007404d800100a200740388a89037e08a45314001800e29ec4538a4b00a200741de8351001202d40358071151219340df95a32956045c41b807d14c609c413988611f46086c18e818703e21e4c40d80e91f32199454082971a5e00047e08ce90c823ddc01f904713ba13046dd401d8116001c05380a100a20ccc0238dc300ba191400e404780a2017404a8009013a4dd41168046813b022c322809f00b9007604e8097003a011a028c00700a202c40508a6f0c8e292c40d86c110561ddc0d740b180a21a4401b80b114ca3ab4038864d1535027e04a8fc10139))) (q (ReplayFast.packedGroup 4 0x43498333002602b40138131139e3e0418c800d167a3c8463280f314c2025c03940138d3e01c400780010d260044009811303023dbc877805900721482009c0150001002e000800b0026005618c8014802701c40088012800701c400080110006002c18c80150027004c1738bdc802b003c03883bd2bd60fa42dd87a70f461e347d1967300ee054434581030add002e0388011005a0b9c056400380e200440018229003d001e18c8084800701c40078011000e000c1be80f305ae148401084ed00623c8479c801b01fe1b343658f37003a13ac16c88131f460182003c0710022003c08981150b22001c018822d11f5001e008800f0056001c012865f0659001e32f956e800701c400a8f33000601ec069800b01f203d409c8f8f1ede00bc3668f8d05b20a840038a2280473c840798f6e800f001c011402b800e00aa013c007004d00260048fae80670024364403180123ef2017c00924c5006e00380b68027001c5e94011806e002400880131f7e001c000806b005e00440098877003602a405086450b660a8403180528037001c43b806b014218341a8826f28b6033c03a852100063ba42a38edc80270004008801b001e00bc3068229000e0284326806b04de1a841a8949b01c200a409c899310421fbc009401b800e00240078031005e) (q (ReplayFast.packedGroup 3 0x2c06780150c8a29341de802903c900560069549001d002e00683bd00150036004800f006e01c40008693002200345e5400b80e2004400488fb001e00dc0009035047a1e9410e877f2a362f2a004c001063200dc0018071002216c4005807b20b20224004800501b2023c0094009801600dc03880090022006c00783bd004a213457f4009800616c401b80010632002c00480c700e24164044807b002603bc1c7919f0c79004e7908f1d05e63c6a004c0c10011002e00185b1002e00ca001c0370005001e04b803c800701c4000801100060364047800b00262f7400382f50045004e0058003011e01c400880d9001e) (ReplayFast.packedGroup 2 0x1ac01b800300e2003c0088001005a028c0428009000a02ac167805900d2001a002c003006e01c40088877000a006400f807b01b2023c0758012801301c40088003000200dc042802d001e026416a8645059e03ec02c80cf015500060018071001e00040088009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40908 : (runProg 6 (evenMask 217) (s40908,get4 s40908 0) p40908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h90 h98 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s40908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4937 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,Z5535,Z1643,Z1643⟩,⟨(R Z2503 u108 108),(R Z7163 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R (R Z5077 u84 84) u90 90),Z961,Z961⟩,⟨(R (R Z1866 u98 98) u108 108),Z6049,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u57 Z2946 57),(R Z7388 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2038 56),(R Z6858 u98 98),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3357,(R Z7660 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4462,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1447,(R Z5365 u90 90),Z1447,Z1447⟩,⟨Z2295,(R (R Z6993 u28 28) u98 98),Z2295,Z2295⟩,⟨Z3566,(R (R Z7808 u98 98) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4959,Z772,Z772⟩,⟨(R u1 Z1669 1),Z5591,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2647 116),(R Z7244 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z293,(R Z4121 u84 84),Z293,Z293⟩,⟨(R u117 Z1053 117),(R Z5103 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨(R u57 Z3033 57),(R Z7452 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z5251,Z1210,Z1210⟩,⟨(R Z2077 u120 120),Z6890,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3417,(R Z7701 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z631,Z4523,Z631,Z631⟩,⟨(R Z1497 u125 125),Z5420,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z7030,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z797 76),Z4989,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7289 u108 108),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4163 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5133 u84 84),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z1954,Z6764,Z1954,Z1954⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7574 u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z463 u12 12),Z4370,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3455,(R Z7736 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z674 u46 46),Z4623,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u63 Z1563 63),Z5449,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2405,(R Z7072 u28 28),Z2405,Z2405⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),Z5049,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5727,Z1818,Z1818⟩,⟨(R u56 Z2882 56),Z7340,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z6825 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4414,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1373,(R Z5335 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z6965,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3512,(R Z7769 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z696,(R Z4907 u84 84),Z696,Z696⟩,⟨(R Z1604 u127 127),Z5501,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,(R Z7128 u28 28),Z2461,Z2461⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R Z4941 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,Z5544,Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z7176,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,⟨(R Z968 u84 84),(R (R Z5083 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1895 u53 53),Z6269,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2957 121),Z7396,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4285 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1183,Z5227,Z1183,Z1183⟩,⟨(R u56 Z2046 56),(R Z6865 u108 108),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3375,(R Z7684 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z603,Z4471,Z603,Z603⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7003,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,Z7824,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z779 u12 12),Z4967,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),Z5600,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7261 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z297,(R (R Z4127 u84 84) u90 90),Z297,Z297⟩,⟨Z1060,(R Z5108 u84 84),Z1060,Z1060⟩,⟨Z1930,Z6733,Z1930,Z1930⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7461 u98 98),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4323,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5261,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z6894,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3425,Z7713,Z3425,Z3425⟩⟩,⟨⟨Z641,Z4546,Z641,Z641⟩,⟨(R u126 Z1535 126),Z5426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z7037,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z802 76),Z5000,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1789 u43 43),Z5661,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2792 62),Z7302,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5141 u84 84),Z1105,Z1105⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6775 u108 108),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7588 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4379,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1282 u90 90),(R Z5316 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2157 u46 46),Z6927,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3470,(R (R Z7742 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4644,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,Z5457,Z1574,Z1574⟩,⟨(R u63 Z2417 63),(R Z7078 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z917,(R Z5060 u84 84),Z917,Z917⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7350,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z6834,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,(R Z7623 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z573 76),Z4427,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,(R Z5342 u90 90),Z1386,Z1386⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6972 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3522,(R Z7778 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z702,(R Z4911 u84 84),Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7132 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4947 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,Z5561,Z1654,Z1654⟩,⟨Z2632,Z7197,Z2632,Z2632⟩⟩,⟨⟨Z270,Z4092,Z270,Z270⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5090 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u117 Z1900 117),(R Z6493 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7422,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4294 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,Z5235,Z1193,Z1193⟩,⟨Z2052,Z6875,Z2052,Z2052⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z615,Z4485,Z615,Z615⟩,⟨Z1476,(R Z5390 u90 90),Z1476,Z1476⟩,⟨Z2325,(R Z7011 u98 98),Z2325,Z2325⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z785 76),Z4972,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,Z5609,Z1723,Z1723⟩,⟨(R u116 (R u114 Z2695 114) 116),(R (R Z7268 u98 98) u108 108),(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5117 u84 84),Z1070,Z1070⟩,⟨Z1940,Z6741,Z1940,Z1940⟩,⟨(R (R Z3092 u52 52) u64 64),Z7469,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z447,Z4338,Z447,Z447⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6898,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3441,(R Z7719 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z649,Z4560,Z649,Z649⟩,⟨(R u126 Z1546 126),Z5433,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z7048,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),Z5670,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7322 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4199,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u82 Z1113 82),(R Z5152 u84 84),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1977,(R Z6789 u108 108),Z1977,Z1977⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7592 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4389,Z493,Z493⟩,⟨Z1341,(R Z5322 u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R Z6936 u28 28),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3498,(R (R Z7750 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z684,Z4666,Z684,Z684⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨Z2431,Z7102,Z2431,Z2431⟩,Z3671⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4052 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z932,(R Z5065 u84 84),Z932,Z932⟩,⟨Z1831,Z5769,Z1831,Z1831⟩,⟨(R u57 Z2933 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4258 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R (R Z6840 u28 28) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7633 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z578 76),Z4432,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1391,(R Z5350 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z6979,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3530,Z7788,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),(R Z4919 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5521,Z1633,Z1633⟩,⟨Z2484,(R Z7141 u108 108),Z2484,Z2484⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,Z4954,Z754,Z754⟩,⟨Z1658,Z5579,Z1658,Z1658⟩,⟨(R Z2638 u52 52),Z7222,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z289,Z4113,Z289,Z289⟩,⟨Z1044,(R Z5095 u84 84),Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z6715,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3020 57),(R (R Z7445 u28 28) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4308 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1200 56),Z5240,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2067,Z6885,Z2067,Z2067⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z625,Z4495,Z625,Z625⟩,⟨Z1487,(R Z5401 u90 90),Z1487,Z1487⟩,⟨Z2336,Z7024,Z2336,Z2336⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨(R u76 Z791 76),Z4981,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1735 u50 50),Z5625,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2761 117),(R Z7279 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4148 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5127 u84 84),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R Z1948 u46 46),Z6749,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z3102 116),Z7480,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R u57 Z1245 57),Z5287,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6917,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3449,(R Z7729 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z653,Z4571,Z653,Z653⟩,⟨Z1556,Z5441,Z1556,Z1556⟩,⟨(R u126 Z2394 126),(R Z7060 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5031,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u107 Z1802 107),Z5691,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u117 Z2863 117),Z7334,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4215,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),(R Z5173 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3303 126),(R Z7601 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4395,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1365 u28 28),(R Z5329 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z6941,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨Z1600,Z5483,Z1600,Z1600⟩,⟨(R u107 Z2440 107),(R Z7120 u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4063,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,(R (R Z5073 u84 84) u90 90),Z942,Z942⟩,⟨(R u116 Z1850 116),Z5821,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2939 57),(R Z7366 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4264 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6849,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R (R Z7648 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z586 76),Z4443,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R Z5356 u90 90),Z1427,Z1427⟩,⟨Z2259,Z6987,Z2259,Z2259⟩,⟨Z3548,(R Z7798 u98 98),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,Z5527,Z1639,Z1639⟩,⟨Z2495,(R (R Z7148 u98 98) u108 108),Z2495,Z2495⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4938 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,Z5537,Z1644,Z1644⟩,⟨Z2504,Z7164,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4069,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5078 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6145,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7389,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4275 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5222,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R Z6859 u98 98) u108 108),Z2041,Z2041⟩,⟨Z3359,(R Z7674 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4463,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨Z2308,(R Z6995 u28 28),Z2308,Z2308⟩,⟨Z3568,(R Z7809 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,Z4961,Z773,Z773⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z7247,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,(R Z4122 u84 84),Z294,Z294⟩,⟨Z1054,(R Z5104 u84 84),Z1054,Z1054⟩,⟨Z1925,(R Z6727 u108 108),Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z7456,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4320,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5253,Z1222,Z1222⟩,⟨Z2078,(R Z6891 u28 28),Z2078,Z2078⟩,⟨Z3420,(R Z7705 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z632,Z4524,Z632,Z632⟩,⟨(R Z1498 u125 125),Z5421,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),(R Z7031 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z798,Z4992,Z798,Z798⟩,⟨Z1771,Z5645,Z1771,Z1771⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7297 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4164 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5136 u84 84),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z1959,Z6770,Z1959,Z1959⟩,⟨(R u126 Z3202 126),(R Z7578 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4371,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R Z5313 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z6924 u98 98),Z2136,Z2136⟩,⟨Z3456,(R (R Z7737 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4624,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z5452,Z1564,Z1564⟩,⟨(R u63 Z2409 63),(R Z7074 u98 98),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u114 (R u82 Z897 82) 114),(R (R Z5057 u84 84) u90 90),(R u114 (R u82 Z897 82) 114),(R u114 (R u82 Z897 82) 114)⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨(R u56 Z2888 56),(R Z7343 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5196 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R Z7614 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4415,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1375,(R Z5338 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z6966,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3517,(R Z7771 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z699,(R Z4908 u84 84),Z699,Z699⟩,⟨(R Z1605 u127 127),Z5509,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2463,(R (R Z7129 u28 28) u98 98),Z2463,Z2463⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4942 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5546,Z1651,Z1651⟩,⟨(R u57 Z2522 57),Z7179,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z4082,Z267,Z267⟩,⟨Z969,(R (R Z5086 u84 84) u90 90),Z969,Z969⟩,⟨(R Z1897 u53 53),(R Z6309 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7413 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4286 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1187,Z5228,Z1187,Z1187⟩,⟨(R u56 Z2047 56),Z6866,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3376,(R Z7688 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z605,Z4473,Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5375 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7004,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3574,(R Z7827 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z780 u12 12),Z4968,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5601,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z7262,Z2659,Z2659⟩⟩,⟨⟨Z298,(R (R Z4128 u84 84) u90 90),Z298,Z298⟩,⟨(R u117 Z1062 117),(R Z5113 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7463 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4324,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5263,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2082 u120 120),Z6895,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3427,(R Z7714 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z644,Z4547,Z644,Z644⟩,⟨(R u126 Z1536 126),Z5429,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z7038,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u76 Z803 76),Z5002,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1790 u43 43),Z5664,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,(R Z7303 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4183 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u82 Z1107 82),(R Z5146 u84 84),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1974 u118 118),(R Z6785 u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u63 Z3229 63),(R (R Z7589 u28 28) u98 98),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4382,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5317 u90 90),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R Z2159 u46 46),(R Z6928 u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3471,(R (R Z7743 u28 28) u98 98),Z3471,Z3471⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨Z1580,Z5459,Z1580,Z1580⟩,⟨(R Z2423 u43 43),Z7079,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3903 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z922,(R Z5061 u84 84),Z922,Z922⟩,⟨Z1825,Z5761,Z1825,Z1825⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7353 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z6835 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z7624,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),Z4429,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,(R Z5344 u90 90),Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),Z6973,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩,⟨⟨Z703,(R Z4913 u84 84),Z703,Z703⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4950 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,Z5564,Z1655,Z1655⟩,⟨(R Z2634 u52 52),(R Z7198 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z285,Z4093,Z285,Z285⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5091 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1902,(R Z6517 u108 108),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4295 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1195 56),Z5236,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2057,Z6877,Z2057,Z2057⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨Z1479,(R Z5392 u90 90),Z1479,Z1479⟩,⟨Z2330,(R (R Z7012 u98 98) u108 108),Z2330,Z2330⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4977,Z787,Z787⟩,⟨Z1725,Z5610,Z1725,Z1725⟩,⟨(R u116 Z2700 116),Z7273,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4140 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z5119 u84 84),Z1076,Z1076⟩,⟨Z1943,Z6743,Z1943,Z1943⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7470 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z450,Z4339,Z450,Z450⟩,⟨(R u57 Z1239 57),Z5272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,(R Z7723 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z650,Z4562,Z650,Z650⟩,⟨(R Z1547 u90 90),Z5435,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2390 126),(R Z7049 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z828 1),Z5016,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,Z5682,Z1794,Z1794⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7327,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4202,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u82 Z1114 82),(R Z5155 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1981 7),(R Z6808 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7593 u28 28) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4391,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6938 u98 98),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z685,Z4667,Z685,Z685⟩,⟨Z1585,Z5468,Z1585,Z1585⟩,⟨(R u107 Z2432 107),(R Z7103 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3672⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4055,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z935,(R Z5066 u84 84),Z935,Z935⟩,⟨Z1833,Z5772,Z1833,Z1833⟩,⟨(R u57 Z2935 57),(R Z7359 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4259 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5209,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z6841 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z580 76),Z4439,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R Z5352 u90 90),Z1392,Z1392⟩,⟨Z2253,Z6981,Z2253,Z2253⟩,⟨Z3531,Z7790,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z4921 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,Z5522,Z1635,Z1635⟩,⟨Z2488,Z7142,Z2488,Z2488⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z4955,Z758,Z758⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨(R u116 Z2644 116),(R Z7223 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z290,Z4114,Z290,Z290⟩,⟨(R Z1046 u53 53),(R Z5097 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z6716,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3022 57),(R Z7447 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4314,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1201 56),Z5242,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2069,Z6886,Z2069,Z2069⟩,⟨Z3412,(R Z7697 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z626,Z4506,Z626,Z626⟩,⟨Z1490,(R Z5410 u90 90),Z1490,Z1490⟩,⟨Z2339,Z7026,Z2339,Z2339⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z794,Z4983,Z794,Z794⟩,⟨(R Z1736 u50 50),Z5627,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7283 u108 108),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4151 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5128 u84 84),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R Z1949 u46 46),Z6757,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z3106 116),Z7482,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z460,Z4351,Z460,Z460⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6919,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3451,(R (R Z7733 u28 28) u98 98),Z3451,Z3451⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨(R u63 Z1557 63),Z5443,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5034,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u107 Z1805 107),Z5710,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2864 117),Z7337,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4221,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5176 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6814 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3306 126),(R Z7605 u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4396,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1368,(R Z5330 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2226 107),(R Z6942 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3506,(R Z7762 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z692,(R Z4904 u84 84),Z692,Z692⟩,⟨(R Z1601 u127 127),Z5486,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2451 u127 127),Z7121,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4065,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R (R Z5074 u84 84) u90 90),Z943,Z943⟩,⟨Z1851,Z5830,Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z7367,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4266 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5214,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6851,Z2030,Z2030⟩,⟨Z3352,(R Z7649 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z589 76),Z4450,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1430 76),(R Z5358 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6988 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3550,(R (R Z7799 u98 98) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5530,Z1640,Z1640⟩,⟨Z2500,Z7153,Z2500,Z2500⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4939 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5540,Z1646,Z1646⟩,⟨(R Z2505 u108 108),Z7166,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6209,Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7392 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4283 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,Z5223,Z1177,Z1177⟩,⟨(R u56 Z2042 56),(R Z6860 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3372,(R Z7678 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4464,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5368 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,⟨Z3569,(R (R Z7812 u98 98) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z4964,Z774,Z774⟩,⟨(R u1 Z1675 1),Z5596,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,(R (R Z7253 u28 28) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z295,(R Z4123 u84 84),Z295,Z295⟩,⟨(R u117 Z1056 117),(R Z5105 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1927,Z6731,Z1927,Z1927⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7457 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4321,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),Z5256,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2079 u120 120),Z6892,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3422,(R Z7707 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z635,Z4527,Z635,Z635⟩,⟨(R Z1499 u125 125),Z5423,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7033 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z799,Z4995,Z799,Z799⟩,⟨(R Z1787 u43 43),Z5655,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7299 u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u82 Z1103 82),(R Z5138 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1965,Z6772,Z1965,Z1965⟩,⟨(R u126 Z3203 126),(R Z7584 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4372,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),(R Z5314 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,Z6925,Z2140,Z2140⟩,⟨Z3458,(R Z7740 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4631,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u63 Z1566 63),Z5454,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2411 63),Z7075,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3651⟩⟩,⟨⟨⟨Z157,Z3884,Z157,Z157⟩,⟨(R u114 (R u82 Z909 82) 114),(R Z5058 u84 84),(R u114 (R u82 Z909 82) 114),(R u114 (R u82 Z909 82) 114)⟩,⟨Z1820,Z5733,Z1820,Z1820⟩,⟨(R u56 Z2894 56),Z7348,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4245,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5197 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z6831 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7615,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z535 107),Z4422,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1376,(R Z5340 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2234 107),(R Z6967 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3519,(R (R Z7772 u98 98) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z700,(R Z4909 u84 84),Z700,Z700⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨Z2472,(R Z7130 u28 28),Z2472,Z2472⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4944 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5549,Z1652,Z1652⟩,⟨Z2613,(R Z7184 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z268,Z4083,Z268,Z268⟩,⟨Z976,(R Z5088 u84 84),Z976,Z976⟩,⟨Z1898,Z6325,Z1898,Z1898⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7418,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R Z4287 u90 90),Z386,Z386⟩,⟨(R u56 Z1189 56),Z5230,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2049 56),(R Z6870 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3380,(R (R Z7689 u28 28) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z606,Z4474,Z606,Z606⟩,⟨(R Z1473 u61 61),(R Z5377 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7005 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3575,(R Z7843 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z782,Z4969,Z782,Z782⟩,⟨(R (R Z1706 u98 98) u113 113),Z5603,(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,⟨(R Z2665 u113 113),(R Z7265 u98 98),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1064 117),(R Z5115 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1934,Z6739,Z1934,Z1934⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7464 u98 98) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),Z5266,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,⟨Z3428,Z7715,Z3428,Z3428⟩⟩,⟨⟨Z646,Z4558,Z646,Z646⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),(R Z7043 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,Z5007,Z808,Z808⟩,⟨(R Z1791 u43 43),Z5665,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7304,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1108 82),(R Z5149 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6786,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u63 Z3231 63),(R Z7590 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z484,Z4383,Z484,Z484⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5319 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6929,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3472,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z680,Z4655,Z680,Z680⟩,⟨Z1581,Z5462,Z1581,Z1581⟩,⟨(R u107 Z2428 107),(R Z7097 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3665⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,⟨Z924,(R Z5062 u84 84),Z924,Z924⟩,⟨Z1827,Z5763,Z1827,Z1827⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7356 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4254 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5203 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3331,(R Z7627 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z575 76),Z4430,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),Z6976,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3527,(R Z7783 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z704,(R Z4914 u84 84),Z704,Z704⟩,⟨(R (R Z1630 u30 30) u64 64),Z5516,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7138,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z4952,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,Z5567,Z1656,Z1656⟩,⟨(R Z2635 u52 52),Z7199,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5092 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u117 Z1903 117),(R Z6549 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3018,Z7439,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1197 56),Z5237,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2058,(R Z6878 u108 108),Z2058,Z2058⟩,⟨Z3386,(R (R Z7693 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z620,Z4487,Z620,Z620⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨Z2332,Z7019,Z2332,Z2332⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z788,Z4979,Z788,Z788⟩,⟨Z1727,Z5612,Z1727,Z1727⟩,⟨(R u116 (R u114 Z2706 114) 116),(R Z7274 u108 108),(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4142 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1079,(R Z5122 u84 84),Z1079,Z1079⟩,⟨(R Z1945 u46 46),(R Z6744 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7475 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z457,Z4342,Z457,Z457⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z7724,Z3445,Z3445⟩⟩,⟨⟨Z651,Z4564,Z651,Z651⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z7058 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1796 107),Z5685,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u63 Z2842 63),(R Z7328 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4203,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5165 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z6810 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7594 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4393,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1363 u28 28),(R Z5327 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6939,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3501,(R (R Z7755 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z686,Z4702,Z686,Z686⟩,⟨Z1590,Z5471,Z1590,Z1590⟩,⟨(R u107 Z2434 107),(R Z7114 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3674⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4059 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z938,(R Z5068 u84 84),Z938,Z938⟩,⟨Z1836,Z5781,Z1836,Z1836⟩,⟨(R u57 Z2936 57),(R Z7362 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4260 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5210,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z6843 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7639 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z583 76),Z4440,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1393,(R Z5353 u90 90),Z1393,Z1393⟩,⟨Z2254,(R Z6982 u28 28),Z2254,Z2254⟩,⟨Z3533,(R Z7791 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z713 7),Z4922,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5524,Z1637,Z1637⟩,⟨Z2489,(R Z7145 u98 98),Z2489,Z2489⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4956,Z761,Z761⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),(R Z7234 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,⟨(R Z1047 u53 53),(R Z5100 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1914 117),(R Z6723 u98 98),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7448 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4315,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1202 56),Z5245,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,Z6888,Z2071,Z2071⟩,⟨Z3413,Z7698,Z3413,Z3413⟩⟩,⟨⟨Z628,Z4508,Z628,Z628⟩,⟨(R Z1495 u125 125),Z5418,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7027 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z795 76),Z4984,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1737 u50 50),Z5630,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7284,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4159 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1099 u18 18),(R Z5130 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z1950 u46 46),Z6759,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u116 Z3115 116),(R Z7485 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4362,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),Z5293,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6920,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3452,(R Z7734 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z657,Z4583,Z657,Z657⟩,⟨(R u63 Z1560 63),Z5444,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2403,Z7063,Z2403,Z2403⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z5715,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7338,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5185 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7607 u98 98),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4402,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1369,(R Z5332 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2228 107),Z6945,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3509,(R (R Z7763 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z693,(R (R Z4905 u84 84) u90 90),Z693,Z693⟩,⟨(R Z1602 u127 127),Z5489,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,Z7123,Z2454,Z2454⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4066,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z954,(R (R Z5075 u84 84) u90 90),Z954,Z954⟩,⟨(R u116 Z1854 116),Z5845,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),(R Z7372 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4267 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2033 56),(R Z6852 u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4451,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u76 Z1439 76),(R Z5361 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6989,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3563,(R Z7800 u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),Z4929,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,Z5532,Z1641,Z1641⟩,⟨(R Z2501 u108 108),Z7155,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4940 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5543,Z1649,Z1649⟩,⟨(R Z2506 u108 108),(R Z7167 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4074,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5081 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u53 53),Z6245,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2956 121),(R Z7394 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4284 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z6864,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3373,Z7679,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4469,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6997 u28 28) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R Z7823 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,Z4966,Z778,Z778⟩,⟨(R u65 Z1698 65),Z5598,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7260,Z2657,Z2657⟩⟩,⟨⟨Z296,(R (R Z4125 u84 84) u90 90),Z296,Z296⟩,⟨(R u117 Z1058 117),(R Z5107 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z7458,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5260,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6893 u98 98),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3424,(R (R Z7708 u98 98) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z638,Z4535,Z638,Z638⟩,⟨(R u126 Z1530 126),Z5424,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),Z7035,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,Z4997,Z800,Z800⟩,⟨Z1788,Z5658,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7300,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4171 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,(R Z5140 u84 84),Z1104,Z1104⟩,⟨(R (R Z1971 u98 98) u118 118),Z6774,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u126 Z3209 126),Z7587,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4374,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R Z5315 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6926,Z2151,Z2151⟩,⟨Z3469,(R (R Z7741 u28 28) u98 98),Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4643,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1571 63),Z5456,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2415 63),Z7077,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z5059 u84 84),(R (R (R u82 Z911 82) u84 84) u90 90),(R (R (R u82 Z911 82) u84 84) u90 90)⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7349 u108 108),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5198 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R Z7619 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z538 107),Z4424,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,(R Z5341 u90 90),Z1385,Z1385⟩,⟨(R (R u107 Z2236 107) u108 108),Z6968,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩,⟨⟨Z701,(R Z4910 u84 84),Z701,Z701⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7131 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4945 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,Z5559,Z1653,Z1653⟩,⟨Z2629,Z7185,Z2629,Z2629⟩⟩,⟨⟨Z269,Z4091,Z269,Z269⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5089 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1899,(R Z6409 u28 28),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7419 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4288 u90 90),Z387,Z387⟩,⟨(R u56 Z1191 56),Z5233,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2050 56),(R Z6874 u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z609,Z4482,Z609,Z609⟩,⟨Z1475,(R Z5380 u90 90),Z1475,Z1475⟩,⟨Z2323,(R Z7009 u98 98),Z2323,Z2323⟩,⟨Z3579,(R Z7845 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z783 u12 12),Z4971,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1714,Z5606,Z1714,Z1714⟩,⟨(R u116 (R u114 Z2694 114) 116),(R Z7267 u98 98),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4135 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1067 117),(R Z5116 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z6740 u98 98),Z1937,Z1937⟩,⟨Z3071,(R Z7465 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4331,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),Z5269,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6897 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3430,Z7717,Z3430,Z3430⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨(R u126 Z1542 126),Z5432,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2386 126),Z7044,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3873,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z811,Z5010,Z811,Z811⟩,⟨Z1792,Z5667,Z1792,Z1792⟩,⟨(R u56 Z2831 56),Z7320,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5150 u84 84),Z1110,Z1110⟩,⟨(R (R Z1976 u98 98) u118 118),Z6788,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4384,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5320 u90 90),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R Z2162 u46 46),Z6931,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3475,(R Z7749 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z683,Z4656,Z683,Z683⟩,⟨Z1582,Z5465,Z1582,Z1582⟩,⟨Z2429,Z7098,Z2429,Z2429⟩,Z3670⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4051 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z1829,Z5766,Z1829,Z1829⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7357 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4255 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R Z7629 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z577 76),Z4431,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,(R Z5347 u90 90),Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6978 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3528,(R Z7787 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z705,(R Z4916 u84 84),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z7140,Z2482,Z2482⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),Z4953,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,Z5570,Z1657,Z1657⟩,⟨(R Z2637 u52 52),(R Z7217 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z288,Z4103,Z288,Z288⟩,⟨Z1023,(R Z5094 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6713,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7444 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4307 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 Z1198 56),Z5239,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2061,Z6884,Z2061,Z2061⟩,⟨Z3388,(R Z7694 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z4493,Z621,Z621⟩,⟨Z1485,(R Z5398 u90 90),Z1485,Z1485⟩,⟨Z2334,(R Z7023 u108 108),Z2334,Z2334⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z790 76),Z4980,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1734,Z5615,Z1734,Z1734⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7275,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4144 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1080,(R Z5125 u84 84),Z1080,Z1080⟩,⟨(R Z1946 u46 46),Z6745,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7479 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z458,Z4343,Z458,Z458⟩,⟨(R u57 Z1244 57),Z5285,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R Z6913 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R Z7727 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z652,Z4570,Z652,Z652⟩,⟨Z1554,Z5438,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z7059,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5029,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u107 Z1799 107),Z5688,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u63 Z2843 63),(R Z7333 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4211,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u82 Z1119 82),(R Z5170 u84 84),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3302 126),(R Z7596 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4394,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1364 u28 28),(R Z5328 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2187 u98 98) u122 122),Z6940,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3503,(R (R Z7759 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z687,Z4703,Z687,Z687⟩,⟨Z1591,Z5481,Z1591,Z1591⟩,⟨(R u107 Z2438 107),(R Z7118 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3675⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R Z1843 u52 52),Z5818,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2937 57),Z7365,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4263 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5211,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7646 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z584 76),Z4442,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),(R Z5355 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2256,(R Z6984 u98 98),Z2256,Z2256⟩,⟨Z3534,(R Z7793 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5525,Z1638,Z1638⟩,⟨Z2490,(R Z7147 u98 98),Z2490,Z2490⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,Z4958,Z768,Z768⟩,⟨(R u1 Z1666 1),Z5590,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),(R Z7238 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z292,Z4116,Z292,Z292⟩,⟨(R Z1049 u53 53),(R Z5102 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,Z6724,Z1919,Z1919⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7449 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4318,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,Z5248,Z1203,Z1203⟩,⟨Z2074,Z6889,Z2074,Z2074⟩,⟨Z3415,Z7699,Z3415,Z3415⟩⟩,⟨⟨Z629,Z4515,Z629,Z629⟩,⟨(R Z1496 u125 125),Z5419,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),Z7028,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z796 76),Z4986,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1738 u50 50),Z5633,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7287 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4162 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),(R Z5131 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1952,(R Z6760 u108 108),Z1952,Z1952⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7568 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z462 u12 12),Z4363,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z6922 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,(R Z7735 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z663,Z4584,Z663,Z663⟩,⟨(R u63 Z1562 63),Z5447,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2404 63),(R Z7064 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5725,Z1814,Z1814⟩,⟨(R u56 Z2881 56),(R Z7339 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4226,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5193 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R (R Z7608 u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z525 76),Z4403,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,(R Z5333 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2230 107),(R Z6961 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3510,(R (R Z7765 u28 28) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z695,(R Z4906 u84 84),Z695,Z695⟩,⟨(R Z1603 u127 127),Z5492,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,(R Z7124 u108 108),Z2459,Z2459⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z5076 u84 84) u90 90),Z958,Z958⟩,⟨(R u116 Z1863 116),Z6029,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2945 57),(R Z7384 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4271 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5217,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R Z6856 u98 98),Z2035,Z2035⟩,⟨Z3355,Z7657,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4452,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6992 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3564,(R (R Z7804 u98 98) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5534,Z1642,Z1642⟩,⟨(R Z2502 u108 108),Z7158,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40908 ok40908)
