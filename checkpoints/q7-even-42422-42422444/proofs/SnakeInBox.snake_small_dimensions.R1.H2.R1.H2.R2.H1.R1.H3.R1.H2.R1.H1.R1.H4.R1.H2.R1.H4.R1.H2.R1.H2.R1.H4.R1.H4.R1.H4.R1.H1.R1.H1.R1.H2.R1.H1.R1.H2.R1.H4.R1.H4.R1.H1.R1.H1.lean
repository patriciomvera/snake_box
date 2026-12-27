import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s41058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8781623064364780814404) (lf 57349)) (node (lf 2617548835) (lf 963886877550231636) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 9150548940839411433544) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810645) (lf 5903633724897170210836) (lf 1810645) (lf 1810645))) (node (node (lf 1400971) (lf 3211569) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 8634085118581622439964) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 792710503452475400) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772442819) (lf 7969786155846221561878) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 7896107278036934131756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8265082710607389065360) (lf 792724797103849480) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 130307900137643) (lf 7674638256163890004000) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12550627475) (lf 126453166161960) (lf 12550627475) (lf 12550627475)) (node (lf 860289795624386718) (lf 136351925076026) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076798002144061571270) (lf 7453151215494289850380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13651122103079349665842) (lf 7969930279830390702118) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 1138823) (lf 3260687) (lf 8781650096957661364312) (lf 1138823)) (node (lf 10773096719422698307588) (lf 900805692213231644) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 8412724216084984234060) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321423) (lf 7010483405318030360596) (lf 15101321423) (lf 15101321423))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538393350181) (lf 900822184887795752) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 891794094777597960) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1062975421309026468) (lf 8191246163922941165590) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10537312389) (lf 3424627) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 8634031084182186917932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 891809487940616200) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315497005) (lf 7969885240535582031904) (lf 7315497005) (lf 7315497005))) (node (node (lf 86322065875085) (lf 12482723851) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 126457259802696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8120901719) (lf 7010456379322219577356) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 891813893100847152) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3293467) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 7527109337371195686940) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882211819716) (lf 9150593983432754987092) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 123710025212113) (lf 882806691967041556) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695889) (lf 3391821) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 954875276826345512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 936831191234035720) (lf 14966989007) (lf 14966989007)) (node (lf 16577781959) (lf 7969759136447480545306) (lf 16577781959) (lf 16577781959))) (node (node (lf 963857191810515078) (lf 3506557) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 972881979022753800) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449927727) (lf 7305703376888051138596) (lf 7449927727) (lf 7449927727))) (node (node (lf 2080595991) (lf 14362435670) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 123159664394326) (lf 117111478853827) (lf 117111478853827)) (node (lf 136903762043081) (lf 8191102043237306908684) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 1071961177267748926) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 8486403079600620503068) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 9150639026026098540640) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445746397716005126304) (lf 8781587009179482718228) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2214731785) (lf 3211615) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 8633895976193365557292) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 855771894291628040) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040037) (lf 7305649331493499338784) (lf 2040037) (lf 2040037))) (node (node (lf 1261056276323024904) (lf 10469212171) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 104466155389082) (lf 8265096208204882935862) (lf 104466155389082) (lf 104466155389082)) (node (lf 103367511432038939215052822) (lf 999913472794427400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248936113) (lf 7969786164642314584102) (lf 17248936113) (lf 17248936113))) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 7896125307828606435400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967005339) (lf 972878683977744396) (lf 14967005339) (lf 14967005339)) (node (lf 210014640652350) (lf 7674728344649111994430) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 7969930297422576746566) (lf 155659)) (node (lf 6644097059) (lf 1117009264881107028) (lf 6644097059) (lf 6644097059)) (node (lf 7896134315035445444742) (lf 8634103157169387765832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101305037) (lf 7010438369321756573716) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 11543085096) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 909804095508938760) (lf 112713566560397) (lf 112713566560397)) (node (lf 13134604257418382426180) (lf 936849887629803542) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 8633977040986658373676) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151171) (lf 909818389160312840) (lf 5839151171) (lf 5839151171)) (node (lf 129207851638955) (lf 891813892027105312) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 18143888236557) (lf 11543085067) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 8412616119798322495546) (lf 5033746499) (lf 5033746499)) (node (lf 9076798002144061472918) (lf 8781316788803793485836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16510632146) (lf 7969786166841337839658) (lf 16510632146) (lf 16510632146)))) (node (node (node (lf 1204363) (lf 3162391) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1026906483658653724) (lf 11611185315) (lf 11611185315)) (node (lf 12101460469257547055112) (lf 8634103159368411021388) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1008928926440472734) (lf 7969714097152671875092) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (node (lf 59926672416781) (lf 14362001448) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 999880487445102600) (lf 5436465227) (lf 5436465227)) (node (lf 61029808136231) (lf 8781587010278994346006) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 954848892909928580) (lf 3424633) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 9150548925446248644652) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 999895880608120840) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906726061) (lf 8191264183819008819232) (lf 15906726061) (lf 15906726061))) (node (node (lf 121506840682637) (lf 13422362635) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 66526426865737) (lf 7674539165976971395084) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 7305793455477668479024) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 116558702215196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094859710474) (lf 9150639019429028773972) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 141302345490641) (lf 7305793440084505690132) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1302663) (lf 3211601) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 1026937269984591912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 720660604922314760) (lf 16040714443) (lf 16040714443)) (node (lf 131407143526567) (lf 909828290133966874) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214780949) (lf 3408255) (lf 2214780949) (lf 2214780949)) (node (lf 33539064422427) (lf 126456051843126) (lf 33539064422427) (lf 33539064422427)) (node (lf 990910679573102740) (lf 936856480001851400) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16040943791) (lf 7969849213937586257956) (lf 16040943791) (lf 16040943791))) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 136353804124246) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904298930377) (lf 7453250294686092181516) (lf 136904298930377) (lf 136904298930377)) (node (lf 16711884985) (lf 1071964475802632260) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 2751537157) (lf 3522857) (lf 2751537157) (lf 2751537157)) (node (lf 1333088032240467976) (lf 8265060165114212745244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 42336231399437) (lf 111058526748680) (lf 42336231399437) (lf 42336231399437)) (node (lf 6913040483) (lf 828750302432985110) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 936836688792256520) (lf 14027448525) (lf 14027448525)) (node (lf 1925227) (lf 828753601639006240) (lf 1925227) (lf 1925227))) (node (node (lf 85231410240267290920763402) (lf 954848892238331932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 122610110881991) (lf 1071978764487606280) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105553) (lf 891813892429758502) (lf 2105553) (lf 2105553))) (node (node (lf 53328528777233) (lf 918844284475113544) (lf 53328528777233) (lf 53328528777233)) (node (lf 56629748359235) (lf 8633995070778330677320) (lf 56629748359235) (lf 56629748359235)) (node (lf 122060556353690) (lf 8781505939988143390732) (lf 122060556353690) (lf 122060556353690)) (node (lf 2105569) (lf 7969903271426765963326) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 8781623065464292442182) (lf 548883)) (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14832738461) (lf 7969669061156398088212) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 1053936877918584872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 693635708220506120) (lf 114912724033677) (lf 114912724033677)) (node (lf 13134604257418382180388) (lf 7969849206241004863510) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 1507476) (lf 8412634126500250615852) (lf 1507476) (lf 1507476)) (node (lf 14295916739) (lf 1071947978161569800) (lf 14295916739) (lf 14295916739)) (node (lf 1062978719843958954) (lf 999900283084193824) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85835946946058649289785356) (lf 963864887317676076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13624713411) (lf 8412634134196832010298) (lf 13624713411) (lf 13624713411)) (node (lf 48934106603593) (lf 7674521151578461880332) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 8191210146121038413866) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3326231) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 8265105231896812109908) (lf 13490512069) (lf 13490512069)) (node (lf 53332689952801) (lf 828753600833699860) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 15704342568) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 738672804676943880) (lf 5302214727) (lf 5302214727)) (node (lf 13208400238163494748198) (lf 7010483408616565243930) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3691241495) (lf 3539321) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 111063023042568) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906676941) (lf 8191327234213792120864) (lf 15906676941) (lf 15906676941))) (node (node (lf 990879889489084556) (lf 13690830859) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 128656551526476) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288969) (lf 828750301761896460) (lf 6510288969) (lf 6510288969)) (node (lf 16577650871) (lf 7969885249331675054128) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427555) (lf 126454307012636) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 8634103164865969160278) (lf 13758980291) (lf 13758980291)) (node (lf 123709890896033) (lf 7453376399873705295892) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1117010363385823272) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 909811792090447880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143297191) (lf 7674737332057157451802) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972959255) (lf 3539327) (lf 5972959255) (lf 5972959255)) (node (lf 11584834534455804051498) (lf 7822320307239519846454) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 48934106488855) (lf 909835981346619400) (lf 48934106488855) (lf 48934106488855)) (node (lf 131407411994799) (lf 7674737337554715590692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 136354475212896) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117012018962530504) (lf 7305703363693911605260) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 761917) (lf 1071965575314260038) (lf 761917) (lf 761917)))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 7896161312436369653788) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162573) (lf 720660610626617370) (lf 59928820162573) (lf 59928820162573)) (node (lf 6913024035) (lf 7674566193072293806102) (lf 6913024035) (lf 6913024035))) (node (node (lf 14026940557) (lf 3490145) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 747687700647411720) (lf 14027432137) (lf 14027432137)) (node (lf 61030076604459) (lf 7969741125347505913888) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 102815008792731) (lf 100059182333963) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 109963645616186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 119311441649815) (lf 6051198665889813790732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153052362329948336) (lf 999900283486847014) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 123705863938193) (lf 1026930675263766600) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 8412670170690432434248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810525) (lf 7969885229540465754124) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 7453376426261984362564) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8191327257303536304202) (lf 1138821)) (node (lf 1351717) (lf 1117018060974129252) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510338127) (lf 7453178241490100633620) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479093893) (lf 3244351) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350187) (lf 954863182198259752) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886822541) (lf 792714901499052040) (lf 130305886822541) (lf 130305886822541)) (node (lf 125909316706469) (lf 7969876227838769135638) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981046450943836164) (lf 3342703) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 936842186350477320) (lf 14430134419) (lf 14430134419)) (node (lf 7315742797) (lf 7674728328156437577760) (lf 7315742797) (lf 7315742797))) (node (node (lf 85837127663780156267462668) (lf 1008906381149601846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 116561655005256) (lf 14161600707) (lf 14161600707)) (node (lf 66526963769431) (lf 6125012663782550487052) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 8781587021274110623786) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3162395) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8633850931400998748188) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 9150548947436481200212) (lf 119311039013061) (lf 119311039013061)) (node (lf 12986944728738600517664) (lf 7010528441314304147476) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1187979) (lf 3244363) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 963880277192015912) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 855766396733407240) (lf 7449731143) (lf 7449731143)) (node (lf 15504007335) (lf 828755800259641370) (lf 15504007335) (lf 15504007335))) (node (node (lf 100615985488019) (lf 3391869) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974287311014) (lf 9150638997438796218412) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510599237829) (lf 130854232637448) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449960551) (lf 7969741127546529169444) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214846491) (lf 14227767307) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 125358553464916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 119311441764553) (lf 7969732107153134878732) (lf 119311441764553) (lf 119311441764553)) (node (lf 1693419988264583256) (lf 882809992917844030) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 7822320292945868685340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 8486529217773582450784) (lf 15772278987) (lf 15772278987)) (node (lf 141302345375905) (lf 8781541973183208931348) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1140957193) (lf 3490133) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 747685501624123400) (lf 53331750395921) (lf 53331750395921)) (node (lf 15504023753) (lf 8781650062872800903194) (lf 15504023753) (lf 15504023753))) (node (node (lf 5972860937) (lf 117656804573195) (lf 5972860937) (lf 5972860937)) (node (lf 12752216234) (lf 7822338321638029361206) (lf 12752216234) (lf 12752216234)) (node (lf 52232641372183) (lf 1071965570347876360) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105583) (lf 8781623046772594769956) (lf 2105583) (lf 2105583))) (node (node (lf 14966579355) (lf 15704580202) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 128658296356966) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967087259) (lf 855785093665898508) (lf 14967087259) (lf 14967087259)) (node (lf 1941725) (lf 999913478834339920) (lf 1941725) (lf 1941725)))) (node (node (node (lf 352267) (lf 3440941) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 8634031075386093895708) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 675616911396012040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603))) (node (node (lf 936845490254913676) (lf 3424613) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 26941189365801) (lf 128654404042796) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 891802890870751240) (lf 14027432081) (lf 14027432081)) (node (lf 13355929156955920744490) (lf 7674611234566125731872) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12550643867) (lf 112155286634507) (lf 12550643867) (lf 12550643867)) (node (lf 105015844192430) (lf 123157785346106) (lf 105015844192430) (lf 105015844192430)) (node (lf 118211661586583) (lf 828743704692031500) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 7674728331454972461094) (lf 974931) (lf 974931))) (node (node (lf 1008894837821505680) (lf 954875280517398604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 8265105225299742343240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241820749) (lf 7969930265536739541004) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 8781541999571487998020) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 7674755370644922777670) (lf 90117)) (node (lf 2885984291) (lf 1008922873824018516) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 8634085142770878251080) (lf 118211393151171) (lf 118211393151171)) (node (lf 1810637) (lf 6124994653782087483412) (lf 1810637) (lf 1810637))) (node (node (lf 1663115) (lf 3244337) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 8634103132980131954716) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 101164465094664) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772442787) (lf 855785094336987158) (lf 15772442787) (lf 15772442787))) (node (node (lf 3422740499) (lf 3408231) (lf 3422740499) (lf 3422740499)) (node (lf 1369121227842846736) (lf 8265042159511796252716) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 101166210138120) (lf 1728595) (lf 1728595)) (node (lf 131407411962059) (lf 7969786161343779700768) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6862900449933387776138) (lf 128649974317067) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 7822320309438543102010) (lf 1597507) (lf 1597507)) (node (lf 8191327264458147414166) (lf 7674512144379207122956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 918820090991149084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8486511192379956658252) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321375) (lf 7231844334202947633172) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 909808493555515400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1892455) (lf 7674755344256643710998) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133264076869) (lf 909823886718533640) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941739) (lf 8191246169420499304480) (lf 1941739) (lf 1941739))) (node (node (lf 121506572230805) (lf 900822189384204346) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 128656283091016) (lf 1613893) (lf 1613893)) (node (lf 53332287332425) (lf 7231817308207136849932) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 8264979100320919928860) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 8634103163766457532500) (lf 1663051) (lf 1663051)) (node (lf 123710025179345) (lf 891813891221798932) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302667) (lf 3457357) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 1008918473160097832) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 972859988789870600) (lf 16040730831) (lf 16040730831)) (node (lf 16577781927) (lf 8191120065332397817882) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870385950048390) (lf 3539325) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513974) (lf 117659958689846) (lf 16644513974) (lf 16644513974)) (node (lf 990910679573217428) (lf 999903577189629960) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503516619794991923246) (lf 7969786163542802956324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4228112411) (lf 15033491552) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 125358687682646) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622493385) (lf 6494019602851450667020) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018073) (lf 891820490707484740) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 1237127) (lf 3326247) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 8633977032190565351452) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 9150639028225121796196) (lf 59928820162635) (lf 59928820162635)) (node (lf 9445746397715736690848) (lf 8191327227616722354196) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 9150404810258172526636) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 882793492458504200) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1876169) (lf 7969732118148251156512) (lf 1876169) (lf 1876169))) (node (node (lf 1261056276323008520) (lf 10470121500) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 122610110882003) (lf 1071971067906097160) (lf 122610110882003) (lf 122610110882003)) (node (lf 1941713) (lf 8781442903887011250214) (lf 1941713) (lf 1941713))) (node (node (lf 53328528793629) (lf 16643981323) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14966939803) (lf 1071957875780075532) (lf 14966939803) (lf 14966939803)) (node (lf 210014640521278) (lf 7969876249829001691198) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 8191291226307494019142) (lf 286731)) (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101304989) (lf 7231799298206673846292) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000833945388945089052676) (lf 3408183) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 900814488306286632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 936825693675814920) (lf 121509793849485) (lf 121509793849485)) (node (lf 13134604257418382426148) (lf 972878684648833046) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 936839987327189000) (lf 5839151123) (lf 5839151123)) (node (lf 1071986469458690250) (lf 909828290536620064) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 15944730714125) (lf 900814492534374444) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 8633977048683239768122) (lf 5570617411) (lf 5570617411)) (node (lf 9076798001593970114710) (lf 5682272791614206427148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 972878685991010346) (lf 991349) (lf 991349)))) (node (node (node (lf 1335435) (lf 3211543) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1116978477548240924) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039078920) (lf 9150611993433217990732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1843297) (lf 8191075026037589147668) (lf 1843297) (lf 1843297))) (node (node (lf 385035) (lf 3227975) (lf 385035) (lf 385035)) (node (lf 59926403915789) (lf 15033172008) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1071938082556772360) (lf 5436465223) (lf 5436465223)) (node (lf 65427854647335) (lf 8191327228716233981974) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 104465953177608) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941733) (lf 7969930276531855818784) (lf 1941733) (lf 1941733))) (node (node (lf 121506572181645) (lf 13422911560) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 5973385289) (lf 7969687071156861091852) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 7674728336952530599984) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 117658213859356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 8412724221582542372950) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 123710025113761) (lf 7453367392674450538516) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433735) (lf 3244369) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1053958868151468072) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 765696601867108360) (lf 14966972615) (lf 14966972615)) (node (lf 127008828350631) (lf 999900282681540634) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675913) (lf 3441023) (lf 1543675913) (lf 1543675913)) (node (lf 34638576115739) (lf 128655075131446) (lf 34638576115739) (lf 34638576115739)) (node (lf 1761367) (lf 972885277557686280) (lf 1761367) (lf 1761367)) (node (lf 16040911055) (lf 7305793448880598712356) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 125359358771296) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150593986187843240136) (lf 7969759128750899150860) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1153058410315055288) (lf 936857586492899398) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4899020805) (lf 3162411) (lf 4899020805) (lf 4899020805)) (node (lf 1333091880732508168) (lf 8412634117704157593628) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 59928820162629) (lf 114357061681160) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181475939) (lf 7010483406417541988374) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 109962706092076) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 972865486348091400) (lf 123709085573321) (lf 123709085573321)) (node (lf 61030211084363) (lf 7231871362397781671968) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10404098780955983101962) (lf 1008892087498440732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576148527) (lf 8634040096878999814198) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653084887) (lf 5534689831825006821388) (lf 135804653084887) (lf 135804653084887)) (node (lf 2105521) (lf 909828290939273254) (lf 2105521) (lf 2105521))) (node (node (lf 6509830161) (lf 954873081225707592) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 9150503904843137646664) (lf 56630151028807) (lf 56630151028807)) (node (lf 122060556288154) (lf 7305793435686459179020) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162371) (lf 7969930293024530235454) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 7969930299621600002122) (lf 548899)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 8412670172889455689804) (lf 1646665) (lf 1646665)) (node (lf 1826911) (lf 8191029990041315360788) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3391803) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 1116987273641295912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301325) (lf 720657306387382280) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676963) (lf 7305793441184017317910) (lf 15906676963) (lf 15906676963))) (node (node (lf 945840594210685075) (lf 3244399) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12349374612) (lf 8486421102795223040044) (lf 12349374612) (lf 12349374612)) (node (lf 14295916691) (lf 792726996127137800) (lf 14295916691) (lf 14295916691)) (node (lf 1071985919098699946) (lf 1071957877122252832) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85837127537679366701088780) (lf 1008900883591462956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14161584323) (lf 7896161328929044070458) (lf 14161584323) (lf 14161584323)) (node (lf 66526426882133) (lf 7969669056758351577100) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 7305793452179133595690) (lf 991351) (lf 991351)))) (node (node (node (lf 1597603) (lf 3424537) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8264916049926136627228) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 8412679184486756958292) (lf 119311039013063) (lf 119311039013063)) (node (lf 53332555735073) (lf 7305658332095684329492) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 647199) (lf 3457353) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 16643981352) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 747680004065902600) (lf 6375989323) (lf 6375989323)) (node (lf 13208400242012120989734) (lf 828752501724708890) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322663) (lf 8634103141776224976940) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530389) (lf 114361557975048) (lf 119311307530389) (lf 119311307530389)) (node (lf 15906676909) (lf 8781623044573571514400) (lf 15906676909) (lf 15906676909))) (node (node (lf 990878240020267148) (lf 13691347020) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128261) (lf 136353133035596) (lf 46734412128261) (lf 46734412128261)) (node (lf 8120967257) (lf 7010483400919983849484) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 7969930285327948841008) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 128653330300956) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 8634112172065223917654) (lf 129206375243971) (lf 129206375243971)) (node (lf 141302345441489) (lf 7674737328758622568468) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 936833390257324040) (lf 1712209) (lf 1712209)) (node (lf 135805189808295) (lf 8191246166121964421146) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5972877321) (lf 85770966892555) (lf 5972877321) (lf 5972877321)) (node (lf 11584834534455804051482) (lf 7896107283534492270646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232641470535) (lf 936857579513495560) (lf 52232641470535) (lf 52232641470535)) (node (lf 1076488969238724782) (lf 7969885242734605287460) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14966595743) (lf 15435874315) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 126459138850916) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117015867454570696) (lf 7453277316283856453644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711431637323710524) (lf 936859785516154954) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1138699) (lf 3309867) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 909815093511405600) (lf 59928551661581) (lf 59928551661581)) (node (lf 15504023779) (lf 7969714098252183502870) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879587985) (lf 3514795) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 765702099425329160) (lf 114912724066449) (lf 114912724066449)) (node (lf 13355938164705535475786) (lf 8781397864592202580000) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10671595675) (lf 327691) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309487) (lf 112162668904506) (lf 105015911309487) (lf 105015911309487)) (node (lf 135804250415255) (lf 6124985642184786214924) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 1071957877524906022) (lf 974965) (lf 974965))) (node (node (lf 88521290514576) (lf 1053952273296474184) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 8486457146985404858440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321749) (lf 8191246158425383026700) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 7674737355146901635140) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 8781623067663315697738) (lf 1204357)) (node (lf 55528088969251) (lf 1117019160485757030) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852103) (lf 8265105227498765598796) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510338079) (lf 6125039689778361270292) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3309887) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 101165002031112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676933) (lf 8191237156723686408214) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 1071950177184858120) (lf 1728707) (lf 1728707)) (node (lf 7315742765) (lf 7969876233336327274528) (lf 7315742765) (lf 7315742765))) (node (node (lf 85837127663781805736230924) (lf 1035927978913873974) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 117661166649416) (lf 15235342531) (lf 15235342531)) (node (lf 6510288983) (lf 6272586616372495335436) (lf 6510288983) (lf 6510288983)) (node (lf 974951) (lf 8191327239711350259754) (lf 974951) (lf 974951)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 9150359765465805717532) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399365) (lf 8412724220483030745172) (lf 14027399365) (lf 14027399365)) (node (lf 12986944728738332016672) (lf 7305703368091958116372) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187975) (lf 3293515) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1026930672914726952) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 882787994900283400) (lf 7449862223) (lf 7449862223)) (node (lf 16577847527) (lf 7010528444612839030810) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974287310998) (lf 102266795671606) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510599237781) (lf 882809985133166600) (lf 121510599237781) (lf 121510599237781)) (node (lf 7449960527) (lf 828755800930730020) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214846487) (lf 14228217940) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136903762043093) (lf 828753600296828940) (lf 136903762043093) (lf 136903762043093)) (node (lf 206716307144792) (lf 891817192172601406) (lf 206716307144792) (lf 206716307144792)))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 7896107269240841109532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772246211) (lf 8634103170363527299168) (lf 15772246211) (lf 15772246211)) (node (lf 9445746397716005191888) (lf 7674755343157132083220) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2214731789) (lf 3359063) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 7379517379178834346028) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 765699900402040840) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040039) (lf 6125057710773940551712) (lf 2040039) (lf 2040039))) (node (node (lf 5972959241) (lf 123154362793995) (lf 5972959241) (lf 5972959241)) (node (lf 12752216218) (lf 8265060179407863906358) (lf 12752216218) (lf 12752216218)) (node (lf 65426780905495) (lf 936859778536783880) (lf 65426780905495) (lf 65426780905495)) (node (lf 1958097) (lf 828755801064947750) (lf 1958097) (lf 1958097))) (node (node (lf 12819095703) (lf 15704342539) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 136354877866086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832787611) (lf 882806691430170636) (lf 14832787611) (lf 14832787611)) (node (lf 17181802716) (lf 999917876880851032) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 614411) (lf 3457325) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 8412679153700431380508) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114897932) (lf 693631310173929480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772475619) (lf 7969741119849947774998) (lf 15772475619) (lf 15772475619))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 136350985551916) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206729) (lf 936838887815544840) (lf 15101206729) (lf 15101206729)) (node (lf 13355938164155175485482) (lf 7969759139746015428640) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 102815008776339) (lf 116557292929064) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844192414) (lf 125356808634426) (lf 105015844192414) (lf 105015844192414)) (node (lf 122609976533143) (lf 7010429357724455305228) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 7969876236634862157862) (lf 811091) (lf 811091))) (node (node (lf 123156108132496) (lf 963882479503720524) (lf 123156108132496) (lf 123156108132496)) (node (lf 118210990497987) (lf 8412679177889687191624) (lf 118210990497987) (lf 118210990497987)) (node (lf 6241820701) (lf 8191327223218675843084) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 8191264204709729747014) (lf 286725)) (node (lf 2886000675) (lf 1008922874092453972) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9150593976835685220424) (lf 127008023044291) (lf 127008023044291)) (node (lf 1810589) (lf 6493929535256949604372) (lf 1810589) (lf 1810589))) (node (node (lf 1155085) (lf 3260721) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 8634112140179386712092) (lf 129204361715875) (lf 129204361715875)) (node (lf 121509793849541) (lf 882782497342062600) (lf 121509793849541) (lf 121509793849541)) (node (lf 8634112179769926238370) (lf 882806692101259286) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570224147) (lf 3457383) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 882796790993436680) (lf 5839167571) (lf 5839167571)) (node (lf 131407411962027) (lf 855785095008075808) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1286173) (lf 128652189450280) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 7896107285733515526202) (lf 4765294659) (lf 4765294659)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 8781623047872106397734) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 954848888546983964) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 8634085144969901506636) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967038159) (lf 7305631310497920057364) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 13690830888) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 936830091722391560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808365607) (lf 7969930271034297679894) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14295474325) (lf 3375481) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 936845484885409800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906726117) (lf 7674755349754201849888) (lf 15906726117) (lf 15906726117))) (node (node (lf 88521223348365) (lf 918836587893719098) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412128323) (lf 136352864600136) (lf 46734412128323) (lf 46734412128323)) (node (lf 66526963769429) (lf 7305604284502109274124) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 1071957878195994672) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 109961632350236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 9150611997831264501844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141302345490649) (lf 936849887495585812) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1433739) (lf 3490125) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 1026932871938015272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 999881586956746760) (lf 13893198023) (lf 13893198023)) (node (lf 15503777959) (lf 8781415875692177211418) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386419851398) (lf 3359103) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 891820483057057800) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16040943847) (lf 855785095276511268) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375596059) (lf 15033171979) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 126458199326806) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904298930389) (lf 828755799320117260) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018041) (lf 936856486981271620) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1368199) (lf 3408169) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 9150485866255372320796) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 81371712356360) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445746396616225063072) (lf 8781623037976501747732) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 891800691847462920) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040009) (lf 6272640670563140157472) (lf 2040009) (lf 2040009))) (node (node (lf 1269787) (lf 918820094950866972) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 8486457137089800208438) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 999917870841004040) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941681) (lf 855785095410728998) (lf 1941681) (lf 1941681))) (node (node (lf 6509830175) (lf 16644137080) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172896167501956) (lf 8412634141893413404744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14161633435) (lf 7305766414088694906892) (lf 14161633435) (lf 14161633435)) (node (lf 2105593) (lf 7674737351848366751806) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 8781587036667273412678) (lf 548875)) (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 9150639012831959007304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832804045) (lf 7305586274501646270484) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 954857684640038952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 972854491231649800) (lf 130305886871693) (lf 130305886871693)) (node (lf 13134604253569890156580) (lf 999900282413105174) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 12416491669) (lf 7896125292435443646508) (lf 12416491669) (lf 12416491669)) (node (lf 14430150867) (lf 972868784883023880) (lf 14430150867) (lf 14430150867)) (node (lf 1071986469458690218) (lf 936849888300892192) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143888187405) (lf 900814492802809900) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 9150485882748046737466) (lf 6644359235) (lf 6644359235)) (node (lf 1777753) (lf 7231799293808627335180) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 1071957877793341482) (lf 958565) (lf 958565)))) (node (node (node (lf 1597579) (lf 3227927) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 94568469331996) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 9150621000632472748108) (lf 114912455614661) (lf 114912455614661)) (node (lf 53332690018385) (lf 7305649324896429572116) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647179) (lf 3260743) (lf 647179) (lf 647179)) (node (lf 90673421238057828838834188) (lf 15301640232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 693636807732150280) (lf 6376005711) (lf 6376005711)) (node (lf 13208400242012121219142) (lf 8781623039076013375510) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3691175955) (lf 3473785) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 107764488110088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941709) (lf 8191291205416773091360) (lf 1941709) (lf 1941709))) (node (node (lf 720662262378037388) (lf 13690830855) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 8120901717) (lf 8191048000041778364428) (lf 8120901717) (lf 8120901717)) (node (lf 16577781975) (lf 7969876242132420296752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 8634085150467459645526) (lf 13893214411) (lf 13893214411)) (node (lf 123709890961617) (lf 7674728321559367811092) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695879) (lf 3260753) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 882790193923571720) (lf 16040714439) (lf 16040714439)) (node (lf 135805726941383) (lf 7969849208440028119066) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5972877333) (lf 3473791) (lf 5972877333) (lf 5972877333)) (node (lf 34638576050203) (lf 136351656640566) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232775721031) (lf 999906875724562440) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 7674728330355460833316) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805829787) (lf 15301640203) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 126458870415456) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008925627905638600) (lf 8191120057635816423436) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 893021) (lf 972886383511928902) (lf 893021) (lf 893021)))) (node (node (node (lf 2751602697) (lf 3195179) (lf 2751602697) (lf 2751602697)) (node (lf 1333091880732491784) (lf 8486421093999130017820) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 666609718516678668) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181492323) (lf 7231844335302459260950) (lf 7181492323) (lf 7181492323))) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 999887084514967560) (lf 15101206735) (lf 15101206735)) (node (lf 61030211084331) (lf 7305658338692754096160) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10404224882845061103626) (lf 1008892087766876188) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341815) (lf 9150548930943806783542) (lf 4228341815) (lf 4228341815)) (node (lf 122610110881943) (lf 5682263784414951669772) (lf 122610110881943) (lf 122610110881943)) (node (lf 1712305) (lf 936849888703545382) (lf 1712305) (lf 1712305))) (node (node (lf 10625756950164884652048) (lf 963880280480464968) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 7896161336625625464904) (lf 56630687899719) (lf 56630687899719)) (node (lf 120960373571738) (lf 7674728317161321299980) (lf 120960373571738) (lf 120960373571738)) (node (lf 3187075) (lf 8191327250706466537534) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 8191291228506517274698) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1053965465221333003) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338135) (lf 7010456383720266088468) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 3440955) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 12214255656) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 738671705165299720) (lf 130306155323533) (lf 130306155323533)) (node (lf 15369789637) (lf 7453367393773962166294) (lf 15369789637) (lf 15369789637))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 1343636) (lf 8633995055385167888428) (lf 1343636) (lf 1343636)) (node (lf 1761491) (lf 882798990016725000) (lf 1761491) (lf 1761491)) (node (lf 1941613) (lf 7969849211738563002400) (lf 1941613) (lf 1941613))) (node (node (lf 85837127663781805736280084) (lf 1116987274916986924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 5973401685) (lf 8781325796003048243212) (lf 5973401685) (lf 5973401685)) (node (lf 8121147495) (lf 7674737340853250474026) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 8412490002516081475612) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 8486466160781729382484) (lf 14027399367) (lf 14027399367)) (node (lf 53332287299617) (lf 7674593213570546450452) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 792716001010696200) (lf 7449731147) (lf 7449731147)) (node (lf 16040911075) (lf 828753601236353050) (lf 16040911075) (lf 16040911075))) (node (node (lf 5838921751) (lf 3219847) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 118759604551688) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906480301) (lf 828753601907441700) (lf 15906480301) (lf 15906480301))) (node (node (lf 990879889489035404) (lf 14227767303) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505150469) (lf 117661971955796) (lf 55530505150469) (lf 55530505150469)) (node (lf 8120901705) (lf 7453205258689818394636) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264583256) (lf 8191327243009885143088) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 136349911810076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 9150621006130030886998) (lf 15772262603) (lf 15772262603)) (node (lf 123709622460577) (lf 7969885233938512265236) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7600842271574581133446) (lf 3424597) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1117018059967332392) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 972862187813158920) (lf 53331750412361) (lf 53331750412361)) (node (lf 9076870067985174806694) (lf 7969903251635556663322) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214764553) (lf 9060024331) (lf 2214764553) (lf 2214764553)) (node (lf 11584825526706189451290) (lf 8265042165009354391606) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 47834326425623) (lf 972886377069330440) (lf 47834326425623) (lf 47834326425623)) (node (lf 1958125) (lf 7969930278730879074340) (lf 1958125) (lf 1958125))) (node (node (lf 10671579287) (lf 15436177510) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 128658162139236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117015867454554312) (lf 7674638245168773726220) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105581) (lf 972888582535184458) (lf 2105581) (lf 2105581)))) (node (node (node (lf 106507) (lf 3326251) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 101166210785318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772459235) (lf 8191075027137100775446) (lf 15772459235) (lf 15772459235))) (node (node (lf 14027071633) (lf 3375461) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 125355869110316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 101166075904008) (lf 15101206733) (lf 15101206733)) (node (lf 13355938164705535475754) (lf 828755800662294560) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 102814874558611) (lf 109960223064104) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 122609976631495) (lf 6272559594774731063308) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 7969849215037097885734) (lf 958563) (lf 958563))) (node (node (lf 1008894837821505680) (lf 1117002667811340360) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821732469624815622) (lf 8634031099575349706824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321741) (lf 8781541968785162420236) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 7969885260326791331908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 8191327260602071187536) (lf 1335429)) (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 8412679180088710447180) (lf 44535120453641) (lf 44535120453641)) (node (lf 12913153249393488019486) (lf 6493974571253223391252) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 1053942375476805672) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 855765297221763080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676901) (lf 7674737329858134196246) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 101166881308680) (lf 1728659) (lf 1728659)) (node (lf 7315693645) (lf 8191237162221244547104) (lf 7315693645) (lf 7315693645))) (node (node (lf 88521223397525) (lf 1116992772206690358) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 123158724870216) (lf 14161633475) (lf 14161633475)) (node (lf 66526426882121) (lf 6493947545257412608012) (lf 66526426882121) (lf 66526426882121)) (node (lf 974935) (lf 855785096081817648) (lf 974935) (lf 974935)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613411) (lf 100066027552796) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564270277) (lf 8486511196778003169364) (lf 14564270277) (lf 14564270277)) (node (lf 12986944727638820388896) (lf 7674638249566820237332) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 1053952271081603112) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 891795194289242120) (lf 14027448523) (lf 14027448523)) (node (lf 16040911047) (lf 7231889373497756303386) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107986675685179542) (lf 109963377180726) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311307415701) (lf 891817184522125320) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449960495) (lf 7969759141945038684196) (lf 7449960495) (lf 7449960495))) (node (node (lf 4228128799) (lf 14362402902) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 128657088397396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622509769) (lf 7010510422517748121612) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130777) (lf 936853188446388286) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 9150612004428334268512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8302034753247350751392) (lf 7969930269934786052116) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 792721498568917000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1892553) (lf 6493992592248802672672) (lf 1892553) (lf 1892553))) (node (node (lf 1261056276323024916) (lf 126452897726475) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 104466155389082) (lf 8633995060882726027318) (lf 104466155389082) (lf 104466155389082)) (node (lf 103367511432038939215151174) (lf 972888576092618760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958065) (lf 828759099599880230) (lf 1958065) (lf 1958065))) (node (node (lf 14966579351) (lf 15704612970) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 136355146301546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832722075) (lf 891813890684928012) (lf 14832722075) (lf 14832722075)) (node (lf 7449862207) (lf 1071975470918910040) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1155211) (lf 3522861) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 8634040082585348653084) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 720652908340805640) (lf 114912724082885) (lf 114912724082885)) (node (lf 15504007363) (lf 8191102048734865047574) (lf 15504007363) (lf 15504007363))) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 7527172396562072010796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085524113) (lf 972867685371379720) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407546245323) (lf 828759099197227040) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10671579283) (lf 117656804573224) (lf 10671579283) (lf 10671579283)) (node (lf 105015844126878) (lf 126456320278586) (lf 105015844126878) (lf 105015844126878)) (node (lf 135804653068439) (lf 7231790286609372577804) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059))) (node (node (lf 123156108116112) (lf 1026932874287022156) (lf 123156108116112) (lf 123156108116112)) (node (lf 118211393167559) (lf 8486466154184659615816) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241755165) (lf 8781623033578455236620) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 8781560015069509140550) (lf 548869)) (node (lf 3422871587) (lf 1026937272333533268) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 8486529204579442917448) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101305045) (lf 828744804740546580) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3309873) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 837764092583575592) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 891789696731021320) (lf 130305886871749) (lf 130305886871749)) (node (lf 1876069) (lf 891813891356016662) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 891803990382395400) (lf 5704933395) (lf 5704933395)) (node (lf 131407411765419) (lf 882806692772347936) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143888236565) (lf 136348502523944) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 8265042167208377647162) (lf 5033730115) (lf 5033730115)) (node (lf 9076770979996205891734) (lf 8191020978444014092300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 828759099868315690) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1008892084880736284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 8486529206778466173004) (lf 48933703852041) (lf 48933703852041)) (node (lf 14967038111) (lf 7674566191972782178324) (lf 14967038111) (lf 14967038111))) (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (node (lf 33538393350157) (lf 14227767336) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 972858889278226440) (lf 1695823) (lf 1695823)) (node (lf 56631493189671) (lf 8191291199919214952470) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14295408773) (lf 3408249) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 8634040091381441675308) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 972874282441244680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906726093) (lf 7969903254934091546656) (lf 15906726093) (lf 15906726093))) (node (node (lf 121506840682645) (lf 13422878792) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505150531) (lf 116561923440716) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510288981) (lf 7453178237092054122508) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 7969849220534656024624) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 123710025179297) (lf 7969849205141493235732) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695883) (lf 3178833) (lf 1695883) (lf 1695883)) (node (lf 1062944631225090188) (lf 1008922871206674472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 1071939182068416520) (lf 14966972619) (lf 14966972619)) (node (lf 131407143526599) (lf 855785094605422618) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638710399019) (lf 125356540198966) (lf 34638710399019) (lf 34638710399019)) (node (lf 990909030104334484) (lf 909834881834975240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16040943823) (lf 972878685588357156) (lf 16040943823) (lf 16040943823))) (node (node (lf 4228112407) (lf 15033524320) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 128657222615126) (lf 125908377182403) (lf 125908377182403)) (node (lf 136903762026697) (lf 7010528436916257636364) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956054201) (lf 972885284000301124) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1630343) (lf 3457321) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 7822338307344378200092) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132458688581) (lf 108859503460360) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 7379535393577343860780) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 909815090625380360) (lf 123709085573325) (lf 123709085573325)) (node (lf 136354878750920) (lf 6494001599448057430048) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 32437673631771) (lf 918820095219302428) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9150539923744552026166) (lf 4094009373) (lf 4094009373)) (node (lf 119311441748119) (lf 1071975465952673800) (lf 119311441748119) (lf 119311441748119)) (node (lf 15906513073) (lf 882806693175001126) (lf 15906513073) (lf 15906513073))) (node (node (lf 6509830173) (lf 918844284206678088) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 122060556353738) (lf 7969849200743446724620) (lf 122060556353738) (lf 122060556353738)) (node (lf 17249018081) (lf 7969885257028256448574) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 8191327255104513048646) (lf 286739)) (node (lf 15235063971) (lf 1035945571099918422) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093574) (lf 7896161338824648720460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14832803997) (lf 7674521155976508391444) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3522871) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695816810634) (lf 963864884028997672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301381) (lf 675621309442588680) (lf 121510062301381) (lf 121510062301381)) (node (lf 107598678076771388835266596) (lf 1071957876451164182) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 1507492) (lf 8265060173910305767468) (lf 1507492) (lf 1507492)) (node (lf 1745107) (lf 999890383049900040) (lf 1745107) (lf 1745107)) (node (lf 1071986469458493610) (lf 972878685319921696) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 33537319477261) (lf 918828891043889196) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 8265060181606887161914) (lf 13356277955) (lf 13356277955)) (node (lf 53332287348821) (lf 7453160222693544607756) (lf 53332287348821) (lf 53332287348821)) (node (lf 958549) (lf 7969849217236121141290) (lf 958549) (lf 958549)))) (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 7527046286976412385308) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 9150639015030982262860) (lf 119310502125765) (lf 119310502125765)) (node (lf 53332690018337) (lf 7674584206371291693076) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385031) (lf 3293511) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 720658405899026440) (lf 7449747535) (lf 7449747535)) (node (lf 13208400242012121219110) (lf 6272613645666841002010) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5838659603) (lf 3506553) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669463) (lf 8634085127377715462188) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237843) (lf 108863999754248) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941677) (lf 8781587015776552484896) (lf 1941677) (lf 1941677))) (node (node (lf 990879889489084564) (lf 13691314252) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042054213) (lf 126457528238156) (lf 55531042054213) (lf 55531042054213)) (node (lf 66526963769417) (lf 8781343810401557757964) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 7674737344151785357360) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 125354795368476) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 9150593984532266614870) (lf 129206509478091) (lf 129206509478091)) (node (lf 123709890961569) (lf 7969876226739257507860) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1053959967663112232) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 891797393312530440) (lf 16040845519) (lf 16040845519)) (node (lf 135805726941351) (lf 7674728324857902694426) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214780937) (lf 3506559) (lf 2214780937) (lf 2214780937)) (node (lf 32439015923739) (lf 7527172402059630149686) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232775720983) (lf 1071964470836232200) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407411994831) (lf 7969876235535350530084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805829783) (lf 15301959780) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 128657893703776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117015867454570708) (lf 7231916387398939181068) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 892989) (lf 999907981276201030) (lf 892989) (lf 892989)))) (node (node (node (lf 4899282953) (lf 3244331) (lf 4899282953) (lf 4899282953)) (node (lf 1400875) (lf 8633995046589074866204) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 720652914045222924) (lf 51132727140365) (lf 51132727140365)) (node (lf 6913024067) (lf 7305631311597431685142) (lf 6913024067) (lf 6913024067))) (node (node (lf 11879456909) (lf 3440993) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 1071944679626637320) (lf 123709085556937) (lf 123709085556937)) (node (lf 59930564976683) (lf 7453232291282698944544) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 87421711769747) (lf 94567328481320) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 9150593966940080570422) (lf 4228341791) (lf 4228341791)) (node (lf 135804250415303) (lf 5903624713299868942348) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248690353) (lf 972878685722574886) (lf 17248690353) (lf 17248690353))) (node (node (lf 123705863954589) (lf 1008916276754251848) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 8265096218100487585864) (lf 56630687883331) (lf 56630687883331)) (node (lf 122059885199514) (lf 7674737324360576057356) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195139) (lf 8781623061066245931070) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 8781587038866296668234) (lf 1106053)) (node (lf 1017906985415508131) (lf 1117015861950873696) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 48933166964805) (lf 8634031101774372962380) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690001951) (lf 7305604288900155785236) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 900819985864507432) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 747678904554258440) (lf 121509793800333) (lf 121509793800333)) (node (lf 15369789605) (lf 7674728322658879438870) (lf 15369789605) (lf 15369789605))) (node (node (lf 5704491029) (lf 3309935) (lf 5704491029) (lf 5704491029)) (node (lf 12349374612) (lf 9150503889449974857772) (lf 12349374612) (lf 12349374612)) (node (lf 14430134467) (lf 891806189405683720) (lf 14430134467) (lf 14430134467)) (node (lf 7315742821) (lf 7305793446681575456800) (lf 7315742821) (lf 7315742821))) (node (node (lf 85837127663781805736280076) (lf 12214255627) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 112163608428616) (lf 13624729795) (lf 13624729795)) (node (lf 53332287348809) (lf 5903651734897633214476) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 7969930282029413957674) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8486276978811053899804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 8634040113371674230868) (lf 14564270279) (lf 14564270279)) (node (lf 12986944728738600517712) (lf 8781397857995132813332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81605370723245044590002182) (lf 3195211) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 954873077803057192) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 101165136265224) (lf 6375989319) (lf 6375989319)) (node (lf 15504007367) (lf 8191102050933888303130) (lf 15504007367) (lf 15504007367))) (node (node (lf 84023517546408279781031942) (lf 3375485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855785096552431766) (lf 8634112148975479734316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 117112149942421) (lf 122058139484168) (lf 117112149942421) (lf 117112149942421)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 14228185172) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 123159530176596) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709622509781) (lf 7969714092754625363980) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307161204) (lf 8781623053369664536624) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 7527172387765978988572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 9150639020528540401750) (lf 13893198019) (lf 13893198019)) (node (lf 141302345441441) (lf 8191246162823429537812) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1117021358502264872) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 738678302235164680) (lf 53331750395977) (lf 53331750395977)) (node (lf 1892581) (lf 8781623041275036631066) (lf 1892581) (lf 1892581))) (node (node (lf 5972959253) (lf 1105931) (lf 5972959253) (lf 5972959253)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907527) (lf 999907975236206600) (lf 65427317907527) (lf 65427317907527)) (node (lf 16040960177) (lf 8191327236412815376420) (lf 16040960177) (lf 16040960177))) (node (node (lf 12819095707) (lf 15704342535) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967087307) (lf 7969786150348663422988) (lf 14967087307) (lf 14967087307)) (node (lf 2105565) (lf 972891881070067792) (lf 2105565) (lf 2105565)))) (node (node (node (lf 221195) (lf 3391789) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 8486457122796149047324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 666609712007053320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369789635) (lf 7969732112650693017622) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027202705) (lf 3391845) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 882795691481792520) (lf 123709085556881) (lf 123709085556881)) (node (lf 13355938164705535279146) (lf 7010528447911373914144) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10537361555) (lf 112159246352424) (lf 10537361555) (lf 10537361555)) (node (lf 860289795624386718) (lf 117660227125306) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122609976631447) (lf 6493920523659648335884) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 7305793449980110340134) (lf 974947) (lf 974947))) (node (node (lf 123156108132508) (lf 954875280248963148) (lf 123156108132508) (lf 123156108132508)) (node (lf 98531217821735768226848774) (lf 9150539933640156676168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510321693) (lf 7969903243938975268876) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 8191246189211708604484) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 8781623070961850581072) (lf 1597573)) (node (lf 55528088969221) (lf 10469310492) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 8634040108973627719756) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321431) (lf 828750302298767380) (lf 15101321431) (lf 15101321431))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 12482723880) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 882786895388639240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15369543845) (lf 7969885235038023893014) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408787) (lf 3391859) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 8486457131592242069548) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 882802288551657480) (lf 1744981) (lf 1744981)) (node (lf 7315693613) (lf 7674737335355692335136) (lf 7315693613) (lf 7315693613))) (node (node (lf 88521223397517) (lf 12483354682) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 125357748158536) (lf 15235375299) (lf 15235375299)) (node (lf 5973401673) (lf 828747003226963980) (lf 5973401673) (lf 5973401673)) (node (lf 974903) (lf 882806693846089776) (lf 974903) (lf 974903)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 102265050841116) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 8634085149367948017748) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212121) (lf 855785094202769428) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1433745) (lf 3375437) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 1117002666804314152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 909809593067159560) (lf 14027448519) (lf 14027448519)) (node (lf 16040911015) (lf 7674611231267590848538) (lf 16040911015) (lf 16040911015))) (node (node (lf 819742003734659206) (lf 3473789) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107989974220062870) (lf 112162400469046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510330671253) (lf 936853181466918920) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449927759) (lf 828759099465662500) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375612447) (lf 14362001419) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 136353669906516) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904298930391) (lf 7453232280287582666764) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130745) (lf 972881985465417790) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8412616103305648078876) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9150621011627589025888) (lf 1679437) (lf 1679437)) (node (lf 9445746397716005191840) (lf 8191291198819703324692) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5435957261) (lf 3162463) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7822239236948668891180) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 101165807435784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16711999689) (lf 7231862355198526914592) (lf 16711999689) (lf 16711999689))) (node (node (lf 1261056275651919880) (lf 10470088732) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12550750362) (lf 7896161326730020814902) (lf 12550750362) (lf 12550750362)) (node (lf 103367511432038939215151126) (lf 972891874627551240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248936145) (lf 7305703377987562766374) (lf 17248936145) (lf 17248936145))) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967005387) (lf 909828289194442764) (lf 14967005387) (lf 14967005387)) (node (lf 210014640652382) (lf 7305793463174249873470) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1269899) (lf 3178801) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 8412724189696705167388) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301387) (lf 765688905285599240) (lf 121510062301387) (lf 121510062301387)) (node (lf 15504007331) (lf 7010528442413815775254) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 7822320301741961707564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 765703198936973320) (lf 15101206673) (lf 15101206673)) (node (lf 131407546245291) (lf 7231916398394055458848) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12550660251) (lf 123154362794024) (lf 12550660251) (lf 12550660251)) (node (lf 105015575691422) (lf 128655343566906) (lf 105015575691422) (lf 105015575691422)) (node (lf 135804116066455) (lf 7305577262904345001996) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 7969885243834116915238) (lf 679987) (lf 679987))) (node (node (lf 1335331) (lf 1035940073541779532) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 8634040106774604464200) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843421) (lf 8781650055176219508748) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p41058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c44d485d85b6017c0e19135218221744918898a3131f6438887870bdd22f644e88bca30f13c424d4839926620e28c2c03107c5460e03f81d922e5460603281cf065604fa8bfc20b05e245b6032916ca2fb073c06a517b841608da8bcc4010b0d21b64368276a07f020481f517785da1d4a410c33f068502de41080b6a2eb03dc25f80d4a2e703dc8b8c4c101a945be3fd808c904f2454413516d8d7e095a8a3c8a71009206e05b9147103545ae02d807b0fee45228b4c18503e541a602d9068a2cf019421a86c5081d207605b88b7103945961c49140a2c71e2c1bd50e7a1ce02da8b0c2d5218141062fe9040a2bf03dc8ad515d915222de49a88b6a2b7020417080d4a2b3016c05b881b1266201403880052271455e18380d4a2ab019417180d4a2a7108c26e5151838601dc080914f863a43ba8a6c039011941a61319068a29312a402d83892291452e02d9149883a0fca834d0692181207e40f80b6a28f24cc46384dea28b1fec04450cda19a02da40fc81f101201c2412c825016d450e29e85d4a2831bc4225513f9012232a3fac05b0fe944f640d80b6a2770a5417f5139a18a091a834d069060544de0928546923f24ec48f8780a26b0d341b848839012220a899c63109c5439e873824aa2630db44d0512f852a0c2286ac015016e43543f7512d820e0c42895c8e710e5436e04090daa09718c4825512980c607742b68140914b248c4525127820e431a458c89d11611fee3fd80b6a1af207405b4169869a02dc86b8168a09712b405b84e32096206a892c0ef0611438e10590e2a24720244094273869a09ca890c2e506f9447e887826710ce24b2887c78b221d44764a488939276224a88dc2ef06f94466467889d1031445e07782bb061143d603e80ef057643d288ac7b722271f4c493893b1271219e48d88668fff1ffc46c5111a0ea18e2887c7930f6d24a649589289047208c05b48d39276234a886c4f50ee1442e3ce86150fc50e060eb8380a2130c2c1b68352a1cb03b487251078986035285dc0bd018642ea863c06303b6431a436c0b721aa21b2435c93310d5441610286a90499440e491885c9013248c40450ef80ba02dc87781369123251c448510181ea19540fd4811926a2042820c7810fa6410448e50ff8fc625163e990411289433e3458781219e23d287ac04f013d43b649a886ca1cf43b442e486180be43d242cc1b9031202dc04587fb903624cc40747f7916202dc3fd88248fdb216443087ed0fee201445790e69157207c05b47f5816e206c40f87ed0fea201445590e7a1ce01c287ec38521f702dc1f9881f21f3248c45550f790c2239c45750f5840a091a879c3890ab20fe2878c083097a0352416c923105943be41690ed9246207a875c0e321d302dc4118301110f1fdc44350e7800e0fca872c07d034a42ea414c9331051438e1778065064a095241fc915107d438621683dea1a3434442c50df85de0cf286ec93310b120ee49a883aa1b7083414948a79266229a86cc0b721af20ec86ac935103943368668822a1a702f418447f1816e20743f8883b02d5217e083813e905f20bc48a885ea1a324cc40250cf928e2472861c0812185433612290cb8fee2182864c949121324ec48450c7864e04fa862c861016e1fdc41150c385d60a3a860c205048942fe17e90bd816e21fc499881aa177013404f50b980ca0bbc1058254a16f0194177820b04ad40ce3c987e120621ed21bdc79320650de61bd80cf06f142d6068837ca1670f24447c60d0a812006400888ea16316ec3e550af84261e223ffc7ff125d42b62fb81e70c7142ae3ca87b4a1532494401c803128a429e3c987e2a133077c84c837ca14b1eac1a087caa147416401a50a1841a013c11b509b8a1a16ec84d509f8f3e1f8a84ec50d0c1e426e09285429113251c444509981a618a284bc8d3127623b284ac6030fb5424e2cb83ed20214246308908f8e5a1f6a490c9210f01235649588d4906b1ffc41a508d80a608da845c0f306111ff63fe888d064542262ae88d111b7251c46d50878eaa1f6a842c02f00621a12841c21505da0a32840c2eb051541fe174828ca0fb1c9c83dc60308aa126a83cc7b520ef18dc83ac929125623ba839c78f0b2214142925071803600c41ee506f841a0d7a836c35b06be020410682eb051915d62bd8575022541ae30481f68003001400082cf048e0bfc834c859126621fa833c0c101a207d2832c06708161eb420448ad915a418e48a882ea0c3102c82fc6b70d821e2282ec0c7019a00d282dc7d311f224ac49e5059841e1e222c1c7ad0b06019c262840aa0af019c2628408a0ab1f242ea5053899e0352828c6090941413e3c187870b09237e49988dea09b041c09441fd8c1212920fbc1fd017a07da825c933118d16262c487850b05412632c86510fb5192632486410fb5411e25f8067085a0e3c2055045846a08b401a50438c221f6a820c947126d40fe176828ea07b0844145503b8f161edc3459039924e23de49d88f690f71f4c43d891b127d40de39a84fd8c121f6a275c4eb09fa035281ac78b0f261b5439b90338f6e1f84818c925205f251c4a247b98f161e5c2d087b8a05b1e2c2d787baa0571e2c3cc87b8a05314442898034a04f0844174825ca04b40942cc859d173940965cd85af1781408e5e48bd10b2e2e923dac78b0f69) (q (ReplayFast.packedGroup 6 0x49ae28785e6a2af0c148ab526983e207bc06a526781e607ca932c1250629498e140870ca227444c3da526185020d6292fc20d0519497603d807924ad496e494890aa4b324a43da52578cd61be21c0c2eb06ae0e0292ac05f115e43e486588ab0016091a929c07d01da0352928c6030bd9493e1c7842f0811493602880a0a49720444544dd581ca03640718dd4a28f0fcc8a38070a2e3074c07a9170915b01742ac892b115a04da414c829101d49260c68088913319ec385437185a2208c44c8370a48f0374234804521cd491630581b4a487490c7d884251f51490e20c841f1f5949060869168a47f189428a85e6a47b07540868182a4771cd425146638cc61f5c32e52398ace179a91bc1d5027d48d634f83df07c610f43008542a46714542ff861f0bcd48c608481cd033a060a917c0df008a11b4046522d830604442f3522b8eae1f6a866c07700be0b6c0e190cca453073c0fd52278ca61f6a8cdc1df0c514056341919aa00b401425684b72005401680a84ab2009489636386cd0f11488e3428788a44301f40d9521f8c1e1f6a90ec32f24370e6c1cc8788a42743940d282bd2425486603c82d710da2094009921791620fc20b4c07905ae05a2436c07905ae0d3443652158c12126a868d0d1048d484e82481f6a42312fc205520fa2060912906d0d10489482e2658410a41310c42055207895a23ca902c06303b60352901c64b03f5480640688cf09c547fe0ee813ea3fb1dac3ed51fb8e4e1c428ebc72323ad0dde0ed82e5064e0dda8fcc4af103545f6031917ca3ef033c0f9476f8ede1d9c3ed51f581a614028f9c00f02d947c61af837ca3df1cbc16351ed85ca077c8b9505383be414a8f5c67b0e2147a62dc850d2165479e1c283f0a3cb1d1c06a51e38a9605028f0c743113a218a883c1db00c6441a8efc141006210228eed15307c1476e2fc87d2a3b30cd43c4505385e6414a8ebc6750e2147563918710a3a746ec8e151d1899610228e7c6970f114736236808aa39718342a151c98f920d0a8e3c4bf0811471625f8500a3871da48e0c7630fb546fe05f80bd06f946f615f87daa37703c40d58493014146e61c783dca36f00cc1ef51b391e6209440288b1236546d682c8236a36701c48d8c00707e1213e2ac813683db213c0f651af8ada05128d6c38f0821205e07182cd00f20a6c01c8816a35701c48689160a353202403851a7899a46961c7840aa32323cc8c851a3870a0fca8d0c7290585467e179837ca32b0e3c21883e0a2eb231c26e516fa0b61a3a8b5c69f07c1459607884910145454e1ca83930f11454602782bf0932028a8a6c1c511e5452e39680a2a2830bcc1bf513d927a23c431b513981ea1402899d0f3028144160d29194a1e71ec419c50e780ea45ba835c05f227141a602f90e690b3036c42c506180ce4182811c4b122d5251e16790688fdb01843f645838b061612139c07904e5250e0729152928312b4899493f85a20c0a49dc07b228124e603d9164926b0b6c8a8493380c24412495c4b321e5248e308906a92434094811491b80ce45d248cc4ab2295245e03a914c80e3016c038468d8f1a1a32347c78d0d1d091602f8244811b01d4046427580f209d20b5c07702d505b603b816c87eb01841fa43f380c20fca044c0750111111e03d844687e301841f843f980c20fe21fbc06107ed092602f8248849b017c126424780be091a125c05f049504de02e8136888b01ec222444980f61122045c075011514a63c785288a5b1e3c296452b8f1e14aa293c78f0a4d09de03c8276889701ec22547b78f161eda3ddc78b0f7514963c785248d231e3434846898f1a1a22345c78d0d1524564958920911b24ac4464833925620ca47cc92b11f1244649d8938918324ec4604877927621da422c93b10891fce49187f291e724cc89e47eb92661faa45ac9331221227e49988b4912f227c44b487d913e21f2434c89f10d1213644f884c906f227c41b48f191e623c246ec8f311b9236647988d8918b23cc462484b91e6212a486c91b1219241648d89049187246c46148b3923622ca47dc91b11f51e064a38780920f251c4834901928e240244ec89d123123a644e88e8919f227446748e791ce245a42bc8e710ad239648a88e48fdf24d43f748a3926a228a429c93510a51f4e4a187d2927b25043e9493992721f4a49bc9370fa5247649f87d28ff324f43e94781923a1e0200ac7f900291fce3f980148fdf1fbc00a47eb8fd600528b0c05f22c1459e25f9166a137183c84d50b18f5242c2841c081210541fe040907ea103020484040a580fa0292051c07d01450956032825488bb020c22e425d80ca097212cc06504b1095e032825684b7019412d429381020a4a145c08105150a36040828c851f0204147503d810240f2148c0810521102e033840a827f018c09f414580c605120a3c063028d028603e80a0813f01f404f414380c6050a0a0c0630281060e03f8182881b019c206440f80ce103a204c0670811415e1cb9056a04f0194813510785e6441a8cec1cf10bf018c42f519b8d0200d28ccc2630605465e3ac87daa32b03b40f9516980c6073c09f48738e6a0b0a40bc27510e6239c40b91690111464e39a849aa323231c270518f8caa07da8c6c6570fb5462e0e9864703e910460338410a26b18a4860c5150bd9226e39482c49133) (ReplayFast.packedGroup 6 0xd6c149541983aa15c40a05417870a105c1f854158402504e16e8246a82313748d4d1a91195503e2548461281b11141dc88a51171502e82e840aa813133420554078cf61c4aa02c6c526c5500e06880c103f521be06080bf0ea5080e02182d904060a743f9886f04e9500616980dd115522ee223874311ce22ea9ffd04301454ff60e08101026d4fee02e81c910454fe628b93f7873e1e229fac2d504994fce0d092e4a7e3071c09b53ef8c06113491f42fb80c21aa403d86f1040a0bec8f0824685f70bec43ac27510ea22743a142fb85f64e769ce8742a7db1324381839f08b94f7693493dca7d7019412b802b01a94fa649388f70d114f9e28693e58f621e229edc71d27b54f8e28883dea7c30ebc9efc66b0d114f763058660a7b70eb434453d98a1e192c32a85e924624b0a9ebc3af257114863bd85210d1d4bb62f992eca7ab1f640d881af009a028a9e9c45509454f4646288fca79f19d413d870ca79b1ec42c053cb823e0c529e4c735013a0b128c2c01b23094f1e02880a4a3d7020c04091eaa78b045418b4fd19f9234e420c8fd0a787340c7b384191ed14f0639c86aea1a3434403853bf91b6157a9dec5fb022e4e329ddc603094136ce2f9878f1b654ee647c8894a76f0a8c6e24d91843a1a426c6d3b71b2211846c653b788ca11a474b531fa63e18e29dac5bf26f94e5e30493969d67367c14e8eb29b670c2c6d953b38e46020c040807f0e221e1c2f653b1a05e1f826d9c36d1b654ebe46c8524a75b184425053ab8c2617aa9d4c7370fc14e5e3969396a74f18149d2c08300fe17aa9b5c07d01021ccc9b553a38b8615029d0c07d00fe183c09281b2a2f31eb48bc539f8c0e16dc94d539d91ce208a9cdc78b06da0dea9ccc0c70186020c03f93810c5217aa9cbc08300fa13d425053958cd61a2a9c9c7f9272324a43dd46f784e21bda9c7c08300fe18049c4538d8a0a1654293538b8052006409453898a1e17b29c3c7d903614e1635a8788a7071cbc1625379923a23ec344536b84620b1a937c66d0e3609c493786f4928b25143f04db386c64daa6d0cdb31b413ac63cc93829c43391c0c58de69b674de4710818b1b651ff63fe894a9b433684758538386461ed4400c80112614e06041807f21814dfe3ff8526a6fb1ea43e5537b8052030c09f4915922a252a93ed27d0ff14b2696485249c2b1e2c8894da19c2a06346d05379830e06246bd537785d2084412b537585c64d8a9b9c05101452b265648ac1075a2ada9b8c7770ef615729b7c4cb20c14db638d8739122225249a7536b8e3609c449b889106a14da610a8788a6cf1e2410a835ea6cb01e41668822a6c7082c12b536189620e241fc915d08954d7e3238628a6bb017c10087eaa4130e3c904535b896a0e2435483f8a6b31aa41fb535788ba180c973535580f612cc479535381ba039c63e4f298c5e18d46b04f279e5240643188f269e5318b431a8f28a6a3075c1ab8182a69f1e6c3f0534d81e6074406a52d18c124b429a5c0f303a603529a4cfc708463f5a9a3c4cd081d4d1617082af2687083414553418cd640ea99fd0390f6d4cf61fd8034a65b018c996533b8a2a4a0a99cc66b0d1d27f602b91dc93e34c7406a807f06bd279e4f889e7075e27f24f8c3b1075627c299bc46508c235f299ac8d512154b7e96f837903a24aec0f953339b0a054c6b55331917a0052997c60b23854cb60338588a65703d40768d829c6f0b3c1698e36a653109c2118e98a64f1b4412e5325817e07ea991c83f102a022a990c2e506114c7e478893ca63b020417580d4a63703f40808d6ca6331cbc0515317892a4b3298ac05700694c4e33e93118f5e1e22987c09505894c361668203052e09d2985c5692613132c20752d9898a4b62983ce111c2615a470653058be649d431b53038dea4c061b492ff84de0d6297ec5b70b7a0f7215ec2bd25f703bc051503186da40ac81887e2a5f3184404e81b4a5ef40bc3ef52f58cd21a2a979c5050b1e149a978c90111e94bb628292eca19f19a486752ef8c72253e478894ea5db163c885852711aa252a975c6070fb54ba63038540a5cf14542f452e58212060a971c84511d94b8628790b2a5bf074496ec2eb06fd4b6e39187daa5b30e5c20552d78e5e1f6a96ac50f0a814b4e47c890aa5a3121c3ed43e5a59214b21edc3db003e0f92967c7e50fb54b3607880a2a5970144244839107b94b2646c893ca58f1f9c3ed52c5822e14b2961c6010a1e150a960c45524654afe493910ea4bb1c5c92e52bd85024aee0bc835ea573234c47b86890ef6149295bc72b0fb54ad62878546a56708c418a52b18eb61c2a957c603013a4ab60bc81b2a53f180c3c9867508aa179c94f870aa5570f4c2a352a98f62162a953c7b106754a962868544a54718542cc8638a5431fa427d8664a53f1cdc30987dea53b247448686f8a53714342a15299924e1eea94bc4ef20f94a561e986a0a5270a041af52918c2617a2947c5ff251b1fa43ed528b8cea1c2a944c60308aa179a943c605250511de23b86f9120e22fa942c8d30c2a23b431b528382f217a292cd25911dd4a0646c927f925e1ed293ec8d50a4d49ee175837ca4f3228c4645277924e1ed293ac8ed11de234c49485270ef21ed2939c67924e319dc01a526f920e24da936c5a50a4e149408a83a3036a12940f084d30c79))) (q (ReplayFast.packedGroup 6 0x41da955c41f082610648898e4d00ca38d44ba8d091c5e09844bd51138ed250ea720cd6f037635aa6aec1870826033405d80671aba391472185010832390424791c29abb061c6ae9113030e104c06680bb00ce4aac7e68fd708321404a18916b1f8d4aae03381870826033405d841f084a3f2c7e18501286245ae24787690fb5444e209897500ce175429e942f1a213576209897500c616c474384191aba175429e8f5f9d0a35a60a78f069abb3a2c6a1c14f1e1d34467e58d0f88323f12684c027002e45aa4bdc987260a25ea65fc7bb0cd61c5c9f44187830e1354213841312ea033406485d30c5251020c3c4d50846109c0c3841312ea019c0318cbf286e3d7c8a18e93199b053c78b4cbf89aa109c0c380c90176018c65f81fb133d331e34d87da997f05540a79306933f019c0318e6f029638924cdc50d0c1a4aaa4b2c7930fbd1bae22a870a89ab16c40338187019202ec26a84db83f6339226ac18700ce018c65e89751aaa104c2e9854b0baa135426b84db09a61bac0a48ca08fe30b741678d590eba3482375c0671aaa14f429d86eb03ce04944b246eb80ce018c65e81e100ca341c6ab872d09361f6c3ac8d590bc60b74a3e8cce8c671cd404e84a4830f107420d841312ea033406481870c52174c6b2418789b6135c26a841b083a51bc3ac876b08261f543eb81870dd618cc3f846eb819202ec032806300b2343c6598d111a02178c1698d0900f60e2422288bd104a06ec0fd8cd88c6714542a580631336178c4cf8633198e1bac65f499f9ace1bac6ae499b8196032403380631ad2162c35487b10f5a0dfc6a1899a8c67152c4ba80c9017617540fd853d0c6633bc67386eb87124d6c8ae84448c6718cc0dd805903ce05244ab89e112be31946558c9919461e4c0bc82dd0d5243a41c488bb0dd6444c1b1899e8fe3105420e84d709a635342f1849b135d061e20984db09aa106c20e841528de1f5c3ac8975019a032405d806500c651d4314854b0fe2061c6828cbb1a9e333416e81fb28f91fc606480cd0c52152c065806500c6330c686945319aa1ec449a837f1a81061e2a580c90176018c02c85d50a7a07eca3c947b05ba51fc6578c8f195a03fc0c3807703721fc2a3fd47928fa33240a48c90a8fb032c064805900ee04040e0893521ae43bc41d831902d60dfc0f38ce0a8f7018c6638cab029233baa3cc06500c632cc64b814919b151d66b28d4d0bd24b9ca39c5310b9551be20a841d0836135426b841312ea51bc6a5947528e551de3079136a8eb35344ba850f0c02174c2a594750bda1f6c7ecc0cd004e3f62a3ac0651a0a178c6a38389088a22e487c935b210e353aa39c415083a106c6a584130ba951c61c48444a8df009c00b841328de0f74a319094a8df104ca31946b8c021f6a4ffc9fb07da27faa31c027002e1cb434d83dea89b032405d81fb1c3d3f66396872308b925d606480bb1fb225d43e4946b289a07eca31841d082a34b429e8e1ea8c71f24743544d8826019c0138017289a518c697544d8826009c00b841d082a5134696546da8b234baa35c6e5134d51a62f98638a8cf004c00291469b231c7c6c8546588463a4aa31c41d08461b841f08fc2a8bf019ca2f9461883a108c724545f80ce51766508415193d387e0318e1ea8b704c409690d4a8b310742118fc2a89b1b841f05449900a229c1f85445a496022a755c027002e1a6c1f04975a88a032405d81fb289225d4031944d1d5551264ba94451ac951060338d65083a403a7afc06700c6107474f8e7d829e3c824ccc5050a4925d60338063133225fca22858912fa165c3728974933326640ad8153019202ec0fd80631ebe39d24ccce7d1fb2032405d806700c651041a081fb289232f4657841b0c6a269c36f8998a893032405d81fb02a23d7c6764e7d9cfa3d7ea2486e513d539f603280631cf93cde79b82651ebd515e03380650836109c6835455a8aa163c2d189eca8ab27bc2c88a0aa88f097c1308d269107220c17f49eba89e512c4f54fd9a88e51247ec9453819a03240338063288618a2a28ce7719fa053c7714e7b9cf6053c778544fa89e282c2d889eca89f166c2cf89eea897019c031850d0b0d27ae4f585ab0b4e27ba4f5ca030b6227aa4ccc9990482284aa24c0cd01921ea431454479fb2512c0318eab288e512406480bb03f651360a78f30a8973f64a23944b2892018c06480bb03f6056c73a544ba88e3f640a9944980ce018c6b28cc50aa2355aa23c0631fb2019c2c489bc9cfb343c0a98e7ca88b0334064806700c618a43d494438a2a161aa20c0c9017607ec66f8063284334d40a88cb69fb33f64a104e1f9c0e387c64d8063287f052465b4e1f80c6337c703ce1f029e05547034e1f9c3e052c734543d849a20bc09b5421a86e1f24a10543b819a02ec28094312129508606680bb28421404a1cc603238550de0649435817607eaa19c72508b93a260a58e889e23053c7885431819a02ec3968500a85f02ec06685011246470aa16c14b029e38aaa15c063198a50ac6764fd9819a03242e086291fb150ae0a48ca89a87018c662831d1a853f663e4843f1fb150a60a781551c1d509e1578308a84b18143ed4e8780ce018c7438d2f029e3c2279fc26304c23cfaa11c231061d50860318e891a66053c786541f859e41aa3f6c7ed048d50763c38216a837) (q (ReplayFast.packedGroup 6 0x164258846913f6111409793308d4b356c2348c8a8d2705e41ad41058f92191431f84130ba21f6c2b585631d561e246a486930e5a279c4fb83ad140d040e63280671aa631940338d2f0f9202b46ab864719ca03a40318cbd037601946838c6700b2187c7508e5f14221e4c8878927124a40bc3f187df05b60c7425790ef1156003c08181052206247c352824c9cbf31940338d2f0f92278463280670b1a081c69780ad1aae191c67287c90c3e104c2e8853d1a8a1e5c3da8925205e236c2ae850900ce01946838e5f05ba1f7a72fc06700c632f4097820700ce355c75080e90fbe12bc72f4ea180ce01ec03b8d510bc6333a72fc06700c632f40dd80651a0e34bc02c88ab061a33e402582010fe531960568e5f18c93a6e1868f509cc7194c8e04e5f8832108c648806700c6402c74e86471caf053c78f4c65840e31940564ca99e2e107478c4c958a7a0f841ee8731210d324632691c298cb104c0338063004e008c00b8c650a7a0f841ee81290e62410c32b86530c8a32440a78ea1083a3a9a648cf2d083a3c8a632c06700c6319420e8ff71d26191c6664c6598ca3ff474b8647029e3c62632c6430caa3a6c0a78f1c94331aac354899d8f6a4bdc49240ad815a270a2aac30d0aaa08222adc06700ca3dfca2b8f7c84133d4c2138f50840f08241038067194202b42ad4209840e019c65082091ca6109c72a8e5700c6383432387f7829e3892104c067040e395c10487818c82470a104c0ad040e019c65080651c661db43c08e3a840f081c05682090ab51e06131897e8ab701bc4bf455584c225fa104c207083e107403182090aaa397432393048aab018c321864b1c22053c714420980c6398c72f8e130caa50b2103cca9040e082430f89748413081c65480ad0412187c2da8a168413152c2098ca70ac615ac104939f0c7e190c322899c8413329c0328c9700c6323c632841300b2256c50b87f7194a517c25585550ab6512c65582090d461d7464c8065192e25fc373825f0d3e3252104c95b0412284a2adc0c9017603a41bd455580c6323c06480bb03760dee0fd8c928413019464b8063191e319402c944b270a32aa103cca90826081c4ba944f0ba6329a103c065192e018c6478c9b00b24c1c64981bb02a2329c3218ca528be12ac20a80e90f920dec1f685550ab6081c1c5820900f601dc65185e319210e2e0328c9705ba0b3c655875d193108260dd882321960e2a103cca719361f240328c9718ca08041048207192a23d4492869f0d1a1ed450c438b826a0932103c209040e1e021bdc065192e018c6478c6500b22564508944b06f60b6c18e88ab21de43e40088103020a0fe435586a728610dee632837a863f22ac87c83f900220e341c590ef063e50c2a25c6a905ba22ac87c83f900220e341c590ef063e0c6ca18c7b50f022492983c6470c9638de653841b19492676652945f12ef3aac3ed40ad8c56061c4bb8975133a02b46528ca70fef104c06680bb0a02019464b8063191e019c65080590baa174c306854b0a1a50dc2a38c9308fa12440dd8ca318ee01ec25880db0eda1d6c64c8cab1c6e1fdc9ad40ad933a18ac4ba8977030e104c03380ad1aa651046aa499d8c5625d44bb806700ca16342d785a30b2e4c1c5048a111436512c3d892c3133a02b46838241130d02b62d8947b030e25dc056841328620c3467d5431819a02ec28094310ed2516aa3dc975030e25dc2098d33288234d231dc66b0e2e1a2a056c977030e02b42d8863b11de20cc0b154798c1a421a4bdc7870f06161a056c41312ee02b44ba944112f5516e843860d2385421e0118017208604a24bdc977015a1db40c38975210e25ec2d785a3141125ee0328d0d1a4e097c4bd50878826033405d85010c1a1da4a1887da815b061c4ba80651a1602b46af85af0b464c1c20b8a091436352429f86a91ac6254e3ac9086815b061c6b0841312ea450c6a485d5070a012c29d8953015a3494955c76523f902b60318cc103760194685820104be039c0568d5c92a701d403b8c8b19a6079c0d089529abb0b3c02c88232196516c12240ad80ca342c16780631982016405683eb0962091c6ad885b0fde04042f18cd292ef061c209897500c625dc6ae91430baa14ec955841928f2470c0a78e9690b301dc42c547992ea175429d9143238651d6a1b8f18a55725d42ea853b2556019ca3a94371e3d51d64ba94418baa14ec8e152aba386019c031814f1d3935760c392ab083e35743dd892f11e218ec31b85f123865102a37c8b710b5514e3348688a883018c0a78ea49abb4aac20f89771aba061c4ba8065061a261ca1dd43b04c209947c0876d1ec150ee79c8f5504c61db47a152ab8b62061c4ba806700ca40247bf876d1f62098c4c3806725564022983c5af0b46165c5088a090f5a512a4bbc187082625d406680bb00ce25dc7298501260e16342d785a30b2e282450894298c1a4a6a983c06500ce38cc729876d1c76098c4c392ab8f7624bc47886370be2470a4bbc187082601940318059004e005c0128419083e444c7078e351c9a3974955853912ee0f7c9838e2f046e0a5439a87db0ed61d64a1b8e3d1cc2389c0718263059e0bfc25c81bb12aa42f2983c0651c6a09840318975130e1eec49788f1285218ea982d4291c4d25de0328e3512ea0f4c34f8e2f04c2261c4bb87bb0bea) (ReplayFast.packedGroup 6 0x12442448e351c7a396c03d83890485237e6c18655106f053c6b747f7896e117c304878103924aac27a87f71c791e06304841300c61e04707438b86f6156c20980ad00c60e2c2ac91131c1d0e2e1bd80ad0ab612dc209806500c60e2c8898e0f1c6a072441b8d83092e122424c8e5b071247f471e807b04870b3c13180e300b222ac03590f91aba0fe4007824321dd20de209911308be00e406c87f71c7a019471a80cb01760164184875d052a398416e90e68fef036401c80651c6a016400b802504c60b3c1f590e71c5e0a5434f8236871712dc0318ca5191e1fdc23e84910392328c63b8065192e01643ad876d195632649ad90f928010dee056855b096e08240818413083a0dec1e9838b0c5641521c5c7f707a60e2c0318c8f0392117c20980592322037c0748c771926125c82a8657256d1fde03a807b18ee1224651437b8ab610741048103015a018c647855908be12dc2098027002e0f841bd87c900c6323c0e487f7192603a427088c711be18723fbc58d03c250dc2db8a1102c620dc49887ba86f7156c20e80ad019202ec315863106f5156e1048103015a032405d806718ca156c72987f70c5618c40fd8e248fef019c65080631c1a1fdc0338ca11a2a1f240318e0d039212b407284130c26016468c88ab104a440c474861d0a9617442e986070a62195c2f392d100ce32840318e0d00ca38cc0138017246a01bc09a8e2d1c2f08041224d198176019c00b807500f601dc6bf8e511c2e067c24480a09a2b01940338e33059e0b7471d875d1cb1156e10481030826009c00b853d07ba041608287e90ab5327e3ff87ba992b019c03187870f06162a632c10308263194326878098cb104c1048103015a184c06680bb0a02123c23e8c650a62179a632c0cd01761404247946314171f6c3e385d48ab7450c3e38104841308248e1855a8f03518c913463f8caa50ba2adc10300ce156c29e8c9b1c861074722455b8826342418743e98fb61f0c2ea42098826009c00b81030a72180c1ee4207840e34bc2128fc2840f107c20b8d2c8207082420980270046005c08186090c16181c1ee820702520fa22aac7970f69081e01180170252019c1038ca1084a3922103c41f082e327a081c103041202b4309932d0826033405d8501091e081ca2783e980ce329c72a84191c9d081e10487d90826040c06680bb0a021f5ca3c4103841202b4309932d00ce18fc3c083e90cba081c081855b1416402479086310aa9282e209806700c6515421284271fe63a7429f854f1401081e30983e90cba4cb4209820728aa107c20d854d082e280429f8d48840f184c996806500c6081c20e8f811d4a0c342ac8f5504c225f232ec0c90176069c0fa43e98046005c3058607025108260568613265a019403192ab238618fc3c082090cba12dc1f48d271abe330c68680eb059e15644ac830d27f633f4865820104be091418c831d192a35021f4c65d0c264cb4209854d289e4cb41f4465d80ce184c99680631aa6355465e862d0a9e282c1f4c65b0f8a16d450842098c7e184c996806700c60fa42ad8209084e3a747d7854f18c90826033855b0c26018c8048fb11d3e039425682cf03920c34104803d0cba50dc73e465d819202ec03380590cba07cc0c281a51be201d4151914487d318fc309932d00ca018c25b841f083a3e047528fb3061a07242ac80e304c63d544ac806b0402507c1f48d5c992b032c064837e98cb098c4be491f8826513a3c0c0670f02247c72a84271ca5247e20f841d1cb91e060338e37194119062ac897c8c7f019c632863f083e10747eb463f9f9a109c7e542078c264cb40318ceb1abe330c31885591415040e309932d00ce018c6728d551e5232f42a78a0a815b104c10380ad020618fc3c0841d0832107c48f8c951ffe19047fd491f8c7e1e040568103123d33ce102906a923f1fa48e1841f083210742098cd31ff51e0610380ad020618fc3f4806700c61e0448f842702a63a7248fc067082640242118cf31fe9218616a88608f0318fc056820702061e042098067201e10942138ff72016247c8e1463f820602b4103841300ce18fc68c8d551aa6108468a8d44932326448734d19882634646af84151a2a352a6adc7e919a5264609989909a33104c20d84171a9234563f48cf299ff42a48874cf3992a334ea3187da992b009c00b853f18cf18241ee4c6580ce34bc69a841b1a6518fe056820702061e0431f4a07854642fa1f5c2cf04020a8c873808d07d6204c881824693ef019416782cd19fd279e14d82a319e518fe20980671aca355c20d84171ac2353431f891f804e005c247853f07b918fe0338d571aca106c8e18d60820702b4648810284071d943ed412f8536439a082c53d123d040e63280ad040e104c0138017020604146b084151a9a14f41ee812f0fd2421a082c207015a319408184130c8e18fc3228105082a080c0328027002e3254682491f825e421a101c7db0956018c0978cbb19c606ec10142fb8956080e1018d1505aa1d547ec87651a9e351c17d8d1e8407032c012872f0e460a32097c53d1d55041605686450c7e1f6c396810318ca081c0568d33020a14f46a483850b6e018c66080651a16033405d8059004e005c092830d014233ec645804b040201d40978d5b0bc6117466986e90dfa1c040808d6304063462097c075070a)))) (q (q (ReplayFast.packedGroup 6 0xc648e44c6780ce018ca328e9c94271d8c3b48a1298cb1954a1b4a138826033406480bb0fb64124280861103e9282696183dc933f02b40818a09022a267a504c0ad02aa040a0c3c62b030d280e30783dc91bb14e41ee455d8f2e157446e927e92d7061c4b5497d902202224aec0cd0176104c28084db8926470a101c2611e81040e03380ad00c632f4081820309b5061e31881868f0306343c047f180f208143f7478181b6022a101d43700ce018c65e80fd0f0235544ae860b0caa195c3238d531aae1fc44ac897d040634824bec06700c632f40e484ad00ca341c06580c9059e03ac8778319063a0dfc69e47f180ce1e046aa865500c632f43238d570392354c256865701fa257430580651a0e02ec2db897d199e01dc3f882031a4203ac49a90ef1a7a0c6496f47f180ce01943f88d0692fb019c6a9818500ca341c2098059033e321c3ed80750082037c7558d45239a1d944078d21059e23ca4aec0c9017607ca3c0c06700c6053465e46ff940616bc5044103815a019c0318cbd020605346aa42fb804e005c3038c668207019c17d8d53020602b40318cbd01fa34bc09a81490266339432786570c8e355c3e487db0e5e12b403280671a0e257437f82cf05ba34843ab8d588dff25f403280671a0e032c02c8025016e22ac41f91030f02345c145828d068a1bfc6ac816d0fba333c1ab8d3c92fb032c033802500f201ec68b8d510e020a324aec0bb00ce005c06f914b190d1e0610282d508260934351872b0dcd0bee056806700c632f408182fb09b7052467242fb80ce018c65e864b0caa355c2a78d54820b1e1c2a34103815a019c0318cbd019202ec0a484da815b040c08282fb12ba02b420980cd017614043e48781048717542e9860d0a1a151a056c95d04860414056806700ca018c02c8017193634bc6818cb71a5a12dc0e48559070a1d6c3b68fd11a3a1aa41fc88b11a2a474c641495d84860414033895d1a5e34b420a8d3292bb041412182fb015a019c6888d6912ba354c31889c292bb04141218c6502061f24209897d015a184c033806305f6174c2ea85330b161eb46f58d111ad2152c1bd858d00ca12dc655895d082a18c46828d4f0d52284a4aec06500b2342c6358d630d52284c50d895d03d6512a6f5c0cd01961d4c39191969ad3019c68ccce319d210546724d1184860414632810301920bec05d81f50826049482a4ccd882a342a650cc8b082a32121c5cd1f082a349217dc243020a040c05680c900ce018c02c862b0716344466682fb1a8a339465e8ca10caa46340e48d53220a12b4643807501be11b43b28d21059e464217dcccd00c6346465d8ce3039219548c682fb1a91346668c86550ca6333432ec7db0c26197268cc385082a12dc66680c900b231946558ce9039215648c6910519161d946928d1511620fe435487551ac5345603a82cf01ba2092688c103015a184c0f081050486333432e928c8c830b3c3204ccd8046005c32686070c1604a46324cab80c632ec651c41519813196a2f8ca48cbb1f543ec87630cc1190616a8d128717090c082810300ce01946838d05082a324468542438206104c033806504860e2c21186411ed238cc7be87c90f0225f473146418206190432e8c65192f194c32687da98cb197432082430206104c6328c9700ce328c3c08e249947033405d87690a02032482181f4992f090c2098067285e3c22632c65d0826090c08181e11d0e019c0318781029e383232ec6410716108c121810300ce1974729497d8046005c29d81290c16175232ec06300ce3a740a78f1f1262193c32e4931a51a50da46fc7ad0b1519061c584230486019c46f89310c8208043b18e9a9263019c3b18e5291bf0e2c211810500ce1d8c68846418716108c12180670eca1d8c7d7864100ce018c72b8e9c902f0a8c04646418196032405d8067002e00943b187230e5a1cbc3aa8fd9051a028c801900d1f2a205c6f7438b8486041408180670716190446f8f170c9e195c3ed806700ca3ddc06580c90176005c01287650e461cb439787551fb23ea414680a31ff23fc47c98deb040a205e378881691bf019c031814f1d251fde3f486608c83019c0318e93286e053c654438b80ce04141218fc3020639242098781020a090c03380631d26040c32a8ccc84871904037841d083202b4082806304863a5c7268559071625f2121c64109ea090a320c41d08320414081841300c61fdc32088df029e1e0474b48df8f0251d23fbc41300ce018c6888e85285e35a23c0c7c9288119068898e4c8ab7140c3c442438826040c0828419083a156c12187810f92174429d80630c82470c74b464180de090c32080ac8f03107420c81050206104c06680bb00ce018c6888e850a02053c32a8f068487107420c81050206104c121855b80c6393470591130caa053c7114243883a106408281030826018c1218e970716053ca3a438b815a107420c810500c63a5c0e480651ef23f1425b81030c26016401180170b6e04a41868f4d04c2182c3f486610fb606740d287651d9e37b46ea8fab00ee0a8c16790be8487033405d8c910a0104160818413004e005c08283dd0a7a0f7c104c69f06290416209820902060414121437b80c606fc0e48cae84870dec1c5824309ea3292121c103015a156c1bd838b0f0215640e48609096e019495587f711be) (q (ReplayFast.packedGroup 6 0xc7c8b58500863f061c0238103015a018c17d841f063e0dee0aa8e72863f104c17d841f00c6107475284191d32518c82442fb80c604542098cc30836105c6608cbb28c6196417d8649265a33142a6831f258e284218fc0630b6a330a0c3c063008e040c18f818706f650dc657437b80c6104c06680bb083a0e2c280837a8717106420e838b019202ec0318611085607d4738442b80c631942478e6c8717470c20e806306f750dc7384187815a05540c34223913e11120c3c1e1063e011c08180ad022a104c06680bb00c6009c00b818718f206341bd8501044633041ee896b0a7206d21bdc0ad008e018c0c38c79031a078418f811506f625aca1c8cc086f718440da4187808e018c0328cb3063e18fc081841312ba088c66084970956061c3e492ab142e32d4167837b00c601946598413004e005c1ef869f1962097c4bf437b88be256c07481e100b246441bd81bd19fd0c7e64880470206104c11194630206011c242822380c632ac20c841d1d2d03f63068546808f02b40a580470ca202b431f8149044603f432a86530c86193421540fd8206011c32880ad0c7e05241118d690c8e0c7c32786570fb63f6407e431f9a9a0c6e20a8d6081fb02b431f8651008e13540a482231ad2193c32b811509c21f2420987db01fa1eb418a869d0dcd03f608184b70392011c37f80590eca0e2c1678645194201d406e8d1511621d5408180470dfe072405680fd096e045431f86510292088c270854b21de0c6c6b48647192a1f242c6806700ca016448f86d50d524d6c50d8c69063d191605d8017263113560a482231ad2193c26a44e18f92104c2e8860725691356396918c8857197467642238f92104c2e981150826033406480bb0f92175428685470c1e18340fa85011ad1046628686010a8d011e05681490ca218fc0568047023202b40a5822287d71b5c1f04223882618fc328893118ca088c3e4804707461634081806700ca10ac6858cfb116624b4a1b86471ac215641f587ad192a1b543ae87bb1a4a097c4c343eb8f762842111c223286e19442c68047074602b40a5842b116624b4032863f18ca342c3e48103022a191c6b0855907d64e7c5078a110d561ed21f5c6510cae104c17d89768447194431f8047015a04663e48413029633a4a318c970baa14e48e14047815a052408184ab083a104c32880ad01fa18fc08a8065002e00941f58645286e336463e87c9092e4aac2e985d519ba147c167811908be122424c899b19ce01ec1c4804719ae08dc37387db056a1a8c3ac8cdb19de1bc445d4047820610740328cd901d612ac05680fd008e080412f935d1aba231c0e484d509c104660328cd90176009c00b83df01460284343869f052a061466b80470402097c1118855104e0462322c3eb0206104c32880ad05f6191432b8cd28c8b104c17d84ab083a02ec0328027002e336463e92ab19ba03ac16787f107be028c97e86870d361a7c14a8cd70fb6011c100825f0c8a088c67688570ab225649fd47f1883a31f424c8485882623721f5c103083a134c2098651015a03f431f8115010a010424283eb131e4e7c3f88ce708ca2644a3190509323104c013801707be1b5c4ff47f18a72104c01380170cae1fc466383de8fe3191c06f80850956107426984130196009422f90510e6a1c9c146807500ca01644988765132234046948d231a2619040e483890fe1264602c89f713ce26424c7d4370a7210742098027002e264c1ef869b131d264e04284d30826518c25043eb8ca202b4081863f090a14e4020841301fa04544fd8a011326117c1e980df010a01d4255841d082601940318023002e00943ed87c70ba6152ca1b8cd9036a4aac66e82cf07d6472411b83190f620b14877833f03824d4466443eb99ba019466c805907d6335a4c9c413140227ec32880ad020618fc2428539083a50dc4c7c0170826009c1ef80850d3e4aac66b82c919ba0a8c4c984d7131d28060668027002e121ca1983de93f7194405681030c7e121401385390826005c4fd83df0d364a324fdc7e925a10fae10082cf04be205c1f588130262483a242c0df0082021420e841300ca0164013801707ba3aac22f89fb090a28046848a0919b2335c9688645255633b466e81c904be0faa504c65725a128062098a0a93f7104c7558027002e0f74269905120a925d632186288fe31fc486b438186320e0248fcd63082a353a37fc065199a3412328c0ad0296194232cc91f0826009c00b865914111946056814d0ca1196603380630b1250a430989750dfe168c2d48a168ca3040c0568115019202ec0a48ceb1426352c20a8d5f03f607cc32c86510c9615249968d650ab228041d583af13f62834688c7312085284e056814919d6032405d8a1303f5333e3c2833e9427104c17d8d5a8c7f02b431f8a130296053469a4a138c7e040c0318cb7083e3a2a31fc0ad022a387c08180630c7e32dc20e8c651d1118fe05681151c3e040c06480bb029618fc50985591a6e319e32381fa8c7f02b408a8e1f0206104c69684150c7e34ca509c0ad278a02b408a84131a1251349cf89bc933f195c0fd48dd8fd20bec3ed4497804e005c24b88dc8207267c05681030296019c03181591d3d267e2098a13015a267c08a83151263009c00b8d090d3e14e41ef872d1261284e08180ad133e284c0a58c6698d7) (ReplayFast.packedGroup 6 0x16ec2a0545b83be0d6aa2bc6150b321fc259bc187166d515630a90aca01717dc2fa8a6e9ffb04fc2c54d619ffa402c20c8d6095072a0c38f8a38a5c74b8c0cd544f8f5e19fc3c4544d809a03bc04f544b80de058aa18c7870f0a50c2a20c35f06b60bac146543389ae18daa18c2530da950be81c87b4a85b0e44a0cc05507bd284e50992f2a82f2f442fb8a54a7271e2c9c954138f5a1e2251ac7170e3628d29afc71726bd50461b9835894ff29fc2fa85f714d5503ea078bab0bfa2932a07c5f50bee291a53fcc210bfa29faa00c7af10a94fe6300850f2193015c02985469c9f1ce497990c9269d2c7e58d8aff163e393c58c4e899d120a3283bd0770f754cfe38b933f27bd398638b8e6125e54fde38f8910a7eb4ebc9ef4e2d875e38b49d7d3af11f94fa649388d31d554f8612a86d49d1319e474453d98b460ebc29253d380ae0f829e8c7390f361f7a9e7c3b125714f1610e903aa76b13c431953a38f624fe29afc71b15e94c663049318a493492447e535d8bf224729acc66926a71e5481d4f3786b61ed41b48f3712494d363d7833ca67714549e6533981e647dc18452c98f1e4b224f3c9e720454cd6042819aa64f13d4330531989ea196a983c7ad08021602347c47927a21a3a982c7950f6d489e913845ca5fb0e749fb4c078db61b9460352f78b261694625529d8e2e4a72913c0d30182489a979c66d0e721bca968c0f706114a7e47c899096672ccc38f871d16292cce599872118514a7638d871916214a2e2818526a44f0c24913487b90f60ab2462c087127a231423c4a698d421b8c1ee4a6794d24a2c53385f514e54a2e2fb85fd182129a62fc85f30bf629a2941c04f014149fe5d385fd149149e625e865aa4e31c6438b8c2aa4db03c4050525985f6495e81c87baa49323642965237a5724a6291ac39f0d0948a693a863ca44f12f42648770a41f14740c085e8a3a712f422e51cd8e3a061a8e4c3ab0a5947061ce845ca3770e5c262845ca31b0dd41ac516b8cd61c5c8a5d05b0d15444e1798770941b28342c450e78f5a1b52863c083205215042a18391023a00d2855c1e7149d42a6068837ea127496431c5087921623e49ef5083a462197a4fac04713e9269e02389a6a0ff0bac82ac1d706f940f61e5863289e713cc06a50318a2e00d2811c71724ad400e3bb87b49ff31844493892f11a623c49364ff191b223f27ecce711295284e3c98a1312153f1699a85269f8716642d78bec9f2700d47a0c5190f113cde817910a9e5b2fdc6238e4f18713c8e52a8f2314a13ca628c813b25513c8e39c90329e3b470c2524f1781d6206a767d3491a693b3638b8bca9d5716942964ea7819e07ea750d0750f753a7e85487b48df719b439c86fa9d37185431c4e89841a1a82743c6d50dbe1022742c4ef0b92196a73ec05709491f86486894d0fc139c6494910e9cdb073406a4e6392224afa730d25b2155397e3358e598f2640ea724c78d1c91395e10882e9052539462d185a50b1e3002727c7392125392638b866b253939160729410917712d445d4e438f3e40c271ec057246938ee393929e82d3070c0b4486d838621b271bc387281d38d603a9400860703ac18148ad839222b2719c0e52045251e071894693231c5c4c844978e52125a4f5c0f32451205e2c689ea8087010c40b4e2f838a05b2716c71727c1388630193d29c3f181c9ec4e0f89724d626f7c0df239937b6172934c9bd7074c9af4d6980824922139c2d704e525060748940927f039c49f493b896a24ea49cc4b1127124ce16c8932925701844954d5d8c0e4e8a634c60518d128463008a1092b3015c4ac465d895219723c0c0410f0118ce30886329ab71ca49e74d59839e05026a8c717267134a608694189a47038c9a94d1785e24c9a68ac5f325e5344e302933a9a13043491b491781b2245a680c7252515121635c848499db1f9c9da4cd3809a46ea666c7052105331e174903c998b1c0424682b91983319465080a299571174019839d25060a42650c01d003e0a34069845c98fb1aa43f64c6982f217aa632c0bf01820a34019845c985b133c50dc2ed01a9285e2658569249d284e49487b6942305e446e4a0f84160952506d3cd2339282e2dc85409413170c28792e89403087438f92f493ff0b8c12d4865843a1c7c13492f511ee21924fdc20b04b127de479800d07e1279e92d87b4933b038c3f6d4670fd9266e10293f493272dd41b28a4893230ec499c498f9c423b324c3c6070a8525fe3d887af081925de03f8335021a49c43c4496b86be0abc836495d87620ebc55a495b988e0ec46164959855e24c634f891f841a08da46ec50f0bd1215e0ec92e490ab1e248a988278cfe00d23f8c79313391bfe1c791c68cbb0e1c23084448cb31af4a044651842241fa101cf3704c6080a326c1cf2209192608690c68c8b1c9c34084530e1518fe39783088a9b03cc0f981fb0612138630584d58fd24b5a24bc281058512163c18787215e0b8c12b422584020914112885310b510ae028809e87171084236804501be12ac1c2838b282e22a487c88a311960ee42d384dc87171084236804501be16542cd83b924f2137218fc5950b36168462042fb8e3a1a220c3c7950cd24fa43db41038e3a40ea056c6a92825011e06680bb00c6104c0568103008e061c17d841f0832107474c8ea528c6))) (q (ReplayFast.packedGroup 6 0x1ce44869023088631a431093e924d219942e886dd12b64fd2311c55b0c1603443118cab18d131960bc8c649e6f1b6c9b14c658ab6182c963906d27aa0d6a62ec72d18b7156c595c7e9165531663ce879f16d92cae30587da93cf22dc46444f7875e2faa273c4f709ce03522add4f3296a279c79b855b02f20d7c3289441042a0d6c1b48c6518ba1e4c62d8b2b0e361ed44938925121240bc98187e318b2184c9438c691a261e1481a86dd20ad53be30785429897168462554b593ce156c79b8c6518ba16b461d52f78cda1bd279bcf3702f21454a774f37a96a53eca7985f313ce156c97b8c3302f21e4c79b54fba9e653ea97bd2f70b3230caa7dd4b513ce156c5e1859929a22ee2a7cc7ad0f12209e33e8826a30f1cb41e4918693cf53844f354f5a89e00d2a79c50f02f253bca6b49e793ce2f3ca5a879313ce53cca7a94f78b5a2c6aa7ad3c50b5a2b1aa79d4b527571e4c0bc860506b60d7c1b4826f275553c61e18546a9df41b41ad8f2d29c60ca418754ed8a1a4a6c2a385b929d7015c1ef94e9806608daa5ad4e129694e5638b821d27294f1633587172789539e074881a9d3f1e4c74f5257a4ae1a2a9c8d10b2722252a9d5c7b5124e2494484902f2046429c22193aaa9cb16642d28b18a77f4efc49254e382f2344c31392dca9af143c94f49e7a9c252d4a6b89e6a9c3049418a94df82f241b29a0c79304324d02a6ec7172729536e2dc929aa9b3015c8da54d78be61694a68c79302f20d6c8368369062a04543da8927124a234c817852729a2429a4f3d4b5177a05e41af826f06b60da43c994b70c0a05e42f585b30886279aa6ac72d094952d663294b517a1534e28b867d282552d6a6994d518ca05e4302835b20da52141b4830f022a0ca4796851529692ce638f871716715356a698c6502f20d6c83692dd06d20c54a2d81151a2652d2a69cc65177d53463098503250d533e44f880e9f8b41b41af831504de04547e2537fa6fe1eea843d08726cd533607582d3217d30f63c68c3ca9971c7c38b8b20a72b1ed481c9394a9930d0c18854c786860c3a7f8cff1132153161a094bca98702dc472861c8abf05242af54c191f223baa5fc5bb25354bbe97787e2a97b049418854bb8c22522aa5cc3a309453f167e29366a93b07441ad47e18fc24d9aa45c72d259d4e2639c8af6a6cf19ac37a4f2da6ce5102632cf2d18c94a7e3028179250e17b4a2d8fc298cb05e41af906d18ca0c3ca2d834125b94a7682d93dea2d721f447f4f2d82f23cb4836913786820c3a796c7e50c0a1f6c302817906b64b74a2d81d10bd612340d84e8984821aba279c1250369139627284f2988314ac7f893de987f183c0bc9388987b4a7c3fc4b3382f2521258fd29d16651f163c6916a8ab744dc0bc855b163e0d6c8368369061e3a2468887c518821b5c61e4b1f82f230fc89b835b20da0c3c58f8e891a221cc435087c50796522c7284bed8b62166c5f64b1f82f241b418a830f06b60d7c137944100660da42ad8c3f226e3a2468887310d421f141e5914329161b5c3ac840d1e5a1eec492902f163e442c61b4b1f8f76249c4848b1f293a52de3098cfea93b1c6c30285eb08861be43368bbaa7d34b348b881b08ab74fa40bc8c3f06b641b474487310d420f2c2ad948b17f1156e0bc906d061e3a2468894410f8a0c5461f87310d420f2c8a1835b00664fa4a4586d70eb210341a18c5f0652156ca4e4bf98b5616545fc4e89a26e05e47444cc1818218a2632c6050bd632ac6608c6501a251f29f4d13702f23a240bc835b20da0c3c18a811527d230fc68887c506d205e4a4594b5a5da2f229f4c179187e44dc8368e89062a04542d285f30e621a841d193e90f75527618a86a1022a5272a59c0d10a013a2639586e31d1152c628b9044a95f043c0a153b18a2e0fec1d048d1a7622342a56c5170f1152ae22183a3093552a68179302a94f0d0418853d5861e0d049ea54a58242528e11a8314a50b168c9429072a943525402881b2a93f0c941ac53d5a5ba02f40e893d4a5bb0d7c96e835aa93b0e8c294549b898e1172744c35f06b60bac74452818f2e4a048395499875641ca5aec4d30c2618da570c20d28f11fae3f588a107752b7656e87210e322b8256ecb5d0e362b72a4bd4970e421c645905497982e1c6c5855495835e06cc07680a29d133a241469493803a00cc1ee54918ce64c42a47c61327a15236a4687190e362c3aa46cc250e422cba5b7cb6f0b462d5a294cc9f0a5130fe33c9440987b458c61e8739187d521ea438bb6a917344c28a86270f121ec496e835ea90f16bc5cc4c6196c216a45aa4c5f980a31846278c5f07da1ce48084f2d8b9631047968c48a8eb1304226849a9f87131c3144e51a90e39447e194749d5717cc7555487a91a522ca43548d986231042ce8beea917164c2d48bf8a91301fc0159440a90f30142c88c4ea8eb30e42cb8bf6a26f44dc307850f142205e42f684c728e9520e2e98540a26f44dc3079462a26f183ca41850d226d5216a3d835b03a206baa41c6e30c1e174c092854886bb01fc040835ca90318c47d94fed9e2a3fac3188feca44301fc910547f8f6a1e643cb8b42a8fb07ec0d8547b835e06cc07681faa8f30b841464b698f2e1e645b4547587a6519e1c8845ca8cb19e43c453038cda1ce4981934ea8c71cac967545f8a1a) (q (ReplayFast.packedGroup 6 0x1c441068a028de736cc11286d70e5619dc350860523861f6c3ac876b1f36543ca928033003e028c05f8257237e03b406080bd0a3600c473288bb0c0a443c9f489270c26224ca8685e9088605943798ed7218e408437bc36322111bce887892712121bdc5728b7d16fe19b438d86f28def443c493890927362b745a586f715b1399614883190baa1e2489987b1065e0c343148e911f061f74732550f88a2126a748cd411e2a053c7484f9b88b6340245dc8bb15f53e0e6b28f9b1f6a251c7c15133a2660cda732ce651ace052c756540b8baa4f327eccd251f5610647d74db39b66025c03e8fd90cf208c49ffc31526e7046c965c9a700693cfe3028f3e9fb31cac1128fd89fb73efc7ed87dd1fb93cfe28e81771e7e49bea4d85ec9e7f1814a8685e908ba05dc82e4db3844a1cac33b8fd89a8705cc2f442259a860f1c1e9860f044a1cac595807d1e7e4dcc05d812524ca36cc8224f3f9a8608c49324db382ea52126a1d2cb044a1cac5958db30ab63cfc6804b579d16350c69a4b5596a22d542d28b569e7f1cac34f952b232d36ce028809d07ba089434f830f062a454c0d0835b06520d0a112c6d70449356ea908e46917736cc5df43938de222ea112c225052a0144395839301de1dac9ff4393844a0a5480e872b0726182c3f491970ee10e4e34f9265044a4b2c79f91d707262f445df8b8117b62f743c785f306c61ce49374393aa4a4b2c8eb869f0d2a01441d1807d0e560c542ea89a7022a046c0d581a11ab6465c1a18393006a085c19690af0a0614a45cc8aa7177a2eec03787391acd4e261c7940a87270e4c2f64f3fa5961a7c34a8225052a01443958f3f00660f7418a86110342465c680828f019e034c89a85eaa2cb54ec54a4db3969a2f445c08db317b93cfe39582911406340267ad50f19ea3cfc79a4b838b5e2e0a7c7cfa71e920a5c7c750cd867a3d1e08787889ab73e8c7a382971f152bfe2b1856b20b108966ad8051044a03bc051872b0ed6410a501c7110e920a2a4c5c11b0069089634f9535044a280c34f86951ab640743959265219a18441e291970ee21fa4a63898b00a20e8c03e830f062a2bfc08a811b006a085c19690af0a062bec2948aeea19b40740289373017a030443787710fae1fa4a99501d80a245927dbc0d108153e162b985670f113b5e9c48af8844b280c34f86951ab60144395828f017e0bb40518491252a1dc43f48051051e02fc05184910c220bac069920905da0b2c067829103fe194434f8687061e0c540d09143226a0d0c18c8aff203a3b5c3ee8f491eea35047d3825f007a089276bcf591f6e359c7f7901b1f0a407c76b80eb04ca12cc866551f8a2a5432501c6951ab61cac68087110eb21d248218a0295ff2bfca914a03851600cc0288a02aa1f543ca8f553d898214026adc2311ab554ee1b68a9eaa730bc412b4d5b9ab654d693292ca94272ea45e28bc717921c6450951fd8e5647f2788c5f52a69356e9328d5a9d1b34dc7888e8caa6f2e041b68b4caa6b135c31e4d5b9ab61caca9591fd165654ac028809d07ba00cc1618293019e034c028809d2a670f741c9838f20e254cc314950caa67175418a81a1226a4f3409f8588aa6305dc2f65507979e1ce45e653e98fe233fc863836d2041431e5a58739169140865bf873916f940768108f571f6a40648078f831aca407425a86a904be038c9f44d5b80a20274a83872b0cea34043868d5b25960e4413f90c727964172a87c26504be340a863d2cb0122014403e89a7218d54260928316a18f143c30780d5218e05cc29e950f0bd1541e39595092a62541a501ca030fb554c639582ed052600cc1ee8759243d53ee74994faaa5b1ec47a05509aa121ca43ac875d0fb654b4a94552f8c262592a96c2b52a5706ac18a552984620b22a93c09d27592dbe5b78b66aa4b521ca91cba5177e168c5e85487a90e16a42d28b9caa433a440a58d4097db169c5f6551f9eba3cfc68e551d80aa454c1ee551b83521f6aa8ccb7506da2d02a8bc60502e617b24a5c88d12954b1e30592c6aa2b042c3c44c598f263162a89c1d30c5154460e8837caa1f074c0d7523b8c2248eaa86c6050bcd542e30292ceaa131ca411895078eba0b0a436c20510d9541604881b0aa0714742f44fd984621a824b2cfd912c95406a8185ab2a01540e5da859f173153eea7d8bbe9d2716b474955018b2a2e6aa7fc793267d53f63c9878d267e148c73154e18b5a5382749c5a11769300674985ab0b2a3002a7dc59517912bfe2d685b515fd2c062d085b5160153ce2d685a1163153862d08c36a9a353442d4859317fd53465fa859d186d3a5e5cc859d1769120624087da9d2730e42cf8bf699773a5c65d841d1d2547fe2c391ff0b0152d65cd8135167952265a58135178d262e023898aa7ab09bc9ea53f582f217b29f4c41d0fd94f5622186f8a75702fc05e837e93e30e3c20644ed89da13fc4f853958cd61bca311d4e10c453f1609294c89bfb1e4c9ca46238c4637f45de855b0fd242445d885f929a137f69d5862289ef0ec427b46238ab6188c689c61f1a2532ae30f865a98cb182ca45495b9f6e37f41518f588c47317458f8c6517ba05e41af862325ba2efc0bc835b06be0baca208025003a41b4a44830f06523cb4281895b0bf22eca4adc55b0c1605e4a4a87e9022a09bc2938fc511ae) (ReplayFast.packedGroup 6 0x1ec4a5649f5858e0b24182829293df185489e49ed86b6074496e4529836a06c408d85288197032c2c686050e563a5c092929b16562b744fa804713de16644f64e978e562caca9280ca9c2316cc6084e078e9254fc3b84dfb9d2e164c2d48b9a9baf187c9734c9b9c0e337ca1f8c9a98bf01bc21440cb81961cac59540cb819618140b78125036606d40e6943515bb18140b781251406488493290012089280e1e385110a8d25de3a2870c92b71c8438d8bb081971b5c06548bb8f5a3d02065c60502de1cac4ad8f1d019514a603f8034819705bc065852915f6256c2ad86050e5625dca4287db0eb222ea4bbc55b0e561a8433c8a0292b714a40658afb1bae156c302816f0e561a7c8cb869515ba4b6423e844d0baa0c3c8fe8db912b6430c1478343017e033ca5881fb18be18a44bb8fec9baf1cac0b78605019614a457d855b0d3e1a546eb8a0385221f6c3b585d51b7122ee5ee8ba517b62e045e88bb30e7209c426b91c31f3114a606589f50c0a05bc39586750fb637ec29486a10eb222ec04192ca8a5337ec302816f140611542944a03a94a0f741c888bb140537ee79e816f0c0a52947ab872b0fb619d46fd8e11078a3cea79ec07f01020d7a79dc3dd07221d646804e118d421d649654dfba94a19d439580350512465c3864dd78e5638425abcfff1fc514a6395954888af3e1c9db8f3a81971cac302816f08ae14a434f84a30196156ca4291970baa2d5c1868fd51f8e3e2c6f08fdd1a6a470c23486f126922fa25abc16f0c0a1cac22b85290d3e128c1168697046a1b5c0659221036606d40e68dd7134e500c9cd862916ad375e11682350ab64fa430989a716af2d5c0188f3e96af411428d950c8a53115c302816f0e5614a456ed1c3094114a639586d70c0a115c8cb80cb2a7605bca5285d5062a0c3c1a185290d4219dc56e807f142702e4061947c8a5304543dd892711a60e8ca8e87850f62543430987f12a0e3aac5ab44578c0a05bc39584570a521a7c78e452988ae1b5c065953b0c0a05bc39585d5062a0c3c08d83430fb6470c3ac84a507461a5422694b10a52178c79e4529822a1eec49388d3142606742f485030a522d5e8398bbd17761ce44ad4a13836217940b9878902820ca4748907312b625de3ee8dfa88af05bc30280cb1bae08d41168fb5073a009c34b80830dae156ca9d872b08ae1f6c3ac89770c26178c9f481b12736544a4bbc5d5045a08d42ad85e914260c340ce8fdb16ae25dc1bc4a138bd205cc0da932506221a5c3c485d50ab6521434f936306863e2418c8f832a42284a7dac45d200241726ebc0831bae19dca528adc972b020c5ca40cb8c0a1cac3ed87591a02115433a872b0c0a1f6c3ac870d010234040b78fb51bae08b414580cb259740047cd90449baf52946eb50199e923e9c1518de69f6b19d439586050fb61d64386808102de0a24a528f571f364b2a7c4cfff1f8e0ca47f14f5782ea046c0d94dd78e564dcc5344db99b723e246eb829d1e853cf639584a50d2a52c4a8981b09b7336e414b82a31b9536e66dc829b1e7937ee7ab8dfb05463ed27f4cfe9203155363ee8f56a0e72bbc5758af120e6552e57785f315e5406e26086289fd3406c3ee8fe8aa431854a908baaaa9334043ad84a0aa8f17cc31e55458be617d45d3554381720314184554181e607ea800c11b02ee06ca7ffcfff0fba4002a81c1772a0552c628a93e4a817034ca584a13aa1a110c8dd940b142554fe17082e70e1954ee30291fcaa6b0b8414555338baa0d0c7df54b3817a52caa95c1d5028137667ce8dd905463d12a91c32906b55206a408f02a1a7033c8694add8e562b745345321a37e4c82745c14f1d1552c606083089bdf01146f75485841a0a429ffc72b0cea1d743864b95872200d25c1cb83170e16a45ca4b838b4a2e0a9b9c3910d41280e680872b0cea280c708c01d006629a21bdc37b1c52329c0a78e1086f740141bd8cc2a00b05240a58cea9a2312cc8024c6185d60a4a112c6f104e905be395822502de183c09285470a92143459585d2902f0cf419c81db028105be0b7872b1656344411294a500fa4dcc63082310d420c543c186770cf2046c40b80349a2306940d4819f29093186395822502de2cac2ad86750d424dcc72894a500fa344405180bb017a4e6c96e81a129912d5663085af16a94e6ea5893e49a2308b43958b2b0ab6529403e8d110eb219144d3904502ea4e6a9b9d4a50e56089403e93ff04621a8418a86770cf24dca9ffc16f02f24ffaa90cb9d07562eda9ffc16f0e562cac9ff81a5035252129ffc72b044a05bc595855b0cea1a841af835b05d6445ca9089f527fe1d64a1254b1aa5a52c2a90c72b044a05bc595855b0cea1a841af835b05d6445c1b489a727fe1cdc8b153ff845a19d4a52872b165601f4680939b01464b349d587710fae17540d7811b061a41145ab839d23b14e6e3088645131606ba7d1cd351f46098c7b7416f8e562cac0b74fc389ea4b32732c2ef04ad36ce7e185ec8de74b64a4d858082df36cc379822500fa1cac732860500fa013c11689a7208a046c79f81770a3a05bc0d7809303f5408617987529daf132c2054db39b66089439586750d42013c45d8455014602fc33a86050e5608b43ed828b0eb21c320b7c16f035e073c0894e658d422b7633c94a527fd22ee33a872b1a02))))) (q (q (q (ReplayFast.packedGroup 6 0x586600883f0ac2f3ba473c814f1a0558561af81d706b1584e2f985f71449584655581e7143d58369cc80d4a5d7095c19f4a71a5d629c42d58a5aa5d7167c2ca8a58a59f007401983e0982b17fc9674a058bf617f460a49f98a1a504a4b6c5050b26149a4b4c7312c19259e08b8526835b1fa4975402180fa01fc9c78021035a259c2fd85fd0bee27e49cb8a0492cf25a42fc85f312ce4e5c4b6560f8b864a82b06c60d07a641cab05c3cf141547be03e808123dd58262e1898680434e3c010807d005a00a400c802b02521814294560780fa020444d51898106020403f9189273158162ff87daac071cd4821540781060204a0356019e0a053c741522180fa01fc0d680c3017207ec3059220abfb031406195fca70701f40409382abff18a42ff85ecabfb3cf41be55fb810602048ea55f98a7a0f82afbc5150bdd57d696c9211094157ce39792ce820b18341e98105252957c638c85fd122157be3cb942eabdb00c428d92512bd73d242f355e9976e17dc52455e7938617dc4af542fa85e4d22af2c2b105ca0d7c0eb80d4abc7578413e8358abc300d40c0835a948717d42fe8a42abbf0a04aeec18106bd576e040808323ad576614084972baf0b1c07780a0abab0c3c18880532b85574e1b385f7122140e681c868c995716f465555d18c264a22124c20104c20922ae7c8a711415736248924ca88b037ca8184652889572e3349378ab930834aa8529d8e2e4a72181c0eb0605571e3d7833eab8b1ca433d870cab870a0414482369d131e8c74455c181220b22adfc21d0c7556f62b49056ab770ce419e81db219a4f9c0a04857a4a2215c2f355b9a57249daadbc27d06bd56d667d841f1ea146de00e91b6ab6701340524fad88463eb2ad8c60d07a61502ad7d52d0069465e2679196ab5b1154634480186da1e64a3e8801221d56ae38e9236a8b70764a2d547d848251f2ad3c05b2b4d56a607195a89ec70b6416a82cd1ec556a607380eb19d1569e02e8061197956960e081b9195d3c0607280e11e01568e9cf86070b6e568602a8540a11326642829088ab3f0db4185835092ef19ec4bb559d8212042c2f4559b8c1e151a505c50d1415485627a921498ab1d1444c4c4798aa165462355998f0a0ce25a4cb7d06da2d2263ec4b918f9565e06c8070ab2b06f40748824ab270bb41495421897e103a745c65b01ea197a740c78f0bf624424f9c6f113e539dea10815b1d1532d665a815b029e3a0265ad593196932c6658815b1ced564e0a88d26996333f40a88cb0ab2300b41ef558f83ae0d5c916558d837a3a7aac5c21122d9562635c8788ab0f10b437f5467897a519aac1c01b2b055616018801b0e4e1c941ef435386160d4a7a4c1d9030538160ee8144993338147a48c98a17b01e403b8d9a86070b4c85e8302ab0700c41ef5581895e0a8ca66557f852e42faabec7e70cc955ee87a82b1042d55e610882e904a951eea3d81cf035d54ae086952aaaef13141cb8410aaeb0034009906aaae71854ab8c1e7149555be1c8949aaadb12ec2578636a8571c94a15556b8faa0b0aab4c45524a1559e0838142aacb0bc412d556383b6051293cc62124f2179aab0c5ad27ed220e071888300e11ffe3ff8554a72312a426f531f8bee4c7a9bfc59927214b162fd92c4922b14142c9937e8fbf1e5439c87de8fc724543f1555f824a4b0aa7bc5b329ed238630e816b10762382aaec60d0949556e482894caab3116c2f355578a32161aaaac3651221554e3c583650bfa398aaa8c0571729553e2c993950f75405e25984ad0976405a4cec2cf13391ff63cf87fd213d30be631871d185d553614382790ab555260e68182aa7703ac26f481f80b6207a3abc35b0ec21d5c176870709920a4c019909508b95486857825892df020403e82c112dd54763629208aa0f020417480d4aa0712c41c483f0909f07244274e0582aa053c702542b8cea1c3246ec60111b939de0a78e769ceb038c0384e2b8cf6498a709c063285639d4715814f1c2539d60a581551ce952b62fa89109f833f043548fba9667181459954a58e0e1172a4cc669020551f61858320a87f224c1a8505ba0b60beaa1ac5f30b4a424a9fbc5fb1c294fd668186a91a5d4fa697886b0a7bf13c483e53b78e2e23dc48492f526b6086413782c2a72b249c4698998a4c71ca493146d18da254e2742c6091d090c0e16983029a23184c68850018c0a40024bbc72312ed48ee04e923aa6e71c5c9ca53678c0a4fd29adc71726cd461e3069186a6931c5c9ef52958e624a52021c0dd008538863938e209ad3036c6b44dd78bfe375a96ac6052a05486630092d49ab3041c6ac449f838648621b8c1bd06e1127624f87d9093943de354935b21ee092a965c78d27ed253e31b894f0fc541c602a907102514a162fc949887bb01541ee51fd84321a428cbc2e7269544f63868cc70da9284e03f807d142541ce03e808309453fb603f80830bd93f7609d8fdb8b0e3b5c2c24fd582760cf27dac5f325093e6625994709f170ca43c4439387120e4a7c4c09309412dbe3028b6e9eb32e8439c8ba29e9305540a48cb48d9f1b3c3c44b6faa1a17b491f81d901a92d565aa8b6e82df3d24aa68f588197032c0b7872b04620b243b594249f0f1dbc2504ea7817e3a9a7c1cf6504c234aa7a0c03502ea0d6a79dc51707413a5e1208bae95bb) (q (ReplayFast.packedGroup 6 0x592cb3e8d74a0c7056c6b786d105c61532499c933039606fc6bd8d6f05ca1b442a64933883a5b0425c806105b201e405b88f3104a418c40288b12ce624cc3548d7326ea27fc6b88319007a01c4b3a8d6b0ab25864427493380f20b6425c967300c25b0441190cb104a22c420e86d10fea5ac41fb8d6b0a9659d46b98933028959ce03096c11046432c41288b1083a1b4435189192d620fdc0098d6b0a96051418c824d2ce543f620a90fc844b0b64112557f80f255fa49ac8c9116e1972368cc770da25b246c189351afe03442118d7d24121af4b598d888da35b246c186d1095a361c0ee81d32d2635aa368cc772da235bc36880771ada075498d46d18da235ccb598d892d720b3cb4f56b9ad663624b648d832d825ae43688d73036e4564131969eada715c46b556d1ad92360cb6096b90da235cc0db81cd03a231dc6b68d7b00ee0b6c8ac82632d6635dcb66c75d1b115b060728c76ad7331dc35189351afe5b246c186d11ae6017c0db80d12d825ae420592d9071e360403d933710355b063688d7305b65b02b5cd6cd2d715b3e9048d7cad9b24d421b8d7e926b5b246c186d11ae6017c0db89351ad6076c0ea81dd039e35ec6b68d871ade0b6c03b80e918ee107482556cb882a479a49ac9352d275a4c6b74935ad92360c25586d11ae607340e981d118ee35b46c38d7b01ca156449a56c9ad9231dab60d6c11af55b26b5996c78eb63622b62c0e32d871db46bb56c183a2076c98d8d6ead7f4da4149566781c631da368c6d10c2e599ab2ed65d1af55af636282568da31b446c496b318ed1b46b5e86d12d7731dc98dc14f1ad51b4610582111aea1b446b781cd03a235b41b08d7b069a1d74543cd751ae235dc1608297150d1b4663b86d11ad6033cb598d891af25aec1958a0e8da3033cb5f831918ee5acc0a7806f1b1235bcb5d81cd03a6082c9b1931b1b0e1b443518d7f109e156425b883111620fdab5fc0cf04aa082c63b96b32d763622b5ec0cf22d95aee6b882652d3d5ae66c2933302b6073c6b756b3ad66053c6b581db1af607749c256b78c0e151ab5ac4b9097612bc25a8d7f1b0e360c6c084332b795ace6b781d11af6074c9c256b18ab20fdab33c0cf2cce0952b57c76d1b055ab6abc80791ae95aae18c8254ad53133420856a7919e20c2b3ac2e326ea096cb3a8d70a2fb03cc8be56a589520e1c22356a3a70a3622b50c7dd1b115a7e3ae8d76ad3b1a8cb4e8d8305e2362406980cf0fba361c314864b0c8635bc0a88d84ad3b0ba46ba807905c635dc1788d8900ba0b2c07584af104a435c44e883b0e861bc43ee8d811b0e178c6b6931b2d370d340b656999b1210043ee8d870ad25a62a1ec1c700ba0c7400488ab21de440c007824c80130024005943ca83f01e4102965b283d5a6630f92c31b0a1b6ca92569785820a5c1328a8aad2b35ac1988d7a85ff0b3414b82fead27053c63b569181e620dab47c14f2d1b04fc6b5568b8a961564b345241839207140df8d6b1ada49046b756898af6361ab43c4351b0557fe0ef87072bfd5a162f18d80ad071ba41495681883a107c6c186431b0959fe0de82d111e559f603c82d71155457e16782d51aee457c6ba4975898625d2b3dd32b2cf312ac25484af1afe36046c496778d7a55dab3ac2612ce735e41958d72a62b454c98a5671838e35e41958d6aacdf07740a0558b85960b3416782d31aea35ccac58d88acdb35dc13280eb05a64ddc17f82971ae90a6614c84e2acd74cac63b88b504ca00f49b25669828e35aab33c20b0629599617281d10a99598e30792b4a6cb0394038491381d6138a45ac41d18ed2206b2c8d73041603ac45a88c7122643e447384b900c2107427182990d464ddc9b18d7505de4d946bd81c71ad6096430bc32b1af10a6620e84b9123245241fb82991b02185c1c68d8686031bc4166930d052e43b4440830090eb0b6443a566185c20c24b2fc2af062959761928d7899e701e4679565b84c631dab2cd65518ed595e35484b921f2440c1f980130159595607582dd04c6594e20e8c7ca8cf11f4a33565188fa35f2b27c6e90e8522fe0e581c3117e361ab26c6491af14346001800b21a122fe2f18d6c871b06dc2f18d6d038607046bd8d6b05de0cc41bf4299871236041c28d7d000e00341c182d301d612ac03088251046206c467889d2256117c27182990e861a8c3548d73071a361c2ef8e3d1ae24c349bb8d74871b03ac16987dd1af60bbc63b9363103e09946b842998bea0e241c2838d001a03ac255806118da1c6423c88bf1186241c48e86f9053243a2b25d64b1ade45a40868d6d038635ec9d592deac9706e46848d6cac9315ec9c2c7dd1b0d1aee35d9384ac8f10c432c4ffbac8e352c20e8ffaac8f105420c8d5eac8b0c3c188964380a604a2b20cbcb0b4a2ee2b1fcb4706da2deab1ec56f0aca1e22b1dcad906da2b92734cf0f19be054c7345639968a0db45bc56378cd21ac2700c15302b2056c700563595de2bcc2d28afaac6715fc3c456318f6216126a1c6051a8558be308849a9ebf3d7c696562da66e393272dd62d1cb611a46c1562d88da11846c051a981ca46a49c8562b8daa1b9ab14c4ab0c6a106c2715627897623cab12c05707c5588eb0f84deac4311849c886f12c3f232445b844692670c64499539188c24e42b0ed11909bd586e9bb9375058d) (ReplayFast.packedGroup 6 0x31dc6bb8d7304c60ddc6bf8c7d2caa104c20c96811b0635f4a9e847d24a10dde2bd905f08210d3e45a8c7d18ed02c601480230da202c406a86d31af635e419393aa86931c0c90540b18da635ec0588d73021a1b2422483492cb635dc6bc835f06ed0d26086810f069235fc26584c50bdd0d264368d83016235cc36484491aea0814253805f021a35b403b80ab01f631b43828d89099e13246c38d81038a22d41c480b711562094835883f21f222f435386ab1c5e05aca81844b088a0d241a785530dde4102382c205094e04346b680ab015a1aa44318cf3116207143828d87071222162638d8090db1b242248d75094e03043698d7b016235cc0868d6d015600a425f9107098235fc6c48d870d52071467946c9ad82360cb628c7688931b4c6bd84491af20c9cb254449894e02c46b9805f021a35b403b80ab016e208c4558825107e432c47390f9117a1b246c48449098a12f46bf8d830d521c1400980ad2cb635dcb27802f2cbe0a32382c91918ed11260868d6d00ee02ac25380b11ae6017c05b883f104a22f43648d89115643e407d802f1b02112414983451c5e361c26584c11afe360c354914918ed11266c084a700ee02ac02f8825117a1ba468084a70062006c225844907120e1c22f8d7f1afa10c41ef46c9894e03ec01784cd099e13246bf8d871b0238bc1c486c88da702c46b9805f021a35b403b80ab01f600bc1b481c30da6130c442883f0e0a129c26684cf099220946bf8d871b0222f47178389069a457c22547058da6043c35d802900461b4406a8885107e1b4c261810d1ada070c1b480b11ae6043c07d8031005e46643828d8110da506cb4d8d748e0b00c4369870522e635fc261810d1ada01dc05581c3016235cc02f810f0052008c36880d52332209445e83890ea61ba422547058da6130c0868d6d00ee02ac0e180b11ae6017c018810f0052008c36880d52332209445e8885107e0da407d802f1b0e48946c08e2f069a35d4a0d87050dd21e2422583891afe15fcb5452259ada21b4905c45d0c0617a2436c05f0dd21c1c4368d74a33346646c384b7096635fc6c091c7ad525b74b1951998da245cc6bf84ab1b0646642588d80a33313e427f93ed0f1215f431451738af65aa2442c6d3098604346b681c3016235cc02f8077021e02ac01880b7238e361c44284ab095235fc6c0857b244a55da442c031021e1b4c0868d6d038601dc05580b11ae6017c26180b70052008c36891c71b0e22146c191731aee466463b51c7895a12dc6bf92252d0e5022261c02300521b4406b96c101aa130c6c146d3804600a43688d890da6035cb6080d51b0613049c2515f8dd2506c6ba46d39b1204346b681c3016235cc02f807701561b4c43888ab21f2457c2a596491afe1aa470783f9002641ac8b6c06f18ed457e9c288710062482c6bf8d791c0a02c46b986a900be04346b680770156070c41190cb06d2043c00d802f06320cbc4cd824d20d21e246ba82012cb6506c6b88d770cea570c9a24871821a12ec25c84b51b0e35fc6c085752aed1b4e36886d30f5a1ebc0a246d39b1204346b681c306d202c46b9805f00ee043c05580fb005e1e2433d941b1aea08141a6887104ee1bc46c0915f0da602da8afc10d0062008c01486d1094e12ec25784b908ba361c6c18d7f09ca15d48e3487181f621c4369c83f02d902c630b80b08d9f1b2c36987888d93112c1a29682816b1b440a287ad2b1102c60178254815702ac165802f04aa02ac0588d8905be5972058c0ab059600bc8b640af8d921b3a055c2cb004600a401786d11ae60b3c16a8d771aea02ac0579157051902be6b982d51aea0b6c6bd80af06ae00c40148023003602ac16e8d89005e1c140588d87016a14647c9857d022502d628e95fe816335cc16a8d7505ba36243838d810dd20b6c6bd80af06ae35b41a282cf1aee00a40558c77004637b46b7915f1b0602d405880fb0c6238bc42188bd11d2112c224861d07124cdc2a58d7f249e20f60ad8d84815f35cc36882db1af60b5493d8d74815735cc16d8d7b05961b441be82dd1b1213246c084cd1afe0e242678d8705aa35d41678d7705b635ec05a80af015603ec1a283571ada38bc41e8843117a112c374896b1ae208043f9803d18ed457e16e8d890da2130c8af56dd89921c0c9ab56db8396592c1938d7aa27f44fc489564d839207140e58d6b1ada59346bd56d98da20502b3ac05b0c5a163425696c10da223cc463967526660e5c26294c30a961044b6c81450d6e147498856d980b618b4b6086d12986153cb6bc1411ad55b46b6882132c7a31dc28a90af0afe4ccab0fc4af09a6360472d96750de20e1cb0f56d58c5a109c9198c02ada300cc20895772d52103425384cb1b0236246c396d11ae608446ba86f1086e10c46c28c771afa4cdc31683872c3e250ab68c4cb1b0e129cb68504b837e412ab68c413086e10c46c28c771afa4cdc3168387007e250c72288c904c222dc6b88447041a5b263788d74ad7310d48e35431a862513ab59c4af05be22aab4fcd7b039606f46c38d6f01e635ec0e38d6b038635b408681bd1ade1b440a0861f03f539d61318e74aceb5b042698d811cb612a426e567385e61b441bf5063a0c635cc3b69619acb635da831c3850972105c35183f321f201842c690631aee038c1328d712666438c1958d7b2af2))) (q (ReplayFast.packedGroup 6 0x1a60568d6b026a01a46bd80b71afe02b46b585511b0a152c0048d87004600a4368885b1b1225d412e90530eba03e2034c0b71afe02b46b587051ae60174055831d109e216c6c4886d1156435c4049103049a0fb41f7806911bf1b2463b40698e0a35cc0568d6b00ba03ec11e87ef00d231da126c0ad1ad602ac02e88ab220643e43828d73016e35fc834824d002645b41f9485b909e1c146b980091b0e1bbc6b680b71afe02b46b5805d0156008c354885b115641a487c91032cb609346bb801323060fcc45a8d8290b700246c386ef10b635b2427c0091b0e1bbc6b6884f10b701ecb42484f909e35dc3828d73015a35ac02e80ab1156440c42d8d8905da35d4b2d916090b702dc6bf80ab0d52596c125484f8e0a35cc05b8d7f015a35ac02e80ab05ce0b846c48d750d5201e4862899a8e0b00246c3870505d235d41788d8900f202ac1718d772cce02b46b5805d05de35ec0e38825117a20c63778d6d016e35fc2f189391b011c163778d6d022200bc12a825709871ae4988425d899e37aa05ac02300521b4406b96c101aa13046c14009805e00246b980b505de5aac0048d73016a0bbc0568d6b039202dc6bf85590dde35b408880ab01f600bc42788311162130c877807900f600346ba8d8107f20d5c3518e5704ba1c241998788898700bc38240b5801235cc0178d7b016a130cb338d7705c61c1638286a304ad130e6bd80b71afe03ec0568d6b016a213c41680091ae607242ac805d015643bcb3e8d7505d221b4b5040b5801235cc18c80ad1ad6072405b86130dde35b4088802f04b2095446f969c801302b46b58009063a2a1c6bd400990b635dc05b8d7f0986362435480b5015a35ac0e48559015603ec382800921dd2a1e42d8d77016e35fc2618d890d5202d4368831906fd02d605b8d7f015a35ac07d82e105ca35d46bd831d016a213a261c85b1aee0b9c261886d8dde35b4017807900f635d44368d808987216c6bb82e7098602b46b581c9016e35fc2ac80ab01f643bc18c831d2ce635ea42dc85b18ed22b6383959290e31aa4b2d884090b7599c0568d6b039202dc6bf85590dde35b4055802f04c621043548d8910b601e403d8d751b020bb4436c70703020a4a42dc0ad1ad602ac0e48d79016e35fc2ac80fb21de31ac9994841a4aa55d41fc482fa6565a4a382c0b71afe02b46b580fb004600a436880d72d8203546c184c1097a361c4568d808ddf059405682498a3a044a05bc249015a35ac09880ad1ad609243828d73063a35ec63b86ef016e1a8c18c80ab0da20dfc17282eb1aee35d4b33826319e51c1636280b68ddf31dc25380b704920c640568d6b0062006c0118029005e1b44999814f2d6a35bc6c48d170d9a1b1c6b9831d1af60bcc06a8f932cf51aae25786bd1b110ffe6bd931d1ae90dde0568d6b004600a436891ed01ee35ec8aa831d1ae502de63b803106ee02dc205437784920c640568d6b005e034c060825d1ae60c746bd92df2d2509260568d6b00ba02ac07d803106ee129c26584c5097e361c6c08d83039201ecb60882521de233c2a5854f1b0a09242068413085e4e446be424986ee132c6c380ad1ad6129c0e484bf1b065b0407d80ab098a360403d90ef0a9e36142a5805d1046432c35183ff18ee053c6bc8d6f0d8a1f246b985d30ba2266c12582490c9e144c6ba82631ae2151c4ac8d7686ef31dc1bb8d83015a35ac36886ab0d9f053c8808d6e8d5702b4999437780620ddc20486cf1b0e1aac63b46cfad8200c41bb840b0d46102428c854b015a35ac05580fb039212b487780090d9e35ca05bc0ad016d1b2636480708da7098c73a86c9800a0912355c0ad089315a49994377815a31dc05bc437266502d6417899a8163132c26696a2815b02ac07d8031021a043c6b6807701620ddc0568d8905ce0bcc17682f11aee35ec6ba8d732cce0d3402f80b5016e35fc8b98d87238e360471784b321b102de05880ad1b120bc46b9844905da35d41738d772cb6458418c86d1016e05122bac1fb1add02de05880ad1b120bc46b982ed1aea0814055801b05ce35dcb2d805f021a35b41798d7b069a599c1b0837700ee043c07d802f150e05b4420883f225602dc13984b7052a361c11b857d239d112605880ad1b1204346b682f31af60bb46ba834d06ee03ec224885a816b02b46c4810f0d7502b61bb80b1021a35b403b810f015602d46bb82e30d5602b42ba905f1afd15d66b9805f0972435cb6096ae815b1aac42d80b1016a35dc1718d7300be04346b682e11aea08141bb8077015621c486b85751afe02b40368c768aeb02c405a8d77021a0b946bd80d3006210442ba93848d5704346b680b1016a35dc1728d7b05c235d41a6837701f6112641d816c816b11246b98d79021e00bc19580b504b11126b2d96670892361c25d8c7706ee017c0868d6d00ee02ac45590f91046432c36886ab1afe1aa4056906900260c641fc854b02891aae1bb810d1ada01dc05580b101a6043c01886a708264182353d159103e1a8c01f96ce889300c422484af0972360c6bf857b2d711126b338c7706ee017c0868d6d00ee02ac45580b101a600c436884491afe1aa4b2b9069083e0c648d78d84889315ec20884090d46104c8ac43778162034c05f810d1ada043c0558031004600a405381c50372070c6c38d6f1af6414c6f682ef1b12) (q (ReplayFast.packedGroup 6 0x3604173808301a90b566bb96cd1aee153429c8d7505aa5b0c6c196c118ee016c43a80791156440c4cd83190c9e02ac03380090da2175c6c0808301aa0b94499cd7b11cf0c74b4645d79aee153429c8d7505aa5b0c6c196c118ee016c2eb88758c9e14e46ba82051aee02ac033854d0da202ccb4f82e501aa1d7418480831b120a546c086f110e9193e29c8d7505aa31dc6bc96c31b065b046bb80ab0a9a016c25384cb098a13346c38d811b12175cb6d81c91ad5175e3788079273914e663b853904c235c431f8d768a735b0c6c196c11aee02ac033854d0da235e42eb915b0a72129c26584c5099a35c46c38d811b12080403d941505ba432c473906a8baf35e4b618d832d8235dc05580670a9a31dc02d86d11aea01e416a88612206432c32785d701aa129c26588231b0e239eb6d93fb1ad5175e6ba80831302175c6c0464f9aea01e4b608c7700b60b9c1728d891af65a7cb5945d78d6e1af43898d890de2261229cd6c31b0635dc055806718ee1b448ad8959098a35f46c08485807e108c8d440ab8eda14e46bf854d18ee1b446c196c1083a12ac2eb8d81229243e446580ab1aea02048aa8d730eba137c6c4933705ba193c4ac82611ae1089618c964b1ad502ae13785d71b0235fc63b8d83083a14e436882251ae6121417193eb0156455438986dd13e63622112c54d18ee452445490ed040a0b54719875d1b125a7c11282e5225d221618c831d2cd1175e29c86d1010645546b98d7f0eba36246c187650ed61f6c63b82dd0c9e09846b8863f1aea24cc2eb8d868c7f0b84a1345399afe153463b84a725561f64a05875d0eda36246c1863f1ae6586c36e86d70a7236042638d87126659846ba453998ee1074b6086d1229243e446584e32722137c3158d7d08be0f6c29c860f1b0a07e4b148d6e8c7f0a542538c7705ba193c1308d71055e35d449982050c7d193e63b96c12ca518fe43a8d870de222122bac41d26c91536b57875d1b122a1c6b986a91afe1a8c2ba92d91b0212d403d806705ba31dc02d80090da25b0447382e122b618fc18484cb055e1dac6c38d710fb60984100803d1c1e361432788ab220609142a683191c5f5a3c6b7464f837e35bc32794029c1f109c3168d17a4024d92473d6c10eba36245438d730d5235fc351857525b2360425a807b05ba31dc6ba82050de218d46be838f2412103476b80d32816361c31f82950e1e0894b6a912b1b0a4fecb694635896a108c1c396208aeb104c5438d730eba362416e86d100ce10d421b84311b0635f468b915b0aea35d46c3807918d915d6368806722b635d463b8d850d4615d447395768aeb360c368961f0c5618d42ba4d17899613146c38d8100f631b62188d7d086e36142098c772c9a59d2543c6a30da20b8c9f587652c36502a46fd0af04ad1b2600496d88d5712ac20a91a280d335fc6b982cf00c25b0425380090da259646c484c9099e36046c3807b071222d4034882311e622ac865880521f20fc4b45831911bd01a600486d1039235ac0348c772a0622bc45890cb101a1aac3644975837e35ba49ccd89099e361c03096c1094e082c1088d711aea0b34abf885ba48207240e59694909f5b44b5e4411909e132c42d841111cf15ec999486dad820bbc17482f11af635d46c481c700f25aca42dc84f1b0a109cb60803307060e3c1cb8d7d1b0212a49bb95391aea58846c4484f886e4c2a418c0f31ade20ae6bc832b26351c1601e80d702b601c46b7826501e635da377c2cf00121b4440491030da64ccc355c319027d1546b3384e286ef098c167966700b61a8c86886ab11e50d3e6c282d32cce107c12e8d732cb631f212ec9fb06564cca126c43525b248441cd87630e1502de20f84251afe411c6be40b58cea1a82056cf85028102ae17886bf27d5029e1c7964680d3002436891e2804706fc9aa4009816e35fc3778d6d001212dc25896851b0d00260568d6b004600a436880091b0e029c1268d89099e0354417806904ba35ba034c34f014e09346c4886d0012361c05a80690e0a35cc05b8d7f015a35ac02e80ab004600a48cb88b518ee35dc8d98377115e22c4865880d02621b4a1bbc0b71afe22d40048d8700d21bbc6b695032d090d3e1268d890e0a35cc0048d87004600a412e8d6f232e586212ec0ad2d7509360568d6b2d26097405380091b0e008c3778d6d049a35dc8c18d8300d21c146b980ab016e35fc3548029269622d463b84c72816383c1308d81115e35c447382af2d921d0a12ec0a70012361c01186ef1ada09346bb91831b0602dc6bf87051ae602d4055834e849b02dc6bf87051ae61aa40048d87014e02d403480ad1ad602ac01180292cb621040dd8d6f22e231dcb2a8d82814f01a43828d730012361c3778d6d015a35ac05580fb0bc6360403d80a7049a36241798d7b038e453a126c0a70dde35b40048d870bc6360403487051ae602dc6bf80ad1ad602ac354943d26c235ec37882eb1ae9029e06980690012361c0568d6b01f6029cb6096671b0635dc1bb82e705c204dc6c48d75105622dc41840698e0a35cc0048d87016e35fc03496c12cce02d46c18d7701a60ddc17382e11b1235d4354899b28de20c2034c0b71afe02b46b585511b0a152c3828d730012361c011802900d206ec6b7864704ba31dc6c4824d22e2360cb2a8d7728064d2a126c0d31bd5) (ReplayFast.packedGroup 6 0x12b425d96c71b0501a600486d100d202cc102406980121b4412583192d1a094463b80ab015a35cc13182cf00d2360c12e96670fda1b440e481bb1b0e35bcb4081fa85330c6400486d102625a32125c25100d2360c63b80ab2cce02b46b982cf04c609743ad8d890fda10646be824b10c6227413b90f71b02593ca33427780121b442a581332dad094600486d1040b08148f1825084bb1aa4b63425184ba12c425b8d8104a2361a12ec0691b0602ac0568d73059e599c43896c684a301a46c184c118ee094420984192d025944280425180d2360c05580ad1ae60b3c63b82632cce31f4b63420580d2360cb638c77015602b46b98d6b00d2360c16782632cce1b4463e84b910e2107c2a585591b0a361c321901a80d30f9c05580ad1ae60b3c63b82632cce1b44b2a8069083a12ac6c482051aea020417680d500c635ac1288955044b016c455881f2366440c0028135048908160568d7318ee02ac13182cf0956599c20e87ed0d4659546c483e700d200241128d7b05e608141288d6b240a01fc0418d6d1b0207141c48d872252408437786e91172112a128c1c1039235b46c387590eaa17643ed4205815a35cc1028079095631dc20e80ab059e098cb33805b00121b4445591b32206152c12281352dad08960568d73040a01e42558c77083a02ac16782632cce016c00486d1044a22ac8d991030a9622141224225895631dc20e80ab015a35cc167826300121b440e38d6b044a091443190dd100a39d400381410a96485a112c1c7044902b6055966718ee016c004806505aa031416582f105d20bbc6c48d751af601e41288d83095e09dc6bf841d05fe35c41058881015a1a8c36187430fba1bc46c38d81262a0e3487e8d7c815b31dc055966705aa0bc41748d7504a2360c13b8d7f083a0bfc6b882f7015a1b444fd882b1ade35e412e87c90dce1cac4cf877084ef02b41288d8305aa0ba46ba82f11b12034c055966718ee54743628d7d25b218d46c040ad85aa0bc46c480ab04a2360c1748d7500f20bbc6bd82cb2cce31dc20982ff1ae202b414c82771afd0a6620984af2cce31dc14c86a313f614e463b803f1afa10f41a7831085330a642a640ad98ee02acb3382d505960ba46ba841305fe35c410582511b0601e40628065001209dc6bf80ad109e1b0c98a427798ee1b1463684111b0d02b66be8c77015635e4b3382d505e236241748d7508260bfc6b882511b0612bc069805b07ce0e1422080ad13f620ac1958d6f1ad621b487c83f10a9615646f58d86815b31dc02d80090da21a8c35c8919015a43e44368d6a84a30b541748d7505e23624055966718ee094420982ff1ae209dc6bc8435087e10ec6bf8d851afa418c1a7427785960bc46c482e91aea0bbc6bd830118ee0024368864f04ee21fc49f8d791ade44048c0933284ef01e4b338c7700b621ac44f88f30396070c1b78d871ada09dc2f1801312763602327c2f11b1212e42ebc4351afd0c0663b9667082601e402d80090dd21bc46c094671afa00fc03888051016221c49f8d791ade46046b581c711e612e46bf84f123750bfe01e826500e2202c44382fe84a30b541748d7505e2362405582511afe1b148b3921125b20e6c6c087130de20c0456e89fa860335d417b8c771ae20b04132864e84a30b541748d7500f20bbc6bd82f11b120b2c055966718ee016c25c85d704a23604a33839108fa1ba4a1583df117e015c4118d7122564c32128c2d505d235d41788d890bae0944055966710b60c046b8485b8d3e27eca5386e6909f019463b800904ca35c46bc820b13f60cb498a45d798ee35f420c825105aa0ba46ba80ab05ee175c4fd96971ae1175e63b8d7d083200fc12882d505e2362425c82e91aea01e41778d7b0596034c055882b1ade175c1328d711af20d3c3e48655048614022ebd66718ee14e6b38881e84a30b541788d8909720ba46ba807905de35ec16580c500ca02acb338c770d461b0c35c82510bae36043fa8d7d007e0e1420c8539228d1fd64bb94668baf36246ba807905ee31dc22186f107121c4c29c8abd083235f42eb8d710582193e14b8a908baf002498a45398d4612e4b338c7700b6002436882651ae235e498a8d7d0832418c1f98d8521f202b445581c71ad50b5603280ab2cce31dc02d86d105aa360c8788d8100f6175c6bf853909620e24132875b1ae235e46c4936321c6283c195832d05a61a8c35c8d7b1ad61e240e388ab21f20fcc1fc892b0826107c20c854b1b0e36146be96810f9251ca2ebc2d51b06019436884bf01aa00b43628435242114e616a8d8300ca1b4422185391b0e1304a8380d51aea1d6c6c486f10eb61d8c38789848a730b546c18c770a72107c6c28c7700121b448808d6f10565a3a29cc4b100f60b546c180ab2cce31dc3ad8d8905a6216c3fa881f0d4600f49b18d7085ab02ac63b85391afe0b5435186bf0d861ae46c482d3053215341328d711af2438c507832b1af635ac3ee8789038e361c71985df1b011536b338c770aea00dc003803f007a24646be8d71115e1a7c1058887227608da14cc4ab18ee1074b338805101a229c467829885ab14e46bf80ab05ee31dc36893631ae200f413285751016221cb36825712724faa055cd7701565b0c6c182d51ae60b8c29cc6c5109d0b56b618d831aee02ac03386d10c9e0b5425784a91b12)))) (q (q (ReplayFast.packedGroup 6 0x2e03c8077001635d46b68381048901ae0588d6b00d231dc131806a800702c46b5806918ee000c035d6911aed000e0018c7700d6099413182551ae2082c6b9406b80d2035c63b805b016235ac6bd81c7016622ac881882d11e6201400180c1048e35f41128d73063a41a4369825d04a21a8c035800f0aea4fc46bf854b2359089600180b11ad635ec0e38c7700b601a406b80b311e620141238d7d017e0024368968f1ade283c1128d708167000c6bd80b11ad601a405f80bb001201e403d800b1aea36040598d71041a55446be8255048e201486e825d141e35ca12ec31d0489095603480bf18ee098c12a8d72848f01a463b80090da208149958e2e8167000c0588d6b1af631dc13280b31ae60c744b840b3ad5a000e6bd8003016635ca112c06901820892059c0b300ee35b403d8d8100f235d49bb86b90f5e17943c440b3816235ac0e3806901ae02fc63b805b11e622ac40290f904a202cc1238d771afa08141328d71280a4d8c6bf86a30d5509460588d6b105e01a2123c0b11ad6071c63b805b00d2035c4798805018202ec05c800909a602cc6bb80f91af20cb405b8d71044b59aca8e8d7e816f082c98a40b380d220c463b4003863202c46b58d7b038e01a406b80c118ee4ccc0a78d6f265603cc6bb8263016602dc6be924f1afe107411280030016483473a40b7807e0814211881f100a002c86e8244816702c411c87b1067d02c603480d718ee016c00486d10d92152c05880f701e6360c6b780b3114e02dcb47815b105635e46c28d73064e15c46bd8d7f037a0b6c20e89f6816f01a405880f71b061b2425584ad2d1235fa059c8c700d202c40798d6f18ee20f403480b101e635bc07b8d830d9231dc2b8856d1afe361c20e894081631b240588d7f0ae2361463b80b7084e02cc6c140b78d9202c46bf857b1b0e15c46c28c771aee02dc6b9806901ae1bbc46580b31b0612b431684e281671b240588d7f0ae2361463b806901ea056c6b740b19aee02dc6b982cf18ee098c364854b0166201445390dd0162094412e824700260fd2128c6c90a9602cc40288a7016235dc05b8d73059e31dc034826321ba00246c180f909560fc40098245063245a2058c0b3100a35dc05b8d73059e1b242a58c77083a107c6c18d8504ba15b40588d8681670024368813f18ee35dc05b8d7304c61b242a5806901ae02ec05c800906321ec40598d870aee15b46c2841f0e0a01c46b8803f20b24c546be40b3859e31dc1318069096e02cc0df8d6f265622d42ba86d3000e485c43140b380d2035c63b805b108209746c1841d016502de00486d10c2e04fa059d1b3000615d2058c4b7114e01a406b8c7700b60fdc1fc841d001a4cac4ba88f2815b16642d28bb480d302c463b86d100d235ac0e481bb1b0e35bc633933280d301a436440ab871e1022034c0b100d235fc63b80ab1ad607242248d86815702dc6c180b300d235fc0568d73015631dc2b8857b1b0a361c213862d0dde232c2a840b1816e360c05980691afe019c05580ad1ae60b3c63b82632cce002436882d51aea02c46be803f0846081440f880500f6002c86e8d81048a131418c931d126502c616a8d75010202cc0348d7f00ce02ac0568d73059e31dc131966700b61b441c780b1115601ec6c084c5263a03546bd82ed04a21a8cb4c90d10826415a128c0691afe01ec6c084c5241102c616a8d75010201a46bf80670da20944058840b263a03542048d7b05da5a62058d10318ee016c0559667016602b46b982cf00d235fc2628d8100f6435c41d826301a60b546ba86d1016235ec1bf927b06320d141ab824523e635b2058c069016235fa16ac0b71b0602cc0348d7f015602b46b982cf18ee098cb33805b00f233cc45586a3101208146be838f04a250241818d8884a331dc05580ad1ae6098c05b8d83101208146be80691afe104c21786ee840b00fc2119364816f1d6c0348d7f097e019c63b80ab015a35cc13186d1016e0b5498e8d75040a22e4881829922c1081612880691afe12fc17486a308160e0ca1082051b0236243688067016e0b5498e8d750de202cc223845f238a1d8c1788d87037e41246b742f18af6192c72042e9840a36046c480691afe12fc3688067016e0b5498e8d750de202b46b980b301560b3c63b826323c2218205bc2051b0201ec0348d7f097e02cc03380ab015a35cc1678c7704c6599c36880b719e60ba41ff40b7815602b46b982cf2cce08146c0807b18ee02cc0348d7f097e098c35382510da21a8ca1080b71b0a15c43678d6a85d302cc05580ad1ae60b3c63b82632cce002436890690632239a16acd7b097e1b440e381cb037a35ac6c38d6f0af6192c314425180d2175a102c0691afe08140348d7f0d4610d41288d7b00d235fc82b80b30156599c0568d73059e152ca1e8d6b0af20e5c25f906084a301a46bf8397097e02cc0338c77015602b46b982632cce1b4498e8d75086a5ae496c86a30fea2184a0f8d7d21ba00fc4028e75084a36142b895bd1ad607246c34205886a4b62059cc77040a4ccc0348d7f00ce1b44b5a8d890166361c25684b31b06360421990f10e9a4b62059d6b51b1201a46bf8a170ad235f40598d830866092e35e9346816731dc01f80b300d235fc05580ad1ae6098c254842326ca360440283772aed08160348d7f00121b440a0857b1b0e) (q (ReplayFast.packedGroup 6 0x408639789f48fc31c5c3f05005895e533261ec71d187929a63958a688d1f1c743474e878f4e3a1a1b8c0e706e13cfe00d8f3ea00705348024ffb8c06543a703c7231c0d30066fd8c009feb1c5c8434fa58c0651d27c6c4231c6d1bfe82b86ff0941286e3858711099a286a789c0ed24993b9e02990a293cf12cc23086310cba279c4a1444b80c60204106810700a600d417581db24be217c22581409dbb01441c8848907bd281e06e8a069db7075c98e4d4985da1c1c92f44c189823fec20f841b082e3522260c4c11db610942108d529db73fcc2138d44898313047fa4e95a8da3f2a747c783103d39de3f493189cd30bbc12d4e63871e438272bc1e714a539062fa83b10b4a56e2719c5b31d4242b2717c5af125623b447788f71252400c9ed49858b7626124a7c615129d1fae397921e8f4b045c71446b18f4a0fb433482410d6119c633486710fd5383e3d1947c9bc710dc32c4d89822e48a22aad1110aa9361e3078a0a9b0b0904135455f8a0a1e5c2d285f30f6a50d4493892511a6236c2af896c9b07024407c4d818e6e25926bfc0cb0dcd35f612982169af7181c4c24d7991ee199c344410f8b8a0504083810f130d35de9df87b49aeb17e49e746178f1e185a6b9c78b1cc535c690c946724d535be3348e889adb17ec08b89149ad71fa43049326898313048044d478a1e350e9fc91b499e723dc469868b0f9a4e3266ccf8d1bc60a6c7d24c77ac0234aa636cf131d1e053c69c4c6ba26604fa633c7170e3e2be2627c66d278131060df958c98732dbc22c80d51863189c6a14bf98c0a05e4a4a4bed8e42574a564c6e301952b1622a88570a3a04a402a804d1c412af65f68bf917de167c6184abb80aa57e2548c50f271e4e7c2db861f1bae48ccad18109265a0e44a3385830cc64674506940125b12a1e3399412942f161c08391fe941f0a2410b49f782f251024f9c33b067a0bbc46f499faaf20d641af82ef03ae0dfa4cdc3df0f7e454a4c2c50d2536150402a83df00620e541c785810b0e07749f3813e816b1c9405a498186da2ba24bac515251125c625584de92bb199c3bb93a90e19256613b87872ad1058602e805b02c125562d987ba927f1ce497b493b8b3215522c7c58f060524e680a91d4926715b4a95492b8bea50ca473c14f02a232323b0c76124552316287845510ae151a12ac67504ee1cc405a8e21041a013c15a8254917f1afcab248bdac624f3409d933c916b1e849b886b0915f28b41b18a3e914f0d9c57943e58f1e0f9244fcd4908ca351a43acd8d1d2921ae43588751589221e90d8408910b00740178128910302fc8fb4875959221ac1d58aba90e3048408d882690db01548ee486b92ba2b22431c60309491116259844490c315d4255944890b706c402681ae909f014c02781b290870ec46204841821640c241fd17720420d6241ed31329e920ee3f290b0906f1cbca354831a4e608c41ff482f809a49b2415c0ed01430134050481fa436103240ac51d0a364112405c7e925b51bae39386ea8feb00cc145829105da19123f6c5a51c291d3634182768e0b1c143a68cdd04c23b9a3a6c26504be3362382cedd19ae098c76d416b808a036c0c4932302d51bde017801b046d1bc63948281058d1bbe306948a89fb1cb43f484fc8da71d1471546d18e924792367c3b105f51b261ea80fc8d7b08bc353c1210629193e18792a7045e04ec01a464b8ef217ec93e46358f76057441a892e8c2f17ec08b927c863f0c7c30b85ad0b6630c230bc31f189e0c7c2d38c388baf1e1419d4551aa721c322a6c0cf04ad14e66b28d670fba3502260cffb08463552225c68115b902de03280b6889339dc73444478a1a56c221dc3670e422312208c3670e42021c2fe887a87ff1ccc35043f98b1a557a1fac36d061604d42d08eb0871b09c4185836d06c60d421c0c6f706da05949488e9e86ef1e141b0c1252b360c541d191fc869f0e8c9da431d8c1e520a181c505076217e429243018792174a17fc72905021c42178c32906fd0ba601a82d58d060a2413b4299824e4fe418a427788aa47ea12ec22f024e0c5212ac09f017e03c483e828c84a31f5c3ea849b0946091e078809e848b1cd4a9342258f060ce2100c33706720d843d8952a816712b40e588f2800f12b406f846502d6210c41f88bd102a1114003808a81631f5c0da406b89064b3400f91d280d303a4903400b889e00163938898800702c46b58c77106e000c03480f32b1635da001c00304a212b46c380051afe02c463b84492cf100160588d6b00d212ac4174003800a35cc0018d7921c60c52002c0051ae2080403580b3100a4374122800300d2035c63b805b0532002c47940b3800a35c463b803d00d602c46b5806901ae03040389333029e104c6b7932b040a15d46be8d7f249e0e3c004c56520c1001603580b11ad601a405d8c770012053c6b7932b016620141028d7d000a218c88190cb1162089403c807b1aea57246c0422598ee01a40588d6b029e35bc99582051afa4ccc06b805b11564fec13b8d87142e35fc20e91b10ae900160358069016235ac63b814f1ade4cac0598805040a35f402b80051af24ccc6358244800b31dc1028d7d00d202ec05c800903fe001401a8575071e35fa059c00318ee02c46b5806b00d2035c02d90dd001623cc14c81c122c235b46ba8357237d) (ReplayFast.packedGroup 6 0x39063c48e13802e405269bc6bd1a6d380e1d88b989b131c9c84a4d458e461dc269bc01725764a1c13e8d8c83fb1cb40fe4d17839a06740f94cb3864a55e24c5c0170242262a64ac017013a033418283070c224be40d98e6d09d211341224a69820e05024f0cf470281227e44f8c8493b334143548d4493a310647bc49cb870a0ee24e1c1252cc526f647b91fc936f337c69b86311a6526be1b48692826304c40e58eb0934f1f74190436b861a326211fc30b047e0dac190497b8b5a045c367495f861a0dea4abc1171c05208620c8f1e900b17fc40547ff8fd217fc96b47f18c024ad2338c7d70ee119be3828cb502b60544658825f1965155686e88051ce907e625583f083d703942558d16837b16642aa40fd87464862066c09d01931cd416440bb8e3a390202cc5930ffe17ec02c40638e3a19a482d40278b9e3c3a012d5c306b1005e4d380170dba274200bc017004e0c3a00bc9a70dc6272c07e8219002e06f44d74017802e00944d386e3046e08644e5866901fa1e5401380cd019202ec03184fd09e2270c0f589b7079247a431989bd0c5207e430a8e8c83d71694a6e87b513b2249c47b868d074641f20dec795293103f64d386e513c1019e375878725110196337867080b3164c4cc404784ca3432013c95f004e49044f08793245626f42d0922b137a49044f087b5124e234c02c80472abe26da02cc9a70b8626dc023c60b0fd213f495b89af0606272a013c95f134e019c03186e513c203f44de80270c2614549234027934e1b944f089c30f26257c6c480fd137a25ec2c687b5125e23c449388d30b7226dc2f99437008e255c02c8e9f0fe250d483c836905be55b40de81eb1036009c2b5806500c62082013c45f136e009c00b8c951c260454186852d14d20ec44e540fd9386269c06680c90a961854314855f136e049491485f5135e143c1e480fca453166430a855503c2384a6c4c9a709e226bc2fa84d30f2636244db85a520f2184c30a89bd087e4cb26c4c793134e16cc83c86130c2a26f42dc932c92bf269c4af9229137a1b944f087932456270caf3924909a6362499686130b6641e26c4c9a70b1a16e44db81e71b1149264d386e513c248ac4e1879300ce018c4bd858d0b721ed44db892703ce045c46994350a4e184c2819247a5520d0a4bdc9a70dca27843c9806700c61104996897b0dc61b741d18613139627444b2933f239a1cdc4ec86eb135d48ae4d386e513c2019c27d85bd245548a691492418dca269a914d229068548ae22086e30dba0e8c4e589d1239a13f44d75229a4520d044f05229a45224bc478892711a6257c4d380c9017607cc2d09207136e48aca2a89c2a457181cb07522986821ee44f052259b1a485e144835ea42b13a427c960ca41b183c2a452078bf6045c4b64b2582564aa258dd4e5164a164c58d520588ca245a736c07f1cd9480e28a90568d5711b40228415070a1aacae783ba9b4f01d403d8da6804718c401152018376491a8fbc4b907ed44663c6878f188943ee254846509ba44640465007a052151a240c38509012b7656e95ae8903018425c90fa88ff11fc2404d8f8f12363628e851b00690e761ce9312971f1e1c5c748759b1a21d46c7846d1d4525f625584af0952401a454c97d115147ce25784e29d1717fc3f385150f52187c7458584a3db19940e9865a99930bfc264926289ff13fc3b84cadab4a33240dd8caca3cb1ca4341827f0e19478e140889aa22b1e2c88a51e1899252928bad0c5249648ba616c0811859453603b914c804712a4074802322e9000616780e30002220a4cec41d13392d7683e8b5d251145ce8b9904e96cf17f42fc8a5896bf2d7c2ca85ad16d92d7e5af85a116cd4756287851d02513c5e2578f16a3a74b741bc51cf877e3fea8aec079059a22aa602c54b204a166c6024b3589624574a8146cf8bf20ec492486ce88571284215849a962f2c5c615872116692c5e38f871d162d2ce659c8b350e36318a8e3c8870da946ce13f8683042d46c63c6929ca35f16c4a2551a9968e1c7459f4ed7871e3b5a87ec0350d064f9a704c0192b21327e64f90fc993b32740a98e08991f0544647511386fa0b9488951a384f61c3a8ccc13b022546561378976a2e73b5c4bd4e8b8cbe073c74551718ea222628b6c0570d3e465251fd16d147d437e3d890df254d45b61b68a3ca2d314349744e8b9d1607cc32f51678d6e4822841c5b721064e7a5c7c113104d29065c785f714814586817934ea29f14548a7515fabd217ec2f98a4c9c2316b4708515997761ce45de4ecd9d9a2f3a8a7d14f0bcd455630f8e7685b738fc78281491d050b5e16d82d71eb5395e72b8bce88e711cc0cd514f8a2a4b9c91e8582a293375c30f95490cc1451e2b6923d25cd420e6eb861f210544eeaf585eca25f0db4885511186da427a847c60d211d35c63008d709aeb1c746ba4c4f8f36313a881c4b72d6143f62f993d8a1ef1144af650f18f2a58da877c1d3240543862ff9278a1b312bca9d4f3f805e3cfa311c6870c4543462e192e0896312c4a3850cb88c25a92862c4ab2d9542f639a9094a1430ad485050af8c1a53c2851c72d24293c060718f00a10f00e4acb4e858fce3a12835c60124d520ae0d2882a98ab1c8c62a506380ea42f2824c50d2b45410607895cca0631c5ca7e449f80c2127a5b7c51516dd))) (q (ReplayFast.packedGroup 6 0x549e1bc963f1f7d520e083966e8d331a64a41551d913e198a171d37705c5543ea8a8128aa0f02542505503809e014c0da54fd8a323f72a7cd0290a8153d61d1954ea9e336342f34ac1a46646ec9654a25958217f45124a238bf2288aa72c7332a5151d633b947485c7095c17182c2a99b19cc1ec941ea96b19d4a964551a6ee1542a56c8d3122214b4a4b54a5815a2f042c98bb6a93355dc24e4fdd8f623f72a41c5310f1151f694182c4a8f7411433b931aa8eb19e49484c299f4a18a2613c67722e52e4627c84e901a92c4658f8c27162230a439c866d26061bd41388b90a8e716842d68c32a8e316b42d08c3494db17e4536546f95ea0d8c5bd4b7d95ee0d8c5be546da10a54b2a25c71d295922be457836506ce2b92a24c033003e08daa1fc8dd098e50f2618c515186150f62878601286f44ec08485eca8671e1c2f34cc1817a3302a13c50f0f11507e8149310a82b00741178315009a4082a02c3732809504e0bf837506b550161ba80d4a803015c9f8c05506294f8e8369224a7bb54ac1ad512d864e44b40a05291824e4a4294cc62903b217b25f2cbe52532302297bc6032776179c0478d8c97f74bdc1ad4bf197f6164c5f853d9a80611729e7c7870d96162a5f2d2990e322f928b4d04922d14ceead08542a2d30f7c8b452e78c1649a4950455f8c2a157a965c61f26754a4608f8034a4f3141430b508386b654ac19f424982ee0922819c50f289e566c1e883c9078200d4988867b1e7d40ae6c6883c9d63041c19e4e71a19a205a721ca450bfa2e5a70fc51726652fbe084812897170da44ae47fda4f21ff452c4b67a5222d9c5ef4b8997d217f45314b878d7a4a4c0ba9262970b05e43498d371707077c96e4b55825a2e925a9c22f00692d461d188958b6e45a23fed2790bee2fba2c1c367259504b60968583167a1ff444a85b317391ff659e93c10fd2181c44a858d16e20c2c5a886130ffa420ca5a4b518c0e1fa432f8e1f0cb5225694d87bb124a2d545b84583825a160c5a895250b1a4a6c5b88a45112a2e646fd85fb1ae61c748aa8b96912b2fc42c98bfb17064424738889495431fa45504b518b0604b45a8859316a52b9e38e8d728b0704b42c193c106f254ca2c1c58316792a8627a88e18c1219922c1c79925364f043dd8927124a224c4448b710616442419181651bae52d21a9c45b0e1504b67e28b3d27822a840969525173a390c9bf86130b062e6a096caa127822cf4573862b061606145cc85ad07ea40ac72190331d6204c449384bb025a224c4708352970705946eb4ae78c161fa496b924095434f0459e8b8915422e0c5c38e9f26fe184c5c285838c0a101628a92e72a3e175468485890b06101496c4aa18c161fa43cc92db17164b5c57393c51541453e04e861103612d561b6902f1122427c309835302ca2372548d2c115212d4e2c68b5516a617fc6eb861f2466453c91e83970b114f362d68b508ea31d3c3a880d4a7832cf41b68b70a5574aac44c53bfa6d20a429d7c78d26f14ea690d9060a73b08749ac539b80ae40a29c8c27117454e3647a890726b54e16286933297c740a42a146c982261b2401a4a5d94ba17f42fb8be294bb29742fa8a56a6e3151c18a85130a2208bc1148034a5374a6c5b846b58d7e1ad4add52cd839e051244fc0c101a207ca352c89f0d4a11842368c88a41b4b343324987824a4994906898700ae4f8a605cc0b0b422fea9b0c5a117c14d5665a8f02a69f54aca3d5241a4822dc29a5c9e1067d471e3c391c6a67b0a8c5455225910a0c5200bc0172449401e00b9006985b005c6164e6d802e39b26c7c0171b1d363600b8d8c971f005c5c74add802e2b7287ec01721f93b9e00b8ee69437005c50d4c39802e30e276dc0171db524e600b8938902b005c40a4831802e20c2327c0170c9d210600b8840a66f005c9ee4827802e209a999c01729f121c600b8870917b005c45e483d802e20f2368c0170da14c5600b9314a65b005caa8532b802e5792993c0172bc54c8e00b95e0a4e7005c939531d802e58327c9c0171f25465e00b91969e83005c7a04b6f802e2dba5cac017172914a600b8528a637005c9cd44e7802e139a276c01709d9139600b84e490ab005c42a515b802e456a98cc01726954c2e00b931c9bdb005c6f65157802e455a929c01724a549a600b9268a0a7005c8295183802e460a822c0172089035600b80d489d7005c2754035802e00d2814c01720514be64848902a5ef54ac19d52639c26498a96fca4506ce2baa95ac3b114ad4aae82b86d4a53b50fc493529b86ca291294cc71d0e2e2fa2948c5fb0bf2295a93ec2190c7549e62fd85f314b948b61939562a12b48b42f542fb8e5a425205dc5f9076202ec3bb8779275e0bea93bcd7524ed2e362d6924897072e0c5c6526d88863152935cc550dcd495638f8717161144f633d913ca49b1cd404e82c6a49722c4a8152499aea4a62923c087033149061b18aea85d30f541745215802e55a40bf84550c061c8c851907d09f2485436882870e1d48ae00b956903024a2422a872306ae24e4387905309f248a604793baa1bb0a241ac40a5814a4f1c0268546a0b7133c89a4e758c0a005c0bc8e75250e048491250158432045418a44f797ee13dc6054e8d802e3634aac80349ceb0c540bc95ad109e4a4ca4a42e9802e0f7cab4818105d1) (q (ReplayFast.packedGroup 6 0x79c57941edabde07b26b5c72b035a35c2150c7990f6a249c469892f106a1ecc1a192472a9e508ca7182a1125a2414b33966b270235ac38d87b3068636143cc87b5124e224c6b893f72b1135ae5758aef00de17ec08b92070a5a058c57883ab03c2187c6b58aeca7031ecc1a192472a9e538ca1182a10e5606b26f0c5b7112a111c9e39381010e3782b35c7990f6a24b448282a12cce1cac4938a892a761c6c0d68e81154d599e50f96590dae2942b2cc241189d36164578d719ae20c3c188966728810a863cc87b5125a219c49387b3068607dcb3596590baa3c3c36b82a103ce2e740378d3485431e645268a2d148a2924528871b00de09046c287ed054209a2b2cc7b3068659643cc87b5124e59ac0fb892d10ce59cc38d83672cbe2e740379675281e4e4ab3ac10504321b5c1348241179959ce5798aeb03ce01bc66f56598f321ed44938925205e24243d98a2d0e361b5c7919659147d59ae3c58a1f15564a545445667846a2fbaaa7d2470f66032ca71c6e3248f1e643d983432cce1ed4493889329c659ccb35954f0f321ed44938845061e0c4427e906d022a0594aa48a4f15ea2b1c9238bacacd7599ca71966aace7599ca71967290c31cbc14a830f062208bc66f90b91dd257e42e785d50252152c21e8437087e04247838f091e1a25ac01f838510c2098c77e55f98a7614f43ed91c31e0e1dac786803f1dfa108c13195f8a17342e4abc8358ace71ffcb35c7990f661ed44978835068607dc855966b179559c6b36966f822a0c42b36c163235e039440d566b955a0c3c1888115235e2e7c36e8bd313f609047744f9d84c63e72b34d1c32a4f18cc5ca8244a9c71e643d996670f6a249c44994e32a9e537ca6354e38e5e2cacb3387b306861e643da892711a61cbca5e94e3155a2dec3d995271002175436e8bd2a9c70c4459581152bc6538cad856638f66598ab33c7b30f321ed449388f70c76598e10c94c6acc30db45b9565f8bee4e4ab2ed23b167d596e576836316e559669818a50acaf2204929535f84320e8c91d52958e36574a4b4d35f15e2292cb2195d32be22f048688ba8820b4a544b494750209594e13782acaca33b340cd4831a796097441850aba1562f2a9e7c40d073215020bdc02902f5309e3398c26970f3cf45c353a78f064f3a096c7b3025939d69d38e749a6f4e9c69b40bb8b4a02ea27fc7e909fd47ce07591f29d1716fc74543498f0e0d22501d3a11405144e9d0851283fb13d40fe52ad8c0a4ab287bc60321ed43be07a90ee9e7f00c479f4da780ee369a88cc78b223142be28890ae9ff317cc7fc4ac58f1a1fe24c2c7a91309210e3018ac48ee71c74421443b8bfa10ea325c7730c951fb62f987ec9e2f0b4c78b532b80fa4caa61cc5151871218620e8860918b180c46255ef81ce59fa034c1bf00d1001e0e2800686930e7c1a4532386ba4c8aaecc7292bb14f562ce95ee90af180c42b4c47a8e2311a63ec2dd18f930f62fc8c3c90634dac418532786ba4c9a91dd24d27aa48ea766ce570e2e42ac766564f8b5a16d45cc564d95de0d8c5ba564b8b42590ab24ca3d06ce2b62b23c8a71499590e578836714952cee59d8365147958ee526836516f158ce5e78a53178e1854719562995f20d8c5bf562195de0d9c524561f948e0d9c576561b95f20d9c529561996e60d94523561596fe0d9452951c78f0a471ab09c72f03592e0e0948031021256745c19326a87f50f422e80d125ca50fab07c05507c50f763c491530a6e0f72b06d63f0e3e58eab00d5e11ab955fe286939f2092047c9995381aafe2bb2503c075140d008605c80c303f60082805d3810a2a4cca42acf3d10a9310e2fd8a4a984b402c62185fd184957861e883c1252240a4b0445498a8215242889290ab37566c5bd528ba5161e22ad8cbc312da2ee2acdc365149d4bee30395b0989716cc62550e18c1e578260eca7b0bfa30726b8c22d2449303e2d08c0e94070494932959b046a280a60bc2bb25f52d8630f92331ae2547422e4a778b864864970850f21c249541e0845c94db16cc5b04a0594ee28145364a6f982e29e42fc8a6e982f17ec2fe8c169d073a0c0a98d2aabff16e495255f9859e220a8a0c1d7228157b61ac961506fd57ae1ad835902e2553406a55e982fe516c2f5417b86b20d6c13c817b01a9579ea2d92dcabcb1614217858aabc72f2c2f98bb896c316b45b055e1824a536a53bca0514ed5526aa48a4eab9f54ec50f55cd94a257261b38af6ab7b0604a2055b98c1e56c63d684010b72143450b94daab5f17e45d64ffd9862145496a8ffcab4b00c428b91feab47262c18a55a193160c42acbc1df03b61622ac9c55f16ed564659d836315b149fe93f85fb0bf2291aac6ca3d0bf62d02ac5c55f149556265778b75071a2ef2abfcb73071a2ec2a65cc6726be2f52541c30f29960c42539c5ad14e528d651a8a82a9971bdcb214c43a0162a02512d4cb163a1c6c6214a23944a17ec5114ac7975a17f45274a27944e584c5635575920e4c0aa3ed47d0585559633989f8940708b481445138c1e049450192650a86144c82255598bfa2fa292ad43d25852bf66048afd0e322c22604c71b0e422fa2582d255160a1c6c604555181e24a0aaa7caf517aa0e345bd554986ce2bd2513c5fb0be6289aa9dc367151154ce6c6817d24a154a62ce85a91865) (ReplayFast.packedGroup 6 0x4a2816c315288201545f74887822a4a2a360c6c1110d3fe692182631f9b3dec20c8f7e95c30abc5704fc7a43641744434e958d82486a67dccf919f6105467b4e039a16341420a8d0693a32744211841d1eed27464e88f7c990f32146458415190d378620784c09b0b347c20a8d209ad7108c20c8e9c862f015402b83169a1f167c5684c099d2a30246878d3298874a441884ac195823f1a604d459082a34b2601c4231e0d2ffe187831100a641325f8cbff17ea4bb46014ac19a6a10647e645bd8b7a2b025c2c4fb0fd24a848f69266970749cc9f34a31946217f45854b7f8b422ea25b2cc4317692d8e47b8909269252ac9b94a7b986617ec53d4b618a1e059c1c885ec96bf033492682e12d7d12d6811935b070e12d4a064301a5860c043f84b5997560ec45db4b5188c211b46fb4b4b8b6616b45db4b458b5e3c4483a902c967755dc24d4b15962a2c84593928516112c4627e8b1e958b1edc4948ac48a5723dc46986890ef614aa57cc59324ed2b7e040807d058d2a468f48a9111292a56335933f26be18ea536c3ad1c0528f68f791572b8203524ebcaa121ca07f24b4d52917e1259eabb844090c708a418a44478eda20bc16443f59ff641121c0cba91aea2ed20b3c50f24de2372098c167026216b45de8381026216cc2da816717462f3c8f492fb0c0e22545d88bd92c160e8c8e68bd4870304c42d08167178d0a863c9886282cf059c098858d0f6616d42d682a116be29b49e683810e2e1b8c5b143818c3e1454983838116c90a8615081310b6616d42d081670b1a2d0c59e83f516890a8609885ad0b6a059c3d9823f16be29b49e682a1088e1c6c38c8adf16b213ec81e444787021b645b24381a21e249c48492f3088648ca150c167026229b43c98b6309c22b7c9e28a9882cf04c42d6816705421e64b278aef0e361edc493892511262424817958907024c0c36c8bba87031e645778bb9278a2a9a11fc7b31f89059e0b381310b6616d42d082a10f32163411f860712ce582c2238aeb18121edc493892511262424817838d16e255941c049678dc62e6a11fcaf3047e1c6c2f8860f2c8e44520b3c1310b6616d42d082a10f3216343d9878b0f6e249c49288f7121240bc4b38fc502ce25a444a83a3269255245cf95f123d24bec588496992d22e6a4b3cb9d178247a484e8bab2c8e57c4526486381fa4cfa150c2a10f660c8e11894c685430c8c09885ad0f322ee438b82a087eb22548f483c116c10e069818ba08647584c19141679496059c5274323826216cc2d68bb7026216cc2da85a10f322f045ce834f06462f2a1a7c231079e20c2191d1e917561c64150c66b2cc640ea121c7b3298d08fe5e0960b1739059e5a8933e82630a845a5834f0542218cb0d87990f6a24bc4788835124a222449388d311262ac45298af906462dfc11f8131177a17ec08b85270a06059c2ff838082cf294c08b89db13ae21143c58e57179e28f45f68e332a8e059c59d413192ce0a841918b7f10c62be41a78a530f321ed449388930f660d0c0988de107e904c64b387990f6a249444482a115620c8c5bf823f06160d3c431892715f2294c4ed89d7125e23c441a87b306861e2c72b8bcf03ee17dc5f68e331e1e18f45d88131095a59b41e986e3022a090a4b3c2a110c62be41a78a531562586c3cc87b5124e234c47b8bd52996364410e965f0d160e8c5e7877b152a22545de85fb12cd2a56150832316fe0fd61fa8bc686470a841a788632c361e643da8927108a1ecc1a1830f062241b408a8165064635ac51eca531cae2f3c2fb819486470a84558834f10c6586c3cc87b5124e1ecc1a18311061e014c83681090252086457c8a53124a222447b8bd52996247c6c8965f0d160d641d18bcf0efa0da444a94890645218e1a787990f6a249c469884505421ecc1a18a53147a58545bf8a95177a17ec08b852d0746508c5ea8d75075e2ec45d1872f09fa13c472b933510c52a5654a942317a92a563cc87b5124a2224558823f06161e643da8a5313b6275c558892f11e220d439781ad1cae2f3c2fb8e332cbe18f4098871d095a59c251ec2a10f321ed4493834f13ba1ecc1a1830f062208c41178bd5147a2ef46ba8bb10c062e0a51ec2a10f321ed41a787b306860c3c18890b9125e20d408a82950e5e06b472b81f702c63c3cafc8ee88fdb3cf45c2434f8f320a843d98343069e28f4a5e87ed17790f1639883c51ff51fb63d98ac90f6a249c5ea94cb0fda35d43968bb0947b58a4a6f830e869f0a843d9834f15922f521a7c2a10f660d0c1a7872f05421e643da892711a6224c3d983430fda1f3438e8bb1013a3f145de8a3d0a4a3fe41d181fd179d28f64ee8505178e30c49f78b8522ae2dfc9e4886184de567a3f6d4bd177a1fb45958bce869f1e643da89270f9e1f44a5e8bbd1aea4f5c95c8bb1069e2e8a150c2a110c2361451e9649152a2b6438d965f168a37f45a393930e5606b4ac64d8590c20a8454a8ad90f6637f45648b46967712b4b3648618542361451e87b306861cbca118b470cd621840d68b4112f613f459f486185421ecc1a18d8528462d1c38b8a3d168a07dcb2f81e716762184787503da07a032a903c0cb09e240f26c2c2a10f660d0c6c29423168d361633587170f660d0c3dd9257124e086447b8909062a54249a4811516820e8c367965c9ae3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd260bc04f182d28f63978a3ca4e349c45564699a4ca144c34c8a02a4e32a9455580bb154d30be9388c2e8f471e8c12093e91401583eb079625062929ce2d98a7289271cbc05f830505d651f416284930ee157e69c792192bf24b0ab42c21d22955a0e3399426a86f27ec1874ffd89d619927b0d4531ec223d27ecc7870e15018e1d8806298870c3c1148c429ec322247074f138dee3d824abc241026a255a626c5a1189910163d686051ffa10042024e5b94aa0d945c042c183e603cc78982c09b0b3f6472d8d84a5cb139c8284c19a86e1174a4d80d125ca17a227bcc1909ed45be3c6916e87430e8401a568184fe30aab3fd03d20e21034260567b8fe24b0c21e85d2acf300d442081070b09399e18a929303421bc266ed5d9009a1bc264ccc991c3a33740a58e668aeb00f42ba5675878e4a42756cf331ace053c75656559e563c847788f032caa33aab39c04d025159c604f80ef10dd59b6a589235246559ae5338e14a60f4c1c1ad56678da21c321d0cd8d07411fd670987f50069598e01a845b12710d4e79c80811c260d4c01a4c0b8f6616d460554f9823e049c01a915329f150f6a1e92909a474e3c69156618eee452a357c6690d5d5976123849a92cf259c24d562d887e10f483e562b8b5a2ee28d4d1a92b3e2dec38e8b729f131c7438f8b0e9873184422a8f89187121be43784feac174f4439c93b7129129ae08b8a6aab1b1c7438f8aecab13563457d4d239c26509a63ecceb1e063ccc7788f211e36348c20c8c7c8ce319c424d4d19ab122952654d2df14ba3852410cd191952108c41055e78e5a13c4aaec3c92ab93de633a82171ef14a5e1d192969ceb184c39b80669cd705e4af38e749c97342496e81db06b51766a2d85d925b933862c6862290eb21d40ad8151197121d667081531cd51a9672586a5029621d2b00ca3f2a322ddc02c9536abf30f0494853558a7a575a964d2d9234e1c2a473c8e728a20a8c9aa52b59e363cac2118cea9a4f4b2457d4a5f9a4e32320bec17d0225296652c92b514bd575e81e9074ab8347b40f98664aa53049cab254f9824e53e242cc8592b8254a242ccfdf1a76107c7f142dd85ba2162ae0c425082e34f2ad0d661167d553e66f954f1e0d4b261b18b80a3f705e430290a98a36116c2f6452181a642a21f2c91d07ca4b2447d8520988b1a043fac7f529d12dde5a1836d16ed2c76334868c96172c7438e871f16150e8622d83a09857575c1614c19983230ac6224b1d963a1c846094f438e4e47ec7a1870a98570eac1d78c2a98330eb41d78c189d073a0c7df558d86ce2952ac4c1e717a155968149600aa9f1064784514b8f1a452a601cc0319bd44ee018860108b644eaa94cd4108323f9aa1ec45b2879542687b8603273200d2389c4cd098a1c4a607c5ad181d53a622991fa898f131c3874db39b6617a2a71c459247d537e2c284370b15534616082c90e525afaa55d21b0b0d52262b3833ca8ef0c3c11495a098771d94a124c2198760eac6104c11875a0ebc60851eb8e424e4a8b4c5b7112a0e3c8b44fada3d64fda7d5c69f0dcd3dee20c8f509be31eb441386d49a17342c7bd4d339a3e342c1318d33084234b2693cdf11bf1347e6938d1f084a109c7d54d1f9a4a108468f4d279f5a349aa30c50d28ed517630291c29cf751441308e7aa8b31adcb1e5447a79650ae0939384a81b19d43928a1aa66b503499a841908463f92a06cfe11a7610747ef4e0b9c16328a9fbc67b11753ea6a9285d506f5382e7058d190292329245dc8bb1c3f387c01a4e4da5b250246804e0da8c2393420c8e529aa712dc2568d529c17052c7058e0c9cb7108c20e8fa8994b51746524e4b9cb658b47254e2395161c8455a4e0d9c4610647124e0b82aa053c70584191c1927e633d89f8a7af00c41f0539b8a821f6435053298e561a827d8c5b50b622b4a661cea52652330a6dbd3d707b638248db812524ca4e6c2a14d939a4e3ecc20e8fb091cf364c4738db6a7bb43742ad53d78c1e18441ed53cd824a0f6a48dd4b31235423e84783dea7030c343f85373ad721b5289ec74522794d7e39586790d412a2e55a8a8b157e28842fe83671ae54d1e2fe85828a2314449488314a66b34f420a8d3ea60f54ac19b4df1884e10746f8526f8e461d149554d6ba0ae4d1c6804d57907a1b9a45fd579117e50aa65ec7552c5532ee6ab8d02994732ec6b58ca2995b1a7ca754ca3994632f20b5ccd5198632346a5926f195a33ac080816aa5f7015c1ef528b8d522f9a687c5b51a1d4a1630684a2a4df352c646846d1abd491e7b781531cf12b063548d66840f081c5604d059a0e105c6824f79816a2e548eb4d0ba48e342c2128f78a48f109c2108d04a48725dca1586e69ec3247c79c4d579ed210747b646ab9a96357c6aa86ab1919353691693dc8637353418d8d569e870bb41454f398e1a1c3c0418e12808f011ca238cfd04c63d0a023cf61008e3ce285cc0552a1d3d4e67e8f55083a3d4a7a7d43b04c2108c7a7507580aa0f827d6cfad1f65413615a835e9ef73dec6864e95a8423a54b5c4f7b9ef6108c7c04c0398063c327e6c69f20993e867d08d0b0836341a7d0c41f084e3df27cfcfcd1a19380e6868f7f083a3e0268ecfa11f3e106468e4c578bb61e22624d4d118ae31242c88c0c93a32744701504da9d20f8281ec031003e) (q (ReplayFast.packedGroup 6 0x23c19784f5062a337436b830f04860f1c08a87330f6613fc1ff86e3221e249c469883114ce1754392896d02de0da41939163184e21bc3b6967f17fa1ce45f8416f811e0cbc27a883114ce0c5408a830f221e249c46987250a5a4dac12187b309fe0ffc37194130baa24b448287830f0e40f466e86d7078e0cfc993812b1a9a013415586f329ca1db43ae91570c4a05bc29c8fe9090a50ec130842316a2313c5f3448583ee58442428f2a8e4b023c19784f5062a337436b895b06d21c92437c2c9008e20bc437495b865e023c9b5831504861ecc18784f509fe0ffc3718831282617543c18787207a337436b83c7067e4c9c6a68037009a1bcca72875d22ae1c943128fff0a723fa45538f8d287521beb3f8a2090631ffc0474725a2b2458a27fc08f065e13d418a86e320e113d618a873326d60974418967504fa30aa197c08f062a13d4a0a832f020a04c40948107244a408439986d705c613fc1ff8783067e31842a8c8730ed642f227fc10b0912215a27ac32f020a210c18a432f811e0c54399832f282a13d4019943f110913d61499020865f023c18a80b50dc60cbc83842939856028405f8292865f02d402a873326d60414b4096748557395c31a408f811e0a963d98ac8811f1b5c371832f0f661cac9479525065e1ecc12182a5061e0c5415580b5011e0f1c395928f0baa2214a208bef009a13fc99484f5184e011c193947906b113d63d985d10f26011c3b5876d2c0a59fc57e8ca885570c3c18a8885055640b21e3d377293d0a96371832f0f660a9499483c70f660a9499486770f0e02d419782430aa21cc439284f50baa3f7418a81290ffb013427f47258f660a942a880b5265219dc19785d1081a0c544eb87250982136c27f4725915e1ff46b98ba30e362baa27ac1fd0fd213d43049671003645222a8c2a5016a4ca43c187870cee22bc19787930f7624bc47885510e4a309c379923d246657dcb35861315fa5234495895b15d91c962a8832f054a02d43d993290e5619dc2ea87e9244e48ca2a8c2a5065e023c45780b50f664ca43c18787277e1eec4968905124e234c33b878b0ba2103418a81152b6630642f88d73295a2bf4a4b84c107561db40238db904722c546278b12854b0a9450e8242854b0a943d9832f0aa20f5c18a888517de04a4148810b09fa180c2f48db31982033c12b8a8c8aa341c418a42a5865e090c3d98675054a52c460042a58f66023c1978243062a1c9433a968d110a1ec42a88f450ba2011a047c6e3065e0a9405a93290f0e1e0c04783151e5a04545f7804d09fe21bcb278a2689ff1cc427f4a278f661eec49388d30f26288c5458e152c424724b0f486f816a5a7227fc6031e39023e19787b3054a4ca404783c78b1a3004a438c27247a375a047c32f0f660a9405a88af0e560f1cb4e93930be2289c27a87e903fa59c400d808f22921744ae043c78f2622bc511969d1c290a9619782a5078e0c54442902c878f0cbc12187b3054a0f1c27f858d18024554a4344ff8f6621bc457879309fe3852437c72b0be2289c27a87e90d2a52c42e88aa12b8247b4933886e89ff1ecc3dd892711a60e8c27f8a1d8d2a52c227fc7cd143a1c6c5658999159d0f1e4578a232d3a35ca152c243065e19d439292c9054a0c3c18a82ab80aa5a345f79522854b0e8c1e382ab048622bc3c987250cea1ecc19784ff054a38542f88a27258211542e893bb085603b455044ff8e4a1634a4387e91542182473b91ed2b82499c3098d8109fd0a963e687b30f76249c46982a527ca140c2928aa6854b174451082a514390aae23e875b1a010a967a982a50556364c52f953f22490f1e457832f144651546b9432f865e0c54093811f26524e3c939432f84860f3c1ec8b011e7a0c3c18a9675279614fc29b853d28ca2e0c196832f0e564adc0d6876b27fd0cbe580824307b20f1c18a8f3d2cea0c3c29b9465065e0cb41e7897f27962e0c29e853f0e564adc0d687590ed61da40fb90252c2259547564b0184862c043d7968296032c041e38105287e0c52580c3cf048619d49f388af020a343c62f8b0116fe35cc2da8e4296ff1c845bf4c5fa21e24b445988af079e0e8ca9a93931c86388c2fe8a4b18be2942a9ad10f125a22cc1e783a31c461c845788af718be2baa711cbaf1752317c5cb4d0f848619d49f383cf020a1ecca9a8b011a1e388aa9ac105115e51549c98aa50bfa287aa2aca890e422a929ffd025008d317e1f68c5e92f725ec2d6877724ed44f6391913c9f07166ca2a4f45aa6a4ffa521cf831e8929065218a408d33499434c8d46ad3b2a2438d8ab0ad37454c91156998eb613026bbc7971aed25be03e804712dd3eb63948facad2f01f4810496f9b7225ba63ed61118f95a569f3868325215a4e5168e3315e52a362e7830915195a460948bff021627cab46c675217202d2972c7291c2602046154ee3abb6411405a4a8f805600b434244e789ce4b9492988e0951b0c7c0fb80472c2228747718efb052e3c0a50eca8d143a2a3c6b68a92815f02bca9c4a21956e288455c8d6d157d06360c6968c9a434b64a04870e9a0f080c683825f1a415a3e66e8314a55719ec955568d8d522942b45c2b109394e369c6863aa6630a1c06a5223a0b2488a258c389266212c2b44c84f29295a1e114822f1b1d58969d0812526e20f441e093e990c6) (ReplayFast.packedGroup 6 0x90c04789cf158e0b04286838102622f5438c910f1ae6249c492959b2a92242481793cb04ba4c0c41e8bd28703023c12182c1149e0e048558bcb168a2e7c2dc8b45173e1e2c887892717da2bd4394946b2bf21d648f24381811e1ecc28689cf273e412408f8e1327ca531a160c08f04862b1c5dc8793058204c43d8962b0f76249c18a88d3244a045481e852d0a4e221c1d585030d0a2e7c20085bd21562f2c84986350c262c92160c243011e0b04acd968f2a910b060478243158e0a4e3c98bb9149e58ac08b95610f6a1c844938af5108a234c3ff852d215611ca121c8290fa2090cb0f8315022a0a4c5238a851752443c49788f10e5e0a867c181ad17550a4e41482432c3236e43e783151e7a2ec48878927124a24248179303175e0a4ca238ba685271e4c99f83af0dba2e5a121c24310520a8428882c12c660e0428f8293092e104c3b98f3d062a049c9e587d10f9e1e4c887933f124e24941da8909205e4c0c3dc8b8914462f323dcc7fd17891dce3e8961b2c96590cb2387b90cd649641da8b888583144424b82931e7a20a412183150702049c15085c30c0e54a4019877304fa4c9ca09921918560b041b987d51ff91dceb0d964b0cd603f492c4511892e0a4c79e882904860c541c0812727960a841878d9319ba384cb2187b9124e23dc300850f284e20f419695cd141e2804ab28c190c265a4a24bc2931e7a20a412183150702049c9e582a10f66023c24b87730e5e30ac13e85111aad1dceb0d92df1706590a24bc2931e7a20a412183150702049c9e58cdd1c262a2c24b429390520c541c088af0ee61cbc1498033287d1dce45781270e522ff21c0c2a110520c5408a87b312c6271ca7d968f0f7625ec493892f0ee623dc1c088f114924d247c187ff16b132fe2dc9218892f4b7cae683ad23990a8612187b110520c5424b8cbf1af214342dc8d7b054204545298e57179e38cc2d986130c6a04aca6f4293852627d26bdc315024e4f2c28687b11c824f9c79e92e5115d35e665f849710521f3c5a58963138e1eecb478927124a25ec4848d75205e4c0c36e8bba997f125c12187b110520c543e78cbf0a1a4f2c093889507460f040c38d791af62154a7f8bd89af753fcb0a4d7993f227546bc4cbf892e20a41218963138e5a3c2de477387621dcc3bc933e92f72ef44bd8a52938f2e34b104963971a264a24bc2430f6220a418a87b3011e125c6bd850d2796049c4b189c71e7a355a4e3d29b2c7658542d983ad197d258e72089c71356258c0f38b449af720a40fb87d10f9e023c3d98a6d07b6593c2ea92371e362edc0f38a48892f090c3d8808f092e16dc6bd449790521f443e78a6d2c9e48dc4c99621092e1e4c99f8bbc9713249481789271212166430a910b20ee38dc1b492ff20452be63cb8af8950b2ea448a8ba68ffb1cbc41387fd185520a64148a85281e35ca511c7af104e509a414ca851052090c51187ff221e249c47b8b889af35a549cf4b8995da2a9410e8a010d16388c5d74a8594461c5c5d88a850e3e20a41218a23171235e479e83152d1e4f2c0938f891c2638cc9f38615161935e638a88292b1a097418a8bfd9856020413f943c950b20a43038715251920a65428a671ae62e241218a8514ce288c5d3910f0e3e16b449788f1106a249c469884506322eac0f38117277a058c0cd8635032a551c01c80e5011a20a49fe4b899446291a542c805150a023c3ff8b1e950b49fc6b944978de2498424b8bfd0bfe332431084592865298610e82ac9447288ca078ae69447090c5118d7915ce390c79e83152796049c8878927121217f438e850f150a20f41d183ad08ce35745c492f314c1390e2fe871d10622a142e183ad1c8535e651186071015288e38e8d791cde2b9c2f88a2314de1e4c9e284d5146139be57385f11016299a6bcca671ae52a160c394ff150a443c3d789271af2509a711c667151538562fe8b129b73587cb4796189b27287c1b2953b2d1e2a7a562c78b158a1ddc9bc4a8d875e2a32518ca310bf217ec5174025846200923d1c6690f45283e3418a0e9b03143c89d4d7dabb650325b0c60116c1059e3008166989b006c6264d0f806253f24c3c1db130d2676131899c95431fa45504d078cfe35f21a4c4c9069132ae34094e88d9342bc36446b58f5e1ad2654c0b925ed327e2ca927898bf03a48254c4d818654ca610d38f2065261e89695628a27144c4c34c19a74a3a324cec4ab1339000613180009823169464f494f8f3a253a3b9c5f90ee52ff6077932a97e3121466e87f097070eb49ea4b7f8b6631325a8d45b0c512c5608d83149627598488a40178d4e05e400b8e4096030ec43484acf8b5e24aa565cc1118412a8627d85ff19552a362d492809517143c9884a5f972a53c252dc13b13e5289e06f90fa9443052c7374293809a0a4a1ecd5db016a52d41ec4a1d8c0206045b049d781a642d2101c2031a0e33e24adc253067d21be3c389f287b30f645c14831a4aa4b0c90c8391287d1ff613e941e8e4b4f9c2e941dd83ba2372379c5b50b42296a27fc5b526c113d65bb93c107da2d22242d5d900a21bc21ebca5d27250cbe2fe847885571eb47c9416f887a172a047c7b315920c54197808f020a0aac1b48cff0c26180cace816f02510aae1ad8bef02df0f5c3fe408f811e0cbc3d9816f0dc613d43ff952482df))) (q (ReplayFast.packedGroup 6 0x1d74a28821d0d55239e912825909fa56cc55188e702a21d94b0248e79102422ca80804682a31c140a888e69bb706d485a81b29a4b183c9b84cb58fce40da658c01b27ad0b961ac82e52bd931e67f48aac97c302fc8fa4b4f86f22d3a5efc4c10f7e207a5a7c859147e2d24a8c8b7707da045c2d58e5495831b841a1415182b605446588cb5054631e2355c4c10d5639ec55146ab9a1a355456086aa956b106c6924a57aa020dea4abc6a5169e2ad452b8bdf17ce255c5f04b9d948a079c5ce4c839bba320c20c8dda9f9f016c0308d2e9d6712ec25c8fce9bb3006c8ee496b92d6448222bcdd908ae0d347594e7d8f0a39f2875cf69096e3dc27fbc31100a608b47fb931aa1bb49ec89082c4a11317ec8444de1a8161db46f0454d8f560c442a6822d061d433e3d58f8d9f1a0c4408f8fdd061d21be3c1886e9ccb09f46834d61a6ee39941ac431b863635827fbc7870cee296e3d88a5b00690c6e18d841d08463fda860d059185542d60e695409fab1ec47ea50ada61255dc20683990bcd425e5d985fd14a9425697c86f4a0b7131450d504b9722535260cc20b1831412608f942a9b271ebc6c95033a7ca3e142bc844095a72b4c5158f8315a140b63c6944aa04b09fc01a4e8d84a63a327c6cf8d06221534114830ea043345484b8f829fff025407c4ffd954e17cc55543e58f1a0f927f4caa7075e2a8a7c6cfb51f1a0c4c37b8fdd902e42dc9b1833b019e05027dac30f0622048408d917b102d30e63938c389f2718f4ab986369f1b22142a6c54d1cca3ac675888168a9b0cec19c854d14d13e262b391d89e9b1ce43e782c126024e327a5ca69269d38369768bc4994b383465245d7827a074c2eb92a89e3b2cc40f38a3a9e270f3404c8e209d1b1eac73ec7871ce10776a9581dd1b650e863f88123023a384c1d040638f1a17e40314e6f827643f22a2d1cb07be1512716cbbf0be62f422c8c5050b2238b2414c8291b11091e02782468dff415c37f84a29c871a048b94e3789ae3ed2715cf4b1e9a107467d4db38c0236ca615d3691855388e306965d250930b694486eb04ee55a466081d9185936ce2878db29b731e3486744b584e212d26c9d34d020e205a6bdcc5520ae44f26bcc7232ccd355e13f8a8499bb14648cc4c4d810201f41624c298a2e00d244cc729073a226260cd53926ea1dc2327c7b1061e08a4188903d17fe193c5fed0b706790896afe86b904492e2e9b1913289bf5a9c26f4b89875e0eb45d34b1d8bf22eda229c025163a184409887b308a6580c3b7875f2c0e19145734453804a2c7409887b3048a114c0418ae697071dacb014b1d963a00940988611168b1da496d4b258e4e114c1df962e963b1ecc01281310e4e1a1c82194c7158e1d647894ae7868651da563c611013239f2562c7871c2605dcab44a4188a600d2511ca410f0e288a542c60525aa30624afc95f0891299e22983bf0d024ec2520c45526cd288e30884550dd656b40bc95e920b5271e86e8f40910f1ce49c644e58e3e5a12239c3432ba900963d98131004a180c22a93b318aa271c278895d092e41f41d183cd08e61dcc6c488292c02221a239c02502621c9c83e860308aa0e8c21580bd004a04c424b87930f6e24bc478892711a6457c23981872b9a2b12239c02502621ecc24b915f08aa180c343871f15de2bccb1a852509ca140c2398268938f04c401284550d0e1ecc9354497a5c2170c24b4887910e33fc3c395d09053115430193990e4e14549f790c12512076441484a1012a4c7436891a290531c9c3af91a317211d4614095ec85d30ba490a44e5ac1a52dc84a40058cf61c9c30189631052115487b9171000a09dc13f8035189a1d44272950692f7026c16449638c064e643b9495d8c12202a443c27704d209fc6c6482981360f34710477388aa0bfc93087872455125e22a87270a1e47a41e4906b2ad2076461444738f0e1a043418b5d24560f3499142698dd64a2439b952e804b1dcc0988729092e090c10c84730f2600948878927124a224c817826920761df44ae851104de58641a88a41162509a688789271126090c343847302621dcc01291630e6e1f3c1348e2b2b8a09bc8d44269a21e24b4433824308e604c43b9802522c633fc25d8295043220a430d8aa5135a26c459f8baf04821d0413390eb04d120a6239849717551ff61d18b1c8f73587491747738486086423984972c3e5634a078b128b7b186c856447388e61dcc09882430452086438e8793221e040c49389250cce23dc81786910a220e8c2de4773892e090c10c871d26b2443c49388f70d220eb4a078b132b9a1b7496f4473892e04c438e82430432299c58984730f261c7408187b7124e249447b902f0d220ec428889928b7b57eca1e87f08a231ca493082811715125e3ff8496804b08bc1b480252b41125e24b81312b1a587c6b985f11015125e3ff81310e4606b4239c71d048608649ac84730dba2814ae68ae688e71c741218219221e249c47b8a6d0d210b0697a916111e9090e0478243175a0a4e239808f04860a4c16087d12b365524b4787930f6e249481789271212234c0988315022a3cf45ea95b126064f2c12e8bd323aa20f2239c08f04860a4c5638d7285270b041498243011e1f345e18bcb0f2e166430a90ab21250a4e3e687150f9e090c04781ad05250e06aa48d728583) (q (ReplayFast.packedGroup 6 0xd26f0c341107a40ac8058e8c9bbb05dc28e95689447288c2ad4b1daa8a2c745d54d578e520b248d080971aad36de3b794d48963018403d84b09b43184412291830bcd356e37092069a8b183c09293709a4b05d47ab904d162932e613e828918b932be13c82c499430604b314c9d8e522caa647c60b25b50c0609290e106012e1e3a8926105e62e1a63ec14d12ed315e2868e6f2c6130eea9b84532c7d305e7c08fb304c6357a5efc69f07b52d3e1c38469088a533c04542ef85de0c94af6837882271e1c08945318a620f825a2c1e70bee18f2599cb33168a33a420d8cea968b107420f8f2a96673c7c67284271e412b1e7d08e0287ef479c1fb8fc90d523d9a560c1df26152af684d94c515730544a5e447f8c1648cc30f847f0cb5121633a92bd050202d413b848492971e7c190894b213d2ade118808e85831ce438b82c0952f0d040a84a7186da383a52cc60b1015295e7a995b5084e106c67c495b8f0a256a4cdc71925e526064c08ae28e570504a58813e82fb1cac9474139827205f217ec2cf04be385a073c0e705460bf24c7d1531dcd25c652881e7179925be2b8814283fb07f409887af0b13049434383151a8e049418a8219274208a4692825d20520e8ca77858d0f12199c2c4494383b629a249acf3d1079239e2ad828e8b1340e43dd44a180fa020c25041fd847e143c33d931082e719ec3a286ea829b08340a6891f00a6013c0fe8605255a213ca81828b02e64c920fec589029b1b8c058c8e703fa053405887451afd02c60a680cb126a239c0fe8723041a247c029804f255a0a2c9a280bf019e2f843b881fb016124d647381fd0e46184449a891f168a2b1a49ac14d0195239e0a680cb0b131fa430592db123e013c02992ad2909111e427891e83fb156ca42414d8dc2247c02780530b1207f44738053003e1f9410680810c7e053414594850e9235120a6d4a70fca156c18887230db605343b887c90e8e502436895972bd507f62c4891f00a6529c0278057003e006c3f2860b03fa491496d81ef027e497c650831101a61b6c3e4840b0982111a2c4c91f126a4cbc029801b294e1f9484883110db64714a9e94b3029a04fc2c44935923e014c02788e7817e4ab49a145898f92162243ac78f26b9207e49a84a88fd73824ac191b726291a9602791bd046d19be06e915c895312a42308942882b10544b8437ba37a5a220abc37b1c0219bc8018157195d19be7008c8f1925199637281508bb721d474845958cde011a24ac4950cc9111e3528b9682a30d0c36d814d86861f240a6834302a2488418693a10186031400c802b04b2031c01680810dc228f41f0954312de2af455b88e682a305341a1938f0172030c0f980290286006409487c914ad05361a18ac10fca05441868447297605343f594eb0fe105360a681510686111c1868b332976182c27081792d1105361a187c90686111ca5d8ac107b61f940a68a97284905365608379278205441a1844729760f6c18689fb0f7e207c0a68abd15463f8c6a08f751fce098c7d38c170eda1d746f38feb1fde11b4945414d86f24f043f292c70c161d8c8f681450299111e1a187c902a20c34961815115820d0c22380570f7e4772223c4471a9a05441868ab9068616542ed49579e363c8420c8cea8bb705442238d4d061a295c44f888102a2111c56089ed1cda03d4af690a109fa353418689fb06861efc4ab84fd25fa201422e444786861f240a883431582111c2ed86ef2b0646dc3df93148bb74f4c87b83da888f054418692c302a20c341a18447157a176c5ef9421169d176e0fb93c106f23c546a081551c8d111e0a8830d158213f42ed93c106f2263c6848145017a073c94184471b4229c24c7d3c106f20532223cfe3131e29620a8c3430f92111c9618151088e266c29f91c2933748642234151888e05441a18ac12586049c5ef86ef1335111e0a883431582111ca5d83db18761734a2e8bdf068530ee5608447068652ec1ed81510f922ade30591c3215a130254bc76317bd111e223831482d71cbc0b545db969e4c2420794212a39111e0a88ac10686575c81e8885081a096422385db03ee2af42e68bdf2d3237848e18cd3008e31f22edc3430f920d0c0a88ac12bae16565ef84db8ec64a3a223c72f0b2a17345ef844702d7136c0b54595996a1f24223c72f088e2f7a0b5c76d059105460a88314829b05346ad415186861f940a892d70c0a2a5c0a8956706861f9496b8ac10f7e1f243ff90bd244a096481e95d70b2a05ac1b493c124c20d6c3428c5682d72af4023830701420c143b681f7207a575c55b87510d0a1e242ed8e7b02d52ade1bc88751cf6350254bc15106861f9441b415195820d0c0a88a9729761f246db4a97952e05445608343156e0f6c65881430f9213f455cc1f714ad2ade54b83430f924b0a0a6cc9d02b2053465c4a9782a22b041a18a9729764f3254bc15115820d0c9aa95d70a7e1bbc8db87bf29f105461a187c9062a0544932834329762b043f2956715d616546ee8abd152e55e44ff8e6906b24f047c74a979876011a2cacab7152e2ae443581350b2a3a626eec15124ca239e3058343258e2bac3f287630eca47b4abe9105033a4b749e083792a0240620a8c31506862bacab387e50f7e207c90c922504b2239c0a886ab8c06522a0a8cabd03ee56cc55181510eda) (ReplayFast.packedGroup 6 0x35c06080bd08be11b404693ed1ece3d6c1c882cd08ba1ba405990ed2256435c9fd81c51cf23ad4086872a81670a6c166839100c209d498681ff00263cd4996851d016619bc0e281c91d6a043473c40b3a1f20fc42a585591c7a356473c406980ea01840738f6d0972317c0348d02811b117c23691e107223d9a034c1bf00461cdc0738f6d095a12e406b8c75007201a440988cb11c6137422f846508de11c42368f6b1ece0e448f08f5b05ae18743ce8945053e063c044406983c212e40738f6d017a02e487c815b2c2e05543758f6f1c62041c534854b0f62159c0fc83831dce0c3a011cf7300463d7468180f31dd2018425c80e71eda01a44a088cb0e8212e405e90f923ee440c2a58e7902aa2f3a034cee900ea039c7b684b918bd008e03a806101ce3db425684b901ae02f417b82d323e6232c46488c71012204447980b3229a08140e48f651d6a340c6b48e7900723dac086808d08da04fca958f67066a145482c932c801b10e47b480611ee212e40738f6d01de03b47ae8ee9001a3dac03d80231ee60b4c62f40239ed60e240768ee901de3d74681806101ce3db47b884ad0972035c39b80231ece01a422f84dd119222dc7cc4023895a00fc25484611c8a232c464802304ca229445b82cd07764e3486540699ed601ec0768ee901de3d7403080e71eda12e40348f5b059a317a034c0ef01ce3db40348205056a05349e342059a0633d42ba8f34801b0034034c80d119e01a2006c0e71eda12b425c80d7001a138a034c4b901ce3db4256854e801b03b4774806101ce3db425684b901ae232c46390f9040a01a48a6800d2c2e3ad41f8854b2a5508160778f5d1a06039c7b680c105a60b347b98f5b0e0e081422e8033070622b448c86a3107d08160778f5d059a3d6c1698f731a06039c1028f6c8873039c7b68f71095a10e432e8f6b072e1e046dd80ef1a063d7416982cd104a3dcc7ad88cb23c22024102c095091235247b38cf504091e067b880e71eda12b43c08819119e20923c0cf710872340c32e8f6b01ce3db425688e91eba03cc774878102aa38c2474c39709720b4c16688251ee63d6c46591e11012117c84382f9122d1e0677480bd1be119760738f6d095a02f447488c9116e204432e8f5d01de03cc6dd8ee91a0611943c08e311be3056cb0b8f6f0ae229a232ec0e71eda0b4c7b9865d1be123a625c80e71eda035c26e84651b7603bc4898f5c8873039c7b68f71095a10e46dd80ed104a340c02d8ee901ce3db425680d7118e45340ad96171d6a34a47b748258972039c7b6854f81ae138a21cc0e71eda3dc425684b901ae030403a84391cf201740e488f3104a231c47484dd08da3d9c30e854b0a9e493c7b7443981ce3db47b884ad0972035c06080bf017210e4774917d1a063d7402d80391ad23dac1cb8e03229a3ad4716913f00e138b668180b919ea0434684952b0f6215c42bc8f6f1dce05647184e038972039c7b680d7118e13748f9846d1ee637c60538f669ad3340c01c805b1eba01d40738f6d095a12e406b80bf08ca289c26e8e45052a0a6c4638cf51eb6453405993431d6a0d5c7b2443980ea039c7b68f71095a37c42a584391ad201a221cc4b901ce3db406b80c1118e13742368f67249e10e47b74df19ee206fc03a80e71eda12b406b94c31ad3016c68144b981ce3db425c8f6f084e340a25cc4b9018235a47b3920928b2493a6b4c0e71eda2c762118d028973039c65d40f59a923d6a073c0e70eb63dca073cd0301ea3ba425c8f6f01ce3dc41fbd61702aa15b4a418e3081cf12e47b780e701ee3d7439b8d0300b603c46dd80f51dd202f425d81bf1c6a43e421f83f7278603d406080bd2c2e15c48ef43f79a063ba4b0b81551c6229a42a5857107ee3da243fc15b1dd112e607a8ee90873056c68141bb886a4182046c08d01160a6c0c293511eb5039e68180f51dd224e458e8f69097203dc7ae82d31a06016c0788dbb00ea03d477480d7087206ec6f890d7102221fc0734bcf94d238c243fc05700721a7c5e79449052a02346b4845f1c6214f45ef40e780ea340c02d88f310fe3d7467a80e71e6937c607a8ee9037e3dc43218cc0837703d47748df1037e06ec7b8856d1cf137c658e8f69097203dc7ae82d30e6e340c02d80f11b7601d407a8ee901ae02f405c90d711e6204443f8df12c2e1bac07385670ae604ec79a9059262937c621c8d0301e236ec01c80f51dd203dc06b80b919ea1a7c02b8bcf006251246f882950dce02246b48e3109f216ec0c29070979f0f7c55d845f0f0238c258ec0f52b0e2c742b89616963b340c07a8ee91273056c7b746eb9dd2340cb0b815510be38c2049d15f1cd22b247fe80931c5a2f3c2f98bbc812739a47fe915f159217c49cc8b1d1c060a54511872d188a11546ee8c550dce13c4b168f13277624e47098de71caa024c66386eb050a1d745b7831f008d38b67168e030f264f14af14e699cd22c726f0c7ab06820c3c18880531bc2390428a8fdc9cd352ec8af4da1813a38846ee84550e6a1bac8f2870f0f0e1e0c13d95691b424c54a684e558fea08343a64e178d260da467f86131a6d380e58e915f2a96385c04e90011c0608a45c14e17824208bc64a4e03a2be552c2f896689c033cf404e8f570d7a3804a93822919724932700c4e909f25014af54b83970603326f3cd8d2a62)))) (q (q (ReplayFast.packedGroup 6 0x38c40a58e7900cb073c0f94045801e3ba4006918b1ee212b40118f671a06016c7ae8dbb01be01d426980451976029c7b982d303ee18ac0329005140e464414a8f3508be32b2032c1c503923ad46948e78808b00e49b2880d119e244c31581f68087037cb0e808a80472c746dd846d0746134c0078ee900460114b328042808b003c774801108da037c02282950f7101160078ee9002211b406f8045030a58746f74045801e4ce477440439eca01fc040808306ba3ad47ad849d069a2692011cd031b763d7402188a51a063d746dd80431012421c13290f900b611b402283a300ea134c0118081003200a40418f5b1ed61274b37829b070e27a40468a2707723da42d384371edd010e23688131172232c48b804321b20a5414d8f351ee63d6c1068d4905da0a347b586e92d49008e7ae8d0300b611b40228075001e3ba487c8809210e33d4132966f1c62014c032808d1ed203848ce8d590f62008c2bc857120b2486cb3c40e180b639e4923843701c23c5c7b98de304960e6cb1e40e1839204cc7b8856917350236718800f1dd20e1425583f3139643141dd87a10a3e152c33481291ab233cc0ce8e7912063ad40e08f170d5d0196718805b006203ec08381091cf2491c75a81c11e2e3dcc6f18f69070a12ac1f989cb218a0eec3d080650d5e33cc4814011895e12b47b991971ee1003e68181e102aa056cb0b8e311ede041c0468f71001e15c44b781411b2603448d69577081e3d9c7b5843313ce3db2007c1e102b63dbc0468f7102aa38c4b0b8f6921d603bc073800f17fe147c29e8f67278600fc0ed8f651d6a01dc0df810701c2016c1ad830f0432004487a90d3268a36ec14a82d703124512008c385007e01dc0df80e100b63d7416895ef1156228487c89cb077a0fc41f9871d0a96154c2ab81431b720c641a58370801f076c06780c321d63dc40df810701c2016c0c2830f024a00440c785670ae6263c007418f8286173c3d58338802306147b28eb500ee0784315860b0362445c0f68f5c801f4f0c7b38f651d6a43ac7b4810700b6152c2b38573002236ec026800f1c824da4a0d40e781de07840ad8f6f011a43ac7b881bf02aa38c4b0b810701c2016c37581410f62152c2b38f85031e36ec03e804d24e601f47b4830f20b242848da82bb262a3d6c7ae8f672786039c8ae418f820e05047c285670f623ad47b880e103c200e40c4818f010a0c3c09094bd03aa06c401680830c223dac5a7869707c63d9a0ead0591dce4c541cf8f67169e3daa0c7c8dd17fd03be0f0815b1ede02348758f71037e05547189617020e038402d800d00fe0754684952b18d6152c07a8dbb00ea03bc0c281e703064d44a028f5b2986187416c88e51ee6233488384c91eda32ec7b5846509b903d603f93f3034250149f780a081df54ac2b38d09020e00e42a587b100fe3da4187905900a651ec98a91b51ece4f0c14a88a923cd039e87c91e681af01d414588ad052a3dcc04482df0ff500467b2803900ea3dc402d8b4f23ce3dac87c967d11563d6c16882df1eba1d5c7b9400f9ed201dc7ad82d702d259f44118011001e43e4895827307e20a5465d901d2785008e2b4857b248d00360118f6f1a0600346dd80ed10fd003668180231ede00340738f6d017a035c7b3924702b20e2c7188f690af629a206bc0ef0172030400680bf01ae3ba498c8d0300463dbc0738f6d017a491c0ac8e3114d2041c2be857b0aee454c77381f91ed103be00680e71eda117c232846d1ed63d9cab78d0300463dbc05c924702b238c402a80ef020e384a077c0bd020e1caa06bcd031272008e0598dbb01ce3db40118f69001a12e406080bf017203d4774931901de07e406b8f67031e3dac6f5854b1669035e77480c101ce3db406b8415119643e46f5854b218907e67ae8f35040a448c021418f872210f402b869f27a62aec29883df1bd6178c2b68aff0d9103be05c80c1001a02fc0118f69016603d477493191b76039c7b6845f08ca11b47b58f670722063c40480ef0409063e22f800d016636ec0738f6d08ca3dac2368f670bc63ad4ab785df0172030405f80231ed203d477493191eba12ac0308deb0ad615b43c48e790e06070471a8f7281eb078404640b3801a03b4046cee907ee340a011c00d018215a421b86c1261100360738f6d01823dc4006862d1ede008c7b4843700d2092c20791c720bd01a621b856f0aca4ea2011c0bd017e03040738f6d1ee218c477492531b76340c01c80f31eba18b47b784b900463dac034845f08da02347b38f7307220b4c059888319ea03be34f843d25f502ce7b6846d1ece3d7414a82a305363cd47ad8057126101a60118f6b017a02fc06080e71eda18c477492531b7601d4681805b01e63d7425c8069052a0a8c14d8f351eb635247b9861b1e2d01a605e80bf0182039c7b686311dd2494c6dd8d03095a12e406b961d122d008e0738f6d0c623ba40798f5d017a02fc06092531b76340c256838908ca008c9028223101d008e0738f6d08ca12e406b80bf052a0a8c14d8f351eb6497c3749622801b039c7b68f71095a12e421c8f69001a36ec0348ee901e6340c7ae803900463dac2328d69144e0be472240239a0600e40798f5d0046039c7b684ad0972035c04684dd1c8a232467a8811122e0a5414d80f4811b03cc7ae807500c2039c7b684ad0972) (q (ReplayFast.packedGroup 6 0x2b5456b8ad10b222b320a2d2512b6e36320a1c72d0c061f6c226810f0106050ca2d91568287050c228810f0bc6020c396814520de2d4a0a2c2c92ad6026c13e80348287050c0878451089a178c041802f00364c8ca2d835f2616455c04a84f9217a03e43f481f68287043c228844d0bc6020c957914f03a6455c066906f1315043e30193a5028634dc08741438c06483c9d28c690bd6179c3c3851b0266026c99380352b1e050c15d957b05de0c3a0a1c6030bd6179c28d93a50266026c396920f02261f6a099c6032bd21cb49dd8f87195e2e42087c603241e1cb42268451217a043c0bf9157022608bc4bd4113a64e00d41ab82292ad5043e3018451241e1cb41af85e911ba09f43c28787006a08bc04d8315059242e46db410188021eb42c58787117503fe187831120da042400740efa976518c1ed40e78cea0bfc11582332bbe116c01a40e59b1a09a204ccddd08aa1c9c9dd82451872026470987f5050a09da071d40b21a6456a070c63f05c9037e42c853916ae106480787dd2021036684793d281af4e6481540b18f56508c39787e50db6429486780b12706542c32740b18e5e0c3c117822928460abc3ae876d26ea0ce419e8fd51f12076c89485711e7248d454784d122ad029e9fa8d38811b50dc003408b8cd21392044cd091c0a52bc2f440658c12182c1214061a72a24ea02ed5371e09016e06181d9022600d2022c35718c1010e64b87db0fca172a01cc707207d008e00d9293013d004625f81ba801f04a4029830e801b283433140098fca4df2003c00d001e3ba46818007248e073c0fd800d001e3ba46818007248e3dbc0ac8e311a2e375c6ac4007801e3ba40038f6d0caa07dc0088185001236ec681803901b2016c03a80071eda003c774875b0eda3dcc7ae82d300460224407910121de06dcb138f7080470a5414d82a31eb602c479a4011800e10fc7b64009801e3ba400481a9000e470c7b64009800e3db40078ee9001a340c00481f50caa3dbc92381590c9a38c2004cd0300b6001c7b690411ece003c77481b7039a074c0e881cf1d6a3dc47b28e7900ee052c718921310563d7422f848301c60b447b583870966207422240078012003c774800d002207cc0078ee9039e39e40038d03248e052c32b8e31105640dc8724011801e3ba40fb8009800e003c774800d034a38c4681814b1cf2073c0fd8007001e3ba40d28e311a0605647b780e5033e3ad40d480091ed212ac030800d0c8e195c7b887db038a00447b3805122a2126415e80a3040a3d7415c880922ba3d6a008c007001e3ba40d28e311a0605647b786570c5600ec00484d319763da40f58011103e3daa008c00f1dd2001c0d487db1a0603940d28e31033e3ad407f818500123da42558061091a33141bd8f5b19ea05a4b328f648013001c269800f1dd2340c00480111c6220ac0d290e50e6a1934923802309161f6c32b81f6804743944158923232500460078ee91a06052c73c81cf02b23dbc2b880091ece10dc211905723be2e6c7b584cb1ee2185440f4009800e003c774800d001238c40a581591cf23dbc0e78571085e051473e905f13e100261c781a503e603440e79247085e0024927400780463d9c0228e79000e03446819247029638c429e8011071e10bc927907520ca102c2b286730f1100466dd800f1dd2001c0e681d31ee23da42698cbb008a39e42ac80651ed6008c7b38d03248e052c718853d00aa07447b280430186004406880df00ba022c0d3876081173d9475a8129110a40f41ad810b241622b4374849f1eb501962328b34800f011400392471a0501763ee8f72800f010c0228e7900ba36ec06f800f1dd20034681814b1c6259947b281f32a82345c0c281a70c8e195c75a87db1ee20404256800702d23dac7ad870105c20acc1ad828e808b010c0118f67001e3ba400681cf008a3564a958e311a0605640328f6f011617442e98607036607ca045c1cf028200c400d81450f7a43344f58695021e0f82032c00f1dd201146ac8e3100463d9c0ac843d1edd01160078ee9039e011442f8e3100ca15c47b781591a0501966dd800f1dd2073c022885f1c6201046848eb50316010c09f80290022152c06f84d31ed201840328f6b19765112032c00f1dd2073c42f8e310082342475a818b027e03ec01780651eca070c0b48f5b05c20d6c06b4065839e04fc01485211bd901160078ee900865994879404380463d9c6dd800f1dd2340c01c8045030a010c7b79247084e05647188d59233a01942a593a3071e3daca228f6880cb003c774804500463d9c68180431ede056471892471ab246743d8854b020e109c0c28dbb007201942188f69288a3dac28a80831ed201542c08ee71c8207e422f956e80cb0194092907480870c440218e79008a06146dd80231ece340c01c84d3001e3ba46ac810700aa152c2b985710ace0c3c82c8f6919762e54a228f6a808701140c280231ece340c0078ee9029638c40ce8eb5038214f46dd8d030072134c21e808b1ed232ec255806507b6117c021408b9a06016c7ae8075014e45b47b98f3519ea5602032cf5d1b761a7c34d8f3519ea0b2499e4045801a008c7b38d03001e3ba4022843d08623dbc9238159039e38c40fa8d5925964672022c00d1a06003c774804500ca491a022c00d00463d9c681800f1dd2011467a869f26aa) (ReplayFast.packedGroup 6 0x288a151c30f053f3fdc339931a839b143482c94f881cf576c07341b3839a06ca09cc51d02710a6e1d58e36853307442eb42938cf6390a147c60f2c490a36afd8d78808300ec020400b8e9e002a11cc2391e9d005e79e80168517163469942858a2e52aa141c72d0ce109d602b8fcc84e71e7c9774269a1362ae2132c7232a15094663e94c684971c5c54a4233921a52a2115c03d0aaa0bf2111d5f30fca2e1c93087510e92124a10bc7ab06824294a5391371f6a0484102d17b291246d20fcc7ab0fce42941a085bf17f507d6a02926083db2804978965883d7143c3f88e21118a0684ab441d5860a32ba073c0e70909073e39a80cd2ce60b220e2c987260d02ce1b380b283870d043d5831723b906ee9e591fe80931f9485e40418082012464241b3833e595a0d4c66b22dd064622f8292831f171c7e2418ba89e4a420c4cd6f25e2514a0b7c6e1159105163cd8739028905a60aa8a20828b19b438c90950d59044e33b86a081ff23742e840b38bfa1c843fc40959f3a34aa02cc0b300b2025417d87e91446180c9cc80ff0226094422a845100ce00d40a2904526bd05163f281312b12094422187e901261da4a6a809f017e57b41378bd71c922f72089c05905f6180c08940ff80b20bec30180ff022705140278112828b0c5402681138ed2535207fc0b300b2025417d87e91446180c9cc825108aa114403380350352025417d86030fd24e64511805904a211540338451006a02cc087922501fe083c92f8f8b06b102ce02c809505f61fa4511860327321f94396850f0fe2223c90a81150b1a019c0b481450532504c41e8e2303ee110c226845103164a442f48165021e412c06a8085224a1b9c8f480b304de194448f818f03ee044c3dd8927108a2424811954921561c140c88a28822707dc59c8bdb0cda1be4485890f11f223c456987051e3a56fc85540b3821e449404283190b1a143c1ac8369031205bca138f8b042e1e4405982190376044c0fb94dd215606ca0ddc1f71cae06ce66f8efd128e3bd20b7c1f7041e05bc0c7ce570e0a2ac20b7c1130f76249c422890902de1f3c3e69651146905be79192f32b92597c5e641139672044a0b4c09505f6180c3f4939900b2143c90a80670e5a04143b483f4828b0bec30187e92732016428792150fca04c404a8bdd298e08640988a232b122f5ca0b87c48227393c5ed4059812a0bec3f48a230c064e643f283a300b2143c1e983c307aa0f241748067022620f40d9411385f601641e983c90fca1b9a087c2832821019e01795bc80b3016417d87690e5a051404a87e91446180c21587590ed6044c1f3809307461f940b480671952179c3c287870a2a0d640b78211041a1b540c786e3037656240878bda8377420c098418f8126394402395cf031e5a749c9418f97b62b441f68abe82d3016404a82fb0ed21cb43f48a230c06051421580c12776014407695e90eb21dac04983a30fca063c314913506b24c8c28a8181051208441069369201615ac2be87b1026256245ed810f0796549402381691d59043e88c8b39126e572c81789072606318a02cc09505f61da439687e91446180c0a2842b018257a41d193990fca0da49d580590c2618a428a94b124561a5467f810e80b30bec04a87690e5a1fa45118603028a10ac9d593bb01da1d6408983e70fca019c65485eb0bce563ca1885030a2a05bc02c941d078e0cc4224405981260e8c10c869f2232043c3c987b7124e23dc469805912221a44aa440598126289402c8b1b0a49051617d87e907460254511860327321f9422a94010316483c52f814520da0834107869f0bca0d6408781311f1659120a2c6032732483c52f8a232449044ea0082fb0fd20e8c04a8a230c064e643f28113241e019c52f8145244a083c34f94b1036704c408741458226019c17d80950fd2288c3f286032732483c52f83a3244a086434f8144835317949f1411385f61da43b580950fd2288c30193990fca1cb40c595e90856030489a8181031e00d416a8112831f0bec3f48603012a062caf487690e5a288c21580c1226a06046608515017e1d643f28033078a0e3c1df83950dce035c49a93e08227180c0c595e9144610ac06091350302330428a9399006a4ccc904811306b21944106936904061ec40988ab28227288c301842b2756044ca58418b889a178c0c585150c4e11542f18f2d0f624b720c5d19b06b5044e107922480cf180c17d87e927321cb422a811300ce57a4144875f19521b420a2c10f028a2c6c3dd892711ee2bd431d868d14722cbc5938b210eee1854844414580b2024c6b994a50f26586ca17954880b328d4512871b0e3e0164628410fab12043a0a1d3d12ab6313a099d52b126648e2089c72d0c0611549d989590e9a1c3c650817f0e921b445c89228821f2f745eb94172361035e3d687a90dcd025685e87e9012a050c3019399026657a408780d7013605142f0929922ae21cc0c0948b0e5a044c118900b2386473c37340d78ed6035a0c4c33311bd05a65ed873915ad035e08781430c061cb47d284e901a602543f493990266026c0a285e1291621cc34f8181022657b48e793130dcd02560a186030fd24e64099809b028a0604af4809512c6522c396827d04f20ac415a8035172203541e28ffb239e48fc1e191531ca2172c04986e701ae1b0c0238131157e))) (q (ReplayFast.packedGroup 6 0xdf476e84910596417c222846108ce05a47978ef91e4a0e4c78f446799de339c6728cdb0c820e4a0b4c169193111867728eef1dda3bcc7b1839282d326740b444459c36389470e8c93133a389a21fc13b023a092221cc0c30e6a18349c2842d89421dbc62640c387a2143498987b1017210bc02d83df0c02151c08f872f0185100668c90ab1d9a3962061cee7061a01fc0618c4d12d60ce21e8c6b927cd02e621f90e1087e02e42dc805b0f621434300854126760f0420093e707a210e433f88552d2d0f4602d91e9085e1ec428693e70e5e10b205cc5b923d210bc02d87b10a1a536c05c95ff27ce53bc3ec83d103662b7c9c2842c808b1ec409d8cdd008a0cfa21fc3150e5e4f9c21f8adf085e0734948867f0dcd10fe9f3842f039a19f437344398a1a100441e40cd8c661db406644359c5633ec2118f7a885f4acc9f3873304622b7ca3a41cd8c0252fc2dd87b1226e4e3c0e6442d8d0a488c00e8c2a87eb300caa78be1123507660418a4081730f04aff40afa56a109c1bd405b8e521ec4286825d27ca27e434186750d0202e418a81d91a4604ec66e805b0bc602bc19f83f50e1e570c93d43f585e6060482a40afa6ee02bc38740b98a1a4f94340868313f20974394811f2522417405c80c3018a2b7cafe93eb061a31ac95341d98a1a4f94340867513f2097439487b1062a0764014813b1e52315c2dc840b1a420344ae1937724f60cfa0ecc50d04ba1ca43d88e410102581c3ae8f38836710f420092c3027614648bc840119ba10bca36801b005e00a456e87b12aae10b41fa95e503b2461418a91b5086a499c0d9443583b2455c39381d91ffe035421a827b067e0b1405784890e1d10d676d90530bc61c3a0d9c727036607dc8288709113510be00d802f00521a5456e4401880204ec3d8842f0862555a217c43d0801105674f8d18880300c4200811f20e9100628c813b0f62100486f8fd5150e237a200c519080252446874401868205f48a143f98cee3cea1fbcf85254d0fd61fe95571852161a1f9d4af0f110f3e21a9498878b55e44ff82c2819303241f99583236e0f3a064c50d078a47fa028c3db07c2014406443cf879e4e221e2c5190062006c1e292a487e7143495285871dae16121e9c69f13f90f3e00d801f1f6e04fa1e2c7890d2a15121dec1e7235d0eee33d92030e0e1b521dcd1c309810ed67cf8d05084a107c7bb43a78f5e4aaa1cac6e70e8a490a1c5c17d17c90bbe17787b3063e0e542ff8c010b1a443c492902f0fd213ec32d861327a21b7462342ef87a61634961838b24322d840848055271e0bbc1e083cf006a0e9c62583f9048608a45888380874f163490c83a329fe0e561c5858d16fe53842da9219076a0f3c1ca85a118a10e56887892711ee557c90c92c300aa4e3c1e08b61021200d41e783a3048608a458891fc87170eec74942ef87160ee41dd83bd05de0ee41e283bb221e249c48488f70f6630043c98413072a117c3e6933f0c762a541d38c5d00962c6425a8b92877716341dd43d38b6a0ed21e2c3b90b1a53841ddc5b525c20ed21cac3b90b1a0e2c2f885a90b262e6c27783950e620f2c36c8966872b0e5428f9472872b147c1ca94e087730ee41c58c0f07760ef60be94728777443c49389090f261ecc60094e1267e119c4cd86dd28e10ee62c6955f05dd0ed62d08b9a872b148ca7f42ef8b1a1ecc17783b5189248641ca83b90b3a314453e83d30bfa307a1dccb9f14c60f4caac43958b1a1ecc17783b5189248641d187cd0f26443c49388f70d12199c2d08394876b0bbc2c683b50f264cfc1d192191bf50ed6177838b076a05f44b443b58b1a486437985fd09fe0f4c60542ef8b420bba1d3d10f124e0e2c2c985f109de1cb436e915916c50bbe1c587cd0fa2163417783a714f60ed43c9910f124e24241dc9031267e0e8c85186dd08864bcc61a43b994fa17ec61b43b58f9a090c9a08a6e874f05f41c542efa71e4b0c287921925c20bbc02a83a307820f3c1218a1d006a3b9c1078791183a0e563e68025267e2a2c0c38c5287170e2c2c687b31242024c90c83a30a1e4b0c9c792e107820f3c1778c250486287453f8ee70f224cfa1c5c3f901250e262879608870f04240ce800e870b143450b438399d63c0c1318ef086f74ad467484251e310dc66b88a2c86a7079c5d5434d87b621ac7af434b8566158c2b689f2866b165c4f74317a742351217fc3b117760e8c4e1836514a103766ea80eb01ba322a0d9c1b3033e227a17ec6072bc2152217dc06509a90af638e88f70bf20ec415e42f989fa20a2177c50f216620c2174c22905910b86118913685bf115494c928881630d0405840fba21e2494817879301f6144408182191cce064207dd10f124e40b44c980fb0e6e515c4b29163176a0b7ca8c82292366084ca5840fba21e249c81689930e52479416f80fb12c90b7e4dd86130c2a2ed430294e318622a148ab822f1aad03ee3158093154e443c49788f1124e40b44c98b4b2ada2dd438e86e90f2626e44da8cff20ee424c16f836f09b2565444e8743239a4d641d383b50432086c86a86a701f60d4a16cc7850a1a0b5e54b87ca859b23dc15ec52b202a1a4215dc7970f6a24bc4788e9b28ae185462087410e7e539c31b42b98db60ace1a090ce8563183c2878c3f250e05e4158839129364a4ca5042b1a55e) (q (ReplayFast.packedGroup 6 0x2f6c3c98ab70b5a2f4c93b80bb175e385c5e68773110a59b20c3c12d1e7a08641188229045e2f4c56e8667030e0d045ed87930176040c5e684fd175d061e096822f1e7a08a456e87871ac201143d88a5b067a2ffc97e9366825b04b45e6818717b60d0489b94a703f21eac676894317f9061e0968bcd15ee2abc887892711ee061c5e995bf17b213f43918b2b175e4d1c5284187825a05f45e6412d95ee3cf4315812d17b6443c0f5892717a6023c0c38bc5263651ec33a8066830f18ac0f58bd3011e08d4116878b26fe515c1b487370d264c8c5288f9b252a2f62096cf3d068244dc096829f0a9904b689b94a700a604543d5834122f646d419c83691a8e14547068bba817718ac0f58af7025a185405d412d99fe0da43498e3314a102ee5e28045177602ec02c8bae81f71a1c3d980250262114c07d823f0c1e094438e812d01ee143c18e83a32b0646dc1bd8b55030e17d42d784d70f76249c49788c111e211ec1e1863c830f1a1c07d87b3025a08fc012845301ee143c18e82510e3a0e8c0c38bcd047e07f4012412d84a21c740f58025047e03ec0968b03075a061c0fe8b2c825b09440f5823f01f60f4456d8e2f0f2604b21e8c799025a38bc575412d8c26009434383d1142204b21e8c5f50e3a183c1d685af09ae1edc493892f118223c423d8f11078702140f084f284a307ac2298aed004a08fc07d845302621a1c3d980f70a1e0c74ac191b706f609445aa437b86063b7499686f086070a043949261252645043874251804a114c11f850f0c1e1a1c3d980f701f609442e9933a84a300943d980fb047e114c34380f702624e84287831d04a246dcac18729172a384c385873728ae2ea2128c23f08a61a1c3d980f716d21edc496890518362d6c12886b115850946012823f08a607f4611423f812603ec229813103d61ecca92823f04a22e9c5a08b990e3a29b43cc84d7030e1ed45dd8927118249b423a425188a604c401280bb15da26cc59f8b970e521e646088b89151a1ed43bd92371752249c3e788f71126181461894e3257a1a348ab8b7304322184161423f81f61ecca92809308a62eac5ac95ab176d03ee07d823f294a094422981eb28fe2494817830306f62bb457c8aee86f7114c098802506f62cfc95e912f16e50dee098802515f22d0489792bd16e90c0e11f825108a62eac57c8bb684a303ec22980250f662ea47e28bc101762ed211fc23f004903ee128871d004a07ac07d825f1b0e56e41d1818715ed03ee0f5830315de2edc12880fb02610c0e128871d0762061c05d86dd179909463d98453026200940f5868717562bb459f80c3174e16943dd8925205e4af45b991110c2610145d7880124e107ae887892711ee09440f5871f052a0ddc34c418f824a063c96141eba21e249c47b879306060a54128837b0d0e0ba450f8a47278a364452983a303d50c0e1bd82950d0e0c0c1748059148d0e4e10c805904850c0e12882950d0e1ecc79e855b0606438409294bd28c20c541a194eb07860f5437b90fc8607535c12842b185621fc2128c25106f60a541e8836307260c0c5bc95932c990e4e526958b14910c0e12894a50f76249c469829507262edc5e0830314462eaa1c9c251052a0e4c5da80bb14462ea21c9c9af26fd09465a583d106c61a1c128927100b22a7a128c2510e3e087492b8667296109463d98131004a0a54128839287eb1c7c6b9439388a60e4a1e8c79301261c7c88a43938e3e1a1c1c99359043a49c21c9cbcd177602ec5d7437b8e3e0dec10e83671ae617dc555437b830a0d9c38f802516264d6488785f701261c7c49388f70d16199c5458bcc85d3064410c82e90e3a0dec1c983671c290e4e1748a4d0322086438e9359004a17d405d8b132c4257343d78d4686f7064410c82e9004a1c749ac837b146628dc3c985f501761ebc88a8d472c410dee012871d032208642fe8b13114e1e4c88780bb020624bcb10866711e24f9c7c1964285d32bd4390845f14fe0e02164c4ef11c10ad6396910c839b05f454880f7ac2603dc12f81f681ef01141a180f72c26097c02281cc81ef0dec15a825f0186011407b82c9173e00945d242c9818650b444a808307ea1cbcaa782e9072e4a4207bc2b51b620dec12f80c3008a152c14a8f0b01ee3c34232839305923c2420d91751e1e4d5478342c998060e3ca0c40f79e160ad46d8837b04be030c02283d11e1245a48e280f70e5e0b240298e631e0e11a45d6802517650f4678582b51b620dec12f80c3008a0f9c8e1853f1e0e553c2348393973e00945f542b584be030c022837b1056028441780bd27560e4c42f83d1112a07346018b5506b20ad418743d18a7a11221c9c04506850dee02294c884bf0494022860f297e3f120e6cd19004a42aa057c0af256a10841bd416994ae2b1c12f8261008e2ad410140af815e338a006d2330c3e519c8dd800c80bb0de402e40c38b72030c11495f881870c3c02293cb197e16e4286843123fe1ea41a140b9ab6e00d202dd3ab28f9011605c805b085e011465f87b10a1a41642dc969b22f204ec9c79314808b10bc02281cd0dcd011605c822f07a210e40228fd5061a02e2022d3e70f6202e42869059018610e41e8813b067e183421f80290cce10bc0e6805b273e151c5c7804503ae06049f7919f03ee00a439a845f0d4608648ab840121ba) (ReplayFast.packedGroup 6 0x31cc6388c6f13b6177422a85e5014905164f1897300d62624071817d01da1b6c4e689d3047e45ac50040ed80d626244f1871f028902e64f180b901c601ac4c4836700ee01d408b85fb0332211c46a800313c64ef44df8e8b138a20cc1de897281cf52c44df406b80062584035872913c61f94a358d89137226c407389a106ca03b40a2c6e1139903b603d80750e3a0ec443a88c3065d039e4f1806b01da1f946c489b10e5251ac4dc800312c217dc03d807501ce1b4c4e689d3076219a434782192d1d03b6035872913c630544e240e380062582035c06b13c6000c03d807500f225844ed89b10e3217f43f295f30e5e51ac2ff89b9138a038c4df87a90a2a1b943c489a90cce135c23b40e393c60a6c05cc6e5135101ae35589e2807318140bc92bb0d7a349413e8d8d01724d9c9d1929e8007278c00181530072156c03981451cd500e6035834100d600e403b807b00ea377c0768ec880d700e40a98077131226844e2899706c60db4884889712a2427c89786132a3e26fa01cc15300ee00e4309806b131226844cb836322124474888406b80d600e42f187ab00e601dc03a94a702360d0489b8d9f25fa4114850406b8072178c03b807900d60d0475c406b934201dc03c8379132e0db475d4039934201e4071803900d601d46e681a1294e0de44cb836d1f21038e071815a81df01ec03c871b0df21dd43e940ed8342529a071c06b01c606840769131294e265a076c06b01c6068401c819f00f2529c1bc8ef71c7234240a48e7e81c701ac01c819d0f521a8c03a807901c6371c1bc85e51b8a19242c292a90b824b62071d131132e01d403c83411b8900e6035815300ea331c01c907f01da239c06781770bca4efc3d487ab0f4e051cabb89d301c603bc0ac87dd1b7a1aa46f241599bd237d46ca855916ed038e0a981a101c503b6380950a80d7054c035803902a601ac663807701da239c14880d3006608549ab8e8713a655dc0ac819d938a18544df41599db23adc3548ed281db01ac0a9807700ea1c0438480ed1b5a06940ac40ed80d61c040a98cc701da01dc03a819d034a365c0da8dab0c5e27120dac07700ea1f246cf41a5897a120c07886e50a01067603b80750fca1b6c372951b13a64b646cc8daf0d523692076c06b0e121c040a9807700ea03b46d481598fca1dc4703912481db01ac384870102a61f944e2807700ea18c43b88e07224a422c6cb406b80ee01e4761815904ca01e403b8ec500d6285439c815a80d701dc03c906302a601ac75f86310c5a3abc76080ed033a546c24680a3003e4f620cec07700f21f1c75c415980ee01e476187e520c6054c03b807902b21bf4a8d8eaf138a18c43ad8ebe82b71b6c4e941598992418c03b807900d63afc4e286311d5e03b4a8d848d0146007c22e41538e5e542a0a2c605294e046c6f040038c1657cc00140ef9b8237fc3548df280074b1c372872d0005038ea428314800703bc00185bf152e0c42001c0ef258e01dc03c85131352067400180e302a633147608ebd084a332a071c60b033e1b6c1dc957d1f86007c9084003a58e03bc28989a9033a182c03a8079036a000c0f8815b02b2038c18e86db07720ccc4e983e712f205144c1419d8d360f6a0acc07b00ea056c3808df702b232220adc07500f231fc0ac8dca82a701dc03d8ed519a2056470c40efa58e1f9c0ad80ef0b92054c0d282c9090e06746d340ef82b6049430580ee82b74b1c305815b18ca0bec0d089a912e60ccc3b2831c8667202c199806f00ea1d8c643433380f601d403c91bb1b92322432882631b7d0c7603d807500f2373c6e98c811b86106438091bb1ba10bee632860b02b64b1c03b807500f20bec0d88d9b1b4e368c63d81f10e0219448dd80e31b3236946ce841904c62a8a17dcc650c16056c09092c70fce09442df8a9700ee01e417d8cc51d710bee03b807b1d91069630581a50929056e30587e70dbe17240a984ef059247b4220910508fe0f3a0a9c7e70b924294305812104a2054c0ce865f0bc6056a128c82b2419054e03b8075036236ac63d919d02a6362a0adc07b00ea37dc6da815b191108fe03a807906ce29820e0ce17134100060d586e70622014c0fc94bd1f1a06ac5ed87930176094450487b7125e20d4000917b047e579c04f90bb237e44ca000ca09297a07dc20981150f0a02ec4e98295106e1f5c2a0858d12e205740b18f0702561d643b4876b086e31b47808efd1e120b4c0008481000e06dc0e081c70666060c7634251862252f40d58bdb017614fc1e083c904a208fc4ea8c4284a31fa44058a76847f0ba45d741f9805200c462186f68357433c3f290a50f5620ec187831100a606fc3c3886f236a06ac5ff86112be506ae3d587e5214a0c3c0df86670622045441d858d017606ac0fc41bf87ee3e245fe41ab861e0c4402987e5214a1eac372883b038633b43c3886f236a041c09e857117fe1cbcaf98c0903562f8486e8b8a837306e40df8eca83f31b946038bf30d9e2f9a0c3c61109fa3802096c28119424a4a05dc12d030e2f143ce81f9043208c45e980bb175e08fc5ed910f02062494335902f0a222f6211fc12d03f208c40c382b2817704b40fc8231030e02ec1598bda817704b40fc823117a602ec27e8bcc83f304b489b8bdb156e2f4c05d82fb1799061e0968f3d008a2eec0c38315226e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b24a96941f0156002c8dc40cdab0a006c1c7867b0cea348465895c32795019e1c7897f019a03d403380ae81eb03341c7897f01ce030426284bf02221e2407a94b108190446017801d1e7a19fc939820f226e1b9a07ac01d0dae47748db85350e5a316c21540e7803a0e3c2058409289e14341f540cd871e25fc07380c10816102406682291cc9033602280af019a2a1c6ec40e7871e25fc07380d106ea46340bd827d015d039e1c781531e7a25fc073835f01ea0c54959886300ae4c5465883df022201142a2818589fa174a07ac35f06b20e3c79e805502121cbc01a82291cca0b1c07a840c82a73cf41a094a705c251dc62195d681cf3cf413c80d5071e25fc79e827d015e03343c480e72522262c34a95d681cf006c1c7831525664284073969b19620f7c203860d0dfd033679e80ef02164acc6ec40af9e7a02a601a8037a62a4fc2016c03700620e6c00f802d00662b741cc883d081e03440a080c124361eac373817d2652174c49081fb12bd00de01b80a90182011a054c03702a60614afe834112fe02a4a0284c5099602bc83585d0815f101c2b2963d0dce1a5ca32817d062a4a442ea40a9806e06144eb804780d2102201bc00302a602a432c8185064e0c941a08319032603440db81d103ae077c1ba840b081241840578663209e342c351850d0a3254946618157061a00dc68f8047059e56a40a7819920d100dea9295fd06d24c841ff8037244a03340a78d5f1a9635943188aca806f017c01a898b006e0134b088d19082a08e40c891630976323416e8cd48327054c0c2832712fe064c0ce936f0b09067628a81928333357c2578d668327054c0548185064e0d0482b840923a2034c060837d033207ec0578193061a31a402c82431a31066633187e903e6182c32d419383f6055a0c2c97f030a102420680d10d8a1adc9a5418592fe064c2b88565067e061420580d311bd064e05481530682062406384070dce343c065817d113e02bc822808f1a3106260ad840a830b15c4b1e86cb2b8d056e82f85790d8a571a0acc8bb0ce608da054c15912fe484432c80a920bd0566362921082a725fc0a981590dce103420580c7054505664bf87e50db6429420685710aca27ca0a9d05f0d6e1b148669599269a076c2bc8140829327ec1e241478a0a18543f140e186f24eac07041458e2e1ce40c4410d8fce171416c92e881ff3fc42c740ef84ba40a2076c0a725b23402054c7870a2a4dca01dc4b3096e12b425d803b1d4a3a8c0778ea8807712cc25b84ad09760a5430980ed1fae407c8099009072e03fc2bc857f0152397401d84130cb102a604181071dce3d543c48295199a0d247cb8297053a3ecc6fc81a1289900ee25684b3202612ec80f80a90c2600ec0aa8f2b0f1233341a48f97021a34248c083191f0246ac60b82e7211503fe25b84ad201212cc80984bb2cee407a076c4b3095a129c0a480ff0ae203b42078409202e3f4c36686c7028d03fe0a484b7095a12ec25386131f96403468880ff1a120d247c283f30f820d0a07fc32b064e05140a9952b0f9203fa0a9c5670d7505167f28f7d063205147ca81531f0a1c0c3a982e7128e3eba0a9d52b02b63b420a4c4b7095a129c0a984371f96344436e8149245a54ac7f28ed102b20c6419581451efa3e540adc85d04c61d747d74159aace4b3472981551e3d052668884ad096e02a42538613029234241a48f84829315cc2b3841306320cac0a28f7d1f0a4bf47ca8703087a3fcc01f91ab04c205247a84153896e12b425d84372019052634b9222828f48741f941458e0e45da077ce9d072e378a076c57120ad039e15b891e81cb12fc0348e9481c71e3c8ed40b986ce022a052d65912062414484894d260501ee22a824480f3186439f896480ef1e4c0f1861b286901d638d893e80e70d0c003406b8f5e54541ce8034800701ac0be89cd0fd201dc4b0860b00064b6c4ed910f24b64972035c00300ee25840398075043201ac03c89cd01f60c5493286a7022a046c4dc8093122a384c07340798432023c001406b80ea08644e2800313b601ac493890924ba023c4e6407580ee258403a89db00f205bc4e640798c764b4c92e4075938a000c03c89cd03d6262403b896100061c8c0398793221e16cc49381c1257a509403a89b1013a368422a875f275901d6460800300ee258403d80750bea040c6ba871d205a19a44dc847903fa0bfa03cc07712c20a940014077814a000c0398077139a023c55b817d045a08d410c8989138a0d9c2fb80790e36276c33a80e480f3000c3c5807500f221ea03bc0a5000601dc03a910f124e211407180b904320c5427e8115138a17dc0f3819281c7000c8878927108a029403b80750f9e1f340cb84fd03ce271205cc003221e249c484925d13b6224c43b88f712e601dc03c93590d1608fc4e9877d13121b4c4d0836506a902960c28003048626c410c80a5138a05f44e6871d0f26554c887903b01722684492866b131240bc28889da814b26c400180b9131202944dc85a500062adc92489cc814b02944d840b980060614121821913621e2c03c8410814b000c2fe807700ea16cc0f3806b124e24bc42288f1032e3c441b389a91312030c74d89be80d72554001c07700f601d4001806b01c626241b380b9137203b40a281f7138a17dc0f381971092213448687d301de) (q (ReplayFast.packedGroup 6 0x1b9c27e80670fb200a412192650d4e046c80585d0805300b40148021068200ec186872f008605f421a8afb17ae0874559403b80864a3c0518021062a019c021802d00521f543ec817d0eaa470c397880b0eca50c46528d850d4a037401d832b21c61944ad38ca3266a01043238e0a80830b440e3804106361f740a580aa8077000c18a8029005a010c051817d0fb21f5401083410eaa50c435291c30eca361406e8ca500821cbc37b880b0d46019c035858d06321b544e8878700be0b3cb5b85d101520c6c2c580a702560c9c92f93350fba072c0558263151200ec83440ab990e354c6a78d631a3611b409740a98c8e44a470540a78cc2162c4408327029a0bd2051c02100860d0401b406b8f0a1ec4b5b85d080cf00b401484c109b6010e0108341005a00a40218067061a1304051943900d5028e49092a52a4901ae0218029005a008403384c12d322f843b680a32aa207dc186806b2c22029c36b9363076a3fe46468d551ace063465340a7808600b4014802100ce0d0405181f700d634643dd892711ee13043b196990eda52ccaa8821921561b9c055863b286208bc9c182c51cae4fdcae1927b2036037a051c043005a00a4051406b805a00a44ab4067808600b401484c100420d040339525008600b4014806b014718141dc406b83ee255c68c805702d6090a033c043005a4862021c021068200b401485d30baa518402281f700860c5429d80572386208202bcd19011e02ba021d3810ba9008601680291812081c18880212a9e19548809403231e44e414c872d024a069c0214021861e0c44029802d0052081c6048021190601f4669805700d6091c09285cd053e019a035c30f005a00a4604820706220084641806b28460274054406b80a6334c02b80f12506028c09282bf07d1015e3298c97237a4c5a010c05702fa00b40148c09040e0c3c1888057192e1d9c68e8021010a078430581b100fe194c321811b024a014c7e780a72a5617443d582170566205c14a8229196a21c4035917f069a3f441698eb300de34b465b92011a61029e187831100a600b4014820709c2019a02bc00306220084092808500ae036c1878053005a00a41038c091f9e17342ea87b10dc2019c14a95f30db6068c3b6875b26c60d2c0d58d1d1fa23acc0dc80a705a601bc85f40678f620812010c08500ae00b401482070b1a302418780670152508c1b892d11a3a0a9c15486e11a32174c9c98021053d02a60338311005a00a41038c09238614ec9c585cd0baa2a0c36d864e80cf00b401482071922302202bc1e1061e0c440168029040e302402b8c91018a014c5f080670ba634642ea829f008a02aa033c7ab0dde1b6cb484057862200b401482071812015c0d1802d0052470c6044057a70e06c464b861117c100de0be86e6805b019c36b80670f5e00b4014803700ae0c4c02a810710da14dc3c482251079015e0148067006e1ebc8a980b70152015a05bc72d28320c52054c02900ce00dc05b8769015102de014802d00ce00dc932832b068202a43f4876b062a450c05b81692c2102a618a853f0fb5015e83a8314806f039c1a0830d00ae1ebc8a983d30fd6033401b860d09fa1d64a18823701522f8a073c0570f5e454c1e986b503f250c401b8034815301142e94067805202a4033869f0dc205f4065808f1a3202da06cd4d90629033602b80d881530824033c6e706821f940e190b1219d00b6014802d0682019c05486e7011e1a540be80cb03ee346405b8fa90e4a055a05bc1f722862ccc8e1853f091e41c2054c0a900ce02dc93287af0dae21b205bc0b70dae575a05bc0550f5e047c29b84c3067e57f441e40af9a3202ae1b881eb215502a618a8067805a0d0403387af1f55019e01683411f56015c34f91dd0d3e00a4033805722f608dca75867f0c1a254c36a4067805a1a7c01b830d0452019cac1931480cf03bc1a08045030a472a01bc0570056382411b860d0e6a10b2016c02d0f5e4d3419d95fd061e094c3d780b707a653340fc402d805a0cec3d58036805b00b401bcfab061d00b63d5833d216e44da014c037015e00b41c7897f0052019cafe80a880cf00b41c7897f00ce02bc01b80ab019a0622055c029071e25fca008fc680530e3c033897f005202ac06989d72d7a0cfa014c067071e25fc01480cd81a6275c20392ea80530e3ca96801b0052102c3398cb1008a05649e54037805a0e3c4bf80371e8e03342bc93e4806f00b401b86b713e100de01680af0276459c1c7897f018e00dc82e40af805a0e3c4bf801d005600bc057867f24e6083c20692d9081648448ee91b724ca0304022860d0e5a10aa057c02f071e25fc05780cd0af21e22066c0ab01a20502057c02f005600741c7897f015e509c1f09045061e0d04a5885d0815f00ac033838f019a02bc073860f213a04942a180ab13e2275c4ad40e7913e07dc205957f081102be017802b003a0e3c4bf949307c2411407380af039e218a057c38f005600bc00e83e1208a524c39880af00ce0c5491290e5034e1bfcafa84071a0e430c0c440e7acca03cc19f9225049e356c18440cd803a0e3c4bf844902ae0d043c4830d0a6e489406583e0815f00741c780af081610244fc83ea815f00ac06080d1098a35f450d8727236d019e03380af0d06039c1448712815f019c79e838f12fe02bc00d9585019a) (ReplayFast.packedGroup 6 0xf6c52481f72a4229b40f38eea816f02045dd8aa70dc22ee405780b11682090410e8aef02862ef41118b752a320c2c4a540af81022eec05780cd0cd21f3c34588f51112031405b8bbd015603ec5df8b4104462a9c577824110ca01bc3728b98819b02bc05580fb177e02045dd86690fca024c8a5871f0e3a2bbc85e8ba6816f18ec47a8889015e02045dd80b7018b2d045ba8aa72a32383a05bc7170f1a02ac049863b11f21fe40408f4d177502be0408bbb0cd202bc5de871701624d4c5df40af815e2efc058c6e5003102be0408bbb0cd21e548878103124e2e9c47b868d07464f7c00c40ab8ffe02a60be80a7177e2bbc5dc808117762a9c10e8a0111ea23fc444890110d202a45cc80191682090453886b10f4621941338b75176a0f9c20f82f709fa267c2df83db1ff102a60be80a70dca2efa053cbb915de1c7c0408bbb273a2a9a015c019005604c2051c6dd00571c8c015809f96560092040c6db177e02040be8bb90fd21b7400c8131191e0092040c6db01021b5c5dc4081977e01fe07d807d8dba0062035c7970ac1019e37180188007000c8fc406580060aea02fc0032d65015e0019594808f000c40d401580060052021c0030fdd00ee00190d6806f000c479402d80061fca014c00321d1006601487ff00320d040218029156e1b9c0108b9f005a00dc01582ef17361e5c5d1871729ba086418a811500764e4c48a929b03fa2e6201dc02900320d040218ab70e5e00845cf803700560bbc5cd87971746537410c8adf062a174c37387af154617c404987db0b1253e43b58b9d03ee094c3824029805a008401b8019008600ac17783410076174c0148b9f011e52140658b9d03ee2bac77d939116e100ee010817d173e2bac01b802b00860bbc0108aa31bfa2e8a016c0370056010c17780190682008401d804709fa05f45cf8623005a090a023c2ef0ab64b7c02c8afd07ad00ee02c8019068200dc01d85d30086353479e802b05de00e40fb895f048500ee0108043156e2e7c00c83410056135427e8065043200ea021c019068200845d24037804200641a08ba5004200dc00c834100861b5c5cf80470cd61c5ca698f3d1546015c02f806b24ae019c10c86a71cca0aac58a882680d7549426a8e5904320192033cb9f0e2e19ac1c9925680bf396410e8aea80af3cf43d880452092351c18a4047804200dc00c834100861b5c5cf8f3d005630340238bf5008a55fc0f58b08808f2e3402c8be8808700840218b9f005600641a08aa3174a2e8c88787930e2e249c9e2933f11ee24245758045173229b45cb824b25363a0452240438dae00de010801906821b9c5d2808f004200641a086e70d2e26ac98d402b80320d04015803700861b9c023848500ad010e01b867b296100de00c802b006e1ebc33d897718aa019c3c48cb30bca0d6a01bc02b003235340108b9b06820f1c37380371ad602ec0658c050ba607dc5ce8ef11e4239cc35485591e663cc43a38b508057008400c83411546010c015805f173601ac3738037046208b40658f45180a174c0fb8b9d070501ae02f80430f5e019e33d926e80bf00ac021801906821ec402386e7072a19ec3a28081041a2b7436a822f2102056a023c235045a1a5caed8adc8057010c00c8341008e0c5401587b1008a017c37380b50cea032c85c405f8f621ca418a91b30cf63eb49f2804d058e0eec62a402b808e1ca40218019068200840158745074d011e00c83410042011c015c02b0dcd011e02387af1af5011e02b867b27ca534c3d8804300422a8c89e8977080e15e4023815b05d64c84a88859480af1ec4010801906821b9c01b80cb011e02d41ec86750baa549402b81f7217229943d28bf6808700641a0804322fe017c663924280bf0064021917f065a0d0411886e70d72501cb43404380420064196834100861ca456f831500be1b9c35f825311324a444c5884304862e9202fc315016a19d41ee8d5b020a210a021ccc7072a00ae0478ba480330c3c00c805306210066015820b22fe008400c80430dce4dd412b9377019608c434e8697017e1c3404f8aeb1eb23362021c0210056082c4d587af0d72363a015c3110056010c3d883392bfa3f5400c96452b76412409392730dcd00ae02187b1067257f419e813d1faa00ac00c830f06220484225947b072a1b9c8da88710af2439c65e87590eb6316c88940438086017c18840438032010c01b934d038a00640218037269a1ebc19c81db00560084551932113ae49ec1be82f319ea471ca4887e9072a0ad401640438622010c02fc0191b2635fa021c0211736006460285d303ee2e74787404180b25422015c0190622508c18780530dce08a43d7934d0672041cafe81db006a209ca6989e0803300640158045016100ae3d583111d620064187822900561b6c6b0402b8fca0c3c01580cf1e6d00ae3d5802b22360cea015c7ab0f960064187831100a60cc40838a6919da01141fb856702521ae446f9603017e034c280872f1831006601086e100321eac18783110dee51240298ee722f61e1c3d587e50db61f2c0df8e70803301fc0158081003201f479e95fd13462634aa1823708ad00ee010838b174a397c5d1402d80422e7c58292df043200b45898ba4805b00845b38d470f5e1b9a014c1eb15d5008602180671922010c94780210682010c01d830d02fa))) (q (ReplayFast.packedGroup 6 0x7d482984c680bf00ac047805f0f6601240a088bf0d3e280c36b817d00d205343ad876d068607dc0038d1d2a9e58444b8826301d905360248343181101a60be869f009235ac72692d908063404034875b0eba4a941868ecf05163ec20a0c1410056017c04787b301961b5c7d5825482831e4c024802b156e004c2d4814100be1ecc06586d702fa49fc45f814d000e053c74b8aa4829f16a4887892f11e22494444892d120a249c46989290f160eac292877b0efe05440598a8915ee053c5794151a21e24bc4788925111224b44828a1f14a229340a7c2411d12269c567414d967e2b64b2491ea8297023c40a8e3a82831ecc1a1402b828200ac07d4143a19246d20a0c7b302822d1c7e280cc82832d1c3d980490b6a0d0c09880cd155a01bc69a8a590ba904f68cd81d70bd104be8b28c768223302402441058b62012207ac3a3075a282402440ada8a60b3405688f481e700640a840f1830e2e1a075c0490042531a073c3af009100b63c687d3109a1fe446a888d1066079c2d38097022e065498f92c50c2e058c0ae864b033607241db83a90efe141c48b8813101e20b4016883927fa08ec0b6836d0641038636e80ba81bf277438b89ce81bb090cac6822f1e7a0374930929306d2458c39b818124c50376887892711ee090c10c863b0e3a2ec206dc2e92c3d033618c81310e46036c0668243004a2eb406e928f05d10376930828127560384a3e40db86320094acd8b7b06160c640988799155a58fc4008bd312ee09bc94e87b6819b0c640128131019a05cc5e940cd86320094556880100b22dea062ca6b18250286397835f062a0b0c16383070342016405040b783be3b6c8e940af87620f92055d64103d653da04fc6050e6a027422883bf0945025e08b902081230d144f280911cb6295404b8bd1282e027c5d9860d079247a45e495e7010a02ac57d9371022a34649718f828157027c5d991e91792024404b8bd114aa1b8c5eb878d0e3e574c053c8ed1f05027e0488097282e29543718bd70f1a2acc04f8afb043a02e42088bdb04de09c44bb8bdc813f1b8c5eb809717a20d140488e5b205a23b452a80c31f062f2204bc091068a434404b87ff15f5025e3718bd717661c744f285c305fa00bc00e909714aa396c559821d010e28241d188311c261c8c36e8bdb0cd24bd434788ff088621f4b298710812304941c490e1024a183c048828f269e0922048cbd106022ecc2fa81250dc62f5c55983451a4e2bec0c7808b18422f6a02ec049003201bca9b83791a55012604b8ba100ba01245d1405d80ba2a8c48180192cb22cf202ec909003202ac02480a7012201743708b9f0cd2027c3e7929b17461ce437a93b704de0b9204fc05d0dc22e7c3c687e50092029c04f8911217a2f92056c9492ae902ae048950b00b9012655180a70156012402e40ab80ba029c04f80190156088c59e8b711c1e222c5cb805d0dc22e7c3c687e501221c7448882bd2536487c5cc40ab80320da493093c0814f029c5cf8aeb013e024402e8aa30172542c52240a78dc2017204fc5f100ba1f943ed8091813e2a8c048805d0162025c39787230e2a2b6c58380a51611027e3918ba31546017405880970dc22e7c59e81ed1741025e36d805c8123024402e87d92be50246551809f012e2e7c92087d900ba522c3918aeb172e2e8c5b880b1043a02441388b3d1aa24ee4acf409f8e461f6402e948b1546025c5cf878d24821c5405893c106f2027c48e88fb014e004c5758b97174608744c840a780ba02c43ec948b130a09a454b8b9d03ee3c1204fc05d016229741348092812f1f64a31805c812301741d18a6d0b8a4862040c091012e4984a029293199205d4709407985de188a02fc0190261017600c8ba50262017c5d2872300320172039d331051901ae16880eb008d01962cc806480bf006459e8aa30dae22fc5d0824100e501765cf809f01f5015e750863880a34f4c02840438b16173201ecd1900b900ee37180190dc20c8a01bc4b10d59004e05b8bbf0026029c0408bbb006e2dd4553880100ce2d0201bc0b7177e004c0538aef0f1602ac5db805902de2e9c5248bed257d004e05b8bbf0026086401b401381562edc0098615176a184c05b8bbf137600ec062808122b22ef405b8bbf0f1602ac0498bbb260a249c4928909205e1c5c9ad916312220d1c9818b74807720a41218d570c0a30c4a71915680271cbc05b8bbf015602045dd8aa7260a259467f892d125e1cdc8ac8369120a20d493091e52a3200ec3d8803704320b8c0478bb9062a0cfc5a581150256004c0af826121e100de0578ab71771004e0408bbb016e2efc55389650e8202ac5db807919fe0da48ac926116ea0dbc4da80930f3641e484980e9006e214402b88b1052a00a401d854b260a24b44338a19218a447c135803d083a011c1f891cd0026089a01dc0b7177e02045dd8aa719fe0da44b2915924c22dd41b780ab260a24b44338741176e01e414a879b012626d45da80ad037a41e4074805f005200ec0218a1907de447c1358219007a023c0a78bb91aee086c285802c80872efc5539305124a236c496890510ce26d42ae806b116a1424285814f047a010c136821f043203160478bb8816f1f940558bb701022eec55386e1177202bc10e8aef0e5e02c45a08241016e18545da90bd2a16145437287a9174e) (q (ReplayFast.packedGroup 6 0x1a1c3c58b1f1222038404940ab824207f404c92bf11ee1a1c58f811d01560e8c4e1411d81ba07aa055d349166d026652c80fd14b207ac391811d09e200f457980790d0e024c05580618c22128404c907d009a0e8c0308012823b00640a840fd802e07ac579910f15da40b449340e18c161fa402f92db221e249c47b814f00260af45528aed2b7e2ec206ec14f00bd036e06d805f01ba00f42e1824304325634887892711ee03f434840dd80be443c49388f701c228b450f80dd2b7e364493f929714a5038602f910f124e01e43d9878b002617ec06e8ae5057a55545768c67154213ec02594f520f9037600b83f481b707ac579407980f203ec0f580db01ba024c070811d146617f40908b0e823b01e407d80db01ba047404940e1812617d42fb80e1023b0ac4a6b811d02461ec469140e1824228ba06ec0e10286016406e414381c201e4511958c81c3005c6b940db8d0e005c06d8d7300b22c7a06dc0790ab6024c090910f124e23dc121927d184901e606d8d1301b6182c405807881b7036c01294b10cce0164887892711ee090c10c958d0d15036e06d80e1024300f402f40e18a1e181c0128687048608640a187af221e249c47b805f01761ff46ae40db89fa036c38f80e10025043e36e805e81c3090c10c910f124e23dc34892f5002e1e2c1d7891100921b7450240dba21e249c00b868729e628c406d8d75145e35b458640db96164e4a00bd10f124e017c06d87d10f9e005c457964d057a596c2d680e125722df41d1872d09e258bc2218e6120fa58a2070c0db002e59342d688af02a6443c49382bd2cb6184446988f70fa2038418a86a7022a046c29385031fda20f2070c8af043218ec63e9628802f005c887892701b6588415e80592c3d005e00b831502a61f3c10c805f26b2038200bcf3d02a6036c090811b02b20c3408780350d26449c194801715ba0a143408ce0802f054c0ac86930652046c06d830d0f6653ec00b8622821f3cf402f86870066043c0ad835b06b24f744e381711972194427586232c1e0bbc10a9033199e4f920adc10f00663cf402f868706ea0c9450786230ab631742c682ef09d6583c03583fd25cd056609081530f9e1a1c1878219046e083c105891f26b2080405d83690f5e513c6c9934d0af240d20a9c131004a39ac0a9959081b71f3c343805f007a0564887892711ee036c93283771a8d05663c9805f007a1f3c2e187b72432557c49383a3137a090a0abc71d1601054e18c802502a303ec305880b0261053e2e1955e829751cc55096408283169431c40cd804a03345a3413d87560122081cf27202502ce02c8c2f162e5a3c1409293045208bc65040398c0a05e495d86930fda34dc13c80390c4249a4a829404814755ac13d8a3c813f08bc815408d80320d0a010c41300410226114922480ff0c441c389ec80e3290c097406b89821104024404d80960134025806b0db62f12035caa904821a8c18c804b0cca0232026c0b11685012e5e4802b93821ecc025910f124e23dc4848071178601ac00994fb0f2635d45d4802b15520134578824b0d7a027404f8bc7158a40048128276809b23dc10e8a01009a2f12035c07100d62f0a038c16f009501ae02586870056499401e8219221e2ea4493871d009a4d645e2404d91ee18ec0268bc680570064015404d8db62f2405186db00fe2f22025ca4b13821e2c3d9804d002653ec3dd8927124a24a4817804b156e2bc4b2180b31d022ea438d814b178d012e52587b3009a53ec3dd89270026045c5b288d30a4e140c96283a324ea2f0c2c183b115e22ea4301804b03ee173c5e095711c662d7402c8e290c2650545f785e88097012c026c04d00bf006402f404d949600f41218ba9009a00943718bc2809b443c49482190f1627043c980b315e22adc11480ef17861c749ac8103178a199c988404b8f66292c5b294fb0f76249c025817d1785012e2c187ff15e101063d9831f03ee173c887892f11e220d40498f93039612b4269816100d652043ae87dd1e6500fe01e803f00960134020403f807a00fc026c0131792025c52a4041807a01340208bd0809b00fc84c81f70d0e0ae470296390bb5012e30493970e5a2e1495086dd0fd20ad4440889f03a61d4c22a84e6807f00fc0258e7717a1012e01e8e770083443c49388d3176e2f049de8a4c807f00fc34382b8807f1a1c3018089007e3a14b1c81f706f2176a01fc379068630ec741403d8dca125caf392e1230e11342e183c90fe200fc8f4804111ba016409295130079010602c81a1246200f60988343007900fe278804d0e6a55741e491e90c1a05044b3813d0b86171c2c6809b2326110c8398633052a147c22f841326e2047c1a78115029e42f4020876b03ee07fc114956b26ee0544887892f106a00fc8558e571cc225c201fc319009600fc38281631e0201c440388a310a6272c1108ee082a307dc68c87051565053e0ec895323c905363e796508283013439a860d079241cc3f8850f239e062a076c50f2aee41ac2659298809b43440a09187089a0f243f895e7009a016430691e90dc6049418681dd22f603b419b414180b2579c1e490d10fe247a493290bb27e636ca025cedf19c63bfc1158eea807f00fc0258cd6827b0f2430691e908662cea076c50f213204f446e959d0305023e3c38adc80d31ca479e92610502) (ReplayFast.packedGroup 6 0x42ac0448d732be218f40b08c610dda336c0368002808f005401b80650bee443c49380010f16008402285152b3635ccaf8805f01be02249f2814b282a42ac02b8613117a2eb43d8860321ee451c34293a7067d0086177910f125e23c449380010f661e2cacd95f1009616f42fb80010c2a515c95186370e7a1cec0f489c90042011a032c065002a00dc098805904863cf42fb910f125e23c441a800121564a8c71985b30056184c5a280450f621454a5884d320b2027c1b49163175a2ee439c84d7022e2f4c024815d025603b204fcf3d0e5e0d6c1ac818115c21dc43eb85e7013e48d2032c0370262443c49788f100021cdca2b802b008a590403284d31689019639b916306d20d6400a805904864284570827904de0d6c0bf8f3d221e2494817892d120a249c48487930f6607dc07c80d50e961b9c05d8413260619b437d86ad0e322cd201bc015005300045274015802a037400a84fd251e1c54270910f124e00a4000878b28de244400095af177100a68878925205e005430584d50fd2424400280011a2605e417781311e7a1a4c4fb906d06be0da41ba837309da007410890a717f2184c08a87f7266e31a40f0908b098a2f0c10185590c6900560328e1700be019400080290132005401e809d192a184427894d5022a0e8c887892711a63aac5dc4015813200a403280050262443c01b892d120a249c48488d3082600045ea89c9175a1e4c38c92650026590418a94150abe00ac08a811b0c0a402ca588eab0a4e2f4c33383b3074a141c39c92f3189e1ab411e924b002900de0008036813300045e5402980022f2c0328029062e0a3c01e817716c100a60328229026203ec3029399045e36343d9809300520264a8b8de72a1a454c30987b100ae173c7a581e112bd02661178229265a0e448c280db28ed00a6032872f284a1da40498065045204c407d8605273208bc6c6910f125e23c414a87b30c663cfc81580350132545c2f6950d0c2618dc02b80e903c2040409180d305964a643d883fb00d604cc4a995a712fa00a4182836b13e500a60f28028824718149cc931d16de132c2e7806a82030c1c6c140fb80021634177909d2c8103b6114822f020101de09290e12cf5019602f855b0002443c4938077007a51bc0328bca80ef532c88789270ab600043c5809328de2442032c0010f162c7c48880378bea2eb2002c005004b1b8c02f40178c2625d2002caad000300dc28780370f6600047e280248003019438e8037000a005c343910f008a249c47b83610486086434592f50cce01dc988800080ef00dc032871d221e249c47b8361000a090c10c869107464e02032c037000a005c03b860f04be1cbc0fe89ad13662ea45d7910f124e249447b902f035a03ec5d5861528ae1f7c39b8bb123ca03b41d083a328a61f34010806480ef00940028037002e1cbc887892f11e2011452382a1175100de00b8037026203ec64e8024806f004c09c85a50be618ac0028037221e249c47b82190246055c02f8413125e23c441a88d306321a1c9388a4700ee045c9de8353168a38cc29381630c6a12b4283806d09be04da09cc017000a00dc887892711ee08640ab87ff1755048e887892711ee00dc10c801302ae18ec0028bb1006e086400b822f0452004c887892711ee055c00284e1175626cc2af802b011f1ec4047811d9c82046c085c17719b900de00b8005048647bc887892711a60c543538b15022a042c0498013057a38442938503107a024c887892711a60014708852d076e149c28387790ef6140c4b6910f125a241449388f70d0e49c40268baf0f6239045d8863b1cc21ce410d80368217138412140fd8c1a41cc80340ab881a415c62a40698e6a3cf4369828103ea01a46558d21089e1d1c27484d0800b005c39a805f000a13c48e74099803e00cc1cb839f00d62b742e74005802e443c49388f7013218ec10c831512121c5c3359349074648ec02f803d244a0014055873501fa27d404d80350216215c221902304de154207ed10f124e23dc31d821926920e8c02f8909002e13c4050826f26b6408c39b84432d160a0a04cc059002e1ffc00b805f007a114c00280ab01fa022408e809b006a048c04c8489062a042c42b412380be114c00280ab002e443c49380fd023a00f4044809b006a13c40498085108a24a439a878b0c06147424d96151cae11343fc81230272050c9058165032e294a0a1c5e319ba18a2091ce570126443c49788f1124e211434381152b3a05343098a8114e651a453c411d800a005c02f803d08a602ac07e80890e6a27d404c86030e6a13c42524099802e08bc10c805f221e249c46988f707460264346869105de1dec3e68525177903f6a3b87ff01c3061c35e8b8301b702743088229061a14a46ed8ea721b64f22055c017221e249c47b873515be086431d89dc800b017c278907d002e0be40024099836604a49f4400580be0efc1e6801709fa114c02c860308aa02649cc8de7000a180c6c69569251230b416f923d21321e0c06988df067d026613f874c80f3443c492902f22c639d4853401780f2005c06d862b03d62b9400b80db0c5607ac516801701b618ac02f910f124e234c0f587b30f1617dcaaa8c6701fa00f427880132c6a41f41d192c4802f02ac04c92bf002e1e2c070872d18ce2444947809281c302ac04c92bf002e)))) (q (q (ReplayFast.packedGroup 6 0x18140638c6903a644d2063c0bf0ab618148549217018e02f406a8f41006a4eac8f892d50a3a1c249f28b5081ab213c35340c7a93a035205fc17900460d6a05bc6270c4a4c72039c0d10182031c82d405583ee0d0c224853d193500c622a86031e8617b42f3802f1e91006e018801f0036528c02a8ee2806319d428a93e52bb600c405f807308b64eac1ad8181006a0a24af64073806202f433a851527ca01cc0c092dc80e7576c8eb8289006a1b8406e810f0cea14549f2817d0dc2340439b803b15921e6c4a986010c0601cc1f380b504821acc4818025002601e403b80410f1e2fb205ac6e100bd01ce37083f90d3e531a018c0310e8e116468040318cea14549f288bf2bb600c405a80b702fe01ca05bc51506be0834143803501aa116ca2d85ee816b1454aed80b5141e3de45ca828701aa05fc31385ee80631b8c33a851527ca1b840be80311c9a02da087c6e1001902de0c0835b06be474c05b959711ba1752084c44318aa0372024c4290091040e20d80488203106402440fd883a012207dc41f009103c6211804881df1094024406f80de0122072c5ab0091033620b8048818b109c02440ad8b3e0122050c3ed0091026e2cb80488107168c024408188660392034c72d1f0d016e00c80a280b3016401285fd00ed016627e80c4809f008c930403980f2184c30a89750099008e02c80ad004600ec00080cd06d200e479e825d014208a4077821900c20b0406e95dd126900e6066872f1e7a00e402d4023819a1cbc0348f3d06ea008c8f1830722ae1b4422c870e80470334056802300d20d7c79e872f01022fc4027946b03021d6479c4069819a02b401193ab00d24af49418bf080d30334397808280471cbc01e8cab01f601a418180f10046020e0ea95ec80470b54041809b091200d407e8109004503ee3978307261d02ce26b8048815b3cf401c80cd00b21ffc397805b014208c40008229045e0d7c79e8093194202ccaee806100ee004c81583b1015a037202dc2e500b5033606680eb80760002066c28100c20334570836901f603aa066c0590ffe0404140835705d609bc397801906fe148401d81df2966237406687d70bd647042f44101850201841b4803b000203ee07d86dd01b9033603080010ee21cdc41f8ff50dba033207dc2c10e721e6c10c87e104de0282035c771099a01aa07cc335009103b602680790c2a19ac397876b2c16037436e804912424f6ca60892a800300045eb40b3800202ca02ec00100b900fe000803e8123000404840e98002346206fc001130103760008bda81b7000472d40d380025622066c00109ed031600094168177000459c40af8002349a054c001162d028e0009536813f00044ef409980022792047c00116d902260008b8080f300045e8407780022eca036c001145501960008a3a80c300045ee405f80022d3202bc0011645011e0008b308083000457d403780022652015c00115d1009e0008ae2804b000452a402180022ca200ac001152500360008ab2800b17d42d380ae80071c9c23e92b08003009c55b80150c5601043eb800d004e000c0008a13004a590400987bb124e234c0028037062a045468a802a800b043c00080150c5600940108013001a01043eb8a13004e000c002822f04522dec5e9855f100200ac0478b46802b000400a8bca8083003401380030e52509201bc729284a00a630294e31862455c0514027801a05bc0128001001a000c3918b2b2c82024c013805f09e200840308bca804f0004010946f00061c8c012910f124e00343c58b2b01262444013872115e9009e0008bac804b000c00687b30e46017c595807680431ecc0068ac9001a3cf400192bd00420a24302817923f6111cad14021a576003601287ff0052090c0128229001a000c0108f3d025900860008029004a2adc53f824304520084006910f125e23c4494805f00061e2cacd87f9004e0c340fb90ab006e052c5e586390c7a184c8c48d8d00821ec4720813b29bd0106269800114fe18e430987b30b9e38a4062846b08c63c6c081839107c500de3d980452cf5009e0128003004e36049c78c42804f0094010810f004e2ffc4374027956e008400087b32962312c0fb90ab004d009600a8029000200941748bac805313f402f800300021b8c5e5800100be00f4371910f125e23c40148a751f0638cc00b8c32805301e4000805f007a1b8c049845f221e24bc47884132156050400b8040804300940664015900a000a006c6bd045e090a001c025001a00a401080031ae6048458f400d804200dc2868003002a00042f88047048629fca7688950b6e0032023c121004100de02f80210006005401e82432892059c1778003004200f400a82430dee00dc3098f491a8e4fe43c8891f0f6a0d644928369100500de0018015004200f412194490dee2c7c1778029000200143c58131221e24a46a393f920d6247c8bd845d01a2060c1ac940b06521fe47d185c314fd00a6001801500025522010c015006e000c0108029012600041c040378006532a014caa100bd0086001801500020084aa48b1100420bbc9c980290bf602a2010c09300020bbca6595492725000e0008bd50ffe02640988065006e00540108015006e0194022804706d2458c39e910f124a40bc853861b0bee24bc4788835124e0014000878b00be104c0a5959b03ee) (q (ReplayFast.packedGroup 6 0x6e9b6807506d209bc13883590111005e3c7804702fa24dc448893d11b224444458079001a0e8c1e580190106017c4cc80170036012a011c00d002601040238015043a0144030866b00560164035808b004500ae002804700a2018401f8085008200ac0448271001a087439680150c22011427e8092808b01847248045088652e2028c00d00820014023872d00ae2cac049805080af0104006804700b201460b9808b01b900ae015804781a60354057403f8082003410e8013002a00ac0448271055a21e447c8a011aa2008e01180dc8057004c00a80d50036009464f804c800b0054006800500b2034c01580012232004c03b8041004a0ec4018c21d011610ec08480448057004c002801500ee0104012808702fa009402c80d30f1e24f442580e9022e066a00bc319014602bc04480411c1e0e34acf80dd232a0182002c0d5015e004c00285f900ed001602080150c0a003403b8107043a0ec40028045101601e200ac017002a1c840204015802a01da00bc015002e01da010c7b10a2a08bc08e40178e3a03aa00ac03100021c5c030801500ca005c37396030c221d1432291c30ed60144319401780420d1401580a3002e005401880010e2e549403087cd00f2017c01c80e904e500ae00a8018804313f401880010e3e01ec02b802b008e006c01f8020809f1844b01809d08aa013c03484a30ebe1914028407b803e022200ac01500cb00c40468000807f000438f80d5012e019201bc4f10c22284c5928ae6802b005c00a803100021c5c030801f09e201ec013c5cf007d005e01880010e2e257403040158062000438b8061002a13f401b801f06f21b7427887150292180c4ba86270942005c31291570e9209ec17a401788aa25d4a8380b6802b00dc01880010e2e018436e80dd0e3e006c01580df004e00541858241002e252a01bc08f0062000438f803709e21ec438b806114ce1c5428a907b0f1253641e686831c26568c0d9408f8062000438b82f900c100c60b7808f0076006c05586750061023e04780ab80c21c6c01d80408153115468086750e220bb430186a120f6128c9a180d5048d023e0be86e30b96394404786e30032267c36b810f01ba35ac0548f7f0482017a054c6e30142012a047c17d0dc6172c728803b188a02ac00c86d7014622fc087837901ba3dd47f382410142023a018c515006101b60fb80e91e1d013e39a93ba803f00ec02787ff00aa007c03c40238dba039a00fc06d003e008a052c013009a03fc03b40238026025c026401f80460d6c0c0835904fa09bc000806106ba145400f8315043208bc999888701b9007e052801f045e0c3c1a1801927ca1b7434240a5817e04a2036c0bf0049015628787ff00760004027806100460d741ac835b04fa060402a825d006a02fc008804d01d2045438b802500f23e0c2cd88ed11de23ac4848833205e0574981813501ba4c4c02f405580460d741ac827d06b6060412e80350c024b5c00887ff007600040278061215e03b403b401b81aa015400d86d70dba25dc00c84728037015400d80d30002037402c80a500da022c03240a580020374020805901720032046c71f00810156052830f011a1b7402a40a580c2015436b800101a6016410c87c480ab034c00880dd00aa1b8c06e8061001a029438d8040814b0064069805500c2029405a405580c2016488c80bb123a08cc49b404583520182008c01101b2035c12f80c3015201141a181f701ee03a430681052386337c08980fd01e23c24783857100a9036606b80110399035e06c80c30152143406b8d42820b02a40088079020a3c3a065cf051a5631dc0aa885f1c7d030e06182090232030e06c80a90022032c0be80c3008a143434b869f0a8258f408fc34303ee03a47838f090202337a089c34303ee03a478640d9808a0044a6340c3808a14343ec853f0a760364061939b022619e49bd9290818703640228e4b0152004406140d9815214ec613853f0fb21a8429d860f0c0e0c340fb844881870c3402ec05d001902a637186dd002216e484e80c301a600442dc909d00b2000406e8669007a030c05493af0b7214341d180c98c021502035c05922dd004637286db0b7601143d480c9070a1434008838f02464692008c5bb008a1ea40648385023e049c84d850d28be223c3ec87d721620c3490d906100220364a05806a8193049436d80c8824b16ec95286e10f52011428680c3086253640dd40c98b7650a495286e10f520114064412381a2217c7ed40d995be430401a404580ce1ec4022850d01b2049c0918001008a0064870850d0f620364093812301a61e3428680450f62036400c90e1024e047c0918059007a02a449b902f120e04ac04c883d024904ae79e89351c8203749818060824b03743c690e100b21fe447c812114160e8ca294123a36a44da06cc7b1008a143400c80d92bfd048630280db0c02004c30180dd00c601da06acac9018f031c05f80d51656048452c8001017e188c2c680c70faa05e43058f3d06b60d7ca2082eb003a525412881b103de49a427686210cb5048605f872718b9041e564800081ab1c8c2ad40c782f23cf45958605017e156c06a80c708b231a42f684cf1fb10356aa6835e818f181405f855b2152485c06381af10b63d0401a835f25aa14740838ac11982077c2f687092a2a15ac1788448818f) (ReplayFast.packedGroup 6 0x3ca01ad51901ce58fa018c01301ce04f45d64001a9760002016c7bf000100ae3d4800080531f94000402780021f24003402181e6001a00dc3790035007e002802501ca0f6c00dd1651fc500660728d408017002c00889f1279d003e003800d01e500260588000800f000405880010dca000436d8025001e34ac004801f04b6001c00c8fb901e2008200cc00f004a34ac0138fbb0036004400f825b000a006482391a51f7a03147df857122da500c0384027803e096c0038025001e34ac00480fd00433ef43b68095155d002600f800f0d46096c003800d004a34ac004801b004e3f0200dc9f12842006c7dc40098002003c00680250d46007c12d800700423f0469580190dc200242b880291f7a03c47dc838f24122aeca0182da80530004007801f0d46096c003800d004a00847e080090ae21f943708011000a411c3b687631f720254435812f2086463a010c00f1a561a8c01391a71f7203c40104027801e34ac7dd80fd00431d6c7de401f8002008400f4025800a0de200fc0cf001e006475380ca803703c47de400f800202c400086e10002006c00f8001001a006cb1f9165003258e43f2800f00224df4a8c80e700de34b41ed872d208628fc9aa81f703ce045c649400f8d46003400d963f22ca0064b1c8025001e01bc2079421261226dca5e9066804b2ddc3d0963901361a8c27a86690126546407385050a4a235c47d88b3120a1a3402482612c6d007e36d8b488037007c000401980021b94000801b00320c3c67687e7000a2ddc8b280ad00de34d42e29519002a58fc0738d2d04ea40dc5ef40238046009469e80ef1fcd009606681011a81008e7f18d3b01f63f7a00dc0010032006c010c379003f1b94002401b80020c3c67687e7001a006c2e280010f7a34ac1e98fb9020203c47dd80811f79006e00087cb0f4e34ac7df80fb01de3eec4f88fb8803300043f390a50b92006200bc6db0001003e00c916509ea01bc697400580021b6c00080050f920c4418787c31e7a003c55e801b003e005c34e87da802f000400287c9061e0c443de80170f864b5c96d91c32892156c0888ced0819007e02981a30c1641bc42085cc8037000400287c90622003c08d8abd0032392c18787bd0f863cf43c490591dce1a5c846921b25ae13842ec8042801f000400287c9061e0c4402987bd0f86006400d801f0f1246d411192d7210a14ec007401f8f0e14cca87401b80021f24187831100a61ef43e1869d0d2e1f6c3c4852f2a1d001600c8e4b0002001407987bf050a1b6c28a8fda800b00041878311002a006c3f2801f00161bbc00294ea803f575c13a960317bd006e2248001003201fc55e810d03ed005e29e83d28017000437280170a7e002c188401780021f5c16c80c8801700043df800a802b1b84000400d8dca0002005c00100221f5c16b4005abe60006000817d00160014371806700220d0c49080148017001400086e3002d000600280010f1a0044026800b00ee1c740118059001a007c06d80210036584c03c4023800a008c0a7800d003e001400880f300b9008e006801f001601dc0028011009a01e42fa8021124202cc02d894e80430014006801f01220222006c001001601dc38e8005002201343c6800d018e0224057802100f217d4048801a80430034002814f002d00360208001001601dc38e80050f1a016401280d30042003407a80308043034c01280590e3a0014008804d0f1a01e448880a68017008402c8005007a1834000850f0016015406980191e7a531c10c94490dee432401a82d50f8a0182005c0010f1a008402c80db09fa002c0308717123a23ec002803d00b6004400c8c5921fe4d2430983a320d6415c08f400b800a00f427e800b0dcd0086002803d002d006e05980f8802f52f400880f2802b001400885d300d9002e005860d0022143c22a929908aa41aa002c005003e0224002803b0002004c00b878f000a1ffc04980150d0e006c01080231222252403b805f00724442011c0050e5e007c06d8077006e013a010c0190036005c00287ff003e01dc278845505f20914013401b802e00143ff8093002a006c1d180e700421ffc14a8077013e003403c84f10c6600b40124021803e036c9da80768037018400b80050ffe024c00d91b1003e028c030866b0f1e036c03c8605142601dc006805f0f3e0c2c0a2814701ba012c28a87ad16be0864114822f1aa223d481780232221006e00b80050ffe007c00c801b01b61814509807709e2091422880e128ed006e03080932361005e002801f0bf2005c30280db007600041d8801b2362018200dc005003e005c01d800102420ec400a85f90c0a036c071889712ee01f413780a306a21df49d74017800a03ac1d8801700c2001439787db0ffe007c00a809900f2006c00c86dd01ba514c03188fd01b623642c7804b004200a200dc00d07621a1c22f8005003e005402f80a306f23d8406e86dd07b602cc3b48fe0802f17e422f80050ffe007c01d8001076202640068079002e0864114822f132230f405288f511fa036c81788d90036017c0a2911101ba008e30992d51c3d006e28a87b10b4e14b408a810b006a20f497e80dd291e179a00bc0050ffe01e401d80010cd60c5408a85a70d9d001600280470e5a005402080130f1e008c000817d012624dc48380170dae037400d80a900c1))) (q (ReplayFast.packedGroup 4 0x39c0198023003e000c658878723fd0066351800d0e6e1ce400380090016006400dc06f1539006696c8029004e1c8c126801b0e161c3c3b887870d020a4c0159061055e034442f83148017003439b86a3000e002400c8015004e002c0098027168e009407380e51a963b5c29c40198012009c003800d00320084002802522ca00446a080e51531006600a8009000e1a8c8638009000e2d1c0068019043200240168027000e087456c86a30e6e479412c80210022569418a801320ea039c4ec40198032003400486a313f600b40138021000a009400895a5002a4f4c4ec80350045006600480070e7200340168027002a1a8c67e801919f2409c12c825b0142033400e8213005e033c67b91dd051a00445b5402b8e4600a4016824d24361dc4a05840a8037103c7478072803333c43548cf8800f1ce40068027002a00a401080110026001c18c8025000a0064558916518f20394391801f0036410c4368a1f022e391a00cc01100260c643518241003200d403780e51a9600ac686401980220064009403980de03940138d4080574b3c12c401980de0062003c02b000d00b60168006806f00240124033806e00cc06281031a7900de69f8fe501f63faa019cd4101fa3f9a017c009018200cc00b840b017a00bc0038021005a04fca21402b8056) (q (ReplayFast.packedGroup 2 0x1600a80050012459400380e500de006c0078001147e004408b8027194d007601b80388037009c6a54007800e00d200cc0070061004e0038c788023001caeb400f800e0f6a005c013000f00440074003801a005439c80070012002c00d80070012002c00c806f004200440128005005a009c54c8a9b22ca) (ReplayFast.packedGroup 1 0xd006e002c002801501ca000c000800f0032009c7f140038016039400b8005002a007450f8aaf00264b143cd800311a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41058 : (runProg 6 (evenMask 217) (s41058,get4 s41058 0) p41058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h63 h64 h68 h76 h84 h89 h90 h94 h96 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7814,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4554,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7038,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3546,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z5038,Z1058,Z1058⟩,⟨Z1953,(R Z6720 u68 68),Z1953,Z1953⟩,⟨(R u121 Z2550 121),Z7244,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3784,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5249,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2078,(R Z6807 u68 68),Z2078,Z2078⟩,⟨Z2755,Z7439,Z2755,Z2755⟩⟩,⟨⟨(R u109 Z644 109),(R Z4172 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1605 u127 127),(R (R Z5519 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,⟨(R (R u57 Z2948 57) u61 61),Z7623,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3386,Z7850,(R u65 Z24 65)⟩,⟨(R Z885 u26 26),(R Z4909 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1829,Z5732,Z1829,Z1829⟩,⟨(R u109 Z2429 109),Z7073,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨Z295,Z3632,Z295,Z295⟩,⟨Z1087,(R Z5103 u84 84),Z1087,Z1087⟩,⟨Z1974,(R Z6741 u68 68),Z1974,Z1974⟩,⟨(R Z2611 u122 122),Z7275,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z3837,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1363 u28 28),Z5273,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,(R Z6832 u68 68),Z2145,Z2145⟩,⟨(R u62 Z2792 62),Z7470,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z683,(R (R Z4371 u32 32) u96 96),Z683,Z683⟩,⟨Z1706,(R (R Z5593 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u12 Z2252 12),Z6923,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u57 Z3032 57),(R Z7690 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4968,Z926,Z926⟩,⟨(R Z1866 u68 68),Z5772,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2482,(R Z7129 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z322 71),Z3672,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5138 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6759 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2647 116),Z7339,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z541 u76 76),Z3878,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u90 Z1424 90),(R (R Z5433 u32 32) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2183 u122 122),(R Z6852 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z2843 63),Z7515,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4436 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R (R Z5618 u32 32) u96 96),Z1740,Z1740⟩,⟨Z2276,Z6968,Z2276,Z2276⟩,⟨Z3107,(R Z7740 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4997,Z973,Z973⟩,⟨Z1925,Z5848,Z1925,Z1925⟩,⟨Z2504,Z7166,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z339 7),Z3752,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5218,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z6784 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7404,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4071 u32 32) u96 96),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5466,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2214,(R Z6875 u68 68),Z2214,Z2214⟩,⟨(R u120 Z2913 120),Z7584,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z758,(R (R Z4462 u32 32) u96 96),Z758,Z758⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨(R u109 Z2334 109),(R Z6997 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7771,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7823,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4582,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1813,Z5694,Z1813,Z1813⟩,⟨(R u126 Z2388 126),Z7044,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z268,Z3572,Z268,Z268⟩,⟨Z1067,(R (R (R Z5060 u32 32) u84 84) u96 96),Z1067,Z1067⟩,⟨Z1957,(R Z6725 u68 68),Z1957,Z1957⟩,⟨(R Z2581 u52 52),(R Z7252 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5254,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2097 57),(R Z6812 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2764,(R Z7446 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z654,(R (R Z4203 u32 32) u96 96),Z654,Z654⟩,⟨(R u1 Z1672 1),Z5526,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7639,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R Z4915 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1842 u52 52),Z5739,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2452 u127 127),Z7078,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1092,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1092,Z1092⟩,⟨(R u7 Z1981 7),(R Z6745 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2632,Z7286,Z2632,Z2632⟩⟩,⟨⟨(R Z488 u76 76),Z3860,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨Z2160,(R Z6836 u68 68),Z2160,Z2160⟩,⟨(R u126 Z2807 126),Z7476,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z693,(R (R Z4423 u32 32) u96 96),Z693,Z693⟩,⟨Z1720,(R (R Z5599 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2256,Z6927,Z2256,Z2256⟩,⟨(R u121 Z3047 121),Z7705,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z4981 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1895 u45 45),Z5784,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2488,Z7145,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z327 71),Z3690,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R Z5151 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6764 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2652,(R Z7356 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u12 Z547 12),Z3882,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1455,(R (R Z5438 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2188 u122 122),(R Z6858 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u120 Z2855 120),Z7535,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4445 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R Z5623 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2285,Z6976,Z2285,Z2285⟩,⟨(R u116 Z3117 116),(R Z7747 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3515,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z5005,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1931,(R Z6005 u68 68),Z1931,Z1931⟩,⟨(R u57 Z2509 57),(R Z7192 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),(R Z6788 u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2719,(R Z7413 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z620,Z4084,Z620,Z620⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2220,(R Z6882 u68 68),Z2220,Z2220⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7590 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z773,Z4472,Z773,Z773⟩,⟨Z1768,Z5659,Z1768,Z1768⟩,⟨(R (R u109 Z2344 109) u125 125),Z7008,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7783,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,Z7829,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨(R u126 Z2394 126),Z7049,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z287,Z3589,Z287,Z287⟩,⟨Z1074,(R Z5069 u84 84),Z1074,Z1074⟩,⟨Z1963,(R Z6732 u68 68),Z1963,Z1963⟩,⟨(R Z2586 u52 52),Z7261,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),Z3818,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5262,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z6817 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2770 u125 125),(R Z7450 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z673,Z4218,Z673,Z673⟩,⟨(R u65 Z1692 65),Z5536,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2244,Z6912,Z2244,Z2244⟩,⟨Z3018,Z7657,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),Z4927,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 Z1847 116),Z5754,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2463,(R Z7097 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6750 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2637 u52 52),Z7298,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u12 Z499 12),Z3864,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2164,(R (R Z6842 u28 28) u68 68),Z2164,Z2164⟩,⟨(R u126 Z2815 126),Z7483,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4427 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,(R (R Z5604 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u12 Z2260 12),(R Z6936 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u121 Z3060 121),Z7714,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,(R (R Z4986 u32 32) u96 96),Z956,Z956⟩,⟨(R u109 Z1902 109),Z5803,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2495,Z7152,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z331 71),Z3707,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5163 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,(R Z6773 u68 68),Z2024,Z2024⟩,⟨Z2658,Z7378,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z553 12),Z3886,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1469 u61 61),Z5444,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2198,(R Z6863 u68 68),Z2198,Z2198⟩,⟨Z2864,Z7547,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4450 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,(R (R Z5636 u32 32) u96 96),Z1753,Z1753⟩,⟨(R Z2292 u76 76),Z6985,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u62 Z3193 62),(R Z7753 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z164,Z3522,Z164,Z164⟩,⟨Z1032,Z5012,Z1032,Z1032⟩,⟨Z1940,Z6233,Z1940,Z1940⟩,⟨(R u57 Z2522 57),Z7197,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3762,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5238 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2068 120),(R Z6793 u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2735,Z7419,Z2735,Z2735⟩⟩,⟨⟨Z628,(R Z4131 u84 84),Z628,Z628⟩,⟨(R Z1574 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2224,Z6887,Z2224,Z2224⟩,⟨(R u120 Z2928 120),(R Z7594 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z799,Z4490,Z799,Z799⟩,⟨Z1787,Z5666,Z1787,Z1787⟩,⟨Z2348,Z7018,Z2348,Z2348⟩,⟨Z3320,Z7797,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7837,(R u65 Z20 65)⟩,⟨Z864,Z4686,Z864,Z864⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u63 Z2409 63),Z7062,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z291,Z3609,Z291,Z291⟩,⟨Z1078,(R Z5092 u84 84),Z1078,Z1078⟩,⟨Z1969,(R Z6737 u68 68),Z1969,Z1969⟩,⟨Z2596,Z7268,Z2596,Z2596⟩⟩,⟨⟨(R Z465 u26 26),Z3825,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨(R u121 Z2125 121),(R Z6824 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2780 62),Z7463,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z677,Z4342,Z677,Z677⟩,⟨(R u65 Z1700 65),(R (R Z5588 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2248,Z6919,Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z7681,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨Z1855,Z5759,Z1855,Z1855⟩,⟨(R Z2477 u64 64),Z7109,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3665,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R Z5129 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z6755 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2643 116),(R Z7333 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,⟨(R Z1389 u89 89),Z5308,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2173,(R (R Z6847 u28 28) u68 68),Z2173,Z2173⟩,⟨(R u63 Z2836 63),Z7497,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4431 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R (R Z5611 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2270,Z6955,Z2270,Z2270⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7733 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1911 109),Z5838,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2500,Z7157,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z335 7),Z3713,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5209 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,(R Z6780 u68 68),Z2045,Z2045⟩,⟨(R u116 Z2695 116),Z7396,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u12 Z561 12),Z3939,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5454,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2207,(R Z6868 u68 68),Z2207,Z2207⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7563,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4454 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5643 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u109 Z2325 109),(R Z6992 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3207 126),(R Z7760 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3530,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5017,Z1051,Z1051⟩,⟨Z1949,(R Z6714 u68 68),Z1949,Z1949⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z386 u68 68),Z3778,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1183,(R (R Z5243 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u120 Z2072 120),(R Z6799 u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2744 u61 61),Z7429,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4147 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5514 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2230,(R Z6891 u28 28),Z2230,Z2230⟩,⟨(R u57 Z2940 57),Z7607,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z808 u96 96),Z4516,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1791,Z5673,Z1791,Z1791⟩,⟨(R u62 Z2365 62),Z7027,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3327,Z7802,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7818,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,Z5689,Z1802,Z1802⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7040,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3547,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5043,Z1060,Z1060⟩,⟨Z1954,(R (R Z6721 u28 28) u68 68),Z1954,Z1954⟩,⟨(R u121 Z2551 121),(R Z7248 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3786,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5251,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2083,(R (R Z6808 u28 28) u68 68),Z2083,Z2083⟩,⟨Z2757,Z7440,Z2757,Z2757⟩⟩,⟨⟨Z646,(R Z4175 u84 84),Z646,Z646⟩,⟨Z1659,Z5522,Z1659,Z1659⟩,⟨Z2237,Z6896,Z2237,Z2237⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R Z4910 u84 84),Z887,Z887⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨(R u109 Z2431 109),Z7074,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨Z296,Z3633,Z296,Z296⟩,⟨Z1088,(R (R (R Z5115 u32 32) u84 84) u96 96),Z1088,Z1088⟩,⟨Z1975,(R Z6742 u68 68),Z1975,Z1975⟩,⟨Z2613,Z7278,Z2613,Z2613⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2147,(R Z6833 u68 68),Z2147,Z2147⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7471,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z685,Z4376,Z685,Z685⟩,⟨Z1712,(R (R Z5594 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2253,Z6924,Z2253,Z2253⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4972,Z932,Z932⟩,⟨Z1871,Z5775,Z1871,Z1871⟩,⟨Z2485,(R Z7130 u28 28),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z324 71),Z3675,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),(R Z5141 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6760 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2648 116),Z7340,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z543 u76 76),Z3879,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5434 u32 32) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2185 u122 122),(R Z6853 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2848 u56 56),Z7518,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4442 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R Z5619 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2279,Z6971,Z2279,Z2279⟩,⟨(R u116 Z3114 116),(R Z7741 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4998,Z976,Z976⟩,⟨Z1927,Z5858,Z1927,Z1927⟩,⟨Z2505,Z7167,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5220,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),(R Z6785 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7407,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4072 u32 32) u96 96),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2216,(R Z6877 u68 68),Z2216,Z2216⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7587,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z762,(R (R Z4463 u32 32) u96 96),Z762,Z762⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R u109 Z2336 109),(R Z7000 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7772,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,Z7824,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4594,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R u126 Z2390 126),Z7045,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z269,Z3574,Z269,Z269⟩,⟨Z1070,(R Z5061 u84 84),Z1070,Z1070⟩,⟨Z1959,(R Z6726 u68 68),Z1959,Z1959⟩,⟨(R Z2582 u52 52),(R Z7253 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5258,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),(R Z6813 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2766 u125 125),(R Z7447 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z657,Z4206,Z657,Z657⟩,⟨(R u1 Z1674 1),Z5528,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2241,Z6901,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z4919 u84 84),Z897,Z897⟩,⟨(R Z1844 u52 52),Z5741,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2454,Z7079,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z309 7),Z3645,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1095,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1095,Z1095⟩,⟨(R u7 Z1984 7),(R Z6747 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2633,Z7287,Z2633,Z2633⟩⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨Z2161,(R (R Z6839 u28 28) u68 68),Z2161,Z2161⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7479,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z696,(R (R Z4424 u32 32) u96 96),Z696,Z696⟩,⟨Z1723,(R (R Z5601 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u12 Z2257 12),Z6928,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 Z3048 121),Z7707,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R (R Z4982 u32 32) u96 96),Z942,Z942⟩,⟨(R Z1897 u45 45),Z5796,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2489,Z7146,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z328 71),Z3691,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5153 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z6767 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2655,(R Z7359 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u12 Z548 12),Z3883,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1459,(R (R Z5439 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2189,(R Z6859 u68 68),Z2189,Z2189⟩,⟨(R u120 Z2857 120),Z7539,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4446 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z5632 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2289,Z6978,Z2289,Z2289⟩,⟨(R Z3120 u122 122),(R Z7749 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3517,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z995 u28 28) u52 52),Z5006,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1936,(R Z6009 u68 68),Z1936,Z1936⟩,⟨(R u57 Z2512 57),Z7193,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3758,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R Z5235 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z6789 u68 68),Z2061,Z2061⟩,⟨Z2722,Z7415,Z2722,Z2722⟩⟩,⟨⟨(R Z621 u45 45),Z4094,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1564,Z5477,Z1564,Z1564⟩,⟨Z2221,Z6884,Z2221,Z2221⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7591 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u12 Z776 12),Z4474,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1771,Z5661,Z1771,Z1771⟩,⟨(R (R u109 Z2345 109) u125 125),Z7009,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3317,Z7787,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z7833,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨Z2401,Z7050,Z2401,Z2401⟩⟩,⟨⟨Z288,Z3591,Z288,Z288⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨Z1965,(R Z6733 u68 68),Z1965,Z1965⟩,⟨(R u116 Z2587 116),Z7265,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R Z436 u89 89),Z3821,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5263,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2119 121),(R Z6818 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2771 u125 125),(R Z7452 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z674,Z4226,Z674,Z674⟩,⟨(R u65 Z1694 65),Z5542,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2245,Z6913,Z2245,Z2245⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7660,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z4930,Z909,Z909⟩,⟨Z1849,Z5755,Z1849,Z1849⟩,⟨Z2469,Z7100,Z2469,Z2469⟩⟩,⟨⟨(R u7 Z315 7),Z3656,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R (R (R Z5125 u32 32) u84 84) u96 96),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z6751 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2638 u52 52),(R Z7310 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u12 Z500 12),Z3866,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨Z2166,(R (R Z6843 u28 28) u68 68),Z2166,Z2166⟩,⟨(R u126 Z2816 126),Z7485,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4428 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1730,(R (R Z5606 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u12 Z2261 12),Z6937,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,Z7723,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z4987 u32 32) u96 96),Z958,Z958⟩,⟨Z1903,Z5807,Z1903,Z1903⟩,⟨Z2497,Z7153,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z332 71),Z3708,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z6774 u68 68),Z2030,Z2030⟩,⟨Z2659,Z7380,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z555 12),Z3899,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1470 u61 61),Z5445,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2200,(R Z6864 u68 68),Z2200,Z2200⟩,⟨(R Z2877 u127 127),Z7548,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4451 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R (R Z5638 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2293 u76 76),Z6986,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7754 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3524,Z194,Z194⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨Z1943,Z6325,Z1943,Z1943⟩,⟨(R u121 Z2535 121),Z7198,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3763,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z5240 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z6794 u68 68),Z2069,Z2069⟩,⟨(R Z2740 u61 61),Z7422,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1590,(R (R Z5510 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2225,Z6888,Z2225,Z2225⟩,⟨(R u57 Z2933 57),(R Z7596 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4500,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨(R u62 Z2360 62),Z7019,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z7798,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7839,(R u65 Z21 65)⟩,⟨Z868,Z4702,Z868,Z868⟩,⟨Z1823,Z5718,Z1823,Z1823⟩,⟨(R u63 Z2411 63),Z7069,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z292,Z3611,Z292,Z292⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨Z1971,(R (R Z6738 u28 28) u68 68),Z1971,Z1971⟩,⟨(R u116 Z2598 116),Z7269,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u90 Z472 90),Z3830,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6828 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z2781 62),Z7464,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z678,Z4350,Z678,Z678⟩,⟨(R u65 Z1701 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u12 Z2249 12),Z6920,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7682,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,Z4935,Z919,Z919⟩,⟨(R u116 Z1856 116),Z5768,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2479 u64 64),Z7121,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5132 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z6756 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2644 116),Z7334,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z535,Z3875,Z535,Z535⟩,⟨(R Z1390 u89 89),(R (R Z5418 u32 32) u96 96),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2175,(R Z6848 u68 68),Z2175,Z2175⟩,⟨(R u63 Z2839 63),(R Z7502 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4432 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R (R Z5612 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2271,(R Z6961 u28 28),Z2271,Z2271⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7734 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z4993,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1914 109),Z5839,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2501,Z7158,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z336 7),Z3716,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5210,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R Z6781 u68 68),Z2048,Z2048⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7398,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u12 Z564 12),Z3947,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5457,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2209,(R Z6869 u68 68),Z2209,Z2209⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4455 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R (R Z5645 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u109 Z2328 109),(R Z6993 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7763 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5023,Z1053,Z1053⟩,⟨Z1950,(R Z6715 u68 68),Z1950,Z1950⟩,⟨(R u121 Z2544 121),Z7223,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨Z1194,(R (R Z5245 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u120 Z2073 120),(R Z6801 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2745 u61 61),Z7430,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z637,(R Z4150 u84 84),Z637,Z637⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5515 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,⟨(R u57 Z2945 57),Z7608,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4518,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1793,Z5674,Z1793,Z1793⟩,⟨(R u62 Z2367 62),Z7031,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7808,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z7820,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4564,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5691,Z1805,Z1805⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7042,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z247,Z3548,Z247,Z247⟩,⟨Z1062,Z5047,Z1062,Z1062⟩,⟨Z1955,(R Z6723 u68 68),Z1955,Z1955⟩,⟨Z2556,(R Z7249 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u1 Z402 1),Z3789,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),Z5252,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2086 57),(R Z6810 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2758,(R Z7444 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z652,(R Z4176 u84 84),Z652,Z652⟩,⟨(R u1 Z1663 1),Z5523,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2238,Z6897,Z2238,Z2238⟩,⟨(R u121 Z2956 121),Z7629,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R Z4911 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1833,Z5734,Z1833,Z1833⟩,⟨(R u109 Z2438 109),Z7075,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z298,Z3635,Z298,Z298⟩,⟨Z1089,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1089,Z1089⟩,⟨Z1976,(R Z6743 u68 68),Z1976,Z1976⟩,⟨Z2626,Z7283,Z2626,Z2626⟩⟩,⟨⟨(R u90 Z485 90),Z3858,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1372,Z5278,Z1372,Z1372⟩,⟨Z2157,(R Z6834 u68 68),Z2157,Z2157⟩,⟨(R u126 Z2803 126),Z7474,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z689,Z4380,Z689,Z689⟩,⟨Z1717,(R (R Z5596 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2254,Z6925,Z2254,Z2254⟩,⟨(R u57 Z3034 57),(R Z7696 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R (R Z4979 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1893 u45 45),Z5777,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2486,(R Z7132 u28 28),Z2486,Z2486⟩⟩,⟨⟨(R u71 Z325 71),Z3677,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),(R Z5142 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6761 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2649 116),Z7342,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z544 u76 76),Z3880,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1447,(R (R Z5436 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2186 u122 122),(R Z6856 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u120 Z2852 120),(R Z7522 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4443 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5620 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2280,(R Z6972 u28 28),Z2280,Z2280⟩,⟨(R u116 Z3115 116),(R Z7743 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3509,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z5000,Z982,Z982⟩,⟨Z1928,(R Z5957 u68 68),Z1928,Z1928⟩,⟨Z2506,Z7169,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5222 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z6786 u68 68),Z2057,Z2057⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7411,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,⟨(R u62 Z1510 62),Z5468,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2217,(R Z6878 u68 68),Z2217,Z2217⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7588 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4464 u32 32) u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1764,Z5657,Z1764,Z1764⟩,⟨(R u109 Z2339 109),Z7002,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7777,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z7826,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R u126 Z2391 126),Z7046,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z270,Z3575,Z270,Z270⟩,⟨Z1072,(R Z5063 u84 84),Z1072,Z1072⟩,⟨Z1960,(R Z6727 u68 68),Z1960,Z1960⟩,⟨(R Z2584 u52 52),(R Z7254 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1328 90),Z5259,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2112 121),(R Z6814 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2767 u125 125),(R Z7448 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z663,Z4208,Z663,Z663⟩,⟨(R u1 Z1675 1),Z5530,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2242,Z6909,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7651 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R (R Z4924 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨Z2459,Z7088,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z310 7),Z3647,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1101,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1101,Z1101⟩,⟨(R u7 Z1986 7),(R Z6748 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2634 u52 52),Z7289,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u12 Z496 12),Z3862,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨Z2162,(R (R Z6840 u28 28) u68 68),Z2162,Z2162⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7480,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4425 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,(R (R Z5602 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u12 Z2258 12),Z6929,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z3058 121),Z7708,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4984 u32 32) u96 96),Z943,Z943⟩,⟨(R u109 Z1899 109),Z5798,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2491,Z7147,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z329 71),Z3692,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z6771 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2656,Z7366,Z2656,Z2656⟩⟩,⟨⟨(R u12 Z550 12),Z3884,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1461,(R (R Z5441 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2194,(R Z6860 u68 68),Z2194,Z2194⟩,⟨(R u120 Z2858 120),Z7541,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4447 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R (R Z5633 u32 32) u96 96),Z1751,Z1751⟩,⟨(R Z2290 u76 76),Z6979,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u62 Z3191 62),(R Z7750 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3519,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z5007,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,Z6029,Z1937,Z1937⟩,⟨(R u57 Z2518 57),Z7194,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3759,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),(R Z6790 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2723,Z7416,Z2723,Z2723⟩⟩,⟨⟨(R Z625 u45 45),Z4096,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u63 Z1566 63),Z5479,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2222,Z6885,Z2222,Z2222⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7592 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z782 u32 32),Z4478,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1773,Z5663,Z1773,Z1773⟩,⟨(R (R u109 Z2346 109) u125 125),Z7011,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3318,Z7791,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z7834,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4659,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R u63 Z2407 63),Z7059,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z289,Z3593,Z289,Z289⟩,⟨Z1076,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1076,Z1076⟩,⟨Z1966,(R Z6734 u68 68),Z1966,Z1966⟩,⟨(R u116 Z2589 116),Z7266,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5264,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6821 u68 68),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2772,Z7457,Z2772,Z2772⟩⟩,⟨⟨Z675,Z4248,Z675,Z675⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u12 Z2246 12),Z6916,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3020 57),Z7668,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z910 90),Z4931,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1850 116),Z5756,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2472,Z7102,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3661,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z6753 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2640 116),(R Z7322 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u12 Z503 12),Z3868,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨Z2167,(R (R Z6844 u28 28) u68 68),Z2167,Z2167⟩,⟨(R u126 Z2818 126),(R Z7491 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4429 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1731,(R (R Z5608 u32 32) u96 96),Z1731,Z1731⟩,⟨(R u12 Z2262 12),Z6940,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7727,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z4989 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1905 109),Z5809,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2498,Z7154,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z333 71),Z3710,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5181 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R Z6775 u68 68),Z2035,Z2035⟩,⟨Z2665,Z7384,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z557 12),(R Z3903 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1472 u61 61),Z5447,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2204,(R Z6865 u68 68),Z2204,Z2204⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7557,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4452 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z5639 u32 32) u96 96),Z1756,Z1756⟩,⟨(R Z2294 u76 76),Z6987,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3201 126),(R Z7755 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3525,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨Z1945,(R Z6409 u28 28),Z1945,Z1945⟩,⟨(R u121 Z2538 121),Z7199,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3775,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,(R (R Z5241 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u120 Z2070 120),(R (R Z6796 u28 28) u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2741 u61 61),(R Z7424 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z631,(R Z4142 u84 84),Z631,Z631⟩,⟨Z1591,(R (R Z5511 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2226,Z6889,Z2226,Z2226⟩,⟨(R u57 Z2935 57),Z7601,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z806 u76 76),Z4506,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1789,Z5668,Z1789,Z1789⟩,⟨(R u62 Z2362 62),Z7021,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z7799,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z7843,(R u65 Z22 65)⟩,⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨(R Z2423 u45 45),Z7071,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨Z293,Z3613,Z293,Z293⟩,⟨Z1082,(R Z5098 u84 84),Z1082,Z1082⟩,⟨Z1972,(R Z6739 u68 68),Z1972,Z1972⟩,⟨(R u116 Z2599 116),Z7273,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z473,Z3833,Z473,Z473⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6829 u28 28) u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 Z2789 62),Z7465,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨(R u65 Z1703 65),(R (R Z5591 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2250,Z6921,Z2250,Z2250⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7688 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R (R Z4953 u32 32) u96 96),Z921,Z921⟩,⟨(R u116 Z1858 116),Z5769,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2480 u64 64),Z7123,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3670,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R Z5134 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z6757 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2645 116),Z7335,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,⟨(R Z1391 u89 89),(R (R Z5431 u32 32) u96 96),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2177,(R Z6849 u68 68),Z2177,Z2177⟩,⟨(R u63 Z2840 63),Z7508,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4434 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R (R Z5613 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2273,Z6962,Z2273,Z2273⟩,⟨(R u116 Z3105 116),(R Z7736 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4995,Z969,Z969⟩,⟨Z1920,Z5841,Z1920,Z1920⟩,⟨Z2502,Z7163,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z337 7),Z3722,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z6782 u68 68),Z2052,Z2052⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7400,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z3955,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5460,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2210,(R Z6870 u68 68),Z2210,Z2210⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7578 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4456 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R (R Z5648 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u109 Z2330 109),(R Z6994 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u63 Z3231 63),(R Z7765 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3534,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5025,Z1054,Z1054⟩,⟨Z1951,(R Z6716 u68 68),Z1951,Z1951⟩,⟨(R u121 Z2547 121),Z7224,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z5247,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2074,(R Z6802 u68 68),Z2074,Z2074⟩,⟨Z2748,(R Z7434 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u109 Z638 109),(R Z4154 u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5516 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2234,Z6893,Z2234,Z2234⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4530,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1796,Z5675,Z1796,Z1796⟩,⟨(R u62 Z2368 62),Z7033,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,Z7809,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z7822,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4566,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u126 Z2386 126),(R Z7043 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z267,Z3550,Z267,Z267⟩,⟨Z1064,(R Z5059 u84 84),Z1064,Z1064⟩,⟨Z1956,(R Z6724 u68 68),Z1956,Z1956⟩,⟨Z2560,(R Z7250 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z3801,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2093 57),(R Z6811 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2761,(R Z7445 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z653,(R Z4182 u84 84),Z653,Z653⟩,⟨(R u1 Z1666 1),Z5525,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2239,Z6898,Z2239,Z2239⟩,⟨(R u121 Z2961 121),(R Z7633 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),(R Z4914 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1836,Z5738,Z1836,Z1836⟩,⟨(R u109 Z2440 109),Z7077,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 Z304 7),Z3642,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1090,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1090,Z1090⟩,⟨Z1977,(R Z6744 u68 68),Z1977,Z1977⟩,⟨Z2629,Z7284,Z2629,Z2629⟩⟩,⟨⟨(R u90 Z486 90),Z3859,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1373,Z5281,Z1373,Z1373⟩,⟨Z2159,(R Z6835 u68 68),Z2159,Z2159⟩,⟨(R u126 Z2806 126),Z7475,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z691,(R (R Z4422 u32 32) u96 96),Z691,Z691⟩,⟨Z1718,(R (R Z5598 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u12 Z2255 12),Z6926,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3046 121),Z7701,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R (R Z4980 u32 32) u96 96),Z940,Z940⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨Z2487,Z7141,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z326 71),Z3689,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),(R Z5150 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6763 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2651,(R Z7353 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,⟨Z1449,(R (R Z5437 u32 32) u96 96),Z1449,Z1449⟩,⟨(R Z2187 u122 122),(R Z6857 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u120 Z2854 120),(R Z7527 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4444 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5621 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2282,Z6973,Z2282,Z2282⟩,⟨Z3116,(R Z7744 u28 28),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3512,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5002,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1929,(R Z6001 u68 68),Z1929,Z1929⟩,⟨Z2507,Z7191,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5223,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z6787 u68 68),Z2058,Z2058⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7412,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z602,Z4080,Z602,Z602⟩,⟨(R u62 Z1520 62),Z5471,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2219,(R Z6880 u68 68),Z2219,Z2219⟩,⟨(R u120 Z2920 120),(R Z7589 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z771 12),Z4470,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R (R u109 Z2342 109) u125 125),Z7005,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u126 Z3302 126),Z7778,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z7827,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4602,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1816,Z5708,Z1816,Z1816⟩,⟨(R u126 Z2393 126),Z7048,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z286,Z3579,Z286,Z286⟩,⟨Z1073,(R Z5064 u84 84),Z1073,Z1073⟩,⟨Z1961,(R Z6731 u68 68),Z1961,Z1961⟩,⟨Z2585,(R Z7256 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5261,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6815 u68 68),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2769 u125 125),(R Z7449 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z666,Z4210,Z666,Z666⟩,⟨(R u65 Z1689 65),Z5535,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2243,Z6911,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7656,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),Z4926,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1846,Z5748,Z1846,Z1846⟩,⟨Z2461,Z7090,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z312 7),Z3649,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z6749 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2635 u52 52),Z7295,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u12 Z497 12),Z3863,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1377,Z5294,Z1377,Z1377⟩,⟨Z2163,(R (R Z6841 u28 28) u68 68),Z2163,Z2163⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7482,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4426 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1726,(R (R Z5603 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2259,Z6931,Z2259,Z2259⟩,⟨(R u121 Z3059 121),Z7713,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R (R Z4985 u32 32) u96 96),Z954,Z954⟩,⟨Z1900,Z5800,Z1900,Z1900⟩,⟨Z2493,Z7148,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z330 71),Z3696,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5161 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6772 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2657,Z7372,Z2657,Z2657⟩⟩,⟨⟨(R u12 Z551 12),Z3885,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨Z2196,(R Z6862 u68 68),Z2196,Z2196⟩,⟨Z2863,Z7542,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4448 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R (R Z5634 u32 32) u96 96),Z1752,Z1752⟩,⟨(R Z2291 u76 76),Z6984,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 Z3192 62),(R Z7751 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3521,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1023,Z5008,Z1023,Z1023⟩,⟨Z1939,Z6041,Z1939,Z1939⟩,⟨(R u57 Z2521 57),Z7195,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3760,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R Z6792 u68 68),Z2067,Z2067⟩,⟨Z2729,Z7417,Z2729,Z2729⟩⟩,⟨⟨Z626,(R Z4124 u84 84),Z626,Z626⟩,⟨(R u63 Z1569 63),Z5492,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2223,Z6886,Z2223,Z2223⟩,⟨(R u120 Z2924 120),(R Z7593 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z788,Z4486,Z788,Z788⟩,⟨Z1779,Z5665,Z1779,Z1779⟩,⟨(R (R u109 Z2347 109) u125 125),Z7017,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3319,Z7793,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7836,(R u65 Z19 65)⟩,⟨(R Z859 u89 89),Z4666,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1820,Z5713,Z1820,Z1820⟩,⟨Z2408,Z7061,Z2408,Z2408⟩⟩,⟨⟨Z290,Z3596,Z290,Z290⟩,⟨Z1077,(R Z5090 u84 84),Z1077,Z1077⟩,⟨Z1968,(R Z6735 u68 68),Z1968,Z1968⟩,⟨(R u116 Z2590 116),Z7267,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u12 Z453 12),Z3824,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5266,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),(R Z6822 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2777 62),Z7461,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z676,(R (R Z4319 u32 32) u96 96),Z676,Z676⟩,⟨(R u65 Z1698 65),(R (R Z5587 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2247,Z6917,Z2247,Z2247⟩,⟨(R u57 Z3021 57),Z7678,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨(R Z913 u84 84),Z4932,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1852 116),Z5757,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2475 u64 64),Z7106,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,(R Z5128 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2642 116),Z7329,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,⟨(R Z1388 u89 89),Z5303,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2171,(R (R Z6845 u28 28) u68 68),Z2171,Z2171⟩,⟨Z2825,Z7494,Z2825,Z2825⟩⟩,⟨⟨Z705,(R (R Z4430 u32 32) u96 96),Z705,Z705⟩,⟨Z1732,(R (R Z5610 u32 32) u96 96),Z1732,Z1732⟩,⟨Z2269,Z6942,Z2269,Z2269⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7729,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4991,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1908 109),Z5812,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2499,Z7155,Z2499,Z2499⟩⟩,⟨⟨Z334,Z3712,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5188 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z6779 u68 68),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7394,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z3923 u32 32) u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨Z2206,(R Z6866 u68 68),Z2206,Z2206⟩,⟨(R u120 Z2908 120),Z7561,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4453 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R (R Z5641 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u109 Z2323 109),Z6988,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3202 126),(R Z7759 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3528,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5016,Z1049,Z1049⟩,⟨Z1948,(R Z6713 u68 68),Z1948,Z1948⟩,⟨(R u121 Z2541 121),Z7211,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3776,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5242 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2071,(R Z6798 u68 68),Z2071,Z2071⟩,⟨(R Z2743 u61 61),Z7425,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4146 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1600 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2228,Z6890,Z2228,Z2228⟩,⟨(R u57 Z2939 57),Z7605,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4514,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1790,Z5670,Z1790,Z1790⟩,⟨(R u62 Z2364 62),Z7023,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,Z7800,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z7845,(R u65 Z23 65)⟩,⟨Z880,(R (R (R Z4908 u32 32) u84 84) u96 96),Z880,Z880⟩,⟨Z1827,Z5721,Z1827,Z1827⟩,⟨(R u109 Z2428 109),(R Z7072 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z294,Z3620,Z294,Z294⟩,⟨Z1084,(R (R (R Z5102 u32 32) u84 84) u96 96),Z1084,Z1084⟩,⟨Z1973,(R Z6740 u68 68),Z1973,Z1973⟩,⟨(R u116 Z2602 116),Z7274,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u90 Z476 90),Z3835,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1361,Z5272,Z1361,Z1361⟩,⟨Z2136,(R Z6831 u68 68),Z2136,Z2136⟩,⟨(R u62 Z2790 62),Z7469,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z680,(R (R Z4370 u32 32) u96 96),Z680,Z680⟩,⟨(R u65 Z1704 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u12 Z2251 12),(R Z6922 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7689 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4966 u32 32) u96 96),Z922,Z922⟩,⟨(R u116 Z1861 116),Z5770,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2481,(R Z7128 u28 28),Z2481,Z2481⟩⟩,⟨⟨(R u71 Z321 71),Z3671,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R Z5136 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z6758 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2646 116),Z7338,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z540 u76 76),Z3877,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1393 u89 89),(R (R Z5432 u32 32) u96 96),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2180,(R Z6851 u68 68),Z2180,Z2180⟩,⟨(R u63 Z2842 63),(R Z7512 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4435 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,(R (R Z5615 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2274,Z6965,Z2274,Z2274⟩,⟨(R u116 Z3106 116),(R Z7737 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4996,Z971,Z971⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨Z2503,Z7164,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z338 7),Z3750,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R (R Z6783 u28 28) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u116 Z2700 116),Z7403,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4070 u32 32) u96 96),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5464,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2212,(R Z6874 u68 68),Z2212,Z2212⟩,⟨(R u120 Z2912 120),Z7581,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4461 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u109 Z2332 109),(R Z6995 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7769,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3545,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z5036,Z1056,Z1056⟩,⟨Z1952,(R Z6719 u68 68),Z1952,Z1952⟩,⟨(R u121 Z2548 121),Z7229,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3783,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),Z5248,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2076 120),(R Z6806 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2749,Z7436,Z2749,Z2749⟩⟩,⟨⟨(R u109 Z641 109),(R Z4162 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5517 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2235,Z6894,Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z7614,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,Z4534,Z811,Z811⟩,⟨Z1797,Z5676,Z1797,Z1797⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7035,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3337,Z7812,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41058 ok41058)
