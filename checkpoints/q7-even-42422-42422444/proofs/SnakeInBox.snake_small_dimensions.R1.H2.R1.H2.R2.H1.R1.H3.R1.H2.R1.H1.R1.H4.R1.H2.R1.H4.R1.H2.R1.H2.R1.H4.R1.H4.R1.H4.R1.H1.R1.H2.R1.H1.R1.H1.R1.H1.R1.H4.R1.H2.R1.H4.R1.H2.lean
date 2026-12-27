import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s28339 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112155286896651) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 8855301941074556616748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1117021358502264932) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 6272640670563140157472) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 1053962168632688730) (lf 1302663) (lf 1302663)) (node (lf 991273) (lf 981886979388637242) (lf 991273) (lf 991273)) (node (lf 999920078253867162) (lf 6125012661583527231496) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506491) (lf 7674728331454972461094) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 981890277923356700) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 9150593972437638709312) (lf 55530505150531) (lf 55530505150531)) (node (lf 1612353544697692198) (lf 7453160222693544607756) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3408241) (lf 1044949476315889738) (lf 3408241) (lf 3408241))) (node (node (lf 2751766537) (lf 7896071247040891846696) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 8634085144969901506636) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177905) (lf 6272640665065582018582) (lf 16175177905) (lf 16175177905)) (lf 1008898684836642856))) (node (node (node (lf 4630618117) (lf 128652189450312) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1008900880974118956) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 765696606900404250) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 7453376406470775062560) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 126452897726564) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 1008908577824047162) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321435) (lf 7674584199774221926408) (lf 15101321435) (lf 15101321435)) (node (lf 3162443) (lf 1044931881982099498) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 136347495497756) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1035940071326974024) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915945) (lf 7305649320498383061004) (lf 136904835915945) (lf 136904835915945)) (lf 3473785)) (node (node (lf 1044931881915957384) (lf 1116985074618269736) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898083468) (lf 1080983764853276756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 8191147084731138834454) (lf 1007699) (lf 1007699)) (lf 94567328809004))) (node (node (node (lf 106507) (lf 1080976069815566412) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 1116987273641754668) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 891820486613844036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522845) (lf 7453250307880231714852) (lf 3522845) (lf 3522845))) (node (node (lf 117658348609670) (lf 92363808899100) (lf 117658348609670) (lf 117658348609670)) (node (lf 12953575583) (lf 1035933474257174592) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315872) (lf 7231916385199915925512) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490135) (lf 7969885249331675054128) (lf 3490135) (lf 3490135))) (node (node (lf 11476967587) (lf 131948912345116) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1053959967663112264) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 7453277316283856453644) (lf 15772246187) (lf 15772246187)) (lf 105562176487452)) (node (node (lf 129205167055019) (lf 8855401018067335692328) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695943) (lf 8265123247394833252438) (lf 1695943) (lf 1695943)) (node (lf 8121147479) (lf 8191264178321450680342) (lf 8121147479) (lf 8121147479)) (lf 918836587893719098))) (node (node (node (lf 94567664820362) (lf 136348502523988) (lf 94567664820362) (lf 94567664820362)) (node (lf 3959840787) (lf 102260219117626) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 7674476113383164837896) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 8191120071929467584550) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 1053936877918584860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953452704) (lf 1080969471202066496) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 8191246156226359771144) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 7674755369545411149892) (lf 3375461) (lf 3375461))) (node (node (lf 6912548903) (lf 9150359772062875484200) (lf 6912548903) (lf 6912548903)) (node (lf 113813212455107) (lf 131948912345160) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974447) (lf 6272586621870053474326) (lf 1974447) (lf 1974447)) (lf 131950724382748)) (node (node (lf 11068316686594672508964) (lf 837764093523214380) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132506252353741) (lf 1080983764853358682) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712122600) (lf 7453277323980437848090) (lf 16712122600) (lf 16712122600)) (lf 105562445086784)))) (node (node (node (node (lf 548883) (lf 5637734411) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 963864884029227052) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 9150666050922397696102) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3416479) (lf 7453232291282698944544) (lf 3416479) (lf 3416479))) (node (node (lf 1695903) (lf 1117012563415990362) (lf 1695903) (lf 1695903)) (node (lf 33539064422427) (lf 1053944574500307002) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305051) (lf 6051252706886319079432) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 7969885243834116915238) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 1053947873035026460) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1116998268758032448) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 6272586616372495335436) (lf 128108608643271) (lf 128108608643271)) (lf 3506545)) (node (node (lf 128104447402149) (lf 8486367057400671240232) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 1080976068271964236) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 7674593214670058078230) (lf 132507057856721) (lf 132507057856721)) (lf 1053934680841994280))) (node (node (node (lf 319495) (lf 131950724382792) (lf 319495) (lf 319495)) (node (lf 35737416605713) (lf 1116987273641623596) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 792721503199559712) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 8191264183819008819232) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 136348502524004) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 1080966172667314234) (lf 4094124077) (lf 4094124077)) (node (lf 15101321375) (lf 6494001586253917896712) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 1044942877098541098) (lf 3457357) (lf 3457357))) (node (node (lf 12953329823) (lf 123151745450012) (lf 12953329823) (lf 12953329823)) (node (lf 56630687948871) (lf 117653516222536) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957033582760) (lf 8191093036038052151308) (lf 131957033582760) (lf 131957033582760)) (lf 3375485)) (node (node (lf 58827026571307) (lf 8855355982071061905448) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 1053965465221333076) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7453340372176197894166) (lf 2023651) (lf 2023651)) (lf 1008900883591462956))) (node (node (node (lf 1155211) (lf 117656804573268) (lf 1155211) (lf 1155211)) (node (lf 106114751733905) (lf 864793387868880954) (lf 106114751733905) (lf 106114751733905)) (node (lf 48934106603593) (lf 127556503167044) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277089) (lf 7969786163542802956324) (lf 3277089) (lf 3277089))) (node (node (lf 10805764233) (lf 1008898681950502940) (lf 10805764233) (lf 10805764233)) (node (lf 1581121) (lf 918839882737614912) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 7969786148149640167432) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 8191264192615101841456) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 1117021358502264860) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 119853479051336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 7453367388276404027404) (lf 15906726061) (lf 15906726061)) (lf 112159514787868)) (node (node (lf 8633913991695816810634) (lf 1008898682219397160) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434573) (lf 8634085150467459645526) (lf 62127843434573) (lf 62127843434573)) (node (lf 974935) (lf 7453205266386399789082) (lf 974935) (lf 974935)) (lf 981886982677020730))) (node (node (node (lf 385041) (lf 1008923973335646294) (lf 385041) (lf 385041)) (node (lf 1466533) (lf 102261292859450) (lf 1466533) (lf 1466533)) (node (lf 50033349713947) (lf 6124994647185017716744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 7453277330577507614758) (lf 3178801) (lf 3178801))) (node (node (lf 102265185853578) (lf 102259413696540) (lf 102265185853578) (lf 102265185853578)) (node (lf 5033746499) (lf 963875880085143616) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1044946173351772168) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 8191291225207982391364) (lf 3506533) (lf 3506533))) (node (node (lf 1035920284480454790) (lf 837761895305265192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129207314784459) (lf 1117019159478976584) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925327) (lf 8191048005539336503318) (lf 1925327) (lf 1925327)) (lf 837761898727817256)) (node (node (lf 97318390292645) (lf 8633913990591875072044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670284) (lf 9150666044325327929434) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007707) (lf 7674728324857902694426) (lf 1007707) (lf 1007707)) (lf 1008911878976176192)))) (node (node (node (node (lf 1335435) (lf 119855827861576) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 1035922479140896812) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 909801899774525448) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7305703374689027883040) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 1035951068658057312) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665754) (lf 963872581550260282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 8191264187117543702566) (lf 3473729) (lf 3473729))) (node (node (lf 14966595743) (lf 5637734428) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 8855491103254022799424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 7674539165976971395084) (lf 135805324288199) (lf 135805324288199)) (lf 3473779)) (node (node (lf 97318121808009) (lf 918826688061177896) (lf 97318121808009) (lf 97318121808009)) (node (lf 121510062301325) (lf 9150666036628746534988) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085497268139327664) (lf 7674611229068567592982) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1116985075893731368))) (node (node (node (lf 1368199) (lf 112159514853452) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645491159056) (lf 9150566939844758159404) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415255) (lf 909818392046288934) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079))) (node (node (lf 14026940553) (lf 1117019160754192486) (lf 14026940553) (lf 14026940553)) (node (lf 4094009373) (lf 9150639005135377612858) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 7453232278088559411208) (lf 14967038159) (lf 14967038159)) (node (lf 3375445) (lf 1044953872214982698) (lf 3375445) (lf 3375445))) (node (node (lf 15101075617) (lf 131948912214044) (lf 15101075617) (lf 15101075617)) (node (lf 127007486173379) (lf 126450682986568) (lf 127007486173379) (lf 127007486173379)) (node (lf 1925227) (lf 7453232280287582666764) (lf 1925227) (lf 1925227)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 92365688307752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322848423588720623686) (lf 131948912345172) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763)) (lf 1080958477629521964))) (node (node (node (lf 1155085) (lf 123154362794068) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 8043645209526441345082) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526426882121) (lf 5534653800828964536328) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 7453367401470543560740) (lf 3162407) (lf 3162407))) (node (node (lf 1777801) (lf 1116985074618007580) (lf 1777801) (lf 1777801)) (node (lf 4362575905) (lf 8855355995265201438784) (lf 4362575905) (lf 4362575905)) (node (lf 123709890961569) (lf 7305793433487435923464) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277151) (lf 7674755366246876266558) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 774711499716657192) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1117012562409111624) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218401956012) (lf 7453376395475658784780) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 117657073008668)) (node (node (lf 26941055131685) (lf 1035920280117870632) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1080981565830103126) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 6272640667264605274138) (lf 2023655) (lf 2023655)) (lf 1053944576715079738))) (node (node (node (lf 1187979) (lf 1053959969877868630) (lf 1187979) (lf 1187979)) (node (lf 516135) (lf 1116994970222919738) (lf 516135) (lf 516135)) (node (lf 12765696388194831515674) (lf 7231799291609604079624) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178809) (lf 1044931881713664038) (lf 3178809) (lf 3178809))) (node (node (lf 18143888236557) (lf 102261292744732) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 9150548936441364922432) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1044953869933281288) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 7674755370644922777670) (lf 3424615) (lf 3424615))) (node (node (lf 26940786663461) (lf 837761896379007016) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1008918473160163404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992568866095278) (lf 7231844335302459260950) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 92368305455144)) (node (node (lf 97318390243469) (lf 7527136367765052981292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 8634112177562782056544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941725) (lf 7674755346455666966554) (lf 1941725) (lf 1941725)) (lf 1035933476740448320)))) (node (node (node (node (lf 872488965) (lf 9060515912) (lf 872488965) (lf 872488965)) (node (lf 1433771) (lf 918828888695078956) (lf 1433771) (lf 1433771)) (node (lf 52232641470487) (lf 936825696562053132) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 7453340377673756033056) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 1080987064931844192) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 6493992579054663139336) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 1044953871946547238) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 6711476252) (lf 12819095703) (lf 12819095703)) (node (lf 1614018) (lf 963882476215304264) (lf 1614018) (lf 1614018)) (node (lf 15503777959) (lf 7453205258689818394636) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 792726454291169416) (lf 1008898681950765096) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117504253868195217548) (lf 1080981565829988436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007735) (lf 7231916392896497319958) (lf 1007735) (lf 1007735)) (lf 94567060275244))) (node (node (node (lf 9740205138888510980100) (lf 112159246549068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783081) (lf 9150593961442522431532) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 909820591069544490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 1117024658312331376) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 963875879145504832) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 1044926382142177288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 1080981565829988380) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 981902372551442504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 7231889365801174908940) (lf 15906726091) (lf 15906726091)) (lf 92368036757532)) (node (node (lf 102816082665643) (lf 8043744278822639026216) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712335) (lf 1117019159478976596) (lf 1712335) (lf 1712335)) (node (lf 958565) (lf 7453376400973216923670) (lf 958565) (lf 958565)) (lf 864793392096739386))) (node (node (node (lf 80999653353768227677749252) (lf 126452897726548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827363070096) (lf 8633941019886220738618) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 66526963769417) (lf 6493884492663606050824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 8191264186018032074788) (lf 3162411) (lf 3162411))) (node (node (lf 32437673631771) (lf 918828887084204060) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 1008911876090396736) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 8191237149027105013768) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225))) (node (node (lf 11611185315) (lf 8264916056523206393896) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1080987063388209224) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175161519) (lf 1044946173620207628) (lf 16175161519) (lf 16175161519)) (lf 9328951324)) (node (node (lf 24741897609229) (lf 8855491090059883266088) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9150639020528540401750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147481) (lf 8191102050933888303130) (lf 8121147481) (lf 8121147481)) (lf 105562176553024))) (node (node (node (lf 1695889) (lf 1008926172358901850) (lf 1695889) (lf 1695889)) (node (lf 974871) (lf 918836585276473402) (lf 974871) (lf 974871)) (node (lf 122610245066907) (lf 7969669054559328321544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 7674701309857208188966) (lf 3359035) (lf 3359035))) (node (node (lf 1279055281669775372) (lf 105557948629020) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 14161633475) (lf 1008911876358930496) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 6051207673089068548108) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3441003) (lf 1044953874094030918) (lf 3441003) (lf 3441003))) (node (node (lf 26940786663433) (lf 9150422822457658785832) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 6272631657866327261206) (lf 202317723467824) (lf 202317723467824)) (lf 92368305553448)) (node (node (lf 792728653582860428) (lf 8265006130714777223212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 9150639026026098540640) (lf 6107603027) (lf 6107603027)) (node (lf 16577716415) (lf 1044953871141240858) (lf 16577716415) (lf 16577716415)) (lf 1116998269764829248))))) (node (node (node (node (node (lf 286725) (lf 112159514787912) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1117024657037197412) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7010510433512864399392) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 1053962168901124186) (lf 1433735) (lf 1433735)) (node (lf 171531867521064) (lf 1008908577555513402) (lf 171531867521064) (lf 171531867521064)) (node (lf 999920078253801626) (lf 6493947543058389352456) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522875) (lf 7969876236634862157862) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 1008911876090232860) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1035933474257403968) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 8191029985643268849676) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441009) (lf 8191327257303536304202) (lf 3441009) (lf 3441009))) (node (node (lf 3288670217) (lf 8043645199630836695080) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104516) (lf 9150593979034708475980) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145169) (lf 6494001593950499291158) (lf 16175145169) (lf 16175145169)) (lf 92368037249064))) (node (node (node (lf 4630814725) (lf 131948912115719) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 94564711563308) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110882003) (lf 909811794976522266) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162383) (lf 7674737335355692335136) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 128652189450340) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 8855446063959214129210) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321431) (lf 8191093033839028895752) (lf 15101321431) (lf 15101321431)) (node (lf 3195211) (lf 7453340383171314171946) (lf 3195211) (lf 3195211))) (node (node (lf 10625612834976808796176) (lf 963882476215304220) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 1053954470104891464) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803241) (lf 7453223273088327909388) (lf 136905372803241) (lf 136905372803241)) (lf 3506553)) (node (node (lf 1044931881915941000) (lf 918826688598081576) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1044931880639922198) (lf 811091) (lf 811091)) (lf 963864887317676076))) (node (node (node (lf 221195) (lf 1080976070084001868) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 9150620983040286703660) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 936856482484977732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 7969759141945038684196) (lf 3178785) (lf 3178785))) (node (node (lf 1319063) (lf 92364614205468) (lf 1319063) (lf 1319063)) (node (lf 12819325103) (lf 1053947873035092032) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 7305703361494888349704) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 1044943977012838448) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 136347495727132) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1080981565829988424) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 7969786150348663422988) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 105562444922908)) (node (node (lf 129205167022243) (lf 9150548923247225389096) (lf 129205167022243) (lf 129205167022243)) (node (lf 1827023) (lf 8855419057754612645974) (lf 1827023) (lf 1827023)) (node (lf 991351) (lf 1044946174291296278) (lf 991351) (lf 991351)) (lf 102263641767994))) (node (node (node (lf 112159850864778) (lf 136348770959444) (lf 112159850864778) (lf 112159850864778)) (node (lf 1532083) (lf 963872580610621498) (lf 1532083) (lf 1532083)) (node (lf 136354476007638) (lf 5682272789415183171592) (lf 136354476007638) (lf 136354476007638)) (node (lf 3391789) (lf 7010555472807673069606) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897477251082) (lf 1080958476085461020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1116998268757901376) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1044943974328483848) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 7969903274725300846660) (lf 3391845) (lf 3391845))) (node (node (lf 88859811084653856798556166) (lf 7084387486198430908456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 136347495727176) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925351) (lf 6493947550754970746902) (lf 1925351) (lf 1925351)) (lf 136348502523932)) (node (node (lf 11068316686594672508940) (lf 837764094328520748) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085556881) (lf 1117012562409193562) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712122584) (lf 7969786158045244817434) (lf 16712122584) (lf 16712122584)) (lf 963875882433953856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328820296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 981879282807144492) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650886656082) (lf 9150666053121420951658) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3482023) (lf 7674593220167616217120) (lf 3482023) (lf 3482023))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1080966172667183162) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 6125039683181291503624) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1044943976341749798) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 1080969471201902620) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8634112159970596012096) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 7010456379322219577356) (lf 16577798375) (lf 16577798375)) (lf 3359091)) (node (node (lf 97318121824393) (lf 8633941009990616088616) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301381) (lf 1117004865827799116) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856689) (lf 1044926383081701398) (lf 132507057856689) (lf 132507057856689)) (lf 1080956278606266408))) (node (node (node (lf 581639) (lf 136348502523976) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 963864884968865836) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 936836691275677728) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 1044946174962384928) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 136348770959460) (lf 14026940557) (lf 14026940557)) (node (lf 4094124061) (lf 1116994970223149114) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 7010510420318724866056) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 7674737340853250474026) (lf 3490125) (lf 3490125))) (node (node (lf 15100813471) (lf 6711574556) (lf 15100813471) (lf 15100813471)) (node (lf 98530627489893313900199942) (lf 119852807913544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093864) (lf 1044925282898968588) (lf 136355080093864) (lf 136355080093864)) (lf 3391869)) (node (node (lf 32438613270563) (lf 9150503887250951602216) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 1080987063388209236) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7674701301061115166742) (lf 2023635) (lf 2023635)) (lf 1008900883859898412))) (node (node (node (lf 1269899) (lf 117657073008724) (lf 1269899) (lf 1269899)) (node (lf 132504104607913) (lf 7527136375461634375738) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426882133) (lf 972888578441543754) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293473) (lf 1044931881579446308) (lf 3293473) (lf 3293473))) (node (node (lf 14563942551) (lf 92365687947292) (lf 14563942551) (lf 14563942551)) (node (lf 4362592305) (lf 8265060184905422045248) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179297) (lf 8191147077034557440008) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490139) (lf 1044949474571059248) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 1117024657037197340) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1035947767908483144) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177933) (lf 7674728317161321299980) (lf 16175177933) (lf 16175177933)) (lf 9060384796)) (node (node (lf 8633913990596238000266) (lf 8634085125178692206632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 8855446079352376918102) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040055) (lf 7969714100451206758426) (lf 2040055) (lf 2040055)) (lf 1008908580441292858))) (node (node (node (lf 385055) (lf 1008923973604081750) (lf 385055) (lf 385055)) (node (lf 1458340) (lf 1035930175722291258) (lf 1458340) (lf 1458340)) (node (lf 12765696389844703002698) (lf 6272568599774962565128) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211569) (lf 7674638259462424887334) (lf 3211569) (lf 3211569))) (node (node (lf 119857371897994) (lf 918836583665713180) (lf 119857371897994) (lf 119857371897994)) (node (lf 13356277955) (lf 8486466149786613104704) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7969930263337716285448) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 1044949475913236548) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583082487942) (lf 7896044225443127574568) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416439491) (lf 1080992560946430024) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925295) (lf 6272613643467817746454) (lf 1925295) (lf 1925295)) (lf 837761898996252712)) (node (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1053965465221365856) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 1044942876024799258) (lf 1007675) (lf 1007675)) (lf 105562176782400)))) (node (node (node (node (lf 1597579) (lf 119856096297032) (lf 1597579) (lf 1597579)) (node (lf 1450159) (lf 1053936877918814252) (lf 1450159) (lf 1450159)) (node (lf 48934106587159) (lf 765688910319009804) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211529) (lf 7453277327278972731424) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 1035951068926492768) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550600218) (lf 9150548933142830039098) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 7674566185375712411656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 1044946175365038118) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 117653516124188) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 9150639008433912496192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863)) (lf 3506547)) (node (node (lf 128104984289445) (lf 92364614467624) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323533) (lf 1008923970718318676) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 7969759134248457289750) (lf 974965) (lf 974965)) (lf 837764098019508268))) (node (node (node (lf 1630343) (lf 963882479772155980) (lf 1630343) (lf 1630343)) (node (lf 97318524526761) (lf 1008900881242652716) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 909818392448942118) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 7231871364596804927524) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 1080992562758418538) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 9150666026733141884986) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 7674593206973476683784) (lf 14967038111) (lf 14967038111)) (node (lf 3391829) (lf 7453340386469849055280) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 136347495596060) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 128649974677576) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630370142498865226) (lf 7674593209172499939340) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 3506557)) (node (node (lf 90068884532267570048622602) (lf 1053934678895657000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 136347495727188) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7674728322658879438870) (lf 1728691) (lf 1728691)) (lf 1080958477897957420))) (node (node (node (lf 42334217707533) (lf 123154631229524) (lf 42334217707533) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 8265006138411358617658) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559))) (node (node (lf 14563942537) (lf 837764092583575580) (lf 14563942537) (lf 14563942537)) (node (lf 35738221944865) (lf 9150503900445091135552) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709890896033) (lf 7453367386077380771848) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 7969903271426765963326) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 774711500521963560) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 123152013983816) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175161575) (lf 7674755338759085572108) (lf 16175161575) (lf 16175161575)) (lf 119856096296988)) (node (node (lf 33538393350187) (lf 1080956277062664232) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418129) (lf 1117010363385938006) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023639) (lf 6494001596149522546714) (lf 2023639) (lf 2023639)) (lf 1080966174479351866))) (node (node (node (lf 1187975) (lf 1080981567373705302) (lf 1187975) (lf 1187975)) (node (lf 516119) (lf 918836584202731578) (lf 516119) (lf 516119)) (node (lf 122610379350219) (lf 7305586267904576503816) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211577) (lf 7231979452087373643814) (lf 3211577) (lf 3211577))) (node (node (lf 33537319477275) (lf 1053944574500093980) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 981890278594658368) (lf 13624729795) (lf 13624729795)) (node (lf 1053968771877191842) (lf 1044957168468213768) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3457383) (lf 7969903275824812474438) (lf 3457383) (lf 3457383))) (node (node (lf 2751782949) (lf 8486340035802906968104) (lf 2751782949) (lf 2751782949)) (node (lf 8634004080183119200394) (lf 112156897607756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7305631311597431685142) (lf 1974385) (lf 1974385)) (lf 918826692020633640)) (node (node (lf 130304007577765) (lf 864785692092792876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653840) (lf 8855473106447699329120) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1933532) (lf 8191264180520473935898) (lf 1933532) (lf 1933532)) (lf 1053947874981527616)))) (node (node (node (node (lf 2483101701) (lf 9328951368) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 8855355984270085161004) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 972854493581082636) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7305793446681575456800) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 1080987065200279648) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 8634058113476532584506) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 7231862342004387381256) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260743) (lf 1044957170481479718) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 126450682888220) (lf 14966579351) (lf 14966579351)) (node (lf 13691822274) (lf 981896874993221704) (lf 13691822274) (lf 13691822274)) (node (lf 9076843046387410583718) (lf 7674566187574735667212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 1044931881915957412) (lf 92365688209448) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707800064226900869260) (lf 1117010363385823316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 7305703369191469744150) (lf 974947) (lf 974947)) (lf 94567328710700))) (node (node (node (lf 9740205152083120300038) (lf 112159514984524) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 132504104607919) (lf 1035922479141126188) (lf 132504104607919) (lf 132504104607919)) (node (lf 8191327264458147414166) (lf 909820591472197674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326235) (lf 8191102056431446442020) (lf 3326235) (lf 3326235))) (node (node (lf 5570256915) (lf 774711497837576220) (lf 5570256915) (lf 5570256915)) (node (lf 106115691405471) (lf 981890277923422272) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 1117010363385823260) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1008923970718318664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 7453250294686092181516) (lf 15906726059) (lf 15906726059)) (lf 92368305192988)) (node (node (lf 129204361732267) (lf 8265105207707556298792) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1080992560946430036) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7674737329858134196246) (lf 958549) (lf 958549)) (lf 864793392365174842))) (node (node (node (lf 81000833945388945089052676) (lf 128652189450324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 7231754255613330292744) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 1044953871812329508) (lf 3195179) (lf 3195179))) (node (node (lf 32437539397651) (lf 94563637493788) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624206496) (lf 105559827841088) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714698912) (lf 1044942874816839688) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993))) (node (node (lf 11611218085) (lf 774711501595705384) (lf 11611218085) (lf 11611218085)) (node (lf 99739700883462732043010058) (lf 1117015860944044104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974503) (lf 7969930265536739541004) (lf 1974503) (lf 1974503)) (lf 126453166161948)) (node (node (lf 33538124898317) (lf 9150638995239772962856) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901350691461298487312) (lf 9150666042126304673878) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264583256) (lf 1044926383350136858) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105562444988480))) (node (node (node (lf 1302667) (lf 1008926172627337306) (lf 1302667) (lf 1302667)) (node (lf 4228177943) (lf 8855355991966666555450) (lf 4228177943) (lf 4228177943)) (node (lf 122610245001371) (lf 1044917586049024008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 918839882200645660) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245796859940) (lf 6272568601973985820684) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3457387) (lf 1044957172628963398) (lf 3457387) (lf 3457387))) (node (node (lf 2751782921) (lf 864783492264230952) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 1117004865827668044) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723467824) (lf 6493992586751244533782) (lf 202317723467824) (lf 202317723467824)) (lf 963862688294420520)) (node (node (lf 1062946280693907620) (lf 864785693166534700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 9150666047623862812768) (lf 6107619411) (lf 6107619411)) (node (lf 1827007) (lf 6125057710773940551712) (lf 1827007) (lf 1827007)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 548869) (lf 5637734407) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 918828887084433452) (lf 3288719399) (lf 3288719399)) (node (lf 119861130453186) (lf 8855491124144743727206) (lf 119861130453186) (lf 119861130453186)) (node (lf 3318163) (lf 7231871362397781671968) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 1080983766396960858) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 102261292957754) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 7453178234893030866952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162431) (lf 7453376409769309945894) (lf 3162431) (lf 3162431))) (node (node (lf 4228112411) (lf 105559827677212) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1053947873035321408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353544697462822) (lf 1044917586317459468) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3457393) (lf 1044953874765119568) (lf 3457393) (lf 3457393))) (node (node (lf 97318121824421) (lf 8265006128515753967656) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920055308) (lf 1035940071327170636) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175145137) (lf 7305658333195195957270) (lf 16175145137) (lf 16175145137)) (lf 92368305684520))) (node (node (node (lf 73735) (lf 131950455947336) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 1053936877918912556) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 909811795379175450) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 7674755349754201849888) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 131950455947364) (lf 9731940489) (lf 9731940489)) (node (lf 102816283967642) (lf 9150593969139103825978) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162911) (lf 1044925282630533128) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164884652048) (lf 1035940071326973980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 1080976068271767624) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880550) (lf 7674584201973245181964) (lf 136355549880550) (lf 136355549880550)) (lf 3187075)) (node (node (lf 1400875) (lf 8265060171711282511912) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 123152013983828) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7231979443291280621590) (lf 679987) (lf 679987)) (lf 963864887586111532))) (node (node (node (lf 352267) (lf 1117004866834595916) (lf 352267) (lf 352267)) (node (lf 132504104607917) (lf 8855491092258906521644) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 936856482887630916) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 1044928583044513828) (lf 3211553) (lf 3211553))) (node (node (lf 1237129) (lf 963862685005709340) (lf 1237129) (lf 1237129)) (node (lf 12819325087) (lf 1080969471201968192) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212121) (lf 7453277314084833198088) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 7674755358550294872112) (lf 3391835) (lf 3391835))) (node (node (lf 15235063971) (lf 1080990361923141660) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1117010363385823304) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 1044931879968833548) (lf 16175177963) (lf 16175177963)) (lf 9060286492)) (node (node (lf 6862972516324592599178) (lf 8265123222106065813544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 8191291199919214952470) (lf 7986798679) (lf 7986798679)) (lf 102263910203450))) (node (node (node (lf 918828891648401546) (lf 981902375571374166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466531) (lf 981886979388538938) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 7231916401692590342182) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 1116987273641295900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 8043744292016778559552) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7674755336560062316552) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 1044946177378304068) (lf 3424613) (lf 3424613))) (node (node (lf 783718705347707014) (lf 837761894499958824) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 120410282221763) (lf 1053968763756265544) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772475599) (lf 7010456384819777716246) (lf 15772475599) (lf 15772475599)) (lf 136348770959388)) (node (node (lf 11068316684945203691532) (lf 837764095402262572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178579089) (lf 9150621008329054142554) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712007896) (lf 7453340374375221149722) (lf 16712007896) (lf 16712007896)) (lf 981890281211904064)))) (node (node (node (node (lf 1335431) (lf 117656804573256) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 1008900880974020652) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304900) (lf 882780302010253320) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3514795) (lf 1044926383752790048) (lf 3514795) (lf 3514795))) (node (node (lf 7600842271574581133446) (lf 123154362826848) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 1116994970223018042) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 7231844327605877866504) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 7674755353052736733222) (lf 3375425) (lf 3375425))) (node (node (lf 10805829783) (lf 1116998268757737500) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150469) (lf 8855473088855513284672) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638257863) (lf 7231817308207136849932) (lf 15638257863) (lf 15638257863)) (lf 3391859)) (node (node (lf 128104984289447) (lf 8855301938875533361192) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323589) (lf 9150621000632472748108) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 6494019608349008805910) (lf 132507057660081) (lf 132507057660081)) (lf 1080956278874701864))) (node (node (node (lf 1122439) (lf 136348770959432) (lf 1122439) (lf 1122439)) (node (lf 62126769446953) (lf 9150548925446248644652) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 936836691678330912) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 1044953871543894048) (lf 3211543) (lf 3211543))) (node (node (lf 10805715081) (lf 1053968765702455398) (lf 10805715081) (lf 10805715081)) (node (lf 4362575917) (lf 9150620990736868098106) (lf 4362575917) (lf 4362575917)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927)) (node (lf 3408207) (lf 7674755355251759988778) (lf 3408207) (lf 3408207))) (node (node (lf 12953329809) (lf 126450682986524) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 123151745450056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465768) (lf 6494001588452941152268) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3416479)) (node (node (lf 58827831877675) (lf 963862685006069800) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7969849206241004863510) (lf 2023603) (lf 2023603)) (lf 94567328940076))) (node (node (node (lf 1400971) (lf 119855827861588) (lf 1400971) (lf 1400971)) (node (lf 132504104607889) (lf 864793388674187322) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348809) (lf 972891876976427088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 7453340379872779288612) (lf 3195173) (lf 3195173))) (node (node (lf 1319049) (lf 1053934678895296540) (lf 1319049) (lf 1319049)) (node (lf 4362592289) (lf 918839883811356736) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 1044931879700398088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539291) (lf 1044953872617635888) (lf 3539291) (lf 3539291))) (node (node (lf 12013887651) (lf 6862963506918730334248) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 1053962166686400584) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 7969876222341210996748) (lf 16175177901) (lf 16175177901)) (lf 9328820252)) (node (node (lf 8633913991695749628042) (lf 8855446054063609479208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 6125057707475405668378) (lf 16712130791) (lf 16712130791)) (lf 102263910334522))) (node (node (node (lf 647215) (lf 117656804687958) (lf 647215) (lf 647215)) (node (lf 417831) (lf 1053944574500208698) (lf 417831) (lf 417831)) (node (lf 12765696389844703002650) (lf 6493929528659879837704) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244337) (lf 7969786164642314584102) (lf 3244337) (lf 3244337))) (node (node (lf 119859250946186) (lf 102260219002908) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624713411) (lf 8634040102376557953088) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1044953873959813188) (lf 3359079) (lf 3359079))) (node (node (lf 1035923583015338118) (lf 8043618178033072422952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 1117021358502264904) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892559) (lf 6493974572352735019030) (lf 1892559) (lf 1892559)) (lf 864783496492089384)) (node (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 1080987063388242016) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007677) (lf 7453376403172240179226) (lf 1007677) (lf 1007677)) (lf 105562445217856)))) (node (node (node (node (lf 1597603) (lf 123154362794056) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 1080958476085690412) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 909804098395127820) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 7674638256163890004000) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 1053965467167572064) (lf 3288473613) (lf 3288473613)) (node (lf 94905178115550791936065562) (lf 8265123232001670463546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 6125057697579801018376) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 8191291208715307974694) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 119852807815196) (lf 12819095707) (lf 12819095707)) (node (lf 13691822274) (lf 9150666030031676768320) (lf 13691822274) (lf 13691822274)) (node (lf 15504007367) (lf 6125039685380314759180) (lf 15504007367) (lf 15504007367)) (lf 3539315)) (node (node (lf 128104447385737) (lf 963862685005971496) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 117654455763028) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 8191120063133374562326) (lf 958563) (lf 958563)) (lf 864785695515344940))) (node (node (node (lf 1122313) (lf 981896878281670732) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 8634085127377715462188) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 972868787232243750) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 7305658340891777351716) (lf 3162395) (lf 3162395))) (node (node (lf 14027071633) (lf 1117021359777448042) (lf 14027071633) (lf 14027071633)) (node (lf 4362592315) (lf 918839882200711232) (lf 4362592315) (lf 4362592315)) (node (lf 8265145767599913156766) (lf 7969741112153366380552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424597) (lf 7305793455477668479024) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880453079184) (lf 117654455762972) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023109831) (lf 131948912214088) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630370142498865194) (lf 8191102043237306908684) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 3539325)) (node (node (lf 90068884532266470469812234) (lf 1080956277062533160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027448519) (lf 1053968763756265556) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7969876227838769135638) (lf 135255098540210) (lf 135255098540210)) (lf 1116987274648551468))) (node (node (node (lf 42334217674757) (lf 9060515924) (lf 42334217674757) (lf 42334217674757)) (node (lf 8855301943827497320592) (lf 864793389747929146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 6124949611188743929864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 7453376408669798318116) (lf 3227943) (lf 3227943))) (node (node (lf 118757994446984) (lf 864785690750451740) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362477601) (lf 963875879145603136) (lf 4362477601) (lf 4362477601)) (node (lf 123709622460577) (lf 7674728314962298044424) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342687) (lf 1044946176975650878) (lf 3342687) (lf 3342687))) (node (node (lf 10773096719422698307588) (lf 7895981175048344272936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101460473106039095364) (lf 1035951066443415624) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974507) (lf 7969903243938975268876) (lf 1974507) (lf 1974507)) (lf 123154362794012)) (node (node (lf 26941055131661) (lf 1116985074618499112) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 9150621006130030886998) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 7010510430214329516058) (lf 16577781975) (lf 16577781975)) (lf 1116994971229945914))) (node (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 319511) (lf 8043699252721969889338) (lf 319511) (lf 319511)) (node (lf 122610379350171) (lf 7453160220494521352200) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227961) (lf 7305766428382346068006) (lf 3227961) (lf 3227961))) (node (node (lf 1279055281669775386) (lf 1080966172666970140) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 14161600707) (lf 8855419045659984740416) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245797105732) (lf 5682272791614206427148) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3359083) (lf 7969930297422576746566) (lf 3359083) (lf 3359083))) (node (node (lf 22542605918217) (lf 8633913988392851816488) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456714) (lf 1035940071327039564) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 24696987728) (lf 7453205264187376533526) (lf 24696987728) (lf 24696987728)) (lf 918826692289069096)) (node (node (lf 130304007577741) (lf 7896071249239915102252) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 2023647) (lf 1044946174559731738) (lf 2023647) (lf 2023647)) (lf 1053947875249963072)))) (node (node (node (node (lf 4630585349) (lf 126452897726536) (lf 4630585349) (lf 4630585349)) (node (lf 1433767) (lf 9150503889449974857772) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 891795197846405142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7674728328156437577760) (lf 3195149) (lf 3195149))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 8855419042361449857082) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 7305649318299359805448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342663) (lf 7453277332776530870314) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 128649974579228) (lf 14966841503) (lf 14966841503)) (node (lf 1671365) (lf 1008918473160097864) (lf 1671365) (lf 1671365)) (node (lf 136905372803303) (lf 6125057699778824273932) (lf 136905372803303) (lf 136905372803303)) (lf 3424633)) (node (node (lf 8560081976655523119240) (lf 1035920280117641256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132620) (lf 1008926169741606996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 7453277321781414592534) (lf 974931) (lf 974931)) (lf 918828891312324652))) (node (node (node (lf 92368641532038) (lf 1035940073541779532) (lf 92368641532038) (lf 92368641532038)) (node (lf 106114751766697) (lf 1053936877919043628) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571222) (lf 855780694075883568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375389) (lf 1044926384021225508) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044682629126) (lf 837761893560287260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575611) (lf 1008911876090298432) (lf 12953575611) (lf 12953575611)) (node (lf 53332287299617) (lf 7453250292487068925960) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359063) (lf 7453376415266868084784) (lf 3359063) (lf 3359063))) (node (node (lf 6644129827) (lf 1117015860944044060) (lf 6644129827) (lf 6644129827)) (node (lf 1035945575865442438) (lf 117654455763016) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442827) (lf 7969759128750899150860) (lf 15772442827) (lf 15772442827)) (lf 94567328481308)) (node (node (lf 102815948431523) (lf 963862685945610280) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 1117021358502264916) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 7674755344256643710998) (lf 2023543) (lf 2023543)) (lf 102263641669690))) (node (node (node (lf 81000834017446539126980612) (lf 131950455947348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 483379) (lf 9150449853951027707962) (lf 483379) (lf 483379)) (node (lf 15101272279) (lf 7305541231908302716936) (lf 15101272279) (lf 15101272279)) (node (lf 3244331) (lf 7453250308979743342630) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 963864884028997660) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567408) (lf 1035933474257272896) (lf 12953567408) (lf 12953567408)) (node (lf 1013431976446263456) (lf 7674737322161552801800) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490145) (lf 8191246189211708604484) (lf 3490145) (lf 3490145))) (node (node (lf 94569275629730) (lf 8633850937998068514856) (lf 94569275629730) (lf 94569275629730)) (node (lf 99740291179273090748661770) (lf 126450683117640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175128783) (lf 8191291194421656813580) (lf 16175128783) (lf 16175128783)) (lf 128652189450268)) (node (node (lf 33538393350181) (lf 9150666016837537234984) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085573325) (lf 8486511200076538052698) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456473) (lf 7453250302382673575962) (lf 136905775456473) (lf 136905775456473)) (lf 918839886428602432))) (node (node (node (lf 1433739) (lf 119855827943514) (lf 1433739) (lf 1433739)) (node (lf 532521) (lf 9150503897146556252218) (lf 532521) (lf 532521)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 7305793449980110340134) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 105558753935388) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 8634085138372831739968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6493929530858903093260) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7969930299621600002122) (lf 3285391) (lf 3285391))) (node (node (lf 3288670245) (lf 7527136365566029725736) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723467824) (lf 7453223278585886048278) (lf 202317723467824) (lf 202317723467824)) (lf 981877086803935272)) (node (node (lf 1062946280693907596) (lf 8486367059599694495788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 1117019159478976612) (lf 6107586579) (lf 6107586579)) (node (lf 16510599358) (lf 7453223284083444187168) (lf 16510599358) (lf 16510599358)) (lf 112155286896647))))) (node (node (node (node (node (lf 286739) (lf 9060384840) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 94563637723180) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369477) (lf 9150639029324633423974) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326211) (lf 7305658338692754096160) (lf 3326211) (lf 3326211))) (node (node (lf 1433759) (lf 1080983766665396314) (lf 1433759) (lf 1433759)) (node (lf 33539064487963) (lf 1035930175722389562) (lf 33539064487963) (lf 33539064487963)) (node (lf 999919527894007962) (lf 7674539163777948139528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211583) (lf 7674737338654227218470) (lf 3211583) (lf 3211583))) (node (node (lf 6375596059) (lf 1035933474257109020) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1080969471202197568) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257891) (lf 6125012663782550487052) (lf 15638257891) (lf 15638257891)) (lf 3482023)) (node (node (lf 92919941079177) (lf 864783494143279144) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323595) (lf 1053954470105088076) (lf 130306155323595) (lf 130306155323595)) (node (lf 16174948529) (lf 7453232285785140805654) (lf 16174948529) (lf 16174948529)) (lf 1035920282332479528))) (node (node (node (lf 188423) (lf 131948912115723) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 1080958476085788716) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 972862190162477082) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 7969903254934091546656) (lf 3244303) (lf 3244303))) (node (node (lf 10805715085) (lf 131950724382820) (lf 10805715085) (lf 10805715085)) (node (lf 4362575931) (lf 1053944574500438074) (lf 4362575931) (lf 4362575931)) (node (lf 15101321423) (lf 6272640657369000624136) (lf 15101321423) (lf 15101321423)) (node (lf 3342667) (lf 7674728333653995716650) (lf 3342667) (lf 3342667))) (node (node (lf 10625756967207516225552) (lf 1117004865827602460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630151012419) (lf 1117004865827602504) (lf 56630151012419) (lf 56630151012419)) (node (lf 1117024664621465768) (lf 7969732107153134878732) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3219847)) (node (node (lf 32438747504683) (lf 918826689671823400) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 1035951066443415636) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981879286095626284))) (node (node (node (lf 614411) (lf 1117004867103031372) (lf 614411) (lf 614411)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 972885279906660420) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 7674638258362913259556) (lf 3244321) (lf 3244321))) (node (node (lf 1777815) (lf 981877083783626780) (lf 1777815) (lf 1777815)) (node (lf 864796144299262110) (lf 1116998268757803072) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212113) (lf 7674638242969750470664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 7969903263730184568880) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 1117019159478976540) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1008926169741606984) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 7453340366678639755276) (lf 15906726093) (lf 15906726093)) (lf 9328721948)) (node (node (lf 8633859947400709554314) (lf 9150566937645734903848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412365) (lf 1008923970986836054) (lf 53331750412365) (lf 53331750412365)) (node (lf 974951) (lf 1044953870872805398) (lf 974951) (lf 974951)) (lf 963872584167505978))) (node (node (node (lf 112161729912970) (lf 981902375839809622) (lf 112161729912970) (lf 112161729912970)) (node (lf 12550824099) (lf 1008908577555415098) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 6051207670890045292552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 7305703377987562766374) (lf 3522861) (lf 3522861))) (node (node (lf 120409073901723) (lf 864793387331960860) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191264170624869285896) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 7969930296323065118788) (lf 3457381) (lf 3457381))) (node (node (lf 8486285992611741450374) (lf 7527109343968265453608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206375243971) (lf 1080990361923141704) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772475567) (lf 7453178242589612261398) (lf 15772475567) (lf 15772475567)) (lf 774711504212951080)) (node (node (lf 11068316686594672459788) (lf 8486340038001930223660) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353681) (lf 9150639022727563657306) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007723) (lf 7453367395972985421850) (lf 1007723) (lf 1007723)) (lf 1008911878707740736)))) (node (node (node (node (lf 1597575) (lf 117657073008712) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 94564711465004) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650886656068) (lf 909801899371872264) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3383707) (lf 7453250305681208459296) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 123154631262304) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665770) (lf 8265105217603160948794) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135155916) (lf 7305631303900850290696) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408193) (lf 7969903258232626429990) (lf 3408193) (lf 3408193))) (node (node (lf 12819112095) (lf 112155286896668) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 9150620994035402981440) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638257831) (lf 7453178237092054122508) (lf 15638257831) (lf 15638257831)) (lf 3424627)) (node (node (lf 128104447402121) (lf 9150449844055423057960) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 9150639015030982262860) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 7453250300183650320406) (lf 132506789224625) (lf 132506789224625)) (lf 1116985075625295912))) (node (node (node (lf 1237127) (lf 112159246417996) (lf 1237127) (lf 1237127)) (node (lf 91880723694654925561987088) (lf 981879283478380588) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 891803993939427366) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 6272640672762163413028) (lf 3227927) (lf 3227927))) (node (node (lf 11879456905) (lf 1080990363466727526) (lf 11879456905) (lf 11879456905)) (node (lf 4362575901) (lf 8855491099955487916090) (lf 4362575901) (lf 4362575901)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3178833) (lf 7969903260431649685546) (lf 3178833) (lf 3178833))) (node (node (lf 15100813457) (lf 128649974677532) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 6711574600) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355549880488) (lf 7231871351402665394188) (lf 136355549880488) (lf 136355549880488)) (lf 3441021)) (node (node (lf 58827831861283) (lf 1008898681950863400) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 128649974808660) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7305793441184017317910) (lf 1859795) (lf 1859795)) (lf 1035922481624170540))) (node (node (node (lf 1663115) (lf 119856096297044) (lf 1663115) (lf 1663115)) (node (lf 7084346957107568115856) (lf 7896071256936496496698) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526963769431) (lf 127557845344344) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 7305793448880598712356) (lf 3227941) (lf 3227941))) (node (node (lf 1777825) (lf 1080956277062172700) (lf 1777825) (lf 1777825)) (node (lf 35738356162593) (lf 8633995066380284166208) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961617) (lf 7453340364479616499720) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162463) (lf 1044942878440718398) (lf 3162463) (lf 3162463))) (node (node (lf 15235113123) (lf 7084324435803647606824) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1080983764853276744) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 1044942875085275148) (lf 15906480301) (lf 15906480301)) (lf 117656804573212)) (node (node (lf 1417261) (lf 9150593959243499175976) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1053959967663226966) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 7453223280784909303834) (lf 16712130775) (lf 16712130775)) (lf 1035930178205564986))) (node (node (node (lf 81605370723245044590002182) (lf 1035945571099918422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 417815) (lf 1080966172667084858) (lf 417815) (lf 417815)) (node (lf 12765696389844702937114) (lf 7010438362724686807048) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309873) (lf 8191147093527231856678) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952621706) (lf 963872580610506780) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161584323) (lf 8855401031261475225664) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1044949471886704648) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 1044957172494745668) (lf 3408231) (lf 3408231))) (node (node (lf 1384489) (lf 8264979106917989695528) (lf 1384489) (lf 1384489)) (node (lf 129207314768067) (lf 1117024657037197384) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892527) (lf 7010483406417541988374) (lf 1892527) (lf 1892527)) (lf 92368037019688)) (node (node (lf 130303739125925) (lf 864785691287486508) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966672) (lf 1117015860944076896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 208915397509180) (lf 1044943975536443418) (lf 208915397509180) (lf 208915397509180)) (lf 1035933476472012864)))) (node (node (node (node (lf 106663500660870) (lf 123154631229512) (lf 106663500660870) (lf 106663500660870)) (node (lf 12819226795) (lf 1116987273641525292) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 909804098797781004) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8191147090228696973344) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 1053965467436007520) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 981886980059775034) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 6272631650169745866760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 1044949473899970598) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 123151745351708) (lf 14966579355) (lf 14966579355)) (node (lf 13691822274) (lf 112155823800392) (lf 13691822274) (lf 13691822274)) (node (lf 16577781959) (lf 7305631306099873546252) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 128104984289417) (lf 981877083783888936) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 1053959967663112276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 7010555464011580047382) (lf 958547) (lf 958547)) (lf 864785695783780396))) (node (node (node (lf 9740061023700435124228) (lf 1008918476045942860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 127554489851942) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 7453232293481722200100) (lf 3195163) (lf 3195163))) (node (node (lf 14027202705) (lf 1117024658043895920) (lf 14027202705) (lf 14027202705)) (node (lf 11732417495893935505438) (lf 105558754000960) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 8191102041038283653128) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7453367408067613327408) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 1053959967663112220) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 136347495596104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355992207350703931434) (lf 1044926382410612748) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3383707)) (node (node (lf 90068884532267569981440010) (lf 1116985074618368040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1080990361923141716) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 1044942875756363798) (lf 991349) (lf 991349)) (lf 1116987274916986924))) (node (node (node (lf 42334217805837) (lf 9328951380) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855301943827497287824) (lf 8486367067296275890234) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 7674755351953225105444) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 94562832187420) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779502624) (lf 981890277923520576) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1013431976714764496) (lf 7969876220142187741192) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375457) (lf 1044953873557159998) (lf 3375457) (lf 3375457))) (node (node (lf 11342749859) (lf 8043555127638289121320) (lf 11342749859) (lf 11342749859)) (node (lf 1663051) (lf 1053965465221333064) (lf 1663051) (lf 1663051)) (node (lf 16175161551) (lf 8191264172823892541452) (lf 16175161551) (lf 16175161551)) (lf 123154631229468)) (node (node (lf 33538124898341) (lf 9150620980841263448104) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843385361) (lf 8855491115348650704982) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929)) (lf 1116994971498381370))) (node (node (node (lf 1433745) (lf 1117010364661170262) (lf 1433745) (lf 1433745)) (node (lf 974887) (lf 8265060181606887161914) (lf 974887) (lf 974887)) (node (lf 121510733439179) (lf 7674521149379438624776) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277113) (lf 7453340380972290916390) (lf 3277113) (lf 3277113))) (node (node (lf 10478020867438799962124) (lf 1116994970222805020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245797105700) (lf 5903633720499123699724) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3391851) (lf 1044949476047454278) (lf 3391851) (lf 3391851))) (node (node (lf 3288670247) (lf 8855274917277769089064) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478159274122) (lf 1053954470104957004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 24696987696) (lf 7674566193072293806102) (lf 24696987696) (lf 24696987696)) (lf 92368037117992)) (node (node (lf 130303739076749) (lf 8043645201829859950636) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8855491120846208843872) (lf 5839167571) (lf 5839167571)) (node (lf 2023615) (lf 1044949473094664218) (lf 2023615) (lf 2023615)) (lf 1080969472745799744)))) (node (node (node (node (lf 2483134469) (lf 128651921014856) (lf 2483134469) (lf 2483134469)) (node (lf 1564847) (lf 963864884029325356) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151174) (lf 972859991139221526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 1044942876427452448) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 104466155454634) (lf 9150566947541339553850) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195727) (lf 7453223270889304653832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 7969786166841337839658) (lf 3408201) (lf 3408201))) (node (node (lf 1318945) (lf 131948912115740) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 112156897542216) (lf 47833655337027) (lf 47833655337027)) (node (lf 132506789404841) (lf 7231862344203410636812) (lf 132506789404841) (lf 132506789404841)) (lf 3449251)) (node (node (lf 1044928033423917192) (lf 1053934678895558696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 119853479051348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 7674638250666331865110) (lf 1007715) (lf 1007715)) (lf 94567060373548))) (node (node (node (lf 1138699) (lf 1053954472319729740) (lf 1138699) (lf 1138699)) (node (lf 97318390276241) (lf 1080958476085919788) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076770979996205891734) (lf 972881981371777086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 7231889378995314442276) (lf 3391773) (lf 3391773))) (node (node (lf 14429708439) (lf 864783491727163420) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 105559827742784) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 7674611221371986198536) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408215) (lf 7674737344151785357360) (lf 3408215) (lf 3408215))) (node (node (lf 11208532131) (lf 128649974808604) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1035945568885194824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442795) (lf 1044928581433901068) (lf 15772442795) (lf 15772442795)) (lf 102263909990428)) (node (node (lf 129205167038635) (lf 8634040089182418419752) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 1117024657037197396) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7969903249436533407766) (lf 8121147495) (lf 8121147495)) (lf 102263910105146))) (node (node (node (lf 112711552868493) (lf 131950724382804) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 918836583665827898) (lf 3959840803) (lf 3959840803)) (node (lf 16711885015) (lf 7453115184498247565320) (lf 16711885015) (lf 16711885015)) (node (lf 3260715) (lf 7674611237864660615206) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 94564711235612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567392) (lf 1053947873035190336) (lf 12953567392) (lf 12953567392)) (node (lf 1013430876934635680) (lf 7969885227341442498568) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 1044943978355015748) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 8855211866882985787432) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 128649974808648) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974479) (lf 1044953870201716748) (lf 1974479) (lf 1974479)) (lf 131950455947292)) (node (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 9150593986731289870426) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905708339416) (lf 7969759136447480545306) (lf 136905708339416) (lf 136905708339416)) (lf 105562176651328))) (node (node (node (lf 1695883) (lf 119856096378970) (lf 1695883) (lf 1695883)) (node (lf 991297) (lf 963872580610719802) (lf 991297) (lf 991297)) (node (lf 999920078253867210) (lf 6051225685288554807304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473723) (lf 7453367402570055188518) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 963875879145439260) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 1612353544697692230) (lf 7231799293808627335180) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3375473) (lf 8191291228506517274698) (lf 3375473) (lf 3375473))) (node (node (lf 26940786647049) (lf 864783493069537320) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1008918473428697164) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177961) (lf 8191093041535610290198) (lf 16175177961) (lf 16175177961)) (lf 1008898684568207400)) (node (node (lf 1062944631225090188) (lf 8633941012189639344172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 1080992560946430052) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 7674584212968361459744) (lf 3162371) (lf 3162371)) (lf 112159246352456))))))
set_option maxRecDepth 524288 in
private def p28339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f027b2c04d1ec93cae0198f2a899b02d42664371809e0dc2033c04900cd0196024806482cb00c40b24373809e0dca0b6c03102d905a6018816882d700c40b541cd809a07320e2c04d0389071e02681c6839701340e5433980660ce2060c02f0181018e024806281d7012c07540e9809603a2076c04b01d90cee019833a867b00cc19e433780660cda2efc5cd0bbd3d361798f4c9e1f00c47874f37872617ca759c21f058d1b4e71b8f371d250f6e10f8fae840f0e8c10f808c80c30f6c1038e771d6637947518205008604ec0618e19013e01846a381d502ee0b5432c40619d66030c70c809f1bca03f4751813b008608140148049018a333c0bc80c71da60b5432c81cf0d0e3b4405580608cb319640d846659f9200da103cffd040e1992343c4bd06a63f7a342c4ef002d19961388e5c8cb7151c2f942b78e0e1992103c6d3200209c46588dd71c12060c103809b020a0a2c1678025008a196c0db8003006e18443928685056d196e16782070cb61c9c34382b69e670e4c799500181860f6a7fec2711cd11b4e06283da8cc3153c0fd4621808a0a2c0db86610da618847de800100b13ef6022810505163ef406f4fdd839e3e52357c623024518de25d8e908c47011432486450dfa1c9c32f86371fb90f6e7fb8ffc80df01bc1d484bb0c461c9432186af024e08ac1ed4fff808a01240d981cf00c10cfe019833e9f7b06dc31ccfbd0c713fe60bb8ff89ffb39dc7fdc2751b513fe60bd8cc49fef09c41398d868d4f1a2c35346358e4a18d201ec02d00793fd6086808c9fe704fc0ae4ff1817e10fa0e4c04d039101be05183a900dd3fbe1408a5c9fdb0fdc7914feb816e3fa61db808c8c07002c301861e9fcf1a64308403b804a00ea351c7270d453f96026820d01190dd602783749fc7091c0464005804a0012313c06f0c4e02f2002c039000a0caa1bbc04f06ed3f86018820f01193f7e01d8fa5024d3f760db800701bd3f6e03c825680bb006402e43d98d5e0f62301c7170c05126625d84989fb3009405e4fd7859a0ada7eac28d1e453f4e311806e8e1b1cb438685a69fa300940ba801b006d3f3e30a866c9f9b0b2412b46898dfa1a227c8c00b00de3e443004fcb8da6198234bc7170d2d1a76345869c8c4b18940374fc99f4a048a7e2c02501223f127e3c075049d3f1602c80391f87185430f4fc187f6124c23646c580621b1233dc72d0cf53efe31786469f7b1bf432f4fbb8cc21b4c3104fb9809202a40f880609f6f04c426f4f89841e059238ec0c305bd183630686b88d8b083c7c446b38e5a1b12346c71f0e3918a6314806e8cd31cb435946598cb219a411746798d1a19e27dac0a71f293ece148860f8c1e19e27d8c3f91e453ebe1dc808c9f5b02947ca4fab836201bc7c8865a9f531c9432c4fa7859208c232ac7170ca93e9632386158e2e18527d1c7370cf11876393861c9e47169c2f78f230e153e3e2d38f8f0dc13e767a784f68e5f1cbc2f74653808a00a409d8f9d0362194c7d0c7270cb53e7e0148f9d8276058a7cdc2e9083a0cb27ccc9d9035a25da7cbc059045e1874393866a8cdf0ecc046462f8e2e18ba313c62f0e2e189a302c6050cdd3e5602480608c571c943154f938dfa18e2328c7250ca11a6639286989f231c9c3124f8d824601bc7c686429f1f1cdc38546f78e5a1bda7c6c7250c453e2e018821b1f1304fc0b241678062086c09f81668e0b15dc305c60b0e0903be02580ee9ec304c4170414b88b20f547b041498292052c2da460d8c1a1c8a7c3c3d5097d3ca62df85da8e57037407a46098c121cac7944f858bb616dc7c1cf790e35183e30787298e5217ba7c0cf7b097d3dfe2e28325083d3df62608f7b8db23de6304872b0bdd3dde0a180168d1b183c3464f75898216ec1fb86db0d6a102a7b9c22d147d3dc624585f29edf173c22f85e28e1f1c3c2d346b58e3e1ad27b6c51d1ed717342f04f698d961b7c34046c38e6e1b0a2efc51d0bbd1b1e23685a70d8e1c7c3874f678d621af639b86bc8477093411d808c9ecb053c10c81c69ec7151c2458369072d3d862ed84bf07e71c7438f86da87d30fa403c83f29ebf16ec22483f708113d7615082a51eb701340a08217038d3d6615e82a088830bcc22046698e4a19a27abc34719c518c637e86308a130ce428485110b693d56131826a9ea701fc04280169ea316e427d8f4f8bde1b9438f872e8287050c0a285b49e9b00cc1dd83369e970f0c0464f49822212d27a3c2ef05e209a42da46cf8e4a1b3a7a2c48d07413d0e039808102693d062a785f29e7f172c2f144cd899a3cf61db83f09e7714bc79cc5290b9a178a0c8c02d015e064401e4f37805a065401e4f3582b2005a220c04f07760dc221dc4410b5610ea799c4d30be53cc61da8f2f80660bac19c4f2d805a02c401e4f2b876a0cda794c5b70bdd3c9e2358f258bde1b0c791c7370e51072610c81c89e431c6c371c72d0dc53c7e0f08f1d8bde199438387309e37153c78cc48d0be53c5e2f4835908e1296e52d8bab08962f2a52dc44f08aa2e62485c90b054e0abc47a490b92160aac52d4a01855e0ac45004f1592160ab44714f13845615f2788c5eb04ba0ad4153828e9e1f051c10a816c9e1b3c34227845115793c3655c845915cd3c2e13f82811302113c4c24f09845607822edc5b70bb53c1e1e783d51705) (q (ReplayFast.packedGroup 6 0x17ec6ab460186963ccc6a843b1813e03f4343813b008a19640e98205005200dc30886130c2e19447d486a10c923e7c0db812701b612e43008f79064e0ec239bc0c51f7512f604f82d5023e08140918643043e0b84801406f8e6604f40308f310e6e05e407e809f02760114102827505aa19640e78f9500ee01d403c80ab097a401c1e4806f006e00ec00e83491b62031c7718f031de60bac75b4db19b623ccc6dc44bd85aa36f425e80c71df912f60bc809f097a00dc01d801d06963b847998ef0897b027c30b8649024e12e42fd8efe87970d4c25e803b1f4a04921e4c09f008a081401483ca80df04ec04f80450cb20814014806f09760f240934737813e05dc16a813b008a19640e780fd040a00a47ca806701560de4672806f0e6d3cc6399813d1c4305dc7cd81cf1f59104e0ec8412865304ec01480370c2218ac32886a10bfe1c3c7cf83a305c610441948e20827b375c09e8e5c9d6f10d419b46538156082409d8029003a3adc1c78065039e06c4329865d1f4213f430a86251e6200ec1918ebc9d9316242f946199d920e9c0198ebc8c0b02ac1c880628797184430b86190d42400c324860505920f2a803c68706a60b24803803aa0130b24803d0030c21192e17583148793023c0148203008a190c32583c90d413f760a1815c9f7f12e420b81251f7e02f2764c3a9040e047476443d98d420f627d3c6830b4d3e6e04f813b008a0b5432c4ce787521cde2fd8ce68c9701d403b82030c96190c3028fa720051cce09e8177027a04ec1018f9b01361cdc7ee87331a3140160618fbaa00704ec7d49001836e3ff614282c69fbb1cdc7cd809b027a04ec10180c31f761cce0ea80190e65389e27e82e307460c9c1d48d511aae10d419f4e2189fa0cfc6a847378e6e3e6c04d813d0276080c03082751aea04647108077015638940638e2706a600ec3088fa9036e0a147fe4e2184ea35d402480c71c4e3f747104ffd85c20b1a710c119005e026c09d8029040601140d8865d1f96081c30a86290076041c1a58e291c4210d4060463981be18e40db4fdf9c4a3e5e1d48dbf8bf638a239bcf9b027a0184053810f013604ec1018fb50186033c0e78f9703620b2432e8615007609d46df873706a63f127ecc0c51ae93f4e0618c7487270e4c0324279872209d413c4fc584ea36f27dec6930bdd3eee13a8d009f3704f47cd8c91018a1c927cdc0cd1403030c13a8c748e4b09d46ba42799e6e36f209ec13d1c1209e43928a008d831b04385472582de0b5404f80fd04061c9469880f10246191430e8fa103aa016400181b08e4b029401e44958d8612542354279827a382404f827919621c94012809f01fa080c02282d51f2e073c7cd801d1cfe3e540558e8d1eae00ec30886170c321a8432486050797049c1e582309f37009404f8203008a00dc30886170c321a8432486051f2a049c11880ab07963a327cbc203008a08bc32c866d00061cc27abc3491d0a3cce17583188e6b04e400d873284f304f4704809f04f21c9669880f105aa075410180450e4a000c32c46d38a9207f2209c01f027201647dd81b084f3382404f80a505aa1b4c02281d10272196209ec735027a0334500413d9a6202540ea8c331862080c0668cb10032030c06780371b0e3a3c3088103017218ac7d4826f04f202f40d981b108260a2409e8f229e2b0ea4784c5fb1d2128060c18cb08e6f018c799813485e30bc417785b48e6b03346588183019a32c404d80a700c21cd471b80630e6e033c01b803b1d1e00741a98e7f071e3a3239bc6190c0a029c08782031f2a018c0e781f7045e0b2478c81348e6b026c101801b03a204e4399c1b10cba1cc630a80368e5b0e442f94727827206c40aa864f0cb9028e355871280df028c0374687804a1a1a32cc2030cb1188610586208e4b01047cb45098066142238fc20b1f791c5e1d68f9a8e2b01047e2470f81fe3f6202ec04100b9194e10486528e0f0d4c7ab4037804a00da01cc025007114de2f385368a6b179c29a45338bce14ca237c5e908dd11ae2f4846a89f316e427c40df8086037a0dac045036906c602281b081c3010c07040e58086039202cc04100b10d76023835c865700ac195432d80560cb2071c04301c5058e0148162817b009c05e435b808e0d6a1afc04706bd016e020805a87070f441c1440f8b76103a206c5bb0819102e2dd840a836f01140db428f8bd60a3a238c5e908e111b62f4846c852b17ac14a42938bd60a4a148c5eb052110262dd8408836701140d946fd94023c5237dc2ad1e1113ee2dc84fa89eb16e427a44f78b7213da378c71f0e1d1b9638f86f08dbf1c7c37246638e5a198a31fc72d0c7d19d638b86748c9f1c5c32746a18e4a3f4a2ffc7250bfd1a5639286a08d271a5434946838d2a1a0a333c6950ccd190634a86408dbb1b7c36e46cb8dbe1b2a360c6df0d811ae636f86b88d571b7c35546f58e0e1bea379c7070de51aa638386a88dcf1c1c37346078e6e181a376c7370de91b5639b86ec8d171a2c36a46d18dfa1b4233bc6fd0ced192637e86488c031c9c300464d8e4e19322f7c7350bdd1c4e39985ee8e231cc42f745a78e2a169a385c7130b4d1ab638885a68c0f1c2c2d343b18d5a0ec2005c60700151806300800a8bff17fc0054665813200943324fc9842e155415e81cc9f1300c47c44fc18bd2) (ReplayFast.packedGroup 6 0x82420980e103223932105c0f11922386413d8fd8836b0334667827b1fa506ce10981058b0a094a070c27b018a187c6ba40c9804a082409d80c900da03846678c91051606dc32f86891fad038613880df818a3fea064c0df004a082409d8045005203246678c5f0516041402481b71f42189413d83a318ea00bc7fa40c9804a03247fb8ffa81bf084c030406d820a03f470c406584e2333a012c0611862375c6198e5d00ca32c40368d31003202440708211036a06cc70480fd082e00941058079016e3a3414280390e2a184430b81db034e18d432480df01c6049405d84bb1e4d0a161a783491d2639fc74282eb0a1a0ce2105c0fd012200646198c310416184430986170c6a18743248059024a073c0ed81a704aa037c07187290b0e02ec3618e8d097611aa012c0611bae0194658806d1a6203840d98e0901fa06d40488019004a010c21780b71d1a0a1401c86110c26185c350861d0c92016c1e38124850b024400c8025069e0d2473f8e8505d60a1418b861b06f2016a217c0611bae0194658806d1a6203840da80910366382407e8019004a010c21786110c26185c350861d0c920e8c02d812506f212dc1e383eb1d1910be20b821101220064105441781fa06d4108809100320b24332812302de191c32286150c3a3a4c01c8059039e1614129862b016e3a320d9c0611bae39740328cb100da34c407081b50422024400c80b305b206cc035820b0c22184c31a861d00b2069c06f80b9082d06ce0308e5d00ca01b469881b301c1105e0618d86841700dc0b786188367375c65882d9016606d410880910032104c71b820b03650a160218f150d4106ce0da8091021e0b640598211003200dc0b7824f039e016430d8fa91ffa06ca105c6130c3a01640e78284836b0844048801901e2382405982d9019e030c7478d87020602e420b8037007205bc1a9842f04ad03860328cb100da34c404880191cba375c0308e7704160a2c0828499000e06d4311861b0c2205bc02c805b0072073c1bc862b1d1a038405b8e090ca6049416484b7049e022c1f5462b869e3d5c73f449980da375c69880f11c1203860708e76850b1ccc12740e181863fda036c065196201b40308fb9030238da036c061015201240328cb11bae39743458e09013201b40da8e770422038400d8fb91c6d038604c80fd0cca00dc16486110c2e18ac31a8649024a12646c380b90e1e037c0708493050a3a4408e82c6893300bc08c83db079218dc74641b5800e184401b800100061c7a003c28b041618d47d48731000e06da036c09901fa02a47dc8e370272006c7ca8063006e073c0fa86110e6a3ea4367806d041606d473b80dd0be617ec1c88e9109323a32345c061015201946588e5d1bae1a2c73b821105b23ee471b801b0d5e01a404e8e8d0e4e073c12782550b1e067a399c1931d251cc6145810501bd1abe00d80cf01863a3c6c380b9020600dc20bc6110c5602f420b8f088d1732c47dc8e37003602a4105828b1ffe197430a8037013a3a347da86050c6707d42f9462d8b0a3f34091461f84160a2c1668652885f161c746406580ca05bc03080af007901be15d808c80cb375c72e80cd1c1201946988061085e024c0788139003e076402c861f0c9e0552032c0611bae39740668e090d0e39dc07e80af005a01247dc8e37027201bc03480a11d1a125c74880c501a218146c38e8f0172105c05e862d1f4206c40e78f3700c9125e108811d1fd501be02480fd015e00b403780c501a2361c74780b91f7e18ca037c049042203f4057802d00863eb47dc81cf1c6e031406881391b0e3a3c05c806f00da125c319ce910c5f04741e44497817203f420b84b9017a18b43198fa10d1606d406e849680df009c0d8865d1f4218bc31280bd0746105c037808c8d0f03147fb465381fa1aba30cc2570b0a3a4a25ec557011910be0c88e36840f152c2f9406f823a3a42030c06f1bc2010c74e8e69041200a403084bd198a3fe413a8d9d02321a1c70980fd0132081c6a0801901e200dc33286110c26185c16486a10c3a192480183a300b6049403b8379096e0f1c1f58ec4840f026407e81190412081c03b80ab1d8a401c0638ec6840f012404c80fd023200bc0218209005210bc75e82070d42184401b803b0ca60d24762442f809210bc1ed8ec4885f026407e81190086082401486190d42184401d8353018210bc763468784ea030c6ce43db823200bc1ed44bd80de39a413a80c51b3904f630e8644813f0bc418c406f827a01bc0bb8ddd097a383c07e82d50c0232f404f8d3b071f00640788664813f08140bb809f01fa0b5413a8d8f0d0e0e3c75646878d0e19b60638eae871f027c0558f9500c6073c1c7822f1d4a19b400e87308cb3183c147460184ea03146c744bd80de0ec409e43c9843e3d2a1d8c2750186363a04ac5450a8501be09e813b00de075404a8045079205dc32c82d507610f2609e813b040a01bc0ea81b10cbe192404a873301fa03c416a812280df04f40378d0f00c212f41e481010bf637ca1e4c09f02ee0b5409d80450cb2073c7108c851f2a01dc03a80ab1be20f2401b803b003a0d246f38f331bd912f609e806f0763372406182751acd01be09e80610e6601bc0bb809f05aa305c60a80fd1f76046439b8c5f097a031c6aa83b1003a3524300803b0c2e19240938db98972))) (q (q (ReplayFast.packedGroup 6 0xc5e131829e85eb0864142c141038d03de09080f684f3139429b424f8a9217ca105c3bd0ae107d6245848483e314040dbc6f30d5904f6091813d00b106d61ba837705da3d1201ccfe7007106c60d88ec106a23ad20d8c34506963aea09dc2130b0e0ee42b8410587fe11fa080c11301d103ee23c80ea81c70844103825281bf0ffc244849d08fd036e08580e88193094c04583ec814313c4342406d8a2a145c2da40658946135a030c2f705ea16d201ac38d0be500962468396800f001c01a80910132009403090051a3101860038035013a0264047802500c201940368e2480cb030c03182791f8900ee1788314806b001c0128061006a00ec0328c5f012628046484065819a0314032403b8076023c13a8c7501863244050806d19c900ee062808f00761c940508fc500db18142f981f5072501967dd80930e4900ee08782d9026a3eb4031848d0c6500d601280650d0e037a003c02500c208840038c3b18723774036817b01b6032469d8019006e184c30e827500b2363c01a81510186383c07e838f05a23c7a01ac00700c20094036803b1bba05ec0648d3b003200dc13a8d8f01b6184c30e8059039e00d40618e0f01fa0e3c16480e3016e3ab41e5866c81c7084412a824f0b0a067a06dcddd019234ec07883b11c1d03260bd80a91f723e5472081cf026e006c7e886130c9a055205dc13702a901b600380250c0232f2022c3c1067100ee0038ea304e20092003c02500c2001c036803b008a343c0bd8019184a308c1598209027600dc3088fa9036e06c4154825d1f65011601d8045017603ec05480490422082480182d904ea37246b3810101c60f0c6f94045815201241088045017718447e88fb91b9d0116104804500521a841d1827501c6359a01dc17b0176041c07e8dbf007602ec07d821104120b6418b403b8176040c08380fb0422082402480db020a0b648018611006e00ec00e80c9005e082c24b81f10369082e7dc8e5883e302a40248211069236c40718fb91cb20efc72a41b59f72395a082c0a90092041c07e80fb036a38a401783c881b702a4024810701fa03ec10882091fa2184480182d9036a38a407184b1018102ee0bd80bb0422082419181f100ea02dc10580db003234646a99007018e355206dc13b041204140db8045005200dc30886170ca21a8480186491f3e0b247ef838f0246354c06d8e270bfd082e1048fbb0e4a00641c79009006d07c609d8209020a06c40e7821103e2184430b86490416046480182c9050a006468c8127018e36e46aa4285842204ec10481050362073c0f88611036e082c08c8029008a1a8406090030592185c3248285071e07647cb8e25064e161c12943279bfa064c7154285841219447cf8029008a1a8409d8d190246049c06d80c70bfe355419384b91aa210d46ab420b839e3eec392820b071e0a14164824f032609d46e141f1806e07c400e80191a9235640c9832982ba005418c43238176084410482d9021e0c5e8018611006e0064802420b8412011400d81d91a02346405c832883e33f4401b80191a4502ee10480bb0c2204ec7d481b1039e02a47ca40e3805e046404640bb9fa202a41088fb90092082409d804500520a140178119017503267dc828480db01b4064802481c3174c25185fc80db001c012806101c202a405980b700da038c6a38e191da203c40bd8275079636a40638ed2824b00641a7838100723f0c02d40e380da082409d828b036e05ec08240e1800e00940bd8007004a018407180e1018601b2070c061004a001c07182090276011401480e1020a06dc1458d47003200dc30886130c2e1a8430e86490746030c70c80f100b604941bc84b7078e3b441f7858f1da904161048045005219747d086150caa189401b803b1f3e0e8c00e8019064613f46a48f2f1aa103860308025000e041410480e11f29076e2a38542820b082409d804500520a2c0db865d1f423ee430a86550c4a3f4401b803b1f3e0e8c00e832309fa39447978e5481c7082409d82751b520a2c0db865d0c2a3f4401b8d7d00323ee468040e1839e07c439a8e4c800f0094030800701c2321413a80c51acd038610880e100ea02bc05480b3016e317c6488ce501e203f408282c919ce038a082c0fd0412011401481230c86339c35040e18422082409d80e10416324407e81db02de05cc64f8ce91f72317c078862d0c8a3e8408241db81c2082c64880fd041209d463a8119005e084418b8c5f01e2104c0ed8c9f0e76064c674431781fa082409d80450052012405dc08d01763e52105c0e11401041608281b081c30384062820a820b073c082420b819a0824105841303220a1613a8d7c841703c439240e1819a03140708fba83b708240228029011a0e8c07182c91f1903860da8211041204ec02280291f2a018c07081cf03ea04740d88fa10c4a09d46e083a90e5a3f120dac0fd020635d2071c2090276011401486291f964002070c02d008a01247d6808d0177073c1d18faa800f0094104813b008a00a403080bb015e02a405980b7190a333c6488c5f00da339414580f10c4618e40db8007024a00047d0861b0c4a0f1c02d40bb804a02ec064c2711bc902ee0128209027601140148061019206d4036820b01c2303c6088ccf19220a2c38f86210c4606dc05d81db024a197c7d08f930c4a1ca424a80e281c3) (ReplayFast.packedGroup 6 0x384393871d11721d843db8883035a22d41f7854711560e742dc83c5182b1c44305857487df22e444f807f00e20124025884707de31d2441c5eb009a012c14a8c210c1d1d8645c889f00fe01c4027804b049e22d42f9854f108e0fbc1ac83d11be11c7612e807d00920134008855b0aaa05b445888b509ce1c7439687b70e6315340fe472d835a0a5429a867f8dea19fa38ec04d0096092c122871c8e4f01ec060814b0b9e109c1598579059e1abc06e807d009a004402582dd0e5a1c9c2ad824b02da22c438ec7910e3a05846e84727829601ec06085cf084e0acc16e82210d5e0aac2f587268e5b01ec15982dd0442052c06084270d5e0aac2f588830e4f22e445585b90e091c7603e80710f6e094c0d6855511691abe7b787648af301ec61880c0859f3dbc445414b884e01ec06086af0e4e0acc0a5872d0ec20b3c06e8c310e3a1cc2167c07b01820acc03e80710092013402585d301c217f42158c1504aa04d42bc8de31bbe344c6e581d5059e1e5a63ac3d100ae344260ac2b30e39304638889a38dce13d2382c7050e211d8639382b30e3a1d823f8c1530c691d86396842700f60304357872702960aac2db85eb0ab6155415a87f50fe20f243cb475b8dea14d2396c0490d5e17c402681fd0e5a220c03d80c1084e1c9c0a582b30ba630c407085fd0e6210ac2c280dd009615e46fc473b89ca13da396c6af0e4e0acc2f8804d009207fc0fe807d00e21c740ad825682970acc2f88049009a0ad43a185d301c217f43ab84910e76170c2db872d0ec2052c3a3472d855217ac2ad85550eb61d741e4c4e7035a0f2429a47278d5e109c03d80c10e4e1cb42e185f10b6e012402689a30e771cf40fe823d05021cea4d1c25d0bd601f4027804d0022012c15486590bde1d74341854309d20a44270816d1e46001c61884690ea5220e2f88049009a09140fe46598bd60aa432c472d8e4e16dc213807b01820aac61880c3018e0b844d1855504960914396888301ba0aac12e82910cfa1ad450082810ef1220e2f588830f4e097432c49a385c2088461882ab0b6e17ac60a8c110b86268a3c0c7ab047a1e0260acc31055617ac25184dd078a1864443825d18291cb6125872d05021e0261dc0dd11051cb622e872c9873303c3d34c31809e012c6184c338bd619623f4c15b03fd1c9e393807b00fa0b1c35784270182013c02587e90e6230c61ff84ab090d1fa6155825d009e012402580dd1a163794148867d0d6a09fc3f4848d0fc21f741fc837f08191fa63f48a010fc110c6218842b0bf91abe06386ae98330acc2fe4c1783220b82608c25d182d28061fc845508151abe03d80c10e4a109c03e80c30d5e0acc16387c9140216dc2f582e1183209746128c110ead30962db85eb08aa30443a64c238d060a4260cc5b70bd6097460b874d07f2102c35c871305020aa439d823d0e79305e2db8c158bd630461558c0f81ba3eca500c5b70bd61d4c2e182ab13471b3c19148398e36176a3e4c4a309b11cde1f8839c8d5f030c16f807b01821c9439884270e4e16dc2f582ab04fe1f841fc80e10d5e1cd2398c27f0fc91c9e13f87428e4b013c02583ff09091b3e427845510f51abe3f084550fd115e62bc8455056a1f822bcc2b50fd1109e39f807b0182013c0258f6f0fae170c2bc8445084e10ac24387c50f920fe4350c5db0e3619a4205457980f603043508f6f0fae1b3c06185790f260b8411e86ae8af33dbc3eb85b7009e0ac439387d30e4a1f2c06f84a30f9213742f483c50e220b8430582210af11c967b787d70e4e0b843e982b10b6e012411087310e6e1c943e0805707a2306430c47258562170c2db804f00920e742a387250fa2179c1914737896e01fc03883f08e6b105c3974731844212dc3e982b10b6e01242fd87310e6a1f0402b83d11aba346c25c8d5a8e6b17c42db804f0092122c1cd87c50f920bfc22a83f90bd21cce30884088e631f4c03f8071078a0fbc2bc848b0e021f242f48f788e5b128c26e858705c11c9e7b787d70502104c3b5472588b21efa38fc5b70bb61c6c38ac6e31ef2167c27b46cf8e3a1a82357c2810ed51a8603d80c10d423dbc3eb46a184fe1eea345c9b113460c1c4c9441f8b36168c20f4659835a19620a6c14d029e16d2344c0b90c4d1a1e245862a817705d405d4685821e0232336c0b302220232332c3c10679197e10681e90282071232ec65d199a05ec738465d82ee060c65c4649805e192232ac4e509f118fe31f808d00960a92329c5c30bb5194632887ff061220e2328c30b060a206201cc03906551926019843a8c8b119c1ad464384220b1a31fc04d042e0232313c0270c4d188e121854f00be07f2089c11301810efe21483bf067909661dd862284a3096403b82508c7b23b41578a4c8c73111c7ba46378dce18d627184f68c670fdc223840a8c5b1b54370462b87fe1202314c63f0db118962a285f28c470bcc19c462189ea1b7c37c461f82a209aa30ec3d50c331c4430ac60b0af9184635c87128b9f173c2f1460184c60a922ffc6690dc613d42d1840889331ad420444958e221bd429b4479837e0a92235c48b06d211fa21ac36508fd10be36c84be882f1ad4205441384960b821e5c6410bdd0f263768728878f12242f943b1846e3f8a1d1c56101190e5e10f85708727091417043279f4618f2191cf830bb5)) (q (ReplayFast.packedGroup 6 0x109e03f807107a7160c1f84321829601f40388049009a012c19083d304ea376473081ad03aa07642138e6f1c7615540c9825287a701c40268d9503aa07646d08d7f032606ca190cd0304ea34d218dc07d00220594290816c8357104403f807b096a097402587ab0e7a1e843d382ab01ba0fe4249846d1ad209cc61186cc80ab17ac027804b0b9617842f1844500aa120c242849107ea0c7c0d587ab0e7a1e843ce831b055616ec1e88f80835717842f1831f00fe01c4024801307d60c540d5874d10a620c44058057079a352c183885683570aa42f5883f03550c7e03f8071009e0124009831907320e7c2c483f0835716ec22285c904ba17ac40b81a70356224c7bf86bf0e1a138c44741ab80fe01c40278049002614741f883190731069e40b85bb055217ac41b83050e6501562e585e3088a172412e85eb0092004c02685f109160c5443f88170f561d5c4298837060a015c2dd83f7184a34e40d6889680a7004c18a804d0022014c42188030a460f4c41d815d0eea06b43a94053882201fc0388049007e004c026801100960cdc1f5831500a61d1c41480570a46206c0ae87710616054c68f4053860a0f346f48db31d4e3b646a581030172009c0d381ab063e0c8402a80531f210c6e208807f00fa004c00887a10f3a1ecc291851d0f5a0c6c0b287670f5e0cfc3cd830b02c20c9473e487f8916172c2f184450bd621fc39e87a10f3a0aac2dd83f70e261ae463a840890ff17c42e585e3088a17ac0a5804f00920134154888310fe16bc2a1883f0e9a216c02b81ad182630e2441c48b055217ac41f883090ff012c027848709220aa42f185eb107e21fc2dc885690ff111438986dd097e0f34405483f8b761d7638987598d7218ca3a9c30902a638fa38ec5cb0d5711842f145cf88b6173a1e9c555107d0c8e1258f6081b33084191814b0e3a1d4c06c83d310a606b412e82a910fe220a1e9c1ad04ba0aa42db8049009a196444183d304e633ec07881311ad50f4e154825d035a220c06e85b70092013443d8c3110d6112c61c40d998420c8c0a5871d0ea6036444b83d30cb620da1e9c5eb10a60aa42db8897111e1c4c355837900ae0c2c3ae83850a8a226c1e7881681b33084191814b0e3a1d4c15485b70bd6012402580d910b61d6441880570bde1a0c1e9887f81ba15e442740d998420aa42f580d90b8616dc7bc871b0bb6115c41040d998420c8c0a5871d0ea6170c15485b70bd61d643ae85451ef21c6c06c85db08ae200a06cc5b7055217ac2f7868300261d6418d814b0092012c02b83d301ba15e406c47fb82620b7a1e9c25d19ea09cc14840d980ae0aa42db85eb1ef21c6c38986ab009e01340a58049007e012c443887f0616194c69c8cff070a3524686844b034e02e41d283d301b2189a3aec04f009a012c2a185af090a34023acc04f0092004c3ac4753809e012400987570e9a32143a487530eba1d662a387fa8ea709742e182a90b6e17ac2bc875307f23c8c2728758990b0aa42db85eb0e5e1b7c38986b90eb20c2c27a85a308191c7612e814b18420c8c2db804f009a3214244848d19d206b438e87530e920d6465e8d8e8e3b09742db81ad055217ac32c85ef11060acc3338c910e3933a661083230296321424684890be209742e182a90b6e17ac680804f009a1d343a9875d07f233a2680c25d055216dc2f580490096340441f842700ae33d42f78273184534062e185b700fa013c024804d0022012c2a184e109d205b40038d0100ae1cbc7918ce70dbe11a4427887f1a0f0c2c27a4d0190623c8c1fc883499cf33d413a8d06990b17c412e85c3055216dc2f5804f009a1d5c4298c85091621ec1fc80dd19ce225c674c54309c23c8a673c25d05521aba642c8530eae097415485b70bd6052c024804d106e015c6428897035a33ec65ec2730cb132162f8804f009a150c44785b1061609ac0a88f50984b013c0268543111e138418587278e161b3e35c84088647308436783230e991b3e64284b718420aa42db85eb04ba215c7bc871b197a194c227884b18621b3c06e87271849333e27184fe8e4f0acc61082a904ba220c2db85eb0e5e1b7c39486c3029601f402480110096174c2fe8563092205b423687270b46076427b4cbd8b6e215c12e85c3197933162728534997b0aa42f585ef0cce1ca4027804b10b606b427286591106181c15980dd07ea213c0fa883119230b7402b822103c5321661083238b860c8a61cc2a90bd6183c61c432388aa0aa42db85eb064530e612e82a9035a196414a827319f6364c07880cf1ad530863d0873d18721eac2f582ab08aa32143ce8c210b6e1eb438986b908120c243cd4c858b6e1c4c35c840f18eb0c2c3d64c398e7a0aac12e85b70bd604c416f82b318ea122461c4c75855617ac2bc8c38987712242bc4c21809e012c1fa83f903ea1e9a3fdc319073d1f06024804d048a1cc23b0c3d10f811c9e67a8d0704f6342a38ec74901ba20d2357c1ad110515e6027804b0942120a213cc3b0eb90fbe1fc840a859f006401b414b859e052c213807b07de0302218c5070b690fbe7b783ef0eca0aac12e84310d060a4406e8c31111510c615585eb0bdd0fbe2dd8862859f052c213807b01820b3c7b782b50ff50b3e159807b018210c4213807b0182052c2bc82cf0d5e037415582b30bd6013c02485cf04ba) (ReplayFast.packedGroup 6 0xc64019802d001a107c42c884910ba0c9429183930eee05743cf81531c9e0d3c64e441f8b120f3479f84450612103c35b86b10dce1af420f880f89c613d220fc86f107a3cfc22283f71efe0c242c483c5010a020401684f50e7e107c45683491ec612d466c48039e7e111440a8851111a226422f83090a3a21a4448877187ee1dc47bf47d38b123cfc22287d3102a2144446845f061221a41fb84090d6e1ac437386bd0e7e3dfc44a856311211f4e1ea88071032117c2dd880d0c661adc35a86e70c161f3c3e984f709ca158c40f47d382a23d543a287bd0bd60aac39747cf903215cc018802d103a14a431a8151033208842bb47cd87ee3dfc7b386328f970d241a787b31cf91f1e0bd8e7c8f8b21cc291851d0f551e2e290851d0f151ece00783188f171dbc1ea878a8f5f0fdc20447ad9e8603523d5c77b02c221ba3d3c89102c21dfa2c4c5891e7d1e96042807307d63dc43d0c08500e60fc42a583ea82e305c466647719ece10223b5c24502b916262e5845f0bc21dac2e585e1010a020425a80730ee20fc41f585891ee11e761848e7c8f3700c43cd8183030238c23cdc031005a32a40be8c948f2732b40c18e648f2300cc016817702f6330a360c5c50d823dfa3b8c5fb0ee11e360198031005a003c7438cb3068a0c64740477180621dc413982751cf11dc6018802f1b1209c46d5476b806200bc1e98e9504ea37121e9c08500e60f4a002c6170d360d2400242e585ca0d0c1954311874a0dec1ad83110d2e1a923b3cf5306711d860a481648eaf100417dc2fb0b691d4e09983e309b51d461de853d05f60dca3a6c7110dea14ca340c6810d9611b2364c6f50d911b1e2f4825d01ba1b1a39fc3090e7b139427a46cd87fe11fc12c84428d5f0c1c27a46a988a6196618485fe870b0ac41c2462786d20e7a1c2c0570e221aa41c2462189ca1884299438389ca1b8437685328147028c1c1457989ce14ca0a5c03f02961f0420dc5cb0a5217820a5c03f0f82149c01f87c10af200fc3e0804f009201340a58281083615242a1878503fa07fc270822102a215dc19f84f6883701fc03e8570867f1b7c381414b80fa00440b284210bd6052c02588b10f22171c0b0825d1bb6362c45584e3067e30c444580dd0ec90cfe61b88b100fe004c19f88771d16106c0f8457991720a043c644278dbe13da210c03f0f821f4c3e280d90ed61f3414087d70e3a3dbc3e587c70c661adc373860b0842054427d83090f7d1086024804d03f207fc110854f0ec215f206cc049009a08f4029c15b03f100fe0298793007e1f5c2db85c30f8a03642ed871b0cd21cfc15881a99ef2168420540d988ae1efa02ac0cd05c100fe029879300fe01c40278049007e004c02680110096015438e80d90b96178421087cf084e148c2aa87cd02ba1dac3df8339007a1f440a981611c6e38d468e8e2f1b9a32541d583250352040c05c80910c4d109e21087cf0f26109c3e987cb00fe01c4024804d0f7e0fc41ea82751cbe34cc0ea81d91cd6064c71c44278f9a1f4c3c9807d00e200443b5825302ba089c0a981611c6110863e5879300fe01f403880110a4214743b587bf0fa6094c1f887cd02ba089c0a983d51c8d036679f805301b23dbc3e340d980a61c743e585c9088a01c43e283f70f7e033c31986b105c21af421085cb064a17843e785210365014e029871d00a603643db8765084e123432c8579111519663db82a90eca097406e84990d5e22d224cc48d0cb5109e0a5807d00920044025884700ae109c0d688b51876222c06e8ce70ac605b2213c049009a012c68480dd1876222a029c0d900a61edc154825d0bd6052c43185bb084e1b3432c873d116a22e444f807f00e20fc4026849907aa20b23a3c5c709ce3c8a39ec04f009a151c2a184e109d23c8c2e388b08cb303640298427113e218c3db882d08a6152c027804d0e7a1adc37386f50cb222d42a188ab09c20c2427a4659835a196429a473d8d9a102418488aa8d9b013c02583f507f207d4445442781b2014c3db814b084d1966273855b1161126612e81ad0cb209cc6c84427908e218c44f807f00fa01c40248013009a0044416831507d60f3418284271d4e352c0b281d503b23ae40c28e52884f0f34182838f9d0209d46d9432182a613ea0d3c4451e7d014e02981a71ede1d420d3c32100a601540a5838f1ede01fc03d804b10ce12d40d3438f80aa052c02480131ede172c3d2884b0bc2203c18f883300ae0c1418a838e863f122c18f438f99fe09d4697432180a601fc038804f0092004c025849106423dbc24187a510d61d44425848b062a0fac419880f00ae0c141e68d4a8643014c0a585cb071e0c847b78055009e012c026800708ce012467385e100261e943a8887100ae20cc18c8547084e0e6a1c7c321071e3dbc3d2438f80aa013402581ad1ede1d4406e8dd104ea3582190cf6f10cd0c6e27185b91e4506ae07e838e80ab01f4008816d06363daa029c5cb0bc20c6c208807f00f6015425a814b0096014c3a68853109e124c0d3c0dd1ad209d46ec4053829601540d582a90bc20c6c2f18445082201fc03d84b504ba013c02483f70642014c3ab887b01ba069c2fe831f0566109c2f88291073619f417f849880a716ec15485eb0926204c02988870d7f0f5460a4053884e013c02480130ae615fc18c839b00a5)))) (q (q (q (ReplayFast.packedGroup 6 0x16e46c34e958616221c749c53709f537f61858dfc8ec308743b046918c161a423f3c27f0fcd3a460a08f549d1f1c2425f4e8d8456089c4bf4e858566069418b4e7f880235f2382c22b0e0939e67928e5888db1b0c23647098dba1c2273bc3d1079a2cd2737c491056632f2734c22b0aed1bfe36a86fe9cc308ac1138984835312fc36c86690351397e1828f5e9cbb174c71d4e5987f211b238cc5b70b7e139c38c8f289caf089c0f04e5595b2116455b4d398456186239bc049009e01c403f873697270fdc399486f972621bc69c8e5497272e4c72c8e5697272e4c5d684511659396622584571675395e5ad8449179939565cd844d166d394e01680310341359e7e084931acd394627385349c9f012c02682a29c9b01e425a4c39987238ea723c2bd05bd39062f485e717cd0e7e1cf80ab07e138fe14f8c910b6938ee15e85fc9c6f1ca43618f169c5f0d645c64e2b8a3638a61e083369bb317a46ec4e27819e0b7a710c44f08b22d0270dc2a50542085c0e34e199e42176a709c4451f09383e1838ac69c1317542da4dfd8d9e1cf26f9c3f71bdb0c2439f86cf8d9e1ba26f3c3f91bcb0fdc5e24de381d60a926f0c13508c6348a6efc4450e65377618583091645376e2298309081137461d98dd09bb30fe43994dd7861617fa6e8c3e106e9373e1fb86069b2b36543744dcb8b5617f26e4c7210de613fa6e2c24b05b911f623e85b48e6716ec3994dc387c2136a6e0c23b05c103de09080f703aa0b5a6dfc523083d36f62d685e085f70be417d4db98bc214745ae4db18a4617826d5c30b182313942f38c109b531b7c32a4da189ca1abc55b4d9d8c821a4c09082af054a0a7c06b82b301ee0b5c028822103f9365635c840e9b27112c22b8b408c2318442074d9187ee1cd26c7cbef088e2f4a1ddc30b0f5d0bce17983bb06e536260908ba498eb31d42fe4d878bce13947ce4d7f8bce13943a64d7d8ba616d26bac3b309ad35ae13f8b6287e713041f985da9a1b138c6864d699ed20a526b3c6b3085d323620080168b2f175421c4595881a14de35c86e8892b12542ca85970a6e1b2423844958e5212543618c8c9ac3115422b8b569abb115422b8b589ab716bc2d484389ab302d41f84d57878a15d26aac4e3182135461ea887a9a971c042ba4d4989ce12526a3c3d50ae9034e06982e09a8302dc12b4d39889e11645944d35850226c2699c3090bfe1c6a698c28113151b5e36186d69a5f11542074d238182035268ccfe505b9344e0068083039934467de82d69a1b0c9427f4d0b86123d7a681c4450bc534062248b6c99ff114c2238b40892b179c24a4cf5824221ea213c4270df133a6229845516c5339e229845516d902762dc809c81eb048407a4ce5889a2e5a666c24505b918a609084c30c5203d265fc147042a073265ec5cb0bf922ae0908b1490df114c22a8447168902762f384e50929001604e800486230b9c188472d85521cb241ec3c510dd1cae155872a907715244554717907620f2313c48b0c4d02ee00d80ba824b025c092402b80561c5a035c3a500d511ee08b847a80bb024402e40fb822e03ea648c53f1ec9323e7558ea7068a32fa646c5a308e132161e884be98eb16b414f4c398b5a3d620f1cf1d03c530de2908f6a984b098c15046c5830a1b12611c5d307fe12ac21c4c21895618aa31ec63d054e0aac47e4c13854e0aac47f465586161952437c34910dd20ce15281e91eb91c1e3ac8cef0e0e33c23acc8330eb12646185830913210296052806289db05040ae435b89da005a09ec4550e3d01ae173837b06b501a6035806901e2076400f813c9173143402248b18ba610e2457c099006d22b609f816c915706fc0fd489b913621442278848913711542258868912701cc7ca484f805e213c1a283491b65223e1a08cec910f0fe420448838db2130a43fc6691ebd21ee7bd84c288f711ec0754871899e17ca437cedf069e3bda433c48b07391b061fb86c0904b003c4124855991a324c1a08c8e909f00bc0168c7110870d0463b4841835a3c42306c60d0bb520fe2d985ad088520f676f83511df120ee1a2834b1dd920ce1a583491e0920be45b822b0ff1209624683148cd71934335480399c60d0c66d47d38a9a17ca3e7cce506fe31823e6c651105e0c1c42a47719c360d2470e47599dee0d4c77c47198c0e1c620b8c1711971162e2c5852e8d13040c3444589810203aa190c759083e3cfc222858906421484291845f0f8e0f544288869111a1dc444847c7801e0c640198031005e217445288af10e60c241928daf04ea39f23c5c7c719a11e1e27186c086431d6420f83211e7e16240198031001e1e1c13e87e70fbe0f5422f87f70fc614743f783190fd60c940b0879c8f0f1d6420f8f3f088a16243bf877708be1e2c3c1877b0f0e1dc618487708eb33cfc20f83210fb2205422f8807101a1d6437487090f9a09f43b747cd8a42148c3e7882486430c8420fc5cb0bc10c862c48f3f0fa6200c0078319088a02140408033005a117c20f851d0f16209442e88a510e60f3418483f71082102c35b86e706421ec42a785f3091612d466c83491db9107e79f845f0fa6200c222841f1032228443687cd10a9107e79f80cf08be1f4c222841f100e2094406881d0a460e4c1fb840b0ede1e6435b81530c6d107e79f80cf08be16243e98803001e) (ReplayFast.packedGroup 6 0x32920bac17f02f205d4725417f9c7a05fc73840fd820603f463241398136080c09c801b03a205fc117866b02a93fa624480ea9fcf17c40fe447d8e7e115c70c447b88fa0a92151c549037e0a8c14f85b108f6150a012c3e100493f8e10d81649fbf15c41e185fc9fb308640e64fd7834a035c14582a315193f2e1da833c9f833e942fe44958bce125273ac4d7016a1362721c5bb1ef1374600d8dd09c2f05340e24e11822a0a6c0744dd182fe00da6dec07501120fb26d7c25d052135d608b80e88a0b02bc170421584ea14120a3c147042a0592035c57500d63cda6b6c54d03f534661b481f4913b12242508480913308740b54895893e35d423f489180de346418b488d8262128c7e584dc90ff124c26048799b7a09aa434c5b90e3e166c2cc8f9c90a316cc2d6843c867f15d419f84f4836f06dc27f46f586de11fa313c4e50dce1bd431384f68eb716e43ad466f8216012c05a866e85cb0ebc17243ab816200b408e8fe885d30eac174832a902b385c708841d1ad91ea61ea87a88c1b170430686328f530c946dd82751d0d1e9e1558f848d3f19a434f477f8b961fe23aac54106e51d1e06e8fc08e1f047c723450584e639d2208c3451dd50e6e387889d0f4e22442df841110d200cc017887f073616cc21f84450e8e2054428871b0cd21f9c43c8887061222321cdc87f0e1e22741cd877f082221a43d388910b7e16dc019802f1f9a09ac44687a902a21d5431a82b10dce1c7c38884450bd2141421f487f8822174c43447e78ba600cc01783ff0956110a3d3c70f113a0e6c3bf8031005a1e9c44c851f0342092c3f347a7805a0e6c3bf8815111a2144018887f0f4e05440cc82210aee1c0437185630e7e225243fc70f113a115c42847a78ac62234387889d112a1e762e18ee28e8f1c3c2ed889c88231c3c44e85c10822214444d86568e1f0c84248870f0e8e21a422f86488e8f1d1c190841d10a220540198031001e223418c879c8e8f09d4387c41f07361dfc0428073006600bc016800f0a461c3c40a83f11b7631cc1a783191b5d1c3e1cd877f0a46021403983f1102a003c18c884e8caf0fdc3504627998a05440d281fa8a0b0ffc43c439b8a0a189c7b5839a8c4f22340198031005e00b40078281113a0c847b783d3102a0c644348851061231c413a841d1cf914160b78033006200b44488281113a107c3d385c71ede21a41e9881510a20c946578e870a0a0d3c43f86ee87370a0444e439987ee0c2475543758822226c4308447113906d61ba854b1ba206d207ac2af01e90d8e245836282c7151c31340398912390a004c5e70e8d00161cd85f10731000e32b8617006e000c0b14001800a0d24318870f0012000401c4fd38b723de238ac5b90e2908d6121823501193e862448fa09fa3087c65e4fcd82b609aa7e5c0e105820afc1dc808d1f8f02dc1704faf816a3eba7e2c0cf09ad3efe0998fa49f7b0ab411582d69f7717ac1558f788747157c1d14fb382b63d527d6cfa50bfa0b7c7d5c2dd1f53084c3364fa585820afc0464fa18942136a7cfc12109813d466b08b3308b22ea278ac21304a53a7e38b8cf087d701cc04283ea846f07fc1008237039907860d681e09c933d4422584571571390e24e862a9a87013c78a4d3d823a0a82693cd271d3e350c0ec8e489a4f349c0e881df1a79349e69381d51c853e6e10681c49f2f021c7e34f918282072a798cbc51e622f6278ac2ed002d3afe75f8a6708ae2a0a75fc4551f210dc6122820085f30be41b84eb9805e046464680c08d1310743444cc7998e3ae41a28ebe9bcb3c546f28ba29f270bac7c64f9188b229827c6c265002d3e0e1db83ea9b07399c20e8d829ef7330c20e8c6c9eeb31ec20e8ce29d87368c20e8ec29ed33ac476b828b1bf12f06204888707ee2f027b3ce55158e2b8c2298b009cab395422b8455157906a62dd81a885730f3418284531dcd01be15c806e9ecb100c1b94f5788ae2b0a6c9cd93166611445cb4f51956e114456a4db3850a0c5a638cdb318e20d246d74f4b8b5a178a7a2c2eb06753d0e1ef83e70c7d3cde27285329e630d645be4bc387f20fdc5e149b987ee26e2797c5c11f093c96779826a9e430fe41fb8ae49d8b0c2c790446d88da1ca20f3cec503cd3c861848b269e3b0c2c78e4f1f8c6a2c3a78ec30916353c5e2e48fec9e2b0fe41fd8b9a9e130b0c10c829e87c70f8c1ee808c8d9314cc364846e9c6f179c71b4f038baa16d41adc4eb06b53bfe358840a9dfb00540ae4ef382ae005a763c27f12fd373e6e786e09c13033c7634d87880213ac70446959f1e18d230dc6c31cb1075e34a861a83a716e40e98f790e52361c38086ed0aee074466241d383a61c0437186f70e76075c6624da98b72179c6d44ef187ee37f2771c5db1e421cea13cc35704f13b86185830916493b7622286b9110d2c761858b1c8cab0c2c1fb86cf0ca92c761848b1c9dab32f475b84b497270c2c2238b929da7111c1dd442787a221ea0eec22d0aed074e272857703a607742138cc49d0b08ac16b8e851d4a1bea768c5b918213b1e061843e9d8b199c3754d4b87aa1aa46a5475b8e2213943ad4ec189ce3af62e381610a013ade1e18cbc86c712b41b184829d5f0ef417d83769d5b0b0c10c83169d57103429b873c9d4f0c2c39e4da99b521cba752c1511ea93a8e2298dec9d3b)) (q (ReplayFast.packedGroup 6 0x2a434f40f5879603d20f3c2ad044a054c0f3504f86163654683469f9f2a0e721aac4491ebe1a7c1aa504d89c61aba825c0dd208139162dc8fba9aff0fe406e85eb1c8a1cd425c8d7ea0930f442be4e598ba63e042fe46d79cb21b5c7cf40ad815a00f2823c90308aa23f23e4c5d3094617f43e49045821e1912340c0dd07f20b3e3408dae812302441675043919604844c35041856a36ba819c30508a6184253bca7308aa29da802c3ff095630842e9810108793b6e08a86449db3063465f81f891572fec455894a99cf339c5fc4e858ea211fa6f1c42b0d9934be1828d2e885710ac080862a890b16b42d986d0874316b42d9814d1fb10d961d08484816b02d481941f586ca07d244ac48911290d761bd835c9ba302dc6e84d6d8a9e3dc2263c1ed09d90e462638390842702dc10940258a96009266fc2451ad90dc62a683708ea712343a940f7856203da66bc2ad1d091c9e2dd8726846f153411b4629855e18a20e9c5e703a533562448de299a3045c802434b99a2335c1a5834706863352668ccdf19a20d441a68cdc99a33b641a98cd099bf337c76d502f89c6112c8174d118bd63442211c30b08aa108a81fc4e31da614dc683503d8b863e1281dc5bf1f0940be81787aea07316ec39a5037a05e342a236c0dd08d940d62718ebca0670ee410f4c0f84ba303a818c2af0e5d3d3e2dc84e31e9e1aba817c53709e93bd6158872e9b8712346e14cdf99be3bd2816ce7507da135a815d0251e1e0a7a6e8c3b91ba140a62b4808c99fb15a404684af1f8133ee2dc85bb165d01460288cfd19f5409e0cc9025843605b27a5cf4b04d5408e06e8dae91ab23542fe50218b7617ac6888e6f1ef93e4e15e88d51c753e061598dae880f101c7914ee18bd609743864eab89560ffc2354e518e061b9475e4d199c9616bc68c4d8d861218425bccee1166a0c1c5bc43a787ee17043504001874e00022d3c4e30b8a169a226c44d09263e0230ec5e70c3935e67d2817f0745239e287889891ab0b7c10182dc91a7239c46a82a711a5239e15682a911cd334e15882af13f1269e15882ab13d91a2e0198f928c2316ec30843a181d203b408b847e86fb33541be8cd283bf0e8434589a680a3014467e8d7903be36324c8c061066d1a2e34583a1060a266a1d0c9910d150dde1d0848b06ee0012196c3af083a0cb2700c5d10bf9191675985fc83b337ec68a81d91c010eb61d68644826b043c09a8077058d38960d68e509be31cbc2cf84f49b930c2c755467f88a20c946e48f288a6b14d433f828e9aff0aac6bf4d539c4a37c40788d529a13029c0314679856a3c4433c82d6994b34240bd81731949407e10c81c4a03b11547c241e783ce13da80dc3d10ae940667f485f2a02f152c78c50158bc6111420745598a9a09142c844bd8ab212f2809c59d0b321cd269fc3c509b91a461158fbd0d2215da695c5491fed07560ea8d451a56074469f4cdf99ae0d3c66f433f89c60cfa808c0b71e793a8622583ba9cf308f41704e4b86d2076a055c0ab1f29042e08580ea9c8b17a4342c5bb1cf1087e10f868483ab075475081d91c9507560ef81d51c89084e109858704a9403e227845515a9401623a80ea8c9b0fb48058f408c27083480240bb8c26193405d500d843a05b245cc2eb1171402e1f6848d07e11a261d78688876f0edc26484b4a0130ddc1b9848b0901401e0a081e9038d37462c383f08da305340e6469b811201d41f8449b81363742172c41505ca126c368869aa00b07a412943a5823203021aec3a505ce0d72285c0af0a15400e0308338a00300b4057808c99d70bc400b450b831600f2218c50b0861335e6758cd706923b9a675c341068a33aa54dc5e715353ffe0d6875a9fcb15341208ff69af72be422a8ada915b10b421285b482d722b40b54cfd9af607640e88cfc9af733e40ea8d7a915b22b40d14f8393e627e422a8a02953717a42f58a9a9c7b0de418e4d3b85da0c62073c0e7184933d61578cf49a1338f40c08cb898670a9408a829e825704ac26e439181560e447c1486b855e0a9c4744853855a0abc46b484b86920d0466d472b82421caa3cbc24b03451d0e3a187968fd30a9c12e82b518651f963f2844b08aa21aa3f2c84b089e214a3eec3d109851eee1fb844b08151d0e3a187f50fca1f743dd804b835a012a3e8c049009a1fa2025c04f0092013402580571a7634241ac80dd0fa134461538d109aff0f2c3954cbb8b7235fa62bc60101b200fa629cfa31e211cc6024804d0e6118c662b863118a6074462c463183aa076464c407d80fa01ec01f82c6817b03442f2402b820602e420e802b0d3618c405e4c979c9e0eca300c04d0096180262bcc57192e077c65d4d7587fe121a689c1ff0402344c7f241f5880607d46ba847e9c33386439e483b837e20ec7fec1ff1ff702a40314ff782b607ea7fac1c31ea93fb61588f789f87127c26d405d9f8601727f5c3571e6d0ece3e0803e87130e2405583b307d93ebe7c784f49f57038403287c9057e0b047d7489b913621d275bc627140d1b261ac86c8838706fc0e1815c9c7f0af475b8fab19790a7614e80fb1c7d3eae7d58e469fc708fc1004fa98442189a69ec2bd05b919ae12d826a83c30aa40f044238bfe20e20a4c1491fc508be21185e284070f0c7d4417f8ba612cc2fe4175822e34f20b8c17502e2) (ReplayFast.packedGroup 6 0x134e07c84d30f2a04c44174795850220ac26988b70ec602140408073006600b42448fe9104a1234805888910c221141a585e90b760f3c18284d10f2a186470e80f31bd1134e1408763105603e40398033005a31bc2448825091a2224430884500c632643da839309a2134c1a54c99860a16ec2f4802d0562015c1c28dd906a6316a637c16f107e1dac3a0858b0be520be0b78031005a14bc4178ca4985f11743ef4c1d8e42182c80d49a3819e391a44dc3f71dc120fe00687d302b920be07c800d0be60b843fcc1f302b90dd61ba889a8f3700cc017883e86e7021400785490a9e0dca3a0c74102f61e6a3cac031005a060c3ca47f7868a388a3b5c0f9006200b4006865d0ed632923f9c34f18e51e2661b85630eee1e0c6f987888fdf0c2427190368fd7104c07c47e388c21f7e07c802f005a04c406a47d984c600a23e6c0f90102121c71d80e88edb123c2f947198bd21cba1ccc493190909be2f38718842b0a9c82041cd89c6268a07cc1cd04fe07341cc80f9088a020c040882b0f720b1c3ea82b5042a09bc1a287b3006200bc3b68da48f733d540a8886111520c24749840e8f5b0abc3d4c5bb1b2119263bd87bb0eed1146324845708a22122324c80d0896201a07cc02f005a035408f87a901f2128c32440f9839a09fc3d687a9073207340418073001e20ac43a876310c209f415783f708921e3c2058fcd0d761ed432080f900ae21144548319202e0c2412a882f1d751eb61cc81cd01060204018802f04c60b1c13f882b10ea21843ea8449056a39ec13a8dac8f5300bc01687ac842b00cc018802f04291dfe13a8e628edb09d47394399883e0e6429085231e7e13343b6845f0f8d1db679f841f0732148c29084cd010a01cc0198031005e1db4450845f08c221b41cd83f10f511db679f84611e7e107c1cc85230a4213341cd83d51a9615d438186e508be212442c85c91a191336042808300e6003c40e881908be11844068319100e0e6c19083f1092640fc40887ff1ec615c21cccf3f08be1db42b184cd07311db679f81cd0836117c2aa827d0731194632887cd100d0e663b787830ef61ddc1cc8788899b09f40e64215842a369a137c031005e00b4655827518dd07363ec81cd0fee02140418073006600c4017802d099a1db412b826f0efe0a043fc845f08c21f8c1cd83f106420f547bd879582ee32ca3bfc4cd0106073403982570eda1f640198031001e05ec0c18e67068a0c64732426f899a09ba3a0c02d0f3605cc393c177193109be13781cd1e7513a663283451ae5133601681cd09d21fac3ec8151006600bc3ef87b3061213ec37486b91ebe103c3f184450c920354266834a89d307340418073006200b40cc82551f9a16cc2d687eb0fb200cc01784e90fbe1114224843f0fc513a67aa87b90bd61f643a087df05563632137c1cd010601cc018802d0eda095c32e426d806200bc13982711b1507363bf87d904da1fbc140876d04de1ee412e8083006200bc00685550fe607342738fe50f2a06b4154853504e609c46c0426f9eaa05443ef87eb08ae0c242718d9509f109b613687d90efe00cc018802d0b860a043b6851f0a36067c0d084e902a2161c3f587f30e0e1114771426d8fb21dfc018802d0b7a09b43f785d50fc60a04228876d0a3e067c3f5855302a23b8c3f9426d84da174c3f1426d8fb20c943bf84510b7a00cc018802f04da30bc6c2826f0e4d09b63bf87d9064a1144019802f04ea09b460e87278fd61f7c271830907ee1c9a3bfc7d90ff2003c3bf85e30bc2147429187eb0fde1db43ef8319061200cc01881611cfa0c9422f87e2a10f16e46aa4f93857a393c7c947a78b821e9a840c4932101385e15482ab11c937561248e16882320f467784111ded35966ea82751ac9385e09682e08ec316c42d685b30ec2146a671c52f0a35212e15482ab11ad08662a182191c2d085e10b8484907b20f44258ce294f729ec52f83d114dd29ee1e683d514f51bfe37f8576a0b341642ba508597d606b4550505788ba04aa5eec66703c12e9e5ee8887174d061e09f818720ad420e0c880ad05c13be67768ef906823c1257acaf515fe124c577508187f611b2687ce4915e211245714047883a41ea020c041008e343a83fc225045a291a83ec5b90b762eca344c0430d1141ee83d8af10502260283dc27f04fa270a83cc3fb15ad365e16682d51b2d35fe1558d7ea0ef16d483ac403002d3fbe15782ab1fde258a838d07120e7275413e8b08a0e30a0413f8986a0df2c5415a8ab2a0db41b413e8281121941b6468827f117d41ae2258455137541a658a827d13b9419e4ee89610456263a832c181115d35066a0808b0d3d135e2fe84d9016a135a831c5e91aa93dd6225903a94b7296c5fd8bdb088e2efa63ecf0f0331318e562891f02422d6207fcf7519e503f607e8c7d01fe318a830c4c907d11b4e0df86d2a0bf335426d4b859352015c4674755877a1d5214cc115053203a25bacb2116ea0c245c2505d85ba0b84096821ea0b7256c4a9830912a141661bd853280530af414f4027804e00a46c55057807a01dc0b25055805a005a50fc45108ae287a829cdc71f2f09d474c49e38562278a24fc489093e120a086c119021a0b7c7cb4203840617f2828c0e901da020424581f51f191a7e05b83f087970b747df82e0873b12341f08591073a))) (q (q (ReplayFast.packedGroup 6 0x18d2007c37d18b5003600687e301010036040832109220e6c01680f9010a020c018800f001a3d2c1358f550b5a1e6c2f0807305be0b84110802f0fd608f41e98c37038a15c418c84cd04da0a643068d1904ea194401987c680e7020401680cf1e9500be0ff8081005a09ac2d685e100e606cc0408321092203e41108245005e09b6040802d04d60c84248879b07360dcc4328885109a0f54136863286e70204016826b064212443cd8f4b088a0e6c249884910e60fbc1ea826d8c2a1ada017cd6d005a09ac2d685b300e6003c01787cc83ff0204016826b0b5a178419084910f3616cc1cd8073001e1dbc4068741092620440d987cd1ada00be1b9875500c607fa016c0810fc63dbc017826d070e106420f880d1092020407c8031005a00343d9852310da05743bd8309048a1e4a20cc573010203e43e287ab0496394a1c3c80d07360214039887307e20f543c682750f6618321bac3451d0109b60408f6f005e203442487e3073602140398031001e003461b8f6b02ba0c64436851d0c9a1834184887304ea00ce1ea8e80805f02043f1839b06ea0c8424880f904da05440428033006200b4007800d092632f44d1841f07a61ecc1c3860d083a106426984cf186e1e242b1815d005e3ee40f983770ca21e2a017c033006200bc01687911b06060c65744d38bee03e4136808100e600346d885551f9216142bf815d03fa018c6b6887d109a37b444044cf81020dd407c841f0a520fae0c98588870f02043a287bd10320aac74e881f0aaa158c26643759e7e0202136c1a701030e1c040839b099e134c136877b089e17042ed871b0cd21922136c38704da0fac0c9858b0e72020426783748e73194c38d85b70e963d5439c458b87d603e411e8081099e0e1c1cd84550ca61c6c334868d08aa16dc26486330f463bd43a74081899e0e1c2db826d07d602043ef84450b16064c329871b0cd209ac7aa80e90b6622743af83ef0f7621923afc74b0e733eec3e1458b89a60e1c26787df088a1dec1d38776899f30bc1c3826d07d6134c07c84cf0eee08f40c9879f006600bc1358f550e9616cc2d687c30562170c21f85eb1c25133e1c3826d0736115426985c30bb61c6c2db83eb099e1dbc3a281931eaa3eec3de44cf870e0e6c22a85c30bb61c6c33480f907d634bc39c83d5099e092c11e875f0f620ac42648fd31149133e1cd838704da115426985c30bb61c6c3348d2f07d6162c3b983ef099d1ce61c3826d08aa134c2e185db0e461b7438d866907d612fc248879b04d60fbc0c9858b0f05133e7b8877c899316642d086a0870f0e1c22283eb01f2134c3c7823d04da064c7aa84cf0ec621844d385bb0e6a0fdc1fc88750fce22221c3c3eb01f2134c3c7823d0f6a09b40c98033005e1f7c3b182b104d63d542d985ad10c21f5421f85eb06ea1ea443a426d84da22a41c38445099220aa267c0f90bd6268c3ea44c987d603e4269878f047a1ed43b182b10f721f542f58d8d10c10e1e07c84d304da1e3c01683eb0496021401987df10561a7c383426d806600b4007826d0fbe0e6c3b583191d3e0e1a136c44504da0e1e1f584d301f200c4016876f0e8a08f40cf879902a20ac4434881884db0e1c22e83eb09a613243bb873904da133c1358f550f361da424882ab0d021f9c3be44cf870e0fac22e84c9099d1e0e3be8f710ee5133e1f580f9010a01cc019802d001e00340ae8319048a193420844c981f20214019802d001e092c34f831908210e1e22280f907d608842698081006600b40078463134603a43c1824b0632194c38d87210cd2182c1c3880710ba20f42be4387888a02140398033005a0fbc3ca8411107a21c426784c907da0e1c2be848311091e563dd880c8f071ddc3bd87390ed21b6e1fb8451855617ac81c43eb81f23d841cd83eb01f211441e2808500e61b6c454886107e220ac22984130cb2047c44146db9ca60e6c07c83c5010a01cc1f884130a3e047c3b586db09851dae22c8455100d1b6e36d868d0db219a479485db103a228442c859d1bb50fae07c8451078a134c3c787a507361dbc3d083eb08b23dc417087770efa047c1fc84c30db219a46ed87828c1b00cc017802d109e31c43f98dba88a300cc01687950ed61e941cd84630f961144403860d10191dae617879509a600c4016839b0ed61dbc403819908aa05443d988190b86176c2118ee30e361ffc40f86691ec62804408476b806600b43b547cb8f660d2a3d2cf6101f11e56019802d10561dae3d9834b01f2162606782e089a703e4019802d050220ac2c482e109a61ecc067834a89a70a0407c858905c2047c269839b10560f143d2888910c20fe422984c30db219a46ed88a88b1305bc3fc85890b1e1daa2c4c281105600cc01888250b1205ec3e5458989a60e6c140882b0f2a20941e6884510c2114c3b1848b0b1203e43fc8245112600c4016882f196a320462a80f1019e322a417c02f005a05cc417827518cd20be07c87f9048a05bc006815c904b03e43fc824502de00c4016800d104a32cc0b9815d194120960b78031001a06040bd815d1c711fe6269839b050220ac0b7808500e600c41f888b707aa1fe40bd852f1d2d1fe6140882b116e134c1cd83d502de01cc04283f1005a14bc677479582de00c401687950cba1d0441f852e8f2b05bc018802d001a17cc2c587f91949) (ReplayFast.packedGroup 6 0x15245034103861629c4535829d205e203c53186e90ba63b7421c40e58106040c12780071636297c58b8a0507f20aa479f8445162e33ec0148734800f158c127802901ca158c2988cfb07320fcc5308b35140e0aa41518ab7001a0aa4598880b0b9600a439487111f461b9c31a815104d6096c13288d5056640942e38291000e11a418d43f386160fca20ccb6709c600a4683825d0b8e3e3a1f9c0291e7e111444386b70d6a1b9c4078a6b14220aa4397428b85160f2c1e9c1a71bb10f2e15482a713dd0a2e4f08a49055a0a2a1ccc5cb19f629a45078b61055200a438986dd0bc63dbc3558445167a0e645a94391801a172c20f8fad1baa14a21c3c00d1f5a09241e542a380521c12145c029210e29aa081c0830ac633ec014824f02062c6c5938a5f162e281458f8b2107f20aa427185bf04ba3c8a081c24f0ac60c7401480e5001a33ec014852502060a2c530880b166e2cc450382a90e221b9c3f886351326054413585ad04fe15a455b88d51baa3e92145c30b1d5200c46f5829d051617ec767429d861629c453585bf084640bc53384a314c5040e006802914d2206c5978a0f16c62d7415485bf1eea40ec80e8b3d088a2d4c2e984a309ad03ee153908681cb29945a48b2b1696282c78e82a9210d020e29d85f280633bbc77284671bd500a6018808301ca172c07d8029197a0c5c61284750fa60a7207dc0e5006200a40818cbd04c6309407d8431083d040e08180e50052172c0188ead1fbd040e151810284db09b473442a381ca172c018826300520a8414f82a305390d7e22f8c2286bb122c1b48e4b1c22120a081c0e5005232f2072c0830bce03945b68103088a3d446c983218912174c0ff41038bce039459985e709922db2072c0830bce17ac2f48321070e12ac257846310de0f4c245847508e60c746138c4b188e03041738c1f0172040c072863b0d4e0d741af8c4d06fe0e4460d43d38642020c1c384ab10de0f4a1cdcb371d8a2d8a1c3c32107360e1c437439b8642158c2aa839a87a7189419084630ac61494627439b8a4a313c23183878ba600a42fe437d801a41d437a801686e7122425085af0a7a11fa190c083091200c42f980290a760c5a050c00d014107fe00684a11876135a014c0310566179c2fb802903fe09fc13e8b6d133e178438e82630a462d5c48e8fcd16d604843488a1283ff00a42fb8031010607fc13f827d04c6180413581b3134107fe01885f70bc215542b180830a52098c30081fe845f003479240298bee00a401880830bce2b0c1178ac70ac62b0438e8f6f157a2ae455f8ab7207e01cc55a422f8fb60a044bd826303ff09ac0d9c00d02ae3bcc2779076810700342f481b3168e00a455d85e7169a204c01885630ad615542b48b4b169e020c5a881ff05660b1404685e90bce2d3401881c1132e08bc5058549037e08fc7fb422f8bd21a44090891483ff07fc190822f022e309401843218bd2179c5a680310b6214fc14f426d8e2a1c02117c1b31daa07fc2fa826d045e35f2136c263006107fe2f48cbd01062d420e0c59f045a1bfc75e41b38bd2020c38e8b5082ab09f44cb40838bd200a4040c27f157500a601885e70bd2020404184a1094e00a45a64083801a00c40418f931c8e16b40858f588107020401884ad010600a600682bd1c9e3e4c69e8e470b5a19b40e080288107020425584910062179c2cc8b5701062db4710870f07e5020e0068031057a393c71f408180620af43fd8031057a380463a8f0f1cba30e40898cbd10de118c61f8c3504f6307a018c5990bd617a4532808114ce12242508155023e1364222808314e2176c390860b1f420f142f3803114d9020e00685eb010629242f48a650102299c2508155023e3e842f38a6d0f7e172c7e88fc719f900c62aa803082bf156c53540818bd6179c53685550bd6179c53680810a8e17a47b88a64810317ac0404155801a17ac0418a490bce29b42f48a650f7e055453885cb0ad2057c0d98cbd1f820b040ff8a67064204b4136432189160da4189c0e9090509b62f583e914f630b20ffc5eb02aa1c7453841b3801a057c2f485eb14ca020c52485e714da055453885cb0ad21efc25084af14ce06cc34f826d040615ac616808d14f602a40ff426d801a17ac7d282d9015230b453d81ff86d2151c4334081810229820d9c00d0bd617a453284af010629242f38a6d0ad21efc2b585fb011a04b42f5808305b629220afc5eb0bce155453641558bd6179c53685550bd6179c53685e914ca05540d98a6302be02142278a6682bf16642f58a6f14d2176c390860b0de617b443481510bce29b42eb859f0ac615dc535852504423af4280896502be066a0d9c5d30956401421585630d99055600685d70bd6020c52485e714da17a453287bf0912122c53383e914f63afc6268c2d08c604b42e985691f5903e625084d8810b1224222900514c6112c53040838bd629842f580830b960212041c5eb0106299c38e8084810717ac041844508aa178c538408584fe29c2041c5eb0bce29b42f48a65010627846b685550101020e2f585e714da17a453285550102122c2f588e90242179c53685e914ca29bc04081f501060f1418c8f628107130c3848f12810317ac53484b714be29ec1f4831d06163112039c48b0cb500ce255843c806315d4537402f8bd23c9a016c31302aa)) (q (ReplayFast.packedGroup 6 0x2c84153825d00110a26003828916562cbc2aa8b3314c2106c55b42e587f63dbc59442918ab62cc2146c25d0b8e1bc437c85328513002c0038cfb051a1554143828906162d341f98aba85130c2c01483f905162b0c153828916ca377c2ef4289854e0a22143c28714c90a362ad8a69157e2d245ae855516be139c1ac82a700521d32130cf6f1679002e0038cfb05222c6c52f8b1700162ad42ad825d07f22c7c5938b2109c616fc2aa8b2304bf00a437886070df21b84662873b034a06b40a88cdf1409002e58d8a5f0ab62c9c15383f9163e20043fe80291642138c2df855516463a7460887130e520c6c1468f8500460c0c36586d504c2097c225800b08e213fc34e82e88523001c14882e50ab60be2180c25d0b861bc217cc00d05f20c044098b2b16a23c745a585bf205e108c59c8b470abe35e425183e70266117426e430185f233ec2aa846f166e2cc42df8b3309ca0d64402880907223cdc180830d0df21b7c372863509fe140409b844107f60ff4005869d06560ebc36480dd12211106014844088df11bc1458b6c895b171c378447584ba181a237c3f905160c2c014846f16c910ae271825d085511be27185bf04ba3eba17cccfb16922cbc2aa8b5f05f2156c5ae44698d1a194a17cc3f916c6139c2df82f887a73b8441c42f986b200a429984410df10b96148800719f60b945a48b2b1e3a2aec153855518222d32172c291000e0b9417c84670ab60c2c67d83d3054e0c2c1c880291aaa2d92233cb37083309fc55b42f98aaa001a172c291000e33ec0148b2f16c62afc1fc82a70aaa2d7c1ac8e370ab62d742df84e71faa3522148c00714d229845328555050f0a2c536410984fe2922003ccfb000e0a1c1488b1b16462c5c58f83f9021200a474e81511e96111439a41098522042452f4291800e0a1c172829116562d342728f3f088a413a148c2e505f20a4420c444184ba1bc220cc35919750a4617282f90516001c081829085f30b94003828705222ccc6ee83f905f200a40d3873285f30aac48e42e5800e0a4467d82f9165d0a465368a6905222982143c00719f600a41728b1b164e297c5918b17163e0fe408487291f460a1c59084190b860a3220cc0290d0a12447c08e00850f16fc143428d89ca00a4791828d0eb50b9600382e5165629845998b2f06b2106220dc359054e32ea20cc10319750b9667d800705ca0be4185841919f6001c17282f90882106c23383f906163044006830b005220845b68733088a35844468d9288cf0aac18583911239110667d8029054e1c44373830b0e7a09fc5b6441b86160f4a17ccb4916be0fe426682f91c6d10665a6847518210fce1538c1087a72b0c1c8c3590c410be606e891885cb29b4534829194ca0a2e1ac830b0c4103962b4839081073e8c8204031854e0aac47c400781da158c0188007088100be3f88a04800f00c417c8007166a33ec1e94007805e16bc01880e5000e17c42a1804d0ad20be41fa8cfb0522106404182e50835020e18582f90052020c1f9828a81072d2c07d8aba800f00bc01880e50106001a17cca6908ce2982018c563005e16cc67d80290062297c58f8b21021211a2018c525005e33ec01882f9165e2cc408185b3005211a638886e70c3e18d217cc02f0a4a00c418e8cfb05f2039423442f9801a16ac014881b16c62d742df84cd1eea40ec80e8b3d088a2d4c20080e109460114446843b053b04643224031863a29a45308a6506160a7401880e58ad20be2017c563005e0394220ca5f162e2c6c1fc8cfb02122c7c59080290e221b9c31a8151087b10f47a540e5805e33ec0728b3514c20f4e08180290e22182c38e901b165903960178cfb0882119c0728b4f07f21062072c02f08820c2c0728b4b101e1ba435c8f3f088a1ebc22f8b3881cb00bc22080e505170c2c1e9428980523552072c0e5005e1104233830b063a0fcc02783bd051614a41448dea85170c2c23782e505150fce185831d19f60fcc23785290bca00c42229061098a221c77586b707a21b9c4078b5488df33ec23382a707f20c2c2378f3f047a0b84268848e88df00a456084e31f9a096c215446786162994535880f0dd21ae40d38886888300bc5348cfb05210b9600685cb11aa3eb412482e11f7e123a148c4cd16c2172c01482910d562d4a148c3d1182900be2b18029005e2c6c5938a5f162e2c7c59083f90b7e0424143c25d06350426155890e805f14940728cfb005200bc5958a61165e2cdc598828706ae1104081903b210e1ca43618fa3091e244425b80dd08e211bc6f785a5075e0b940848290850f2cd459580290206421c48880dd1bea0dec60a410385562442017c525063a33ec014846706ae1104017830b1bd612b41fc830b050e040a017ccfb00522d245348b6316ba0fe4266903b1eea00bc2228b3d092222c2266c2ab1231119e292831d19f611a423344c381ba247a234c30b005211a4256ca651696421c23ac2ab122911a61858deb07f200c414e828781ba246c01484e3101e421c3708029050e171c3034467801a14940148b4914d2206c5b18b5d04fe2afc2338919055640ec7ba8445111a2cf2233cb6107d22d4c1e884551e0237dc79484670e461b74642443d888a40e2215c5c71f5d0e665348a7114ce0a8e2e1842281cb0a8c07242898512150475442a38a7217ca127c2a90be6) (ReplayFast.packedGroup 6 0x282a144c41f0a3a405c1448b5512360aac1fe868085130fe42e58db10052138c1d7841b0512138c014825d0b8e1ab437387f10522235a20dc29110950ebe01488c105560a2606e825d0b8e133a0aac0e500ca020c5348a650ab629ac2e58db112ca3cfc222829113c21fc437486b907dd020e67d8155165629840418ab682ab0a2403280e519f60ebc018815487fb3dbc2498b3e82ab36fc2ad83fd02aa2aea1fec02907f20ff420d8ac112f607c6271825d0b8e05840f8441b883609f44ce441b87f200a4271841b01ba09742e38fa720810ebe5248dbf075d057e2e58cbd208a370a032c0e5005212b40328a61165e281c08185551ffe2cca032c00d00ca001c072854b02be11a4437855f0a02115441684d28a030034234886f0abe152c40b84d39af20f94126812d0b22156c209852a88d311141f0848d1f6d057e25680e519f600a40af884b08d22d44397868d1e52156c5a5446999f60394256815f08d22d8c50b892101ba09742aa8b6d09ca1cb2268c5c3098700a47c24469909600a4234872e82bf29c44f088e90562057a256c0e500ca0a4600687c1199a0e4c160812d07450a366748b528513039480b800682bf00a4397868d1e52057a072ccfb05120a440728a61001a040c4058b2b0b9600a446a82b30519039614882890b96001c0728b4f14de12b450a82a91ede1aac5a18b59092600345378829169e23541598681123d12b600688290b96153c78c891f16b20aac7b78b4311aa124c1598680887b003422d8faa88573eac59e40e5801a33ec1448291087a12b42e58029007e235415984c31ede212c0728a0b167209741fb85c909a20c6c5a68563169503961fc842b0ac60392215c84b0855134627281ad0a69133e378867d1b5d10ae014842b11ae074c48e44c38b961aac16744ad94ca0fe44f080291e7e1114474846d856240e2220cf6f167110f667d800705120a4421e854f1e3200a41678441122a2d1c15587130d723dbc3198b38888333ec1fc8441055600a4215444187f23cfc222841f19f600a412e8f6f07a6244c29485c907de1ac4303856309ca2472167c00d0b962d2440d84cd12322d4c1fc88d501ba0acc167849304c110f62a78f1914ce29941fc88e900523cfc2228f6f14c640e4079c49307de18e435880f30c350f4e11e858885230a4455b8a61165633ec041c1030052244439480dd01050a46144800719f60a441e9442b81ba1ca42368fa308790a46148842b169e2aec505822b056a2454688871d02422d1a174c2e90e7510ae018802907f210ac2208ac5142a09743f48b6b123e0374820867d0ac62d9c27184ac88df2dac2b18b6688830fe401880290e523e8c22080310052235c38288f8885700c40148b61157e1c145074291806200a42a78f1905222aec48a8b4702421ca47d182b51e2234440d2827d04423fdc4cb429187f200c4014872905223e8c215844181ba11b421ece6f1b5d10ae47c841b84fa23021fecabf12322d4c06e8f3f088a117c36b849316790f4e5328a6f149200a443583f907a60fce38289e087a721ac0148291075f09f44b2429182b610f2144c06505120a44595432b8dbe168c27b429194c2040c67d82910566003459b880b0b8600a47c288d50ba61fec4374291820600a4146cc0f12210a26032800705120a341488b5106020fe467d8029075e2d6c38985ef0d961a0c49080dd08da1d1c6d7849106562d121d7ccfb075e285c180848d0be6151c5b684e5035a0f4c15987fa87a7097429a43af860200a42a78f1912422d6c06e86850bde124424986831cb22d12195c5d318310c061558920852333ec003806505120a44146802906562d3c1fc825d075e3c642a3854f16d6285427281ad060219f42618294875f170c014901d16b10cae19585c307a6282c1d7854703a62d321d7c5c300520eba1e9c0290a9e0ebe78c901d168d0cae00683af00521cbc1fc803f0b860c0480e8f8509ca111419585f10a8e2d5c7d58d92875f153c195cf1900521cbc1fc825d0b860c0418d901d09ca0c365aa856316ad0a460038289051a0aac48a800707f233ec148884b0b860aac2a78f19123a245c272845507a50a461fc82ab0a8e3c6448b85c308aa176c38d8ee109c6158c48d428d94de29c453283f9052229b414681d313c10a362e1854f05190a462e18547051b3c6475f86a08513001c67d8a6916c62d8426680098b860022084c5c3203901960328466810309fc59b4065810233ec032810900622b1c01485ef0d06410406e8920821301940188cfb0212002c1fc802904fe2b0c27283010e5d0a1e3058fa90aed0426084808181022d42084ccfb0016019408482870ac62b02143c27f04bf158c5b4410987f200a4271825d0b8e00c47914065821229c2005cd6b157d0026014901d1f0a30545a9844508960f1424680651679001e67d8007001600242aa828716462c6c52f8b17163e0fe412f8f6d1641097e12e84e50b8e097a143c00b000e155467d82871656298459982e506b200a41448290850f002c003855519f60a34143830d169a13942e58db1132e0c2c7b68b4b101e1b8436a8ebc861b0c2c14583f9005210ac7b68b64851b172c0148b4914d22d7c1fc83591b720a26273828c8013001c67d82891636297c58b8ab50aaa002459142f98fe2054c11282e997ba1baa004c3f90ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x119467d8029156e0c0439786df020e2ccc39e8e9d004610ac69c81ad06220272083c0290ac62cc484382ff1ec6041c34d80e906c500b60038009049e00b407b848b1e82020c42581f519f600a40068f3f083e0c7c22285cb0e6a005c7c683f5028609aa083c54706d2122c1cf8f6281f7035c61040f798760eba016c24f06f20024041800719f600a40188301005a209c4118ac516b2318c48f8d6d142a3fb439485ef0d1e3cfc7d18641088a21ec8108f7d0452088c24883a9197a0f64159810701ee0a4a016c24f01060024018800719f600a420f802d157e17bc38886670dce35b44f780fb12f61484560908703a60bfc56180ab9ec602ac0b140fb82a6395c74e84f7034a2b0c2708e4a805b020c0188cfb00521c1467d80070012093c041803106023cfc20f81af07761114186802911ae0484810822d12a2148450880fb06060c3c01643bb80521c14506430d96a624645078121045640820d7c24f1ada001a035c4e30b8a1a52016c2ff19f600a438886e70e521bb47bc870106f2119460a87050aee0f141168f6320b6284c290875b00d628440d786a50c9e1a5c016424f849e2cd41808b2d162e39dc0418cfb0052040c60a424f80123dbc1de80090602172c0418cfb0052178c222824f163209741fb85c9121e0aac791831b09ca2c842b18b22849f093c5a183991675093e18583f7077637f435b86e7049e203c1cc830c877b0c040418cfb16c22c7c5a983d116c200a42668c1486031c74004424f9bfa203c23740a3963a30445ab40098106001c67d80290012028c245824f166e2dbc18083bd092212842558b5b10de2d141fb8f790e661b6417f84bf078a3d8c5b68f4103a6285a1decb6f04ba0c0459b848b00523d0450b83bd168a0fdc2e4831b16d2074c2b18b6c877b122c1ff8eab08fe2db41ab81ad0139093e0518083000e093c59a83bd094212ac6ae8b430b82130c1548d6d14290ef621e824f166a028c0048083000e00a42e183bd16b24074155891e877b003412e88290ea60ef45b3841909c60f747e0864d0b56285444e846b01ae1cb45b5443d849e09fc562424f81460024041800719f6093c21e8491095621bc26882a9020611a42e182a90bb61c6c39185ff0dba0bfc25f83c51ec635b45098a0909ca226a21ec48b087a13442e182a90bb61c6c37b848b1ada01cc50984e51dc20fd47f5847e88d335b4506445b84fe3d9a21ec445200a21ba127c00d0012001c051848b094230ec127875308320f746ab8fc10e021c0c2d585bd0ba61bdc346846b08fe176c1ab8f371b2510660988fa0849f093c20c442b9ada281a127c0070146122c127844503fe174c172c27f1c91093e00380830146093c67d80291f0a167439a424f9ada0f2a051c00d000e028c215880b166a2c5c59b824f165a0b94222886f0ba612ac61183c11f823754140899285cb170c172424f88562cdc59a8009162e020c003802909120a4422285c31f0a176c390860b0e361bdc1278b3309ca416470c442b801a028c18e8009000e10f41f4842b105a2c9c5b7839b16b60f44220845b1dce21bc2e984ab18463ba41e084b91f8204b470e445b801a20b423185d309560cfc5b4856d1baa3f02220c52f1dd510ae21e8009010633ec014842b08aa2c742208c11210e35842b18b5488831154155891688571344155842a887b001c1488445001233ec21e84d1164e0e6c01487330e5e168c36f8d06852312242508290887b001c051800901060aac490800d091230ec215844508963eac489442b921e0556185815500c9028e0518466852307fc81685ab1129028e00482910836028c5928b6f16b235740f840a381060a9c0038cfb00521cbc39486b51f4609fc593839b16b6028c7698357168a0ffc255848701ae410220dcab5158e3d9c1fec1f115790a460038009010633ec0188291010633ec014839b158e03ec3978b690dbe158c1f9c73d16d90a4624480290e5e1ad413f8ab51d42170c55c8065088a1f22004c083052213345b08b63165e33ec00443bd801a17442b68fc085232cbc58f8b6316c2170c1488b53051a0b9660e85da852335ac55f8b2f16c6001c24482910b86020c01484cd1f090a46006881b088a112c21540e5830632b2041ca6901ca020c00382910512297a148ca61034e375c3778dbf12ca156c81a8a6a81cb020c534800714de0a4453082e501ca297a1d7c00d0b96128465e875305823f041de80e9093d0b962e582e514ce340c1ccc30b0bfe1c0480d42e58616172c3df8489087a07fc531844507ee1ebc35b86e7101e29ac2b18dfd14d90a46537800719f60a440148a4910d635b41f942cf88c207fa148ca6f149229a40418a61000e297c1488a67034e0c2c2ff86d90e02412416a87dc8523297c1858a490b9600a424481ff088a116c53183f710d61cca0a5cdbd0c89020e003814b01060a262a58f7083e30c2c21181558b36167436784f4829729a40038a6f010603966b6807313c2074c536408394c2001c0418a5e810b0f44773408394e229a41cc85c3010a01966eb8838800f33ec01480e500ca172c6d8855b02aa001c5958b2f13262cc417281f0800f055400380e500ca020c67d814a82ab0554530414ba02e0b3c006841f0a3a172c6d8814b11aa0acc1448997169609742e3829107ee1102148c4e300521ab437387f10522) (q (ReplayFast.packedGroup 6 0x1c74004800701022afc56390170fb62ad4185800b157240bc2ad8ac0801700340054081810200240038031202e09fc1cd8b4507ee103435b86e70aaa0fca040c00912320abc040400b8946038422e82c507460f9c005408196c6001c67d802900622cf40f8872e80630034131855f0946038422e8561058a3d0c31f800b825e1372004c00719f600a40048b35156e002c5968911055e020460a8e77162e00a415785ef0cce3de4347812119ae3cfc503844508be35b47be8b2909262caa005c0090e3a119a004ccfb001200c455f8ac500162af447c80291e7e111422f839915722ad41fb8735035e03cc6b68aba806300240038cfb005200c479f8f55088a0544042800700123d540a8841f1e7e117c222803104c6002c67d8029122e244c1fb86330e6a1adc0d786e71f9a1cec294856312390216157903106561cd2041c263058a05d465e4031801600247b78919055e2d4c67d80290eba2cf2016c4ef1cfd002e38e8009800e00c40058085158e3d9c0168007010a002c0188f67158e020c00485c30bb61c6c371810315863a9439d410384c606bc75581bf08f2028e61980ea810b002c0418031000e33ec014827f12422d6c1578e430d1e0abc0148b6f0bde199c090826319ae285c2a78d9d037e088c5b64083806233ec041841b19f600c41f4831d000e00a413f8b6f164e0e6c4908b5b07a20e142208fb3142d020e14680848063003400485d30052128c018848d01062b1c3ed84d70b8611141498f8481070034018848d0012128c2e9827f105a117426b4031801a002400380e1058a0b0c25180310522020c55f8ac50fb62ad455d830b07222b0c2b185691582023419f812f1a7d020e014827f16c60e6c490825f014500c622e8008805b3a94434400980520024016886f0062122c08f8083158e24845ad8b51055e390c09086d910fd020e1d3811e805b002467d80290912123401680831572244c58c815f055e0c2c2b18d55167d020e004848d091200b467d80290106040c563839b1242097e157908704bd00b667d8b63157e2cf448c8b49055e07c438c4009805a21bc004811f968a047c55c4009805a21bc67d802907ee098456380091241098667d8261005207c439782939e8206ba130c02d0063118c4378cfb0062021420d8083023f244c15784d0810b00a45b08abf16a6246458f8121055e109a018c3e9063a2dbc593839b010a2d6a016c00719f600b4018865b023e2ae44898b41055e088e7528e9c823f00341fb802904c618047a081af0e5e3de42f7868f0cce07c45b78ac7142e335c08f8f090e6a111426c84df09520f8a0f8c3f70896105a0d7c85311f20ac44f74163894211aa018c02d19f600c4081815f9572244c58c8b41055e36aa081ccfb0146020e2258082814733ec563839b16da24841578c1081070fdc2e0841700ca00a455a9031121d00c60168031052211140418b4502aa2c62041c0310522111401683f70be615240414031805a158c2f985490146040c59c8ab916320c2c018410387ee112c04140a399f62d44563839b16d2214c831408381062c9c55a885309a1020e014830b0e66214c0aa8ac6806317cc67d85630a922cfc50482ad20c500b667d802916c62afc59e83f70896008e48c8009882e40c2003c0090046001c2af83b3001a172c0d78fac800f001c55b8023001236fc13e8992800f00240038023005a122c01883ff0956155465e824f090e0bcc1af4031800e00b42458163010600c40048cfb0aaa0a4c67d800701060024011803102c600b42448555014633ec0f8402d8012001c0818163010600c40048007004633ec016815f1b7e028c1308f6d04462ae45a08995167e0be46b68a0884c333ec00380830012008c0188163005a057c0518dbf1eda0984149cb191b562d02144cdfd1585098622383f719f600a439787330dbe0c2c0ef8b750fe21f4c50240a39b7e2af45ab80a30ab62d544cc82f908d1057e2e5855f094217f4127815f0451093e08a80e88453128444e8f650905058e01182610046001c67d808302c62d4c111c03103e300a43ae41638b961224167410798a61ca2081c4ab0ab6040a011c00700120a2400680090106001c67d80290046202c597846712220aac08387110aaa2ccc0b185d30956157c7e0855b049a040c3ad85f1035a3ada083c00d101612840834163966e00a4594886f1e5d008e0068009000e008c0b185d3095630c42af8fc1035f093482e416382c600b40418cfb10de06bc0f884d1164e2d147788b6c83e300a41558921121e244c48e83f71d42170427284750d6106be0148b6312321e9c59e4163801a008c0048007094230ec083c48908320f9c1ef8fa51f8216ac2b08587113a11fc33782da804700240418023001600b4018855b020d050e1798486820f00a467d872f0d1a050c22d8106828733ec1cd8c1116d9041e7948b2103e22d5204ec09d156900b62aa800880470024041800719f6128424485550ab6040c3e980230059040e2e98de32009008e2aa8022805b0f2c0148b5f16ba0f245074023879600b401140f7861640ba016c0290e5e1ca435a8fa3005a2ad4563809d9d422ae2016c84116462db47508b40804727bc13f8a168013020c0038009049e122c0168b35165e040c0118f4101ee281c08381d31665008e0168b35165e093c0418103000e) (ReplayFast.packedGroup 6 0x23f2320c64111f60ac44f84641855a0abc46c46398c7227fc15889088c730ab415788e08bff0364032863c81b3036452582ab11f517d62fa8a59055624222fac2af054e23ca06cc2af054e23aa029c63900a6159c2a78f191f6617fa029c6391f9a16b47d985f501b208f41d482e1042e342402945f58c723f347d985f50bfe183622e80e109463acc08c88508beb18e47d9860d0bae001c43785f48c1b18e47e685ad1f6613442eb80070c1a09fc687405f8a9e017c7f1463f85fa16ac28d43899dde3bec1a28cf2831f147c76c8513031e0bf41c4834a89a316cc268889c8c77068c1d080a500a518e62ad85c08c5f166c7c244b186120c1c539437b89620dea2e0c5d10b82315c6ea861b8ada0032306ca9b207917062e8860d0c02098c2e0822f1eaa00542758f5d079203aa306c60d0c3618ae172903c8c3709fc23a460d87fa183462b86158ada0dea1fec60107f918362e885ff0ada128c070845d0c8a01f41dd80752016415a2ffc00708b617d681e85eb0b32179c20d85db1a662a222f6c263013d177e7218ad484bf0b14161825e8b830b140ba8e008b7f41e456a45af89423e842d2d0450bf9168e17c822e8b3709fc78644b9897222f4158894c8b17162c47882b113c9162e15482ab11bd15fe51182b1125515be2b788f1055e29522b8c57111ea0aa4471457185560ac44f545678a9e159a2b7c2a7055624121bdc5d306f5159e0ad823d1f663f341d081fa8acb04c43fd85419a46046406a453f84fe0a044c644cd8046133229ec5d103fd14ee2f387a88a7324ac3dd8934872f0e5c0704535823217f20cec0a503391066131841882d705ac0d0446588ca0ab415389e6899f17ac2f3897482ff0b140bf446988d2133c4824533898622fc15688ba870b3d5413183848a6309fc57d452184fe2baa080c3ff0c5611fc08082f30875142608e8119087514061318f55050a0a7a26fc1211a211366140827f12c5135e09480d48907122424144d384ba06b406e829489a3128414c85fc899f0ac44fd445b8bae116a266c5eb0bce2aba261c2b1055e253a25ec087057636ca25cc2ab055222ea256c3051711127e56d8457157d01be15d806f051b04b4146449786660be2105c4a109120ef4105847e890716bc2508e8488f322fc4b180dd130511d62f585e714b10416255810488e33e644af446f9f8a136a0f8c2df09b207c426f443da0d610f2236c1e1056f0adc35b446b93ee0ac4480444f94fe113c54140b58ab202d46664469855a0abc46f44678bd61cca232c9fd0552295a21ac8d3086a0aac15889de883717ac20d4441855e23ba21ec9ad089e26ba21ac2af11a504be097821e8777128c1dd41ff891207fa215c56f0ada0232213c4030869106e2f38aa68833047c13543cb84fe0f2a20bc3f708d90ff6131826b07e7055c1f3c3a3073d04ce099824905c10f8e11e8f6087bf15942b3808c870f09740d683868397124c363414d829a072a1ecc0610a110ebe25a8644870f0d641fd80dd1ad211c21c2c0eb1eb9081e2e8820687031b843768cc486f73754006435f8ba20d6c2da43118b9617ec7ef80871da908ce119823f01190a266de84da8297052c26d423b89620232101c2d90405003e00787cf06f60e0462f420d80fa0c42103c56d070d05062e58fd101021912081c1190885020604485708013157c1c24007800e0024011c2bd1c9e098c3ec826b1a7a391c0f48141041a04a409683af038d00260118ab702062cbc0048cfb1b7e264c48882af0102107c377851d206a2cc20f3c4e300ae079a081c02308cd02060148f788047040c0d38023001233ec0148081040e122c55d83f90e6a008c04080090206001c103848b0106172c2b087db035e157c11d808c8103008c55f8029156a0c2c04081af0c2102060118ab5000e00240408abf02060d7c55c855507ee0a22081c02301023d9c5638abf0012001c67d83fd156a152c2f9848b1576040c1e5c28112f5040e1fc80291f6606bc39a40238206069c00380090206172c2b086010106008c103848b0abe023411d81af040e122c6df8cfb00521cbc35a827d07de265a11dc3e50c02098c11d805f0da63abc04f8004805f3abc0024023810200240818dbf000e33ec014802307960d7c0d7872f0dbe156c308830b03be00bc5ba435f8abe020c30082630b9615343e9823b0ab6123c255855507fe32f46be87511aea0a6c0fd815909e601841af43cb9b7e09f44cd40238206172c004800719f600a401183cb0e5e1b7c35a85e11eaa405428e8151061618d45ba43cb855e1554489890f1de22472011ccfb00522cf41fb8022801b00347d643c9801a41da1dec00d20e90eee00684d6876300347bb4203801a080a1d7c00d205102d600680b48753003446a43a3801a32321adc00d06b50e7e0068f028723003425e4385801a35e21b1c00d19d5087e006821e865700347e04235801a08d2188c00d1f490c3e006888c861b00344484303801a0e8a180c00d1a8501be006806e85f300347c642cf801a0f8a149c00d1e850a360068dc084c30034779425f801a18fa11dc00d0761088e006862e83e3003424b415f801a08ea08fc00d1e690236006808c802f003400b410381020024003827f16b62484157826319f600a408185551eaa3d7406b80f48207001c7d9827d13410216090887e8103))) (q (q (ReplayFast.packedGroup 6 0x2f245d48bf10fde2faa23ec3d5088215f449f892f0d521c0223ac3d517922ea45f5846b86123a4c685442f8cd2124c217444187aa15f43808669088218cc5d78e4500462a22220cb970d522f3a203c3bf05f90e1646682ab12e90d56728901a8547138c8274287864a0d5211bc23715b509e6572844b15ad08de2258ae882ff164c7c2413d95960c2c56c4101890a018c11b40318e7e001a012c27f004a2c1408080310b862b7c24687f5027a2bb422e820c827b0fdc22586a08063009401885c315fa2b7c31c813c8203009456785c315be3d5c03240f98e361a34371863a806300c42a78f1904fe00942e18afd020203e423a901d15bd03e601280f8827b1154264901c820317d407ccfb31a6100c613f803080f7122407c403387fe174c0194031804a2b3c5828adf06160a044c586511f662c2c23a85f5210d009613f80250062170c03d845d091a040413c87ed041904063f0820c80f701ec08085c3086a179c2eb8f671f090406012803100f6170c1318101050209ac0a8817f0bae04f20bfc5d304c63d743008651057a1d5c7848fdf058a03ac082c48b0209040603d8025020200c209ed06d20e225fc4c284c3027904062a5817f0be6122c1c2407b8062153c78c85e70b86175c03d8d7b08823e1203dc03100f6153c08085c304f311f400341018bce16dc56d8ae105020a8c04ec2870e2101ee01885c30502175c03d8e550bb6167438d87ed20e219a47d983ef0b46010c579407b8bce16dc56d82a312fe189c388403184fe009413c8031013a101c03d84a30ba618bc22e85e70bae16dc38886e70c160a0427a8575020217041e28397094a0f043228d5b04c639fc15e407b8c9201ec3204407804a09e4190c45d0641027613c800b004901ee23583f91b9211a2018c27f0139002e018807b001500c62e984a300621912005c5d30abe156c070845d00163acc30690030a11027604e8279004a179c2eb85b70e5e0a0436f81011f6618347e64101a0e225fc753897c813b09e401285c3000e02742ed8281080d02762e1871b0dc6040434e809d08fa2b32203c45705450406371869d020211f47538ab482031b8c34e849f080e2bca06fceb90875027638d86e30e421bcc37b845d0912037c24e83ff06ae0bcc08085970af23ecc04e8ea7160513d65708b071d4e2b4213cc27f1caa09e2151c63d1f6625fa13cc27f0bce170c13c82a308d23e12151c5c30c12190432d82a30c9109e62e186090bae09e4220c56f1f6641c2203c66907dd09e62e18ee302a23d542ff402584fe0092137c2af055a199c22588dc835f037410a409d95ba3b044bf40258bce170c2eb802515d241c456d83f708961944581826f1f0a096c7e68468804b0a042e185b7004a09e40d7809d0e36176c22589f503a62bba0d7c4e50502170c0d7427989ca179c2eb85b704f2027438d85db089641ec7d98fcd0882096c2038ed0813b179c371809d0e760fdc0a885df1eaa110213cc4e5035f2b544bf865115ba19fc55b4025835e170c27a802504f213942f386e30c9e19ac39d40258b8609e42e181af004a13d62db86970b7e027413cc71b1c92176a04ec4e50bce1b8c386873b04b6187a012c4e50dc61bdc27a873b05fe05447aa809d0d0209e4012466b82a2170c2db83f70cd61c3204ec6690dc6027434e45bf9e4216fa317c6010e8506be2e182811e1a179c2ed871b0dc61aac352862f08d2192439f81ae8d4b3c342ed871b0dc61a9c33485e70d4a18ba355c5d7079641c439f897e8d4f2ae4574873f15a91a967d987bb0c79099e13381bd0147028c152409d8d4a1cfc04e469d8d3a2b6a352cadb15d22afc72f8acc8d3b368456446098bb61c6c2f386088d2f12243e9469596e60f445d2454d9f16051c18b44858a9a01dc123848503f51a465da8b77209a2cca07dc48b01f51a164f98add1c4a2932340ca4d035a27ca33cd01d1595189e2a782410c4d19be1ea8b7e847712cc11d420f841e05b2333c2af055a236a327c6530bbd0eee515884115210af6131822e841b174c1dd4099857a0832000c099000113462d684d0894b129482b41f580364192021c48b03e901060218040852f16dc83e4217852e085a31dc5b91be111362f4844c8b27164c80945a785663f5a186c6010619162e15386788a7316e42d3443f8a9220ea187c45d061d014e3288c570b46014c222843f0baa1004199837b087110fe029865118ae175c103886e87fb17ec1d440538a720ff4029858b0ca2156c62b85a3066610042ea83e30ace001c18e83e907a610fc062834a8aff315c103453980a614e42bf858b8cda19bc2ce858a8aff194462b85a309d6175c0ad8fcd047a0f8c2b3863b000e16cc231831d031e01540cc45399f663d542e181510bb61c6c33485391dc6193c33382b1142514e62bf85390f760ac451546678cd2193c33382b10cb22892337c66f0556278a337c8ed0552236a336c66d05620aa4479466d93d20aac4704667947a0ac449f463b9f6608f47e6815b0ace18ea328c0530cda194421a80530cda19441fe81af1c920ab450f46519f66199c31e444198261104328466d80a619b421a866d00a63d540a886390f3a11a2336c0531f6617d431e856f0b3b001c23e859d1bd9199e22b80068cb7334c481465393ea0ac447f46519826293a327c92f0f7624da324c9f30562) (ReplayFast.packedGroup 6 0x2b40b782830cee185c0c78fb9041333c40488d5e815b063c0078209025204b4056813110de118c67882ef1d9a060c4db89c3134237cc4ea42ef85b2184c18b8ed71d6203a46fc8f690b4e29c45498df31555082684182ef07623d843fd82110276003c0c785e7088a105c0ae8253002a01e405b8319066e10441044417888a07cc78d8871063a105c210c6650821105e59b8b6916c60a8c59343b1801e420c1d842ef801e063c1778f6110de118c6788ecd030626dc4d08377894e2752177c18f001e1b141d8856504d20cb478d831d05dd0cb60ae8015028a174471542ef888a05440ac81f31e3617cc4388489065a0bbc28b8410865b07d428d8411105a0d6a177cb3716c62d4474a8b2684070ed434f418f865a0bbc62b85a304d616c42d98f55001e149400382031ec221bc23182e1019a066465f818f06ee3ed4693418f8ace0c740c7420385de003c1968c5704d616b41018405832e14941ebcc57040e0ec623183798a820b7a177c00f065a14940ca81931ec2118c1bc800707060c64177826908610e0e286834a86f30cb40c98f610c1100d61c5803486ef28a42538a4086c303341abc50500790cb6007852e84132d144908b37082e285a0fac0611ea62642086c51100c1034e06a810d1a45003e06981e1001e107a0f0d08306c1003e069800f0a51069e0c1818102f638c2064c0c909aa0b82092c18102f637ec68e8e391c6637340788124803717740d38019003607d2091c477196501a60b98068801f13f416481e11e96111413582650b6216b42d98f5501a6189c06780c71c4e0b841088299042e0524110850d1ba217ec0078253007e023c0548017000e0b8c104831d05da0de415b80fd005601a40b982830ce619d435186470d02048c24f40698ae232046538c5500d2322a015cc6718fe327464f802b19450ade15b835702f60a0c0d3867100321a6467c8d21065a34a21abce35069238e2104c2fd00060d5c10483d50a12127c2ee859708ee05cc63f80f11911082610485c108ee0e0c31081730d41003e2fd8dd10292073c121868d000e186c16084f50026013c2108d130632121c2a786a706ee1774007883710621d2441a83998b7635fa1bbc7790f021e141cc8774856f006c0c083d683c31a242e685e31c4e001c16486a505b21a242e685e3018e3ee41108627088a13f40a880d306ee01c403a8079011e02dc12184ed1fe6057400a831907620cdc20285fb0046093c238831306ae000c1c185c107aa28fc5d88bd11552078415b86328b83082423b8a33210a09d4635438387061cea23bccad068232ba104c34f0bba18844e44003991e11dc1ba85dd04120a0c33b800288ef32cc63b8c8719ba1704676447187ea122c23b84710d5217fc1e68a7b17120ba450d46a9879e0f545bf8ded16e111c664786a90e0215ec23885091aa6177463b8c8719ba00ac67646a98dc619a439d840b0c710dde34485cd0bc61a9413482111f720884313844502a2034c12981f30a0e374404f85b507ea15b430d80130d4e0ddc35587010d5215ea355c6e30cd21cec20588568d530f3c1ea88368d4f217c25388a68d4b1a242e685890bc51a8618489ae8d3b0e547f3468d80fe186a344c0d30a5117760bd837586ea0d3c1a48e7c86eb0dd4743459798b631841a08c5c8ae3315465980970ae1164e6608341198515c66348c81195e1a2465b44738342409416e44078c4e1822069c0070c4e034a1ebc2830cee185c457809119ee09d468a43d3869e0d146dd41a7850619dc30b88af012215c2093c0fd0d02069c049c093024d0cae81382dc81a7034c195841e86cb06541b0c0d11e950cae1958f3e803b00746a6432b9baa30dc2ee83d30c120d842a88589032609ac2d985b104ca315c71385f3002e0a64247836508e60dac1954365880e121a1b0cdd507a63e54002804f0b460d8400641f5803a347a0d3cc5104ea3152069c16f05920a0c33986750cee1a8c3238617083e069c0fa8195032e034c7a541f5863a0d94245838b1e7e0c6417682e30026005418e85671baa3e5461b8f4502de177417885ed20a207d21b2c31d006a3cfc18c82ed1baa0c742b38f9505de0b8c0098015186e3d140b785dd05e217b4828836503eb09a406780c71c4e0b84812822107ae02442b881f51a4a0d2469045719a360d2468b43d7863a0de417f82c901fa1a0409185710a12179c2cb85930c222ec2091c3d7024e048c1ea859d1aa60eb464343d787ae024c630468198ca19fe13a8c8a8b3b0f542ce466b8e2e200a328c9c3064a275a064c0b70191193e2d882fc8c7726ac1ac89c68c732a140d68a22894f0c246ca873e82773d843fd821102620b042b280af007a315c1039001094e04ec26e462f835a28a2313cf6108c23d2c0c885648c130ee42fa45ff96b22eac6f68bec8beb1a7c6ac82e08bbf2fcc5e5832516b1170610486888b3b3a3c2be45978bce2fcc5e58b5915462eac2e4825d09ce0c941fb85bb036d164e39e86e10d8615e45e18ea28af32e645458747174114264a089391be624c227ac0490152186a24fc9b513a637cc4e04451977a11440118ab0889311245a08b33088e2d5a224c49f19fe11245e4449f99ca2ea224ec0cd182d121661b84611ede033c1708221032609ac12d8485099a2f5c6028bff1776172427185b906120fdc7d7448588fa)) (q (ReplayFast.packedGroup 6 0x1f0410f405585c204a40968302806f026c0bc82311f9e00da029ce65068a399a015c55f0131003e33282fc8007000c0078029005602dc7b087fb015e142c1d280d1007a065c829402b800600a4007844908c600ac1b080c5019a049a015c0030056065c02a402b86c2000a014c1e106ca02f2001c02b0006003c05686270ff602dc071826b033e099481280530051038e00780ad0c4e02dc00187fb02623d8411c813307c63d6c62b856501c619b4003820705820cb47d08a9b024640f45de4123816e40f45ec8c010fde301a071c269097a3d7466a830d065a3f0c07540b79b262f646808bbc815b003c22480ad08c6000c0158cf118ae168c00380e3063a0bac01a8758815b00ac20f402f86ea048a015c0030056189c7b08131080900ae001802b1eaa003c0178f4b089202b4600800712922f645de8ab106120fdc2f582ab0e6500be0078463090a001a015c0ad02a2003c15f8f3f07d6000a014c94917b22ef41fb84508007000c014802b04d61594132852f02720ddc7c482728057000c014852f02ca0de2014cf390bc9000e222800f000609ac7aa8265024a0bfc017803f0cda1a2c05b802b0052184459940b78b5a17843b08169194a276c4d983a7137d00ae2978125000609ac7aa802f007e1a2c1328301019e031c2eb846105be0b84108822104a602dc054826b053216cc2d6814904ca3d5401f801705c6053400782c90a5207d427e85fb056e00aa092c003019e3d54222800f005e0824092891d16822ccc36d8a6c84133d54007866d04d609942d685e106ee3e2465289db1366133c0bf41258a5e00bc00180cf04d616b42d9800f08c20b7c170821102920a641108253016e02a40fa812504e211f45ff8bbb04122912138cba917d628d4104c30902a6326a0fac8cd139611044ec402f800609ac0fa802f000d07d600180cf04d609942d68f55088a003c2f083771f1232944ed84cf0b860e12017c0cf0b5a003c294852f08c20b84121868d04e20032001c003065200bc001831d083e3c6c231402f800614a4297831d0632173400a801302ba08247ec86230c35000e222800f000600bc2eb84631ec21fec108826903ea094c03c80b705762d041d38b328577104419e85d1132107d601785d708c61fec09882691ec208448038003088a05640f985f310e2131424482bb1536001c007841103ea16f41c2c3851f090aee15d905e870b0a041c2402f82a2003c01782bf96da2f645de846b1801061e1848e92805f107c001c0ad000e00bc00785290a5e173423080230c1209c43368f9107520afc12785cd074a061c007846109fa0b240a8844504d2033c170825300f2023c4c885fb000611d42668bff1b1a2eea017c00f0a5214bc2e684610c1209c40ac8269019e0b847dc81f30be60d6c0174271912e228c42d8d4b116508262e6860104c6033c713841906b616d417082bb080603ac41941878d8a3e2c16e413b9dda33c474f834f1f963c12071ccf11dda0d3c3048f0480d33a0c1a28e88805f0f24017848e801f003c0718069030e09ac13280cd0a0a00f4029813b05b640940cd413b819a141401e80d1018a175c0c5813b20a5061e2eb8191030e3d8443784631d3209c474c83a504ea371a071c00f041209ac132806901c6014c13dc1a3033e08e40b640e3801e175c104826b04ca01a40718139859204c406780c310de371c6788e5b04f63b3409c82751d62051c74c427b85b23e2476b827b1d31038e13582650bae0b241bb8f8901c63294139831d1ff6077c3fd8e1f1a9e336c14c81ab1bd50dde7b082db08c61502071c26b04ca175c7c482730ff63c6c24680e30bf61d4a139c86f08c63a642a0827184e23b5a034c0ad001d00ae034802a843b180413183c881a7150406982da8413003c2eb80ad041204a4098886f08c6059402981570182371c13a82731d32409476b41658262118c437812902ca03046e38ff31f2d05960ac81651d3209d40618dc682cb08740b24209801e02b42eb820900a6055c1bb80d507ae0e3409dc13b10dd0e36678838d1c590f5e0d0902505b50e360b782c91f72357c0d581131bf10dde104815b001e175c23187fb04d20ddc18e809f1e3212341c685f909b50dde2eb84630ff63d8411c8053015a001c62b82c108420cb643882cf0aa108261bc800f015a175c2318f610ff60844134820902ba094c7f98015016e0cb418c83318676063a104c5d708c63d840ac8f1b03e621c418e80ad04120bbe210800684130c7400384110a2e07d20c7c411000d02b62eb852500a614ba007c0ad01a204ec05680cd0a0a00f406880c5001e063c437812785c2062c82940ad815a003c003826b04ca063c1048129025a04c4067886f024e068c0cf8c5704723f8400b833102d9049e72d8cf10302049a104c0ad001e09ac132818f0412068c0cf823907ae05b2104c00704d609941048d230aca1504043886f1dae05941388e98841311142318f611f123294093c377136d02b6056815b04123d840c8818502760b2409887fb02663e5425b816f050619dc30b86750c8e063c0638023058203a409380911a6e09d46824209859202b40b782830cee185c007815b031e0bbc0968f95019a118c437816f04110ec611c808d06630cc46e8870685df305c177433783ea146a177c00f08c60bbc2a082da85df003c231886f0592) (ReplayFast.packedGroup 6 0x34a0a6cca102e632ca0a4c13100aa0fa4297831d01a604cc1348149000e000402a83e9024a145445641498a5e063a099c26b194a09947c440c380f2030a098c055026604c41f4831d0a4a05ac0d0821b05b6001c06780bc826304c409940cb819600a2098cc57000204c409cc26907e504c600085d504d6068c0cc85b30a2604c2069c3e9063a001c0ef80d31dd504ce02a83e90a5e001c17080cf024904c670482e0825b031c21c412982ae149423941278a5e1d82061cefd0671015602a806f849a09140008069001100be06180cf087500a6014802e80ab015417082dd0002180403780cf01860f041e1843a80f3022c03c8252824b1c1c32580bc824719ac74f410d869e0d2475a40fd8a560fa40c740bd817a03f41a8834d19dd03f666d83531dd5038e2a585f3071622e42c840d381a60f341ea89a881a727341e789a481930ed42fa40bd9dda3c141a78cf0816f2dbc59383d116b502562878198805309d463883d3005101a6300803e8053210c639401b805e05dc2ee8cc3198e0d04660400385c20b74684821703f100060008003003602541358f5518ae16cc2d685b104ca031406690550826141401480d1016e038c05e8069043102f62f882e103e214940c5886f20a502de001801b0133033473c4095893a006a049c04f06ce168a036c3b907e1006e001806d04d6099400d824b0ab60caa00dc00300da09ac13280010036068c04985630a49024e61b832a8037000c0368c5704d609942d88f550002092411e82391f36024c00d819f10f205b400380950aca374428c834a812b118c24c87fb016e36f428c841080370004001806d04d616c41328f55047a3e6c049801b000e149404a85651ba20e0a04ac003003614942bf8462803701b47a5806d018e033c001818d047a09247ca8f5504d609947cd8c570b6205bc00082c90bae101c61b82df0532199411180930036001a049c31d0602076a00dc02f00360a0c2cb88550192024c25d827518ed01b600085550006055c000809500da068404c837718ae04b409482dd016f0f7c8124099986e11ca036c0950006026403680b7026204a44378c570b46374400382490e0e0ec47a2813a816f0de4036c00301320614124809502ae00042318499063a09a462b800700da02d4210406d81420cdc2d580b500da104205ac3b907d9026620f8095800600040c980950a4a0b84096812918ae0f7a04acf3f07d6000a034c36d0019000e1b0800280573c1c5c88bbf05722fea001c02b00021514164809900d202f41358f5510f2000c06982e105be16cc2d685b104ca0ecc1278463049a3e2410c801709323e5465282ed013501a6015809900020254096812900d20e44008815c812b00ac04c800107260b8416f85570b0e154c19e80b5012a34ec0c740b5809a01bc32f4095812a13c40ae4099800200ac04c85530a55026605680b6805702d400082c904d63d54132802b01fa04e41bb8f89194a09cc24c87fb063a3fec0ef824f013103f6297802b816a09ac2d6802b0bc1038e2b18000819333644478ce0816702cc78a40b5816a00ac20f8164816b0de4015841f08c6000424c831d0ac602d40ae80c9002a0cc205ac31d08c6152443882ee8057000400cc5630a51000e2ac83710c0a1f4a000c00300560064001800104d616b413285e1016a1e5c05ec26b04ca16b42f08138816b0b241c9841305c20b7c069824d1f120a642318f95194a405c18e809b83be026670f8deb1a9e06ac66d400180060064000824b02ae156c23940018032000c00081290262033c2f2886f00d2026404d83290276001a04dc2dd192e15740af40998006006400080cf0bca04c443780c30ab6059c82940698f8202d2000c0030726034c00182e1072609a40a880c70132189c7f980690cca160405e8f5d01c6000c04d862704420e4c00c800081c7000c17082df072602642c0826900d2199400c809b082234ec1ce85f7007501a6001801907260b8404c8ff30c4e031c110826902a2026c2c080bd1eba038c03480018be6131400080fc81c738a428b806080d3000c170839301320064034809b8b1a21c204cc019083e118a000c09902f63a5c7458e9b1c1a362c20e8000813332e413a8c7a80d30ca4208401980060064015c0cd08260d5a00cc0030056092c28f8019006f09ac132832a8033001c001802b0826030c1348dd502b63e546e281890a460c8c231886f0a3e092c00c8665069617dc04f401985923b2400c838b063900ae001802b006e09ac2d985ad01c63d8417082dd10de118c0968149042e026c66f8f951a4e25844aa83a712a500de07182dd006e008c1274037800600ac0718f6108c621bc16e82e11f1602641948fb50136030c1348f5d099e12e401b899302fe268201bc09b059200641a58f4d000a077c00ecdb504ea3a0a00cc57300323f2c0868f2a803301a400c827518f100660d88205006e006400e409985c204b416e80990aba14aa07ec99f12a226544c98965134211b43dd40bd85be035405e846281c7161400140bd822a4062049c0fd0cea191c04986808057000c0158f4b019e02de2c282e0815f124c7bf402b805602b4170405587660152056c0cf1e7d00ae00182450a3a057419480150676001c122858f049a0d2c0158e268137026c0bb817b1991026e65a81831cd901a60348cb48133)))) (q (q (q (ReplayFast.packedGroup 6 0x81c0b180070a4a0c7462484b1150a0c1453c40db80f607fc2d580db11390196032800101f3158c0124065800200940f8806500fe02ac000845a815710d481e407f886a00942f58599040e3aac03f81f90bb603e417f80aa827b08540ae8f1080ff113c2258455151d019600080250bae07c421a820f00ca026c81e85d904fe411c6bd8f8300fe085c09e825d03a104f6298813d210d07462db85ef0d061cbc36f845515ae2b7457080dd0c6a0f4414a81d10c31085e33c8ac880ff16dc5288a7714ae01fc526409b8bd217ac2cc809b150229d42118a9480cb00cc222903d0bd6166413f8a4d1496019452a40338956174c01985350c89083e21a82098b8616dc10485eb1ef21c6c2cd85da841309fc52b8a4d149e292c52a903f14a5081e2f485eb04fe2942102caa111e23e7c52a420381d2036c6de8fa083f70004012849903e1058e250837302c60d746e541f984fe29520fac4a109120df20f8c1f104fe170c00082630c02196c15e802d01b2403c32b865283e309fc7aa81510002098c30082bd005a170c786871f0b862ba432b8ada82bb069406b8d1881ab03540ae8a02829f028c0a781e39c36071c075415d81aa05720f0c8550ee20d3c3fb41c7810e071c61941d39626074c50141df8616165468341cd855a1c120cbc05703c5034e31e80d30add00ae015811d1dcd063e0cb818e830b1c440e6818480d301a44a28941126224e427186c083b72aac0d68a408363339c6c641ab8a4a04c20c5c18b14f9068e6cb82d50efd06866b782751c05067e2748d70832f0aa41568a5c831f27b41538a0283172b4c50e8841171d06162328ed1180d05fe27184ff0c5a13da0bcc3d5144105be5de862f151905b62d9864e82d72c541538ab282d313ac31f41679b7a12920afc26f055a057615788e482ab3be40aa8eeb068e3b7a0aac34d06863bda0a6cbad177e0f445bd41498b7218f47688d55176900be0178a82801f15247e685b10b66117c2f9848f06de003a04ac09503450516290827f08962b720a1cffd03f504962228ff110dd047608e8125176504fe0528c7c827319ec334828f081e2a12099c2151746037449941318346083c0cf412984d616cc2d685b101f9004e0ab80930a8e049c2d885a909de027c0098016824f407c0ed4125860a0c245c5411d860e0c245bd41038852050a05bcf07016d03f604985470431038e234864102aa0366333864881ab0ac4156890c816b021c05a852502d5034e0aa80d8819316e47ce40b5810e01d412a40b39bce40e2054c5e90bd62a7a053d03d10d217a42648b9e80df16c403782f8813717a42f58a96813317a42f58a9c80ff0c2c83140798fca218c44f844710ed01c62d685b3023a040a037c36703b501a62dc85bb1761015602a8b8e80c72ec41f78be080ab2ef460382a31801013e0fc82010a921b42001ce9902ee3b32000c00300020d8404c80028003000c24e8003019a0d5c034826b0006000406880c506f62142024c4ad176100fe5d2830516fd00de5d78305170d0036183830916e1000e0068f610002000c122806901a5000e0068f61000200342e78003006e056c2978f1b048602d4003845d0249000e006826b006e3c6c01f82e11a1208042a48002807f003401b8f1b007e3d5400085cf0486018c024824f05b20b24297831d0266026a01bc069006d01263fd800c807f315c01bc00d061e0002006c0011ede0032017cb9d125203746b2401380921cdc027807100fe402c002400d801a00bc17080550026038c01f825900de00dc004800080df0f940538004809b385c4d388f6807f156c00640378c021cc401f402f80de0036009800d005e032401b852d1e66001c2c480bc806f04a401b402f80aa0034017804d0092180401f8fe701f900be0008013066a003403c8f330bea09a40178333023e14bc0ae8145000e22b405e407980020ccc0a4402f8272068c2898198801b01540098203015200bc12c800d1f7201e2054c049009e01e67998004801b0964000826b0b5a09943458017065e1a7c00280a9001900be0098001066a0ccc34f802f029209a403c815907cd01e6134835b073e22b421980b301a900be00980010baa001c017826b013e055c0c98167017900be00084970027000400982e105ba17ec0174013802601e400080d3849a002203cc0010ba604c4134801301a6049c29680550002027c09f811f00f2001c2c4812280f301e434f818e827f027c20087571c1204b41708fb920220012098c013000209ac2d985ad07fa04b2093c1270ba60002093c01301a6049c13585250002055c1d1809f025a11cc808818e824f09a40934013802601c403f8c570c0200fc1d9864d0a5e0c640c740d38ab600042ea814d01a604c40a2813f19c5053630a8000826309a41f340fd8c0203f401f412784d60994292827a81fb153c39b40d3824e09aa061c14d030205ec71c405580aa3dbc000405580aa0fa400081310186315c11c80d301fa057c0ab819304d2059c092800682cf22b417b801682cb40cc5fd415f8a4a057a07ec05507d203f406980550a4904b6096844282bf09ac0cf826502d9052617c826a81a7030c069813081fb0c740c740d3800217541248c570c35030e098814900aa034c13480fd018600040ac8767002601841978235085a10dc26b40fd863a03f2069c52d0266) (ReplayFast.packedGroup 6 0x2a1a01bcaa3056a2bfa00ec3cf0cdd003e0078f550c02055c01b83bd04c600746be85d30956029c0a284f2814f174c13186010365007601b800f1eaa055c00e841f1b7e3cfc2e586650312065418e8007043a120c1f48071818e00a200ec037001e098c7e68f5502ae007c0388f5d038e40ac08980a700da118c18e801110de0072036c26309121284237806d05860a4a053c551203200aa038c555001e00dc7aa81570c0207d40cd406d8ac2140201bc00f1eaa055c30080370746098c7e680a3192235f201bc00f1eaa055c1318037083e36fc04186652056065418e800701821c741f48028806f00dc0078f5502ae098c7e681e300ce007c0008555091e0c740f580eb19a202d46de80d1025500de00f800f1eaa004418e82631f9a000406a815703c6019c0038625006e02f4085806c809f0c940bf40498b720612008c11d0735003e00f8001001e00447e682650092134403880a71fb23f940274071895616cc2e985690bfa1914069833900e101260088fcd04ca012405c8fd91fc902e60078f6f0092003c0008089003e013e003831d0a4a0fa401b811d02d63c1c77540498022056c007854902861f4478781bb0aaa013c2928048809f173c3b6404980223f3413285b302b6003c2e9804f026208fc06280d104762142008c00f0ba600040088555009212ac1ff85fd049e35d4179829d08850126008801f0aaa36fc0244011801e3dbc00840a78ba612ac081829d197900460088001086a007c01b80068093026c0008435026e012201bc31d07d2149408e8c491dd63c1c0a681651721004600780e10002059c759400f802236fc38e8f3f0cca0fa4003831d01a2031c0078fcd04ca029a007c0111e7e031c0688665000e0c7438e8dbf07d2033c0f0800104161114007841f086a072405c8037086a076c39487111b1a1bb437386850d2100de1f4831d041610d405c82d5006d02e62dc85bb040100de21a831d07d21c443738037029236345bc800d0c3a1a4201bc037031a00a2008c00f003e00440ad8fcd04ca0404015810109a203b40e24011801e000421a801f0002001c14b81d3013602e2007c0111f9a152413287d1002e1554107871d1e7e0c74007420f833600447e684d101da09940ad801f038b0c7429281eb014a04c2008c1c50e3a199479f8dbf07d2001c18e80d1018e0044053420b8bd6080c2588c0d188a0d24620420394aa2a8409088f0814f403401440118022029a100c1db1b1224aa0e2c555038907ee5568a9314fa2aac552903f151907e65ea8bb9171a3b4c5fa41f197a62ecc3198bee838b071400f8001005602fe25084890522080c24085ab017d07ae003811d0179077e556894720962f92035c25d00d503be0548b091556250c5f180ef181d071600f80ed00ce001c18e811d0aaa02f2077c2b5155502f62928d4f029637ac0788e1f019e033407780bc809310d45c58c011556250c5f181c501ba0d6424a4037886a106c0ed81df006e012401f83d5191e331c31c822b060a28620efc41b03be16ec20d87330e520fdc7d183bb179d077e5d88ba50d2a24ac6218cf4829336340a441db95b62be48198acc83a72c246008aab0fd229020e2c1db180106ae08b8e5f17b228b44208a92833b2e2c6008aab12862f8c520838717a5066e00f802a82bf17a42f58a5082bb2c245878ad315e22c0481f8ae280570c74003886f08c60fa4015414b928e24ec49987ef128502fe24484a1017d012e45a87650fae1edc423804b1115041e02c8106817f02fc0a5413f8bde40e434181168207174c25583ff006619142fe8443022a040a09bc0b9000d049612e86830a71045e5de8a2910822a32077cfcb0245013e0ce804e81c70354501890d15a62bc452e8af7070e2c4a05fc4cb0b4902e62dc85ef0e221a0c373818b0d5e41342728c06813717ac2f38ab0812f2c540e98b0880db01b4075408d835a162a044c39701c20224759406d822e0a22032caf715c6017e6bf8b0080b30abc15388f6808315ac0e2402781de045408b85fc803f0004012856300ca000401285490fa2056c0e785d70136017c78c80e31eaa09ac2d985ad04ca168c049806f20a20b8c2b48f0f0376023405f81eb0082149409880cd018a03440368027000a1a2c0928e5b1c5a3a646fc8d5f1b8e3c1409b801f012e03c402c80b90c0502fe07185d70a4a0004032802502b6066c7878d2a8137019409f8241027e01940ad826b04ca000401285490fa2175c04d8569046612cc05f885101a206aa04dc065000200942a4815b027e09ac2d685b31eaa1f440af85a30ad208cc2cd809b01a70dbc0ae409b8136170c0698f8482bf019409f823f02b609ac1328001004a15243e885d70ad208cc2548525026203441f6812a827f019400080250a92056c100813f1a55050e2a4814282bb12bc2fe824f090d051617b812c80cb0194071c0010aaa0092053c0150b4501f661d820a80cb029c03e82631eaa055c000802500ca18040fa815103f6175c2db82bd005a158c0a280e30bd20574388864108d203640af84e31e42077a0aec6e70c6a09fc11b40e384fe09e2053c00100fa07ec0718f5502ae0094032860103ea0544053407d80ca0004012815d000201f20aec00105ca019400080250ac6057405541d19b1a001a03ec0e10c1a00b403e85a282bb000401285d70bd6)) (q (ReplayFast.packedGroup 6 0x26c2f786830e5e1b7c0e98117006e00c402cc949035e2f9a01bc09b0e261ae40958a92805b00b47e68001003e134401b804f80b224341558a5c806f0a5c05485ef0d0600dc024c13f151900de14b87130d720044062402f8ade03ba016c001001e158c017856d0ba200b2017c01f0002003c2b1809b031e038c14b85ef0e261a0c35c818b0356001a016c4a1091208a476d8e00801f003c7b7802c802700bc16a81e0801f00b40098f5502ae05441318fcd0c02003c000902b1d5a107c6df8f3f0b96020c3328007032a111406080371eba0a14117836305f6013c051848b0806087423f84e10922033c031804915c22c1c2538b10809301242348af915b60f540d440639eaa054403186fd00520f1403484f70dd21b7425f8bab094e2fda034cbb103522fb2031cf5504c63d7406b815100d213dc37486e30dba1c047c38f5502a2018c01483c50afa3c4c1698e9d146901a6234806907aa06a4314892a80d32e945f5853b178d012627b86e90dba3e1c02440639aae0782027c07d01d500de01680130106030479f84451eaa107c0c980070cca172c6df815104c63f34300800f000212640398ed5057a033c27785b50bf60fd401b804f0b72012403181870815018e06c8ad715c22b541ea844c809f11a45798adb0bd240e201bc03708161adc35886690dce182c35e86d9009e0c2427d404f809e39a45f0894117a202145f6404f945e28ac51d80af146500de06c804f00c62edc01b8b9880c71c543808e6902f215d2027c92b174a2e545d88a23024208ac40a4013802600b40078001083e36fc027806300860c7c2d1406386220502027c71d005901265738afb006f1714027402f998e04342c94013801e151c01680011b7e3cfc3328007088a004c0ad8fcd0fa235b478d825b04ca03b406880c7201a024c0378017033205b40d2822105fe00bc2dc803702be16fc0248aef15ea1e1c58640498aee0124380833f014e39144834037800e00dc03180490aea0cfc3808659014e39144964063921602640318069081e1ac435d8fa30d260a3c16b812111e901a64988a8b0242162a031c5b917e62eac2ef84e30b8e2f0c0db4037856632f42488037009216742ba833f0e0219a45d34037806e02640348f9f0db219a4359840f0af101261ea85770e021b8c334880f174d00be0178b0715b62be45748b0307aa0a1a017c56f1e7e111401782b302721a3c38082d704060a3c33e86b500c6103c2bd83d5174900be2b78f3f088a32f4248804902721b643808205051e19f435a8063081e15ec1ea802e809301242ce82b51551012615a8aa0802700b46df800f0932004c094402d8092098c7e6800f009200b42a585f30916098c300809703c6005415e40978aaa00b60248fb3012e174c02482630c02003c15e802d1cfe1d5c082814e812f01241318fcd01660124131801f0002035405c809704d605447ae80d701d2179c6008bbd180e2f645fc86350a6e18ca074c2970e261cbc35c86df03e2052407a863517e902e6059804904c61804007848d057a00540f184a1084d0206612808101d502ce0248fb3001e01cc007804904c609ac0a8801f0002035424c80b30bd221bc05c40b397d22bdc518826d17c5019605480b2809301940248fcd1fca09942aa8fd880930194000800f0a963dc42aa801f052e074c05a80a9086a001c1848048816b0a5c04d8a8d15c605bc083405f852e017a032c00f003e000405a8fcd0a9e096c3e88f190b460a5c02180fd052e010c06980a90e2217bc3738683027a01940ef880f01d204ca09ec0a9155a2a3454f84e30b8e3ec2069cb091556250c5f18bef01a60c9c395405f80be03f602c806514b9017e054872f0bde017c38940b5816a003c09e800f016a007c00085d3086a02a414b87110bde1b9c34181430b6616c407e809703a6045c0ef80e9101d050e000801f086a0a5c30f810080cb0194486413f82662b8a09ec48b00861c942d1410181521c442f786e70d06040205ec45d017901e643b886300f21ea209bc94717aa2f943a38bf48263250c5f18bd30e8e2fba095cd0b000d044e14b84350e221b9c0988297086a1c4437381130bde1a0c09581370c6a302209bc635128e290c5fa82b50456137a095c13d03a5044e5568635155503a61848006816b003c089801f000202d407485eb14ba27b4559812b0d6e182c73440e9852e10d4388872f0bde182c35a86930d0605240748af1160218cc57140e9825603a409b8bdb0c662fea09bc137024218cc51682b51f7904de7348a3881d304f408b40b5801e0a5c021848b003e000421a80db0942058c22280d1019e136c04d8097027e02d41ee83f501d24024189405f8d6a1b2c341812b029204dc0a2805f02850526499893b0c6624f20a2c137035e050e5e2863317bd04de5cd8ba30e8e2eb2095ca8d152618cc5524125815230245ed8ab3177e300c09583f70249044e00f82970152000421a85ef0d06001c08981df0152001c0a580d3210e0c2454681af1745040608081319e3e2c22095c94b156641bc8118be88203077c08086351285042e003810b0295044e5848b0f15e21fbc571410b852e02a4388872f0bde1b9c35a868302022c245788d0b15c504060ef863501a72aac0d78be2818b379c20640bd891a1f2205cc29701661c445dc86371765029e3718659101e) (ReplayFast.packedGroup 6 0x16e4584405f801e009c020806b04a2149c02f406b84a2273c4bc88d120ce263c15a81211a2230a409a8c3c80830a040078435004e13642f5827f12fe04244c24027801e0104834800f002a00b401c85bb0152038475981190ba6009c44c8251010a02dc113806b039a29744868af702c203746e9408584a225e44689067138e03746b182751ba5010600a800f010a0f1429f80410bd616dc21a8c14810b03842528eb2808314fc01680410bd2057c54c81c112d9010614085b7129a07344b140158082029c0008041002a003c2b180970156026c14b800f016609f45718b09010a2bc205acae316122c045698b9315e1026604c88d081672c4c13e89da814f00040274099931e06bc4e34097852e026c4ed8979138626dc4ea808589ca097478b40418082158c00a407f801e14ba00ac001002901be4d589c713aa276c14589b680d3139427389d0808f0fe44dc4015802a0094027800f008e41c40128068808f011c04d89db13ae25e44e189b709ce09741fb85bb1e4501ae02780b2803f30046018bef17fa007c5c54069809e026c02c40659f46085202cc5b91ef21bbc13e80848083000401240158aaa01042a48015078e0a5c032804700d201bc03e8549078e003c0498d6d04ba17ac035807f05560162035ca5b0bd62ee4499814d00d501f66c78bb280df01a40328047008200542a483c7001e35b412e85eb052e0264037807d00fe0aac49e893b128e40fc493407f8e221cbc37386b503f2138c18d8d07016901f62f5894317a60aac3d4406f8bd60a5c5dc8933029a2ecc5df806b89c60aac30c817d019101a60208549002a0f1c0328d6d03f5019602080150a920f1c00780a700ca170c0078041002a0a5c14085db0e3601ac6b685db0e3601bc7dd806880d734d472288c280d3375c491892509c6226a032c015001e0a044b8807300d50056007807f00d20a5c0548065002a01f40698093012e016602c893c812f09740238de5055602fc37780c501b20c6c04b40d997ea2f3427181610d8e105428140d3852e019403e80471bca02a4069894709c6097406c40d38556011c054825d01a62fd427180d98c0e3bfa069c0d306362f52069c0a9008e0aac12e9081018b0c6c5f240bf808e1acc09b84e31dc101f60238de517722eb44998b9b00fa2e8a032c8f7153e2a4c5528a8d088e03cc03240a7850210f203fc00100d21264007807f007241cc0238de5052e013c054825d014e0c2c7d784e301672c3c30781de814f2b4c13e89aa807300e4571407f80d2013c054829709322ab45558a8d14fa01e61858d5480d30004034406f8bd626c44e888cb137a0aac7ba406b92d225cc4b580f712cd01a6034800f00d609742f585c320da09fc1408fef0b7e0c6c4c4406b801e41c2034c00f09b10136580827d139d01060008040808f171c2e48bd48083003c0358041086a011c13285b1001e15540938369052e013403f80a900d204940e6806e809b1264020c041086a003c0534041808e003c2688041004a0134071807900de02fc112815305d202ca020c04709a2099400785550082094429380c500d201bc134806703a90316023800f09a20312023c001008d005600a81f0816b0fdc5be40af97b22fe42238bbc808f003c05a8435008e02bc1354095812a2c4a05fc025017309f458940478002003c05c84a10912036c05f8555004a11bc06380d107c2001c2958fcb063a04741c48db7008e3b7a05fc0b901b6003c29382510942031c06780d1000e02fc7d0816300863f2c012831920f60e2407f8ec30306419a05cc00f0172405c2aa802500f209f407140b984d6054421a80b90216126401240c5886a41ec103903d08960a0476340b981da10d4033831d03d6081c31540b784fa280a05ac55500d502ce55688f714fa079c52e404d809a067204ac2270aee1c0c3728ec080f3013403c406b852e009404d80b500d6074c13e8095140502be14b8151001e029c03f8101022617ac055c97904fa297203fc00f00fe3c2c05540a78412057413e8099936e26ac4e789d713aa40fc4e1409797aa111c5dc407980f2258204acb0f15e2297412e85c709c6373c3f84093887a273c4e18447136d01ae01284cf131e01ac4b04085804a2c3c7608b1280fb138c0e54079938e276c46889c312f20e1c4d5406f84fa2582035c9db136e25e40d685bb020d01a60548af71612263c5018b0f15e229741fd85b902a601aa031c95912ae25543a3894c80bf0fa405b822d1d950166223893a809701645584049844e058402b8d2c807309f44db401f89ce0d5200ac6b115561b0c098400f801e174400f82630c023ecc15e801509d6158c10e81e280630b14073402b80c20bec0b4401f801e30dc007802b0baa007c1ff8c31095604b424b839e803f007c0548001009e00e4069829700621cbc2f786df0d0600dc02440398056003c00f80010c1a02f42b18fcd1b0e012c2d14037800e1cfc0d8402d81c200e408a8eb28057003c61b800f006e00b400f8001009e017c7e682650ab6158c04d8079002e010c015405f803e00c404d8001005a013c14b81d3016a21bc0e84037800200b400f805e8063158c007402d805a003c78d801f00021744018853d0b5e30ec021821304c2034404a4031852e158c04d818f0bde1a0c0188a03121a297457b84d3162500c60c782970ac6))) (q (q (ReplayFast.packedGroup 6 0x1ebc35b86f3199d005e308859f0b421b3c27c40158106000a008c71d00050036006803e801701740484009801e3f72002c0751c99000e00185d30012098c3008011000a0ffc255812d00c21062002c00904c6028c008800b0006174c00482630c02003c0a381bf037a06e40118017004a0e8c1af875700c20bc40968175047603ac1508f5502a207b40f481ef0be6123c00283e50756149c32e801e8023000c2e98009001e00541ff8fdd1ea9002e00185d30012098c30080e1058a002c22e81ff01d60a9425180e10ba606f40088061002d004606f84388017000c000802b00160042015c3210005004600482630146000c004860104c60004648845d041a123473f80e10536003c0a381a504a2128c008856d0ac6097c09780251eba137401980b10a5e05c2008c00300121804106848d09460384007852d008a10ec003831502aa048c05883da8007000400880371ada000a00fc9db0bce00ea001c0090c0200dc01c801102b20ef4131835f006e007c0178039001200440188003048e06446f040038012003c0158025005e00e40a880490a9a000a00fc009001e00ac017803902a2180401b801102b20ef4131835f004a01240ae801f009a1cec74e86e9055e1ae40a4402f8012180401b8039002205641de800f0a9a0544015802504c61a5c25083c7091235b423f81ef03e6005c1af836b053e149c12f8e75088a00bc068865c806f00ac01280110012003c06a803700720544025907100823a7405c404b891600c430084a100960b0c1678fc51f41012e17a8316806f00ac01280d500220024131800f007205447ae80d7052e00dc024906d20e202e402585e701ea02d2025cbad170636a45fc4049812600ba01bc031078e01b42a8402f93b626ac4ea89b70caa270a015c011001200ac2a48073009210fa015c01100e6158c0078039009615140178efd062a00aa017c00f009615141288009002200c401c80c100ce15342b18527009e00bc01b907f1b4609d4738404f8012012c008800f0a8a158c29380390a9a09440a8804f0cba0334068807a809f41b4838907b1d8e130c22588688097004401c80498012098c300800f0386028414f85430bee11ea020c9db0bce012a015c52700550046020855b001e0024008804104c6028c0248025002a051c7aa81e9001e405c720804f000714ac43784630005013e4db88d1131e270c04987ac809726dc4e180930f510106007800904c6028c0a386010082174400a82670072047c1b1806105f614bc0b44041801e002413180a3028e06940088527002a153c0df8f19004a39047aa815103d200ec32e80d10082000a024c00f1fea0022020c0af004e01f201dc9db00d223444c789d5055e0322015c0070676118c0158f2d02a900ae003886f08c604ea008c0110ab6002413180110ba2005401d800f0146051c300803900fe00ac08f402787021cea008c00904c6003c01380a3028e06fc012804b0fa6123c18e852b000e19940088edf0ca201040248ee50abe06d2025c0270012098c05181bf004a06e400781470a4e01bc024804a809b02bc02a404b84c6028c040829b063a07aa024c0a51ff6131c0b840419e620c945f28e2f180d009e00482630146009c74881e2804f15540048263001e09440518067034a051c013803304fa00da01ccf55001100de4868ad3161e2c540248a02806703544b089b711a2271c4d590670b7617a40cb402784c6028c14085c3034a003c0138f5502a200cc38d85db0796115c76340338cc619a401982ad0df62e140f2403392aa1eec4a9402f84a2258446889ab20ce015c6a24027917e260c4c0898912fe130c2f48f74802b00240078f5504c613b40514009802a174c0138009005e12ac2aa85fd0c8a045401940098abe0ecc0048075051900be017800f004a005401c8027001601340278a9b20e6001c2298d8c806704643438102805f1554013c001004d00b646482ab12dd009e013800f008241a2013c027002a01040278563013600b40178b090b7202f439786df006e2b8a017c02d0082003c00a80270ac6026c02780ab052e17bc341827d013203ec10a402d804e158c020804f005a2c4c5848ad31c1e3b42016c041001e00540138563013600b4055829704fa013c2f7868311a226ac4e7809907a200cc2228cf4805b013c0168563052e2a6c0178f790bde1ca438086830dda012c79b81dd0c75010607c8027801e01048348041009e0054007805f004e2c2452e8b0f131e16e42f584e30b8e097479180591d562bdc1fc8ae2804f0104013805f001e153c027806b013601e402c907080f3276c4ea85b9013901ae00a805f0082013c0078eab015241cc2dc85ef01561a0c13e809880bf010402f8ad3161e29742f5804f16123d3c563405f84fa010400789ab12f217ac4eb804f13aa16e403c89b680830a04020800f04fe26244b188bf0bd60aac0078985207611644bd4041804e0054007802d1e360a042db827f12fe26244b188bf12fa057c4c382ab00f1009e00a800f004e02240128041148e2acc4ee8b151156302c112808c808300540138089004a003c0358085161e02545014027801e01048348041004e0054007805f1d5601340428a5d121a2bdc1cc8ae2810b003c013804104fa01aa02fc041001e009c035843500be29745808a0315a617ac11383d10c32) (ReplayFast.packedGroup 6 0x8841288d6d0b3a0154006838f079e00742538b808037006c0158269132100160018f3f002a004c1e180170016001c22f8005096a3cf40018f3f0002014422f841f0026003c01d80490035005e0058013001e000c79f80150002014422f85cb013e0c7418c826304d20f0c021802b0076007a005c0031e7e0064003800f0002002c02e845f088a172c01b80330bce005c17f809f063a0c641318043005a0f5435f82d10069005e00780031e7e000400580190066179c0098037018e001c20f85290a1a003c0018f3f00020054028805d08be004c01483e90d3635041db80311ada00bc29986be802b000c79f800100a2002c02e841f08be11142e58013001e0124063802504c600543008f5502a214a40038019013e0d7c283842b07ea023c010802907d2350401880171ada028c0d28033004e410c4e440339316233409089ca802f14cc01980171d1a014a018c031008a013a010cf5504c6031c222800f004208740ac82510052012c1e280391a8e1c04334840b00820112010ceaf01d6028c41984c7009600f40bb81831962315465b8021190100f6025803102f63fe462c8c8319960086010804c8073015420586b70c1615ec113804713f1009600185cb1e7e111422f805d00160004028841f0092031c0078013197a00fc322869b022a0094000800f0b660994134802b000e00a417f8301090e00b41ea80350242231446188c7085e18ca01ac98108f2359c4c1402d80aa01645e088c9138a261435880dd00c900960018f3f002600042e586450d36003c65e803f08be107c024805104d600940388006804b00d418e400b800e00f400580031e7e014420f845f018e033c024819f0cfe09d4702834504ea381a011c0330046015402d802e8017000c79f80d100063cfc000845f0b96004c007800b04a200e401d831d013e35b4131801e80170bfc0018f3f00a2017422f8445001e002c1ea8055063a00d47aa802b00b200b401289ba806b000c2e5800f0652027c00c854f1e82098c1d0839503f9002e00180131e7e0174028805f1c7a1114005803507d1002e000800f185a30ac64980571c2a382c00581cf1cc214cc6a8400b801e002c68d80611bfe0ca418e81f7072a17ca030c0bb0935017e05680028033004c00780030032107a02ec0031e7e004c0038001083e117c222800f00ba2b8457783f70a522c1c2b18ded16210176009800f04fa017202dc30900950146028800280af324c0bd8e0a80a3003c473841e808f08b41128a36805f39844ac401f8b960eba009c0031e7e03440018f6d001e2264001841f0b0a155400185cb002617b417f801f0002003c31e8047005626c476889b28027000c20f80510b0a00bc1e28003000e003c7b688991e7e015c065801280a3000c7b680511e7d007e0018f3f1eda007c028c45f0cc9007e001841f1eda003c02f8585008e22640158011003d011e00185cb083e17b42c28555063a003c194809f0fa60e8434e401f8006107c02f831d0a96172c2f6802f1eda3cfc00380010b0a15542af845f063a0bfc0018f3f088a003c00f8051008e010c18c4047800632f42488f3f088a003c0238ed51e92102408d866900b61b640d084c1056a0162028c00f0006172c79f8445003e133c18e82ff0b7604d41d2809f0632103c12d82690742010c35886b90be6198402386c3072a0144030863103b20d2416a8e6680c3018c45d405184ee09d4385805100d2257202fc02f078a000c7b68f3f000e003c44c807080af003c0018f6d005e0f140038899083e3cfc222800108be007c2c2801a803f007c4c0405380aa015c46d402f8006107c2c1802e809f09d46cc404b809633040bd8e64809705dc0724045806209d463683451b3500c60298ca8805f003c0018f6d000e3cfc018802f077e226422f803d0052046c060403d8006034479f402f8006107c2af80311eda3cfc003800f113200bc131803d01a201c201ec04f0cc900be00185cb0002001c7b68031083e16140078899197a012c32280451e7e117c332802f01a2006a017c0031eda199420f85850062001c000800f005e00f400940318006172c000805f197a17b43228119001e000c7b68899083e161479f80070b96000422f80d105fe003c18c80cf1e8e030c018806104ea382c16a8e6a80c335dc16a8d9e80bf000c79f80c700063cfc22f80d1001e3db444c82ff000e172c000805f0062000c20f8585001e000c7b68f3f113217ec02d80cf03420b2c70a405f81863d1c18c402f805e00c200fc00712fe261c00f898880bb00044c688cf055e00444e6800700be25dc7aa89b502a2017202fc9b5000e00444e684530bd600044c688cf055e36344e9405d88a6005c4e9405b859a068a02cc00f12de000413e8a5280af04844f9405580aa000456c405584fa003c4d7404d81e20132027c42d084a0f62026c2e706fe0eb40eb805a806700cc5838987044e27ea025c07700ea0b1a024c50d0cc901160878111197900ee043803a80830104116822713e50106513822515c100fe3218211007701d412b403981163f6a017c02f130d00de2dc85bb136100ce01982251ee500ce4ad822b13a500c64c4897f050e2602017c97f061225ea00bc309002d00ae01581a70e4e3252015c17d02e60604654402587ee119a00fc309003d008e1ea84bf0e1215d200fc3250b8a)) (q (ReplayFast.packedGroup 1 0xc79f800100a2017422f84450b96004c00780070032031c00580170786001400683c507d235046b6802b00120fd4011859d00710036000800f0036) (ReplayFast.packedGroup 0 0x1100063cfc06880150922))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28339 : (runProg 6 (evenMask 217) (s28339,get4 s28339 0) p28339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28339 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4471 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1128 u94 94),Z5244,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5858 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z7411,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),Z4634,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5543 u106 106),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R Z2344 u125 125),Z6766,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3595,Z7607,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),(R Z4983 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,Z5636,Z1718,Z1718⟩,⟨(R (R Z2635 u52 52) u55 55),Z6911,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3827,(R Z7835 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u28 Z984 28),Z5118,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,Z5734,Z1937,Z1937⟩,⟨(R u119 Z2908 119),Z7215,(R u119 Z2908 119),(R u119 Z2908 119)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4500 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,(R Z5270 u106 106),Z1182,Z1182⟩,⟨Z2213,Z6245,Z2213,Z2213⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R Z4674 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5566 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),Z6801,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3661,(R Z7641 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z774,(R (R Z5000 u78 78) u100 100),Z774,Z774⟩,⟨Z1770,(R Z5658 u100 100),Z1770,Z1770⟩,⟨Z2701,Z6952,Z2701,Z2701⟩,Z3862⟩,⟨⟨(R Z1021 u92 92),(R Z5136 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1976,(R Z5765 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2943 57),Z7245,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4542,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,(R Z5301 u114 114),Z1221,Z1221⟩,⟨Z2240,Z6603,Z2240,Z2240⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R (R Z4909 u78 78) u100 100),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨(R u127 Z1589 127),(R Z5593 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6831,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3722,Z7714,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5044 u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z5676 u100 100),Z1819,Z1819⟩,⟨(R u119 Z2761 119),Z6986,(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4070 u78 78)⟩,⟨⟨Z1064,Z5162,Z1064,Z1064⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5789,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3021 57),Z7280,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4380⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4582 u106 106),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z5522 u100 100) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2287 76),Z6726,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3524,Z7575,Z3524,Z3524⟩⟩,⟨⟨Z621,(R Z4933 u78 78),Z621,Z621⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5614 u106 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6866,Z2507,Z2507⟩,⟨Z3775,Z7803,Z3775,Z3775⟩⟩,⟨⟨(R u27 Z926 27),Z5071,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1898,(R (R Z5695 u100 100) u114 114),Z1898,Z1898⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7176,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,(R Z4112 u78 78)⟩,⟨⟨(R Z1098 u54 54),(R Z5223 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2070,(R Z5825 u114 114),Z2070,Z2070⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7347,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,(R Z4432 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4475 u100 100) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z5249 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z5866,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3331,Z7417,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z331 71),Z4642,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1455,(R Z5547 u106 106),Z1455,Z1455⟩,⟨(R u126 Z2377 126),Z6779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z7614,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R Z4987 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5641 u114 114),Z1726,Z1726⟩,⟨Z2642,Z6920,Z2642,Z2642⟩,Z3831⟩,⟨⟨Z1000,Z5122,Z1000,Z1000⟩,⟨Z1954,(R Z5740 u114 114),Z1954,Z1954⟩,⟨Z2916,Z7222,Z2916,Z2916⟩,Z4174⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1196,(R Z5275 u106 106),Z1196,Z1196⟩,⟨Z2220,Z6305,Z2220,Z2220⟩,⟨Z3388,Z7476,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R Z4686 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),(R Z5574 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u127 Z2437 127),Z6807,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3675,(R Z7665 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5014 u78 78) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1782,(R (R Z5663 u100 100) u106 106),Z1782,Z1782⟩,⟨(R (R Z2715 u100 100) u114 114),Z6956,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3873⟩,⟨⟨Z1027,Z5145,Z1027,Z1027⟩,⟨(R u7 Z1986 7),(R Z5770 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7259,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1225,(R Z5509 u100 100),Z1225,Z1225⟩,⟨Z2244,(R Z6623 u52 52),Z2244,Z2244⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z577 76),(R Z4914 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1606,(R Z5598 u106 106),Z1606,Z1606⟩,⟨Z2485,Z6835,Z2485,Z2485⟩,⟨Z3738,Z7720,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R Z5052 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5681 u100 100) u114 114),Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z7010,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4080 u78 78)⟩,⟨⟨Z1073,(R Z5172 u114 114),Z1073,Z1073⟩,⟨Z2033,Z5798,Z2033,Z2033⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7301,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4594,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5526 u100 100) u114 114),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2313,Z6751,Z2313,Z2313⟩,⟨Z3545,Z7582,Z3545,Z3545⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z4967 u78 78) u100 100),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u1 Z1672 1),(R Z5619 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6872 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,Z7809,Z3782,Z3782⟩⟩,⟨⟨(R Z967 u91 91),(R Z5105 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1905,(R Z5700 u100 100),Z1905,Z1905⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7185,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,Z4134⟩,⟨⟨Z1103,Z5231,Z1103,Z1103⟩,⟨(R Z2077 u100 100),Z5835,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7372,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4482 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),(R Z5253 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z6007,Z2189,Z2189⟩,⟨Z3351,Z7437,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),Z4654,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1470,(R Z5553 u114 114),Z1470,Z1470⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3617,Z7620,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5647,Z1734,Z1734⟩,⟨Z2647,Z6927,Z2647,Z2647⟩,Z3839⟩,⟨⟨Z1008,(R Z5127 u100 100),Z1008,Z1008⟩,⟨Z1965,Z5750,Z1965,Z1965⟩,⟨(R Z2930 u128 128),Z7233,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4184⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4516 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1207,Z5290,Z1207,Z1207⟩,⟨Z2225,Z6425,Z2225,Z2225⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z367 71),Z4704,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1520 62),Z5582,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 Z2444 127),Z6812,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3707,(R Z7683 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5018 u78 78) u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1803,(R (R Z5667 u100 100) u106 106),Z1803,Z1803⟩,⟨Z2719,Z6965,Z2719,Z2719⟩,Z3877⟩,⟨⟨Z1046,(R (R Z5151 u106 106) u114 114),Z1046,Z1046⟩,⟨(R Z1998 u55 55),(R (R Z5776 u106 106) u114 114),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4242⟩⟩,⟨⟨⟨Z247,(R Z4562 u106 106),Z247,Z247⟩,⟨Z1230,Z5513,Z1230,Z1230⟩,⟨Z2250,Z6714,Z2250,Z2250⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R Z4919 u78 78),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R u28 Z1618 28),Z5605,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2493,Z6856,Z2493,Z2493⟩,⟨Z3754,Z7782,Z3754,Z3754⟩⟩,⟨⟨Z864,(R Z5061 u100 100),Z864,Z864⟩,⟨Z1833,(R Z5685 u100 100),Z1833,Z1833⟩,⟨(R Z2821 u114 114),Z7016,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4088 u78 78)⟩,⟨⟨Z1077,(R Z5178 u114 114),Z1077,Z1077⟩,⟨Z2044,(R Z5804 u114 114),Z2044,Z2044⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7320,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4608,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5530 u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2320 u46 46),Z6756,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3581,(R Z7586 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z654,(R (R Z4973 u78 78) u114 114),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5623,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z6879 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,Z7818,Z3787,Z3787⟩⟩,⟨⟨Z971,(R Z5109 u114 114),Z971,Z971⟩,⟨Z1919,(R Z5710 u106 106),Z1919,Z1919⟩,⟨(R u119 Z2874 119),Z7194,(R u119 Z2874 119),(R u119 Z2874 119)⟩,(R Z4144 u100 100)⟩,⟨⟨Z1114,Z5236,Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z5843,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3207 126),Z7383,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4490 u100 100) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5262 u114 114),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2202,Z6083,Z2202,Z2202⟩,⟨Z3357,Z7455,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),Z4662,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨(R Z2425 u63 63),Z6795,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R Z7628 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R Z5654 u100 100),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R u119 Z2658 119),Z6940,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3858⟩,⟨⟨(R Z1017 u92 92),(R Z5131 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1972,(R Z5758 u106 106),Z1972,Z1972⟩,⟨(R u57 Z2938 57),Z7240,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4530 u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1213,Z5296,Z1213,Z1213⟩,⟨Z2236,Z6469,Z2236,Z2236⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),Z4724,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,(R Z5589 u100 100),Z1581,Z1581⟩,⟨Z2461,(R Z6816 u52 52),Z2461,Z2461⟩,⟨Z3713,Z7707,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R Z5026 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5672 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u119 Z2748 119),Z6974,(R u119 Z2748 119),(R u119 Z2748 119)⟩,(R Z4050 u78 78)⟩,⟨⟨Z1051,Z5157,Z1051,Z1051⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5781 u106 106),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7272,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4370⟩⟩,⟨⟨⟨Z268,(R Z4570 u106 106),Z268,Z268⟩,⟨Z1234,Z5517,Z1234,Z1234⟩,⟨Z2259,Z6720,Z2259,Z2259⟩,⟨Z3517,Z7554,Z3517,Z3517⟩⟩,⟨⟨Z602,(R Z4926 u78 78),Z602,Z602⟩,⟨Z1640,(R Z5610 u106 106),Z1640,Z1640⟩,⟨(R Z2503 u128 128),Z6860,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩,⟨⟨(R u90 Z895 90),Z5066,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1879,(R Z5690 u100 100),Z1879,Z1879⟩,⟨(R u119 Z2855 119),(R Z7025 u52 52),(R u119 Z2855 119),(R u119 Z2855 119)⟩,(R (R Z4100 u78 78) u114 114)⟩,⟨⟨Z1082,Z5187,Z1082,Z1082⟩,⟨Z2053,Z5812,Z2053,Z2053⟩,⟨(R u28 Z3081 28),Z7329,(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4622,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5536 u114 114),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2334,Z6760,Z2334,Z2334⟩,⟨Z3589,Z7600,Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R (R Z4979 u78 78) u100 100),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5632 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),Z6903,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3805,(R Z7828 u52 52),Z3805,Z3805⟩⟩,⟨⟨Z976,Z5113,Z976,Z976⟩,⟨Z1924,(R Z5714 u106 106),Z1924,Z1924⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7203,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,(R Z4152 u106 106)⟩,⟨⟨(R Z1123 u94 94),Z5240,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z5848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3256 127),(R Z7393 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4472 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5860 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7414,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),Z4636,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R Z5544 u106 106),(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨(R Z2345 u125 125),Z6768,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3596,Z7608,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R Z4984 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5638 u114 114),Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z6914,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3828,Z7837,Z3828,Z3828⟩⟩,⟨⟨(R u28 Z987 28),Z5119,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5736,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2910 119),Z7216,(R u119 Z2910 119),(R u119 Z2910 119)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4501 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R (R Z5271 u106 106) u114 114),Z1184,Z1184⟩,⟨Z2216,Z6269,Z2216,Z2216⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),(R Z4680 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5569,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2433 127),Z6803,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3663,Z7654,Z3663,Z3663⟩⟩,⟨⟨(R Z779 u12 12),(R Z5003 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,(R Z5659 u100 100),Z1771,Z1771⟩,⟨Z2710,Z6953,Z2710,Z2710⟩,Z3863⟩,⟨⟨(R Z1022 u92 92),(R Z5138 u106 106),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1977,(R Z5766 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z7246 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4544,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5305,Z1222,Z1222⟩,⟨Z2241,Z6609,Z2241,Z2241⟩,⟨Z3469,Z7508,Z3469,Z3469⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R (R Z4911 u78 78) u106 106),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u127 Z1594 127),(R Z5594 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6832,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,(R Z7716 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5045 u78 78) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5677 u100 100),Z1820,Z1820⟩,⟨(R Z2770 u125 125),Z6988,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4072 u78 78)⟩,⟨⟨Z1067,Z5163,Z1067,Z1067⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5793,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7281 u52 52),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z4584 u106 106),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5523 u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6748,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3528,Z7579,Z3528,Z3528⟩⟩,⟨⟨Z623,(R Z4934 u78 78),Z623,Z623⟩,⟨Z1659,(R Z5615 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6867 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,Z7804,Z3776,Z3776⟩⟩,⟨⟨Z940,Z5102,Z940,Z940⟩,⟨Z1899,(R (R Z5696 u100 100) u114 114),Z1899,Z1899⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7177,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4114 u78 78)⟩,⟨⟨(R Z1100 u54 54),(R Z5225 u106 106),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2071,(R Z5826 u114 114),Z2071,Z2071⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7349,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4476 u100 100) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z5250 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u10 10) u46 46),Z5869,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z5548 u106 106),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6780,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,(R Z7616 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R Z4988 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5643,Z1729,Z1729⟩,⟨(R u119 Z2644 119),Z6923,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3833⟩,⟨⟨Z1002,Z5123,Z1002,Z1002⟩,⟨Z1961,(R Z5741 u114 114),Z1961,Z1961⟩,⟨Z2917,(R Z7225 u52 52),Z2917,Z2917⟩,Z4178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,(R Z5279 u114 114),Z1197,Z1197⟩,⟨Z2222,Z6329,Z2222,Z2222⟩,⟨Z3422,(R Z7477 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),(R Z4688 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1510 62),(R Z5575 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u127 Z2439 127),Z6809,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3677,Z7668,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5015 u78 78) u106 106) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1787,(R (R Z5664 u100 100) u106 106),Z1787,Z1787⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6957 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3874⟩,⟨⟨Z1028,Z5146,Z1028,Z1028⟩,⟨(R u7 Z1990 7),(R Z5771 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7260,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4556 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1226,Z5510,Z1226,Z1226⟩,⟨Z2245,Z6659,Z2245,Z2245⟩,⟨Z3473,(R Z7520 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4915 u78 78) u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1611 28),Z5601,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2487,Z6836,Z2487,Z2487⟩,⟨Z3739,(R Z7725 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),(R Z5054 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5682 u100 100),Z1827,Z1827⟩,⟨(R u126 Z2812 126),Z7011,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z1074,Z5174,Z1074,Z1074⟩,⟨Z2038,Z5799,Z2038,Z2038⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7303,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4396⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4596,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5527 u100 100),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2316 u46 46),Z6752,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3546,Z7583,Z3546,Z3546⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z4968 u78 78),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u65 Z1689 65),Z5620,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7810 u52 52),Z3783,Z3783⟩⟩,⟨⟨(R Z968 u91 91),Z5106,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1908,(R Z5702 u100 100),Z1908,Z1908⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7190,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,Z4136⟩,⟨⟨Z1105,Z5232,Z1105,Z1105⟩,⟨(R Z2078 u100 100),(R Z5839 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7375 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4484 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5254 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2193,Z6053,Z2193,Z2193⟩,⟨Z3352,Z7438,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z336 7),Z4656,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1471,Z5557,Z1471,Z1471⟩,⟨Z2402,Z6788,Z2402,Z2402⟩,⟨Z3619,(R Z7621 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4993 u78 78) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5648,Z1735,Z1735⟩,⟨Z2649,Z6928,Z2649,Z2649⟩,Z3840⟩,⟨⟨Z1009,(R (R Z5128 u100 100) u106 106),Z1009,Z1009⟩,⟨Z1966,(R Z5754 u106 106),Z1966,Z1966⟩,⟨(R u57 Z2933 57),Z7234,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4520,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1209,(R Z5292 u114 114),Z1209,Z1209⟩,⟨Z2230,Z6427,Z2230,Z2230⟩,⟨Z3430,Z7493,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),Z4712,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z5584,Z1553,Z1553⟩,⟨(R u127 Z2446 127),Z6813,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3708,Z7699,Z3708,Z3708⟩⟩,⟨⟨Z804,(R (R Z5019 u78 78) u106 106),Z804,Z804⟩,⟨Z1805,(R (R Z5668 u100 100) u106 106),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u55 55),Z6966,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,Z3878⟩,⟨⟨Z1047,(R Z5153 u106 106),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R (R Z5777 u106 106) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7267,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4244⟩⟩,⟨⟨⟨Z263,(R Z4564 u106 106),Z263,Z263⟩,⟨Z1231,Z5514,Z1231,Z1231⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z590 76),(R Z4923 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1620,Z5606,Z1620,Z1620⟩,⟨Z2495,Z6857,Z2495,Z2495⟩,⟨Z3756,Z7783,Z3756,Z3756⟩⟩,⟨⟨Z877,(R Z5063 u106 106),Z877,Z877⟩,⟨Z1836,(R (R Z5687 u100 100) u114 114),Z1836,Z1836⟩,⟨(R u119 Z2852 119),Z7022,(R u119 Z2852 119),(R u119 Z2852 119)⟩,(R Z4092 u78 78)⟩,⟨⟨Z1078,(R Z5180 u114 114),Z1078,Z1078⟩,⟨Z2046,(R Z5805 u114 114),Z2046,Z2046⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7321,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,Z4412⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4610,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5532 u106 106),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2323,Z6757,Z2323,Z2323⟩,⟨Z3582,Z7597,Z3582,Z3582⟩⟩,⟨⟨Z655,(R Z4975 u78 78),Z655,Z655⟩,⟨(R u65 Z1698 65),(R Z5626 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u114 114),(R Z6881 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3789,Z7819,Z3789,Z3789⟩⟩,⟨⟨(R u28 Z972 28),Z5110,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1920,(R (R Z5711 u106 106) u114 114),Z1920,Z1920⟩,⟨Z2878,Z7195,Z2878,Z2878⟩,Z4146⟩,⟨⟨Z1115,(R Z5237 u106 106),Z1115,Z1115⟩,⟨(R Z2082 u100 100),Z5844,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7385,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4492 u100 100) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),Z5265,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z6087,Z2204,Z2204⟩,⟨Z3372,Z7461,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),Z4664,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5562,Z1487,Z1487⟩,⟨(R Z2426 u63 63),Z6798,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3647,(R Z7630 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4997 u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R Z5655 u100 100),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨Z2663,Z6941,Z2663,Z2663⟩,Z3859⟩,⟨⟨(R Z1018 u92 92),(R (R Z5132 u100 100) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1973,(R Z5759 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z7241,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4532 u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1217,(R Z5298 u114 114),Z1217,Z1217⟩,⟨Z2237,Z6471,Z2237,Z2237⟩,⟨Z3449,Z7498,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z405 1),(R Z4904 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1582,(R Z5590 u100 100),Z1582,Z1582⟩,⟨Z2463,Z6818,Z2463,Z2463⟩,⟨Z3715,Z7708,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),(R Z5027 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5673 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u119 Z2749 119),Z6976,(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R Z4052 u78 78)⟩,⟨⟨Z1053,Z5158,Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R Z5783 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7273,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4372⟩⟩,⟨⟨⟨Z269,(R Z4576 u106 106),Z269,Z269⟩,⟨Z1235,Z5518,Z1235,Z1235⟩,⟨Z2274,Z6723,Z2274,Z2274⟩,⟨Z3519,(R Z7562 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z605,(R (R Z4927 u78 78) u106 106),Z605,Z605⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5611 u106 106) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2504 u128 128),(R Z6861 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩,⟨⟨(R u90 Z901 90),(R Z5067 u114 114),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1893,(R Z5691 u100 100),Z1893,Z1893⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7027,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,(R Z4104 u78 78)⟩,⟨⟨Z1084,Z5188,Z1084,Z1084⟩,⟨Z2054,Z5814,Z2054,Z2054⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7330 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4624,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u27 Z1358 27),Z5539,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2336,(R Z6762 u52 52),Z2336,Z2336⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩,⟨⟨Z705,(R Z4980 u78 78),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6905,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3806,(R Z7830 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u28 Z978 28),(R Z5115 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,(R Z5715 u106 106),Z1925,Z1925⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z7204,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,Z4154⟩,⟨⟨(R Z1124 u94 94),(R Z5241 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7398,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4473 u100 100) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z5247 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u73 73) u106 106),Z5863,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z3326,Z7415,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),Z4638,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1447,(R (R Z5545 u106 106) u114 114),Z1447,Z1447⟩,⟨(R Z2346 u125 125),Z6773,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3606,Z7612,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4985 u78 78) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5639 u114 114),Z1723,Z1723⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z6915 u52 52),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3829,(R Z7844 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z997,Z5120,Z997,Z997⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5738 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2911 119),Z7220,(R u119 Z2911 119),(R u119 Z2911 119)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4502 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R Z5273 u106 106),Z1193,Z1193⟩,⟨Z2217,Z6271,Z2217,Z2217⟩,⟨Z3384,Z7474,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),(R Z4682 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5570,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2434,(R Z6804 u52 52),Z2434,Z2434⟩,⟨Z3665,Z7661,Z3665,Z3665⟩⟩,⟨⟨(R Z780 u12 12),(R Z5007 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,(R Z5660 u100 100),Z1773,Z1773⟩,⟨(R (R Z2713 u100 100) u114 114),Z6954,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3866⟩,⟨⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5768 u106 106) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7257,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4546,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1223,Z5307,Z1223,Z1223⟩,⟨Z2242,Z6611,Z2242,Z2242⟩,⟨Z3470,(R Z7510 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4912 u78 78),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R u127 Z1595 127),(R Z5595 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2481,Z6833,Z2481,Z2481⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z847 65),(R Z5048 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5678 u100 100),Z1822,Z1822⟩,⟨(R u126 Z2800 126),(R Z6990 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z1070,Z5165,Z1070,Z1070⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7284,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4590,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5524 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3531,Z7580,Z3531,Z3531⟩⟩,⟨⟨Z625,(R Z4935 u78 78),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5617,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,(R Z7806 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R Z964 u91 91),(R Z5103 u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1902,(R Z5698 u100 100),Z1902,Z1902⟩,⟨(R u119 Z2863 119),Z7179,(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R Z4116 u78 78)⟩,⟨⟨(R Z1101 u54 54),(R Z5229 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2072,Z5830,Z2072,Z2072⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7364,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z5251 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u10 10) u46 46),Z5999,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨Z3337,(R Z7421 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z333 71),(R Z4650 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1464,(R Z5549 u106 106),Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z6785,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,Z7618,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z736 71),(R Z4989 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1731,Z5644,Z1731,Z1731⟩,⟨(R u119 Z2645 119),Z6924,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3835⟩,⟨⟨Z1003,Z5124,Z1003,Z1003⟩,⟨Z1962,Z5745,Z1962,Z1962⟩,⟨Z2920,Z7227,Z2920,Z2920⟩,Z4180⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1200,Z5283,Z1200,Z1200⟩,⟨Z2223,Z6331,Z2223,Z2223⟩,⟨Z3424,(R Z7484 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z365 71),Z4694,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1515 62),Z5579,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u127 Z2441 127),Z6810,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3682,Z7673,Z3682,Z3682⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5016 u78 78) u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,(R (R Z5665 u100 100) u106 106),Z1791,Z1791⟩,⟨(R Z2717 u100 100),Z6960,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3875⟩,⟨⟨Z1032,(R Z5148 u106 106),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7261,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4558 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1228,(R Z5511 u106 106),Z1228,Z1228⟩,⟨Z2247,Z6675,Z2247,Z2247⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R Z4917 u78 78),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u28 Z1612 28),(R Z5602 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2489,(R Z6837 u52 52),Z2489,Z2489⟩,⟨Z3741,(R Z7728 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z854 65),Z5059,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z5683 u100 100),Z1829,Z1829⟩,⟨(R u126 Z2813 126),Z7012,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z1075,Z5175,Z1075,Z1075⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7307,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4598 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5528 u100 100),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R Z2318 u46 46),Z6753,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4969 u78 78) u106 106),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u65 Z1692 65),Z5621,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7813 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R Z969 u91 91),Z5107,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1909,(R Z5703 u100 100),Z1909,Z1909⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7191,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,Z4138⟩,⟨⟨Z1108,Z5233,Z1108,Z1108⟩,⟨(R Z2079 u100 100),(R Z5840 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 Z3183 62),Z7377,(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R Z4448 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4486 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R Z5255 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z6077,Z2194,Z2194⟩,⟨Z3353,Z7439,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z337 7),Z4658,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1472,Z5559,Z1472,Z1472⟩,⟨Z2403,Z6793,Z2403,Z2403⟩,⟨Z3620,Z7624,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4994 u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z5650,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u119 Z2651 119),Z6933,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3841⟩,⟨⟨Z1012,(R Z5129 u100 100),Z1012,Z1012⟩,⟨Z1968,(R (R Z5755 u106 106) u114 114),Z1968,Z1968⟩,⟨(R u57 Z2935 57),Z7235,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4202⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨Z1210,Z5294,Z1210,Z1210⟩,⟨Z2233,Z6435,Z2233,Z2233⟩,⟨Z3441,Z7494,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z369 71),Z4716,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u27 Z1554 27),(R Z5587 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z6814,Z2449,Z2449⟩,⟨Z3710,Z7705,Z3710,Z3710⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5023 u78 78) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1808,(R (R Z5669 u100 100) u106 106),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u55 55),Z6968,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,Z3879⟩,⟨⟨Z1048,(R Z5154 u106 106),Z1048,Z1048⟩,⟨(R u71 Z2010 71),(R Z5779 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7268,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4246⟩⟩,⟨⟨⟨Z266,(R (R Z4566 u106 106) u114 114),Z266,Z266⟩,⟨Z1232,(R Z5515 u114 114),Z1232,Z1232⟩,⟨Z2254,Z6718,Z2254,Z2254⟩,⟨Z3501,Z7546,Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4924 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1623 28),(R Z5608 u106 106),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2498,Z6858,Z2498,Z2498⟩,⟨Z3757,(R Z7785 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R Z885 u26 26),Z5064,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1839 u52 52),(R Z5688 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7023,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,(R Z4094 u78 78)⟩,⟨⟨Z1079,(R Z5181 u114 114),Z1079,Z1079⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨(R u121 Z3058 121),Z7323,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4414⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5534,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2325,Z6758,Z2325,Z2325⟩,⟨Z3583,Z7598,Z3583,Z3583⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4976 u78 78),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R u65 Z1700 65),Z5629,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6901,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3801,Z7823,Z3801,Z3801⟩⟩,⟨⟨Z973,Z5111,Z973,Z973⟩,⟨Z1921,(R Z5712 u106 106),Z1921,Z1921⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z7196,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,Z4148⟩,⟨⟨Z1118,Z5238,Z1118,Z1118⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7386 u52 52),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4494 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5266,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2207,Z6207,Z2207,Z2207⟩,⟨Z3373,Z7463,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,Z5563,Z1490,Z1490⟩,⟨Z2428,Z6799,Z2428,Z2428⟩,⟨Z3651,Z7637,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4998 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),(R Z5656 u100 100),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114)⟩,⟨Z2697,Z6946,Z2697,Z2697⟩,Z3860⟩,⟨⟨Z1019,(R Z5133 u100 100),Z1019,Z1019⟩,⟨Z1974,(R Z5761 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z7242,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4534,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1219,(R Z5299 u114 114),Z1219,Z1219⟩,⟨Z2238,Z6497,Z2238,Z2238⟩,⟨Z3451,(R Z7499 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R Z515 u12 12),(R Z4907 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1583 127),(R Z5591 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2472,Z6823,Z2472,Z2472⟩,⟨Z3716,Z7712,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z830 1),(R Z5040 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u100 100),(R (R Z5674 u100 100) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2757 119),Z6978,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4056 u78 78)⟩,⟨⟨Z1054,(R Z5159 u114 114),Z1054,Z1054⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5784 u106 106),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3018,Z7278,Z3018,Z3018⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z270,(R Z4578 u106 106),Z270,Z270⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5519,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u76 Z2275 76),Z6724,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z4928 u78 78),Z609,Z609⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5612 u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2505 u128 128),Z6864,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3762,Z7800,Z3762,Z3762⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z5069,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1894,(R (R Z5693 u100 100) u114 114),Z1894,Z1894⟩,⟨(R u119 Z2857 119),Z7028,(R u119 Z2857 119),(R u119 Z2857 119)⟩,(R Z4108 u78 78)⟩,⟨⟨Z1087,Z5190,Z1087,Z1087⟩,⟨Z2058,Z5818,Z2058,Z2058⟩,⟨Z3105,Z7337,Z3105,Z3105⟩,Z4428⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4626 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5540,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3593,Z7605,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4981 u78 78) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5634,Z1706,Z1706⟩,⟨Z2613,Z6906,Z2613,Z2613⟩,⟨Z3823,Z7833,Z3823,Z3823⟩⟩,⟨⟨(R u28 Z981 28),Z5116,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,Z5723,Z1928,Z1928⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7209,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4158⟩,⟨⟨(R Z1126 u94 94),Z5242,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),(R Z5855 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7405,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,(R Z4469 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4474 u100 100) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),(R (R Z5248 u100 100) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2138,Z5864,Z2138,Z2138⟩,⟨Z3327,Z7416,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z330 71),Z4640,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1453,(R Z5546 u106 106),Z1453,Z1453⟩,⟨(R Z2347 u125 125),Z6774,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3608,Z7613,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z720 7),(R Z4986 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5640 u114 114),Z1724,Z1724⟩,⟨(R u119 Z2640 119),Z6919,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3830⟩,⟨⟨Z999,(R Z5121 u114 114),Z999,Z999⟩,⟨Z1953,(R Z5739 u114 114),Z1953,Z1953⟩,⟨(R u119 Z2914 119),Z7221,(R u119 Z2914 119),(R u119 Z2914 119)⟩,Z4170⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4503 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1195,(R Z5274 u106 106),Z1195,Z1195⟩,⟨Z2219,Z6279,Z2219,Z2219⟩,⟨Z3385,Z7475,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z362 71),(R Z4684 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1504 62),(R Z5573 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 Z2435 127),Z6806,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3670,Z7662,Z3670,Z3670⟩⟩,⟨⟨(R Z783 u12 12),(R Z5010 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1777,(R Z5661 u100 100),Z1777,Z1777⟩,⟨(R Z2714 u114 114),Z6955,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3868⟩,⟨⟨Z1025,(R Z5142 u114 114),Z1025,Z1025⟩,⟨(R u7 Z1984 7),(R Z5769 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4548,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2243,Z6615,Z2243,Z2243⟩,⟨Z3471,Z7517,Z3471,Z3471⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R Z4913 u78 78),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R Z1600 u91 91),(R Z5596 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2482,Z6834,Z2482,Z2482⟩,⟨Z3737,Z7719,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R Z5049 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z5680 u100 100),Z1823,Z1823⟩,⟨(R u126 Z2806 126),Z7003,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨Z1072,Z5170,Z1072,Z1072⟩,⟨Z2032,(R Z5796 u114 114),Z2032,Z2032⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7288 u52 52),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4388⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4592,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨(R u121 Z1279 121),(R Z5525 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z6750,Z2310,Z2310⟩,⟨Z3534,Z7581,Z3534,Z3534⟩⟩,⟨⟨Z641,(R Z4966 u78 78),Z641,Z641⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6871,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,Z7808,Z3780,Z3780⟩⟩,⟨⟨Z966,Z5104,Z966,Z966⟩,⟨Z1903,(R Z5699 u100 100),Z1903,Z1903⟩,⟨(R u119 Z2864 119),Z7182,(R u119 Z2864 119),(R u119 Z2864 119)⟩,Z4124⟩,⟨⟨(R Z1102 u54 54),Z5230,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2076,Z5833,Z2076,Z2076⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7371,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4480 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R (R Z5252 u100 100) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6005,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3341,Z7428,Z3341,Z3341⟩⟩,⟨⟨Z334,(R Z4652 u114 114),Z334,Z334⟩,⟨Z1469,Z5552,Z1469,Z1469⟩,⟨(R (R Z2396 u78 78) u106 106),Z6786,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3615,Z7619,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4991 u78 78) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,Z5645,Z1732,Z1732⟩,⟨(R u119 Z2646 119),Z6926,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3837⟩,⟨⟨Z1006,Z5125,Z1006,Z1006⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨Z2923,Z7232,Z2923,Z2923⟩,Z4182⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4514 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1203,(R Z5286 u114 114),Z1203,Z1203⟩,⟨Z2224,Z6423,Z2224,Z2224⟩,⟨Z3425,Z7489,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z366 71),Z4698,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1516 62),Z5581,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 Z2443 127),Z6811,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3689,Z7674,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5017 u78 78) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1802,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1802,Z1802⟩,⟨(R (R Z2718 u100 100) u114 114),Z6963,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3876⟩,⟨⟨Z1041,(R Z5150 u106 106),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R (R Z5775 u106 106) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7265,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4560 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1229,Z5512,Z1229,Z1229⟩,⟨Z2248,(R Z6695 u52 52),Z2248,Z2248⟩,⟨Z3491,Z7539,Z3491,Z3491⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R Z4918 u78 78),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1614,Z5604,Z1614,Z1614⟩,⟨Z2491,Z6850,Z2491,Z2491⟩,⟨Z3750,(R Z7774 u52 52),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z856 65),Z5060,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5684 u100 100),Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R Z7014 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4086 u78 78)⟩,⟨⟨Z1076,Z5176,Z1076,Z1076⟩,⟨Z2042,(R Z5803 u114 114),Z2042,Z2042⟩,⟨(R u121 Z3047 121),Z7314,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4404⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4602,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5529 u100 100),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R Z2319 u46 46),Z6755,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3550,Z7585,Z3550,Z3550⟩⟩,⟨⟨(R Z651 u73 73),(R Z4970 u78 78),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u65 Z1694 65),Z5622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z6876 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,(R Z7815 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z970,Z5108,Z970,Z970⟩,⟨Z1914,(R Z5705 u100 100),Z1914,Z1914⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7193,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,(R Z4142 u100 100)⟩,⟨⟨Z1109,(R Z5235 u100 100),Z1109,Z1109⟩,⟨Z2080,(R Z5841 u114 114),Z2080,Z2080⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7381 u52 52),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4488 u100 100),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u71 Z1169 71),(R Z5256 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6079,Z2196,Z2196⟩,⟨Z3355,Z7441,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z338 7),Z4660,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z5560 u114 114),Z1484,Z1484⟩,⟨Z2423,Z6794,Z2423,Z2423⟩,⟨Z3635,(R Z7625 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4995 u78 78) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R Z5653 u100 100) u106 106),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u119 Z2656 119),Z6939,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3854⟩,⟨⟨Z1015,(R Z5130 u100 100),Z1015,Z1015⟩,⟨Z1971,(R Z5757 u106 106),Z1971,Z1971⟩,⟨(R u57 Z2936 57),Z7239,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4204⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4528,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1212,Z5295,Z1212,Z1212⟩,⟨Z2235,(R Z6441 u52 52),Z2235,Z2235⟩,⟨Z3443,Z7495,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z370 71),Z4722,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1577 u63 63),(R (R Z5588 u100 100) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,⟨Z3712,Z7706,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),(R Z5025 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R (R Z5670 u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2744 u54 54),(R Z6969 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3881⟩,⟨⟨Z1049,(R Z5155 u106 106),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5780 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨Z267,(R (R Z4568 u106 106) u114 114),Z267,Z267⟩,⟨Z1233,Z5516,Z1233,Z1233⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨Z3503,Z7552,Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R Z4925 u78 78) u100 100),Z599,Z599⟩,⟨(R Z1630 u64 64),(R Z5609 u106 106),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2501 u128 128),Z6859,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3758,(R Z7792 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R u90 Z892 90),Z5065,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1871,(R Z5689 u100 100),Z1871,Z1871⟩,⟨(R u119 Z2854 119),Z7024,(R u119 Z2854 119),(R u119 Z2854 119)⟩,(R Z4096 u78 78)⟩,⟨⟨Z1081,Z5185,Z1081,Z1081⟩,⟨Z2049,Z5811,Z2049,Z2049⟩,⟨Z3071,Z7326,Z3071,Z3071⟩,Z4416⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5535,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2326,Z6759,Z2326,Z2326⟩,⟨Z3585,Z7599,Z3585,Z3585⟩⟩,⟨⟨(R Z676 u46 46),(R Z4977 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6902,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3803,(R Z7825 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R u28 Z975 28),Z5112,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1923,(R Z5713 u106 106),Z1923,Z1923⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7197,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4150 u106 106)⟩,⟨⟨Z1121,Z5239,Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5847,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7390 u52 52),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4498 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5268 u106 106),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2210,Z6219,Z2210,Z2210⟩,⟨Z3375,(R Z7466 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5564,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2429,Z6800,Z2429,Z2429⟩,⟨Z3653,Z7639,Z3653,Z3653⟩⟩,⟨⟨Z758,(R (R Z4999 u78 78) u100 100),Z758,Z758⟩,⟨Z1767,(R (R Z5657 u100 100) u114 114),Z1767,Z1767⟩,⟨Z2699,Z6951,Z2699,Z2699⟩,Z3861⟩,⟨⟨(R Z1020 u92 92),(R Z5134 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1975,(R (R Z5762 u106 106) u114 114),Z1975,Z1975⟩,⟨(R u57 Z2942 57),Z7243,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨Z194,Z4540,Z194,Z194⟩,⟨Z1220,(R Z5300 u114 114),Z1220,Z1220⟩,⟨Z2239,Z6587,Z2239,Z2239⟩,⟨Z3452,Z7504,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z526 76),(R Z4908 u78 78),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u127 Z1588 127),(R (R Z5592 u100 100) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6824,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3718,Z7713,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5043 u78 78) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5675 u100 100),Z1817,Z1817⟩,⟨(R u119 Z2758 119),(R Z6980 u52 52),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4068 u78 78)⟩,⟨⟨Z1058,Z5161,Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R Z5786 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7279,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨Z289,(R Z4580 u106 106),Z289,Z289⟩,⟨(R u57 Z1253 57),(R Z5521 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2278 76),Z6725,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3522,Z7573,Z3522,Z3522⟩⟩,⟨⟨Z620,(R (R Z4931 u78 78) u114 114),Z620,Z620⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5613 u106 106),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2506 u128 128),Z6865,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3763,(R Z7801 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z917,Z5070,Z917,Z917⟩,⟨Z1896,(R (R Z5694 u100 100) u114 114),Z1896,Z1896⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7032 u52 52),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,(R Z4110 u78 78)⟩,⟨⟨Z1088,Z5222,Z1088,Z1088⟩,⟨Z2064,Z5821,Z2064,Z2064⟩,⟨(R (R Z3118 u122 122) u128 128),Z7339,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4628 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5542 u106 106),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R Z2342 u125 125),Z6765,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3594,Z7606,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R Z4982 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5635,Z1712,Z1712⟩,⟨(R (R Z2634 u52 52) u55 55),Z6909,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3826,Z7834,Z3826,Z3826⟩⟩,⟨⟨Z982,(R Z5117 u106 106),Z982,Z982⟩,⟨Z1931,(R Z5732 u114 114),Z1931,Z1931⟩,⟨(R u119 Z2905 119),Z7212,(R u119 Z2905 119),(R u119 Z2905 119)⟩,Z4162⟩,⟨⟨(R Z1127 u94 94),Z5243,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5857 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z7406,Z3317,Z3317⟩,(R Z4470 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28339 ok28339)
