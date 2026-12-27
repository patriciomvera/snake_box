import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (node (lf 1630403) (lf 891813891356016662) (lf 1630403) (lf 1630403)) (lf 128108608413863)) (node (node (lf 110511187435657) (lf 116553870114827) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 6124985639985762959368) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198019) (lf 936849888569327652) (lf 13893198019) (lf 13893198019)) (lf 140754200363192)) (node (node (lf 5436088337) (lf 9371720692151699734552) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 909801897425715208) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 8191291226307494019142) (lf 1745107) (lf 1745107)) (lf 3211543)) (node (node (lf 101715094462613) (lf 112161729380396) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 909828289194442764) (lf 105015911211163) (lf 105015911211163)) (lf 14832853205) (lf 3162439))) (node (node (node (lf 1204357) (lf 774702701744422923) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 9372062992111659581512) (lf 10805829785) (lf 10805829785)) (node (lf 1745101) (lf 7453232287984164061210) (lf 1745101) (lf 1745101)) (lf 136355080093896)) (node (node (lf 9887652990688889487364) (lf 900825483422728199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 7674521149379438624776) (lf 11745468587) (lf 11745468587)) (node (lf 14832738445) (lf 101166210547750) (lf 14832738445) (lf 14832738445)) (lf 141304358887647)) (node (node (lf 1812127763) (lf 9371900836136794882072) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 828743704692031500) (lf 106114751766673) (lf 106114751766673)) (lf 14295916693) (lf 3244321)) (node (node (lf 10404224882845061103626) (lf 12482723892) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732417495893935505438) (lf 999876089399148556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 12913288357932668928030) (lf 3375445))) (node (node (node (lf 1409359877) (lf 3489988619) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 7305649331493499338784) (lf 15503777987) (lf 15503777987)) (lf 16040911023)) (node (node (lf 647185) (lf 13691314252) (lf 647185) (lf 647185)) (node (lf 59926672416805) (lf 7305649318299359805448) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 1044928579018358826) (lf 16040730831) (lf 16040730831)) (lf 3187075)) (node (node (lf 10268876933) (lf 918836583665713192) (lf 10268876933) (lf 10268876933)) (node (lf 1387172460461703204) (lf 6272586616372495335436) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 48933972287513) (lf 3195179)) (node (node (lf 10403094669) (lf 15435874356) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866527) (lf 7674593213570546450452) (lf 140200551866527) (lf 140200551866527)) (lf 1843297) (lf 3211615))) (node (node (node (lf 188423) (lf 1138728) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 139654620758136) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 8560181050895361425440) (lf 13490512009) (lf 13490512009)) (lf 991349)) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 7674638242969750470664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 936857586492899398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195149)) (node (node (lf 1302679) (lf 14630469672) (lf 1302679) (lf 1302679)) (node (lf 104465954029718) (lf 828753600296828940) (lf 104465954029718) (lf 104465954029718)) (lf 122610245066955) (lf 3391803)) (node (node (lf 990895282853150860) (lf 123157785346106) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 141300197744817) (lf 6125039690877872898070) (lf 141300197744817) (lf 141300197744817)) (lf 1153045214564942032) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 9150503904843137646664) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 891795195497594902) (lf 14161600707) (lf 14161600707)) (lf 127558852591782)) (node (node (lf 900803497552822404) (lf 425995) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727649128485) (lf 7305577260705321746440) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 891802892078989348) (lf 1679437) (lf 1679437)) (lf 893021)) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8781587002582412951560) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 8560289158177139441734) (lf 1794259) (lf 1794259)) (lf 3326231)) (node (node (lf 88520954912905) (lf 116559775957036) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844155546) (lf 1071957875780075532) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101305037) (lf 3293511))) (node (node (node (lf 1204359) (lf 954846692946640920) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 9371900864724097204300) (lf 123705863954585) (lf 123705863954585)) (node (lf 954875284611940484) (lf 7674611231267590848538) (lf 954875284611940484) (lf 954875284611940484)) (lf 15973564586)) (node (node (lf 9731940485) (lf 12885426187) (lf 9731940485) (lf 9731940485)) (node (lf 102816082649251) (lf 6272586614173472079880) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 7674737338654227218470) (lf 5436465223) (lf 5436465223)) (lf 140754603065534)) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 7674512144379207122956) (lf 864788446912544912) (lf 864788446912544912)) (lf 14967005335) (lf 3227941)) (node (node (lf 12550660251) (lf 954873077803057204) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 7674521155976508391444) (lf 106115691405487) (lf 106115691405487)) (lf 140202833862875) (lf 3490133))) (node (node (node (lf 9463472261) (lf 109960491499560) (lf 9463472261) (lf 9463472261)) (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 828755800662294560) (lf 48933703852103) (lf 48933703852103)) (lf 140203773452463)) (node (node (lf 385055) (lf 1008922873824018516) (lf 385055) (lf 385055)) (node (lf 11068532857727317475340) (lf 6494001586253917896712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1044936280431722544) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 1237015) (lf 1144016568389681192) (lf 1237015) (lf 1237015)) (node (lf 12416606375) (lf 7453178237092054122508) (lf 12416606375) (lf 12416606375)) (lf 66526963769369) (lf 3457325)) (node (node (lf 14832328845) (lf 105565599039546) (lf 14832328845) (lf 14832328845)) (node (lf 1581121) (lf 792714904183635988) (lf 1581121) (lf 1581121)) (lf 53332287299617) (lf 3342687))) (node (node (node (lf 1237127) (lf 94561490010123) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 6124949611188743929864) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638077641) (lf 1044923081460219936) (lf 15638077641) (lf 15638077641)) (lf 8121147495)) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 936849886690279432) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 114361558040656) (lf 123709085556881) (lf 123709085556881)) (lf 3326221)) (node (node (lf 48929945346069) (lf 16643981352) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 6494019602851450667020) (lf 16711622809) (lf 16711622809)) (lf 999920078253867210) (lf 3162431)) (node (node (lf 4228128799) (lf 9372062984415078187066) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 720658409657204758) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214564843680) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 35736342749209) (lf 9371900862525073948744) (lf 35736342749209) (lf 35736342749209)) (node (lf 14295867587) (lf 8191291199919214952470) (lf 14295867587) (lf 14295867587)) (lf 66527500755017)) (node (node (lf 221195) (lf 900822184887795723) (lf 221195) (lf 221195)) (node (lf 10920940888539839889416) (lf 8191020976244990836744) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12249124504285802504204) (lf 828759099599880230) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1810621)) (node (node (lf 14026940553) (lf 7822320290746845429784) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 8781695088973470040072) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1044957166320730200) (lf 14698569875) (lf 14698569875)) (lf 3522841)) (node (node (lf 6789122479188201341064) (lf 9150593961442522431532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 7674737324360576057356) (lf 12685107373) (lf 12685107373)) (lf 1810637) (lf 3244363))) (node (node (node (lf 1335435) (lf 1008889885857349643) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 123158993305676) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 7453340374375221149722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 11610988677) (lf 1008916276754251848) (lf 11610988677) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 828750301493461000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 936839987864404006) (lf 6375989323) (lf 6375989323)) (lf 17249067257)) (node (node (lf 14161240211) (lf 9372062965723380514840) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 8781316788803793485836) (lf 3959857203) (lf 3959857203)) (lf 14899888278) (lf 3227943)) (node (node (lf 14698373275) (lf 13690830900) (lf 14698373275) (lf 14698373275)) (node (lf 12953575583) (lf 828750302298767380) (lf 12953575583) (lf 12953575583)) (lf 140202833862863) (lf 3277145))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 792721501253402656) (lf 48933166964745) (lf 48933166964745)) (lf 974931)) (node (node (lf 1187979) (lf 1144030862041055243) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 747672310840082440) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 8560181059691454447664) (lf 53331750412365) (lf 53331750412365)) (lf 3383707)) (node (node (lf 1252017190694215686) (lf 13422362664) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12416508055) (lf 6272613637970259607564) (lf 12416508055) (lf 12416508055)) (lf 1794139) (lf 3309873)) (node (node (lf 12684894349) (lf 109963645616186) (lf 12684894349) (lf 12684894349)) (node (lf 175926222913568) (lf 8191246162823429537812) (lf 175926222913568) (lf 175926222913568)) (lf 12986944728738332016672) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 954857684640038923) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144907794593103878) (lf 7305541231908302716936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 747687704002871332) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13872496543863466164312)) (node (node (lf 1140957193) (lf 17046683659) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 7674701293364533772296) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 127555697705048) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260687)) (node (node (lf 18143619751945) (lf 954857684640104492) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 765688908372852748) (lf 34638576050203) (lf 34638576050203)) (lf 1810525) (lf 3326271)) (node (node (lf 6375596059) (lf 8043735284817523802176) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 7305649325995941199894) (lf 141300197630113) (lf 141300197630113)) (lf 1900708) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 1105931) (lf 548899) (lf 548899)) (node (lf 10625612834976808763408) (lf 9371954905720602493000) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1679561) (lf 7453205266386399789082) (lf 1679561) (lf 1679561)) (lf 16712016103)) (node (node (lf 1269899) (lf 12482723847) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 6124994647185017716744) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832738507) (lf 855785095410728998) (lf 14832738507) (lf 14832738507)) (lf 14093884496544902529118)) (node (node (lf 7674638256168252833928) (lf 112160387203096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 6051198665889813790732) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 102762974726248130400632852) (lf 3277083)) (node (node (lf 828750302635278472) (lf 9372062976718496792620) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548461) (lf 909804096448970764) (lf 1548461) (lf 1548461)) (lf 53332690034719) (lf 3244369))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 8265123246295321624660) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512067) (lf 7674755346455666966554) (lf 13490512067) (lf 13490512067)) (lf 1648386740299874350)) (node (node (lf 7527046280383705464964) (lf 13422911560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416811) (lf 6125057697579801018376) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 909828291207708714) (lf 7449862223) (lf 7449862223)) (lf 17249018049)) (node (node (lf 10182836929063844724740) (lf 11543085096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466531) (lf 7305586270103599759372) (lf 1466531) (lf 1466531)) (lf 53332287332425) (lf 3424553)) (node (node (lf 10805797013) (lf 1117009263874179124) (lf 10805797013) (lf 10805797013)) (node (lf 12819325103) (lf 8560009907512451268628) (lf 12819325103) (lf 12819325103)) (lf 14967070879) (lf 3440987))) (node (node (node (lf 1220741) (lf 126453166161960) (lf 1220741) (lf 1220741)) (node (lf 801734203301724323) (lf 139653010145376) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729796874249) (lf 101165807894560) (lf 57729796874249) (lf 57729796874249)) (lf 679987)) (node (node (lf 1695889) (lf 1117012563415990362) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 7305676339897124077576) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750363153) (lf 1044931877553242160) (lf 53331750363153) (lf 53331750363153)) (lf 3260681)) (node (node (lf 10671562903) (lf 13690830888) (lf 10671562903) (lf 10671562903)) (node (lf 12819161239) (lf 720652912099065868) (lf 12819161239) (lf 12819161239)) (lf 104576584825608357357895706) (lf 3473717)) (node (node (lf 990879889287708812) (lf 9150539925943575281722) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691389105) (lf 1044916484390453268) (lf 106115691389105) (lf 106115691389105)) (lf 123710025113761) (lf 3260783))) (node (node (node (lf 79791760605864921497911300) (lf 1144008871808172043) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 5534689829625983565832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 7305703376888051138596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 141303956185273)) (node (node (lf 2214731785) (lf 10200875032) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 891787498916200456) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 936853182003937342) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 10330573015638421454868) (lf 7822320301741961707564) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11585104749883086422042) (lf 7453277316283856453644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321749) (lf 3440961)) (node (node (lf 10805829787) (lf 123158187999296) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 747680007421476886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 57731273252903) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 9372062987713613070400) (lf 12819095707) (lf 12819095707)) (node (lf 1663171) (lf 101165136805910) (lf 1663171) (lf 1663171)) (lf 131407143297191)) (node (node (lf 684626317392527492) (lf 119852807651339) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128487) (lf 6493920521460625080328) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698537163) (lf 101166076330020) (lf 14698537163) (lf 14698537163)) (lf 1040507)) (node (node (lf 5436219409) (lf 10200973336) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 936823495189987336) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 8560226107782356140102) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 88520954929289) (lf 9371864818334892130348) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 936849886958714892) (lf 102816351084699) (lf 102816351084699)) (lf 14832853197) (lf 3211591))) (node (node (node (lf 1335429) (lf 864774695634010119) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 8043735291414593568844) (lf 12953329823) (lf 12953329823)) (node (lf 14295867525) (lf 6494019610548032061466) (lf 14295867525) (lf 14295867525)) (lf 16040681643)) (node (node (lf 9887797105876965343236) (lf 900825487650652224) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102815948431523) (lf 675614716802023432) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 999900283486847014) (lf 990906280989769868) (lf 990906280989769868)) (lf 141304358887615)) (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 7010429357724455305228) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832803989) (lf 3277089)) (node (node (lf 10404368998033136959498) (lf 1144016568389681204) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719620923834398) (lf 1071933684510818316) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 12913288357382577569822) (lf 3391829))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 9371954912317672259668) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 828753601639006240) (lf 15503843527) (lf 15503843527)) (lf 17114718415)) (node (node (lf 253963) (lf 13690830859) (lf 253963) (lf 253963)) (node (lf 11068262641749675245580) (lf 7674584199774221926408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 909828291610361904) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 14295441557) (lf 954865381221548072) (lf 14295441557) (lf 14295441557)) (node (lf 1387172460461703188) (lf 828747003226963980) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 66526426865689) (lf 3244331)) (node (node (lf 12684845205) (lf 16643981364) (lf 12684845205) (lf 12684845205)) (node (lf 17114325167) (lf 747678907909849108) (lf 17114325167) (lf 17114325167)) (lf 53332690018385) (lf 3244383))) (node (node (node (lf 319495) (lf 136348502523944) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 5460866824533992112136) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035271) (lf 936836689329520672) (lf 128107132035271) (lf 128107132035271)) (lf 958549)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 792708307113869320) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 108863999901766) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 1253401) (lf 15033172008) (lf 1253401) (lf 1253401)) (node (lf 104465551376534) (lf 7305658327697637818380) (lf 104465551376534) (lf 104465551376534)) (lf 122610245066907) (lf 3440955)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 828750302432985110) (lf 141300197744801) (lf 141300197744801)) (lf 1013431976714698912) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 14966841503) (lf 8265096218100487585864) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8191246163922941165590) (lf 14161633475) (lf 14161633475)) (lf 1071984270166769830)) (node (node (lf 900803498022609030) (lf 1138740) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112224777) (lf 7453151213295266594824) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 936838888352776228) (lf 44535388921869) (lf 44535388921869)) (lf 1711434936395595868)) (node (node (lf 14026940557) (lf 9150422813661565763608) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 999873890375893000) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 999910174259609674) (lf 1728707) (lf 1728707)) (lf 3408153)) (node (node (lf 101715631349909) (lf 9150539918246993887276) (lf 101715631349909) (lf 101715631349909)) (node (lf 846779546229620890) (lf 7453340366678639755276) (lf 846779546229620890) (lf 846779546229620890)) (lf 1843421) (lf 3342663))) (node (node (node (lf 1335431) (lf 981868290710913048) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 8265123241897275113548) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 7453277323980437848090) (lf 1630279) (lf 1630279)) (lf 1654954)) (node (node (lf 11611021453) (lf 1116998269764829248) (lf 11611021453) (lf 11611021453)) (node (lf 11745452195) (lf 7305604282303086018568) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 891803991590617126) (lf 6376005711) (lf 6376005711)) (lf 140754602934462)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 666609716570521612) (lf 105564995960976) (lf 105564995960976)) (lf 14161600663) (lf 3309861)) (node (node (lf 14698143899) (lf 1008916274136809524) (lf 14698143899) (lf 14698143899)) (node (lf 106115691405471) (lf 675621313871790100) (lf 106115691405471) (lf 106115691405471)) (lf 15101321423) (lf 3539285))) (node (node (node (lf 10000343173) (lf 112159246352424) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 9372062998708729348180) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 7305676353091263610912) (lf 57729796874311) (lf 57729796874311)) (lf 1144045712428351662)) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 11068532859376786243596) (lf 828753600028393480) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 7674737344151785357360) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 12885426216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606359) (lf 8191048000041778364428) (lf 12416606359) (lf 12416606359)) (lf 66526426767385) (lf 3178801)) (node (node (lf 10805747853) (lf 9150449853951027707962) (lf 10805747853) (lf 10805747853)) (node (lf 35738356162593) (lf 8560081965106489327636) (lf 35738356162593) (lf 35738356162593)) (lf 12986944728738600517712) (lf 3375457))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 6272523563778688778248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 6494001601647080685604) (lf 14027399305) (lf 14027399305)) (lf 8523800679)) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 101164197281800) (lf 7449485359) (lf 7449485359)) (node (lf 123709085524113) (lf 1044949475108126800) (lf 123709085524113) (lf 123709085524113)) (lf 3162383)) (node (node (lf 18143619768329) (lf 17046683688) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 828755799320117260) (lf 136902151184537) (lf 136902151184537)) (lf 999920078253867162) (lf 3244351)) (node (node (lf 6375612447) (lf 109964048269376) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 8560009908611962896406) (lf 106115288670369) (lf 106115288670369)) (lf 1153045214430625952) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 83571943604235) (lf 548875) (lf 548875)) (node (lf 35736342700049) (lf 119860189937736) (lf 35736342700049) (lf 35736342700049)) (node (lf 1679555) (lf 999881586957287446) (lf 1679555) (lf 1679555)) (lf 66527500754985)) (node (node (lf 352267) (lf 918836583665713163) (lf 352267) (lf 352267)) (node (lf 10920940892388331913224) (lf 8559955857719852957704) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027432139) (lf 7305703377987562766374) (lf 14027432139) (lf 14027432139)) (lf 17181671612)) (node (node (lf 11879587985) (lf 8265042148516679974936) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622121) (lf 5534689831825006821388) (lf 35737416622121) (lf 35737416622121)) (lf 1744981) (lf 3162395)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548475) (lf 891789697939456012) (lf 1548475) (lf 1548475)) (lf 1826911) (lf 3457357))) (node (node (node (lf 1597579) (lf 10201653272) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 126457528238156) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 7674701303260138422298) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 69826438291535)) (node (node (lf 13758472325) (lf 13422362631) (lf 13758472325) (lf 13758472325)) (node (lf 1417261) (lf 7305631303900850290696) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8560226090190170095654) (lf 7449731147) (lf 7449731147)) (lf 17249067233)) (node (node (lf 7748434236364146507923) (lf 837764092583575592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 6051207673089068548108) (lf 3557187603) (lf 3557187603)) (lf 14094483606) (lf 3260711)) (node (node (lf 120409073901723) (lf 1008922871206674484) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114341567) (lf 7305631310497920057364) (lf 17114341567) (lf 17114341567)) (lf 140202833862815) (lf 3342681))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 891813892027105312) (lf 57729259986953) (lf 57729259986953)) (lf 974899)) (node (node (lf 1187975) (lf 14630838362) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 8560036922513145774088) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 936845485422542896) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 1252017190627065862) (lf 1117002666804314152) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259559) (lf 6493974566855176880140) (lf 12819259559) (lf 12819259559)) (lf 52232909840411) (lf 3375413)) (node (node (lf 14832377997) (lf 112162668904506) (lf 14832377997) (lf 14832377997)) (node (lf 106115691421881) (lf 936830092259754004) (lf 106115691421881) (lf 106115691421881)) (lf 12986944727638820388896) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 981879282806915083) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 7453115184498247565320) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 8560036937906308562980) (lf 1663051) (lf 1663051)) (lf 1693419988264583272)) (node (node (lf 2214731789) (lf 837753097467265048) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 855758701897170952) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 130854232637528) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455)) (node (node (lf 48930482233365) (lf 11543150636) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909034) (lf 8191120057635816423436) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6510321755) (lf 3350935)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 738672808166719510) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1892455) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943735320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 126457259802696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758963845) (lf 7453223280784909303834) (lf 13758963845) (lf 13758963845)) (lf 15638257865)) (node (node (lf 1400971) (lf 12482723851) (lf 1400971) (lf 1400971)) (node (lf 10994520702001000833034) (lf 6493929528659879837704) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13758980237) (lf 891813892429758502) (lf 13758980237) (lf 13758980237)) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 8265096191712208519192) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 6124985642184786214924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12544308436063486623764) (lf 3293467)) (node (node (lf 828750302635262088) (lf 864793387331960884) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 8191264172823892541452) (lf 1564735) (lf 1564735)) (lf 69825498701855) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 1143997877296545816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 119860995244116) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 909811793030365210) (lf 13893181639) (lf 13893181639)) (lf 13503584176538181550126)) (node (node (lf 139275) (lf 954875280517398604) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 6272631650169745866760) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 936849888971980842) (lf 14027448523) (lf 14027448523)) (lf 17248821441)) (node (node (lf 10182981044251920580612) (lf 105557411659816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466515) (lf 7453160222693544607756) (lf 1466515) (lf 1466515)) (lf 66526963769429) (lf 3457321)) (node (node (lf 10805797005) (lf 14630469684) (lf 10805797005) (lf 10805797005)) (node (lf 12819325087) (lf 7674584206371291693076) (lf 12819325087) (lf 12819325087)) (lf 17114587343) (lf 3490139))) (node (node (node (lf 1351813) (lf 327687) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 9372063005305799114848) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 7305766425083811184672) (lf 57730333745161) (lf 57730333745161)) (lf 111830139851395718072385586)) (node (node (lf 1302667) (lf 1144034160575987723) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 765686709349597192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 1071953475720118320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293449)) (node (node (lf 10671562903) (lf 1144026463994478632) (lf 10671562903) (lf 10671562903)) (node (lf 104465954128038) (lf 6125057699778824273932) (lf 104465954128038) (lf 104465954128038)) (lf 104576584816600607743361050) (lf 3506485)) (node (node (lf 990895282853200020) (lf 9371900854828492554298) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691389089) (lf 6272586621870053474326) (lf 106115691389089) (lf 106115691389089)) (lf 141302345490593) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 102258474123275) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 5682263782215928414216) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 7674638258362913259556) (lf 13893214411) (lf 13893214411)) (lf 17181909224)) (node (node (lf 3288473609) (lf 1143997876691861528) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 8191246156226359771144) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 909835982286176326) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 10330573015638421438472) (lf 8265042159511796252716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105016045559963) (lf 792710506137124876) (lf 105016045559963) (lf 105016045559963)) (lf 6510321741) (lf 3506497)) (node (node (lf 10805829783) (lf 9150593972437638709312) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 6494019608349008805910) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61029808136231) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 7822338331533634011208) (lf 14966579355) (lf 14966579355)) (node (lf 1728707) (lf 7305766419586253045782) (lf 1728707) (lf 1728707)) (lf 130857454854342)) (node (node (lf 7379382255801213173892) (lf 123154362794036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 828743704423596040) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504387) (lf 1044936279626416164) (lf 14698504387) (lf 14698504387)) (lf 1007707)) (node (node (lf 9731940489) (lf 7822257240352062128152) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 8191291192222633558024) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 999907975236354118) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 101715631349911) (lf 8043735273822407524396) (lf 101715631349911) (lf 101715631349911)) (node (lf 855787295844221098) (lf 101164465717260) (lf 855787295844221098) (lf 855787295844221098)) (lf 1810651) (lf 3227975))) (node (node (node (lf 1597573) (lf 900803497418096664) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 8265096220299510841420) (lf 15100813471) (lf 15100813471)) (node (lf 1679493) (lf 828755800259641370) (lf 1679493) (lf 1679493)) (lf 1949898)) (node (node (lf 81000834017446539126980612) (lf 1008911876090232839) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 8191029983444245594120) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1044936279760633894) (lf 1695823) (lf 1695823)) (lf 140203773386943)) (node (node (lf 10403094675) (lf 9150566928849641881624) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 7305577262904345001996) (lf 105564995961004) (lf 105564995961004)) (lf 120960574963860) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 12885426228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 5903633724897170210836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15101321435) (lf 3424597))) (node (node (node (lf 1409392645) (lf 105557411561483) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 7305658338692754096160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718383)) (node (node (lf 385035) (lf 1117004866834595916) (lf 385035) (lf 385035)) (node (lf 11068532859376786292772) (lf 738665111585325064) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 936849889374634032) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 14295408773) (lf 12482723880) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461588500) (lf 7010456379322219577356) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 66526963769417) (lf 3309867)) (node (node (lf 14832328853) (lf 17046683700) (lf 14832328853) (lf 14832328853)) (node (lf 17114325151) (lf 8560036929110215540756) (lf 17114325151) (lf 17114325151)) (lf 53332690018337) (lf 3277151))) (node (node (node (lf 581639) (lf 139647037456424) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 5534653800828964536328) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 8191291205416773091360) (lf 114912455614601) (lf 114912455614601)) (lf 958517)) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8560081958509419560968) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 1044943977549987910) (lf 123709085573321) (lf 123709085573321)) (lf 3260685)) (node (node (lf 18143619768341) (lf 15435874344) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 7453232280287582666764) (lf 12953526425) (lf 12953526425)) (lf 122610245001371) (lf 3506491)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 7305631311597431685142) (lf 106115557171377) (lf 106115557171377)) (lf 1153045214564941984) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295834819) (lf 8560181045397803286550) (lf 14295834819) (lf 14295834819)) (lf 130857387475110)) (node (node (lf 1138699) (lf 139646432870411) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 7674512142180183867400) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493458444) (lf 999889283538681892) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2105565)) (node (node (lf 10805715081) (lf 105563317338136) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1044909887320686600) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 999913472794493008) (lf 1728659) (lf 1728659)) (lf 3424537)) (node (node (lf 101715094446217) (lf 119858310889516) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 855760900920426508) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832804045) (lf 3162443))) (node (node (node (lf 1597575) (lf 981868290979348504) (lf 1597575) (lf 1597575)) (node (lf 12953329817) (lf 119860458373196) (lf 12953329817) (lf 12953329817)) (node (lf 56630151028807) (lf 909828290133966874) (lf 56630151028807) (lf 56630151028807)) (lf 15973564586)) (node (node (lf 13758505101) (lf 954873081225707592) (lf 13758505101) (lf 13758505101)) (node (lf 12550791339) (lf 7453178234893030866952) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 8191246172719034187814) (lf 7449747535) (lf 7449747535)) (lf 1153061708313116862)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 8191020978444014092300) (lf 105564995944592) (lf 105564995944592)) (lf 14966907031) (lf 3162407)) (node (node (lf 12550627475) (lf 13422362676) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 7453178241490100633620) (lf 140200686117051) (lf 140200686117051)) (lf 17114603743) (lf 3178841))) (node (node (node (lf 11074084997) (lf 112155286634507) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 123159932829786) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 828759099197227040) (lf 44535120453641) (lf 44535120453641)) (lf 1007735)) (node (node (lf 647215) (lf 14227767307) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 7305658325498614562824) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 891809489148756016) (lf 16040845519) (lf 16040845519)) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 954873077803057192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 8559982881516640485388) (lf 12819308711) (lf 12819308711)) (lf 12691792317210304249880) (lf 3211569)) (node (node (lf 12684894357) (lf 7822320309438543102010) (lf 12684894357) (lf 12684894357)) (node (lf 175926223028272) (lf 7674737328758622568468) (lf 175926223028272) (lf 175926223028272)) (lf 12986944728738600517664) (lf 3408225))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 1630343) (lf 1630343)) (node (lf 10847144904496058220550) (lf 6493884492663606050824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012041) (lf 828753601907441700) (lf 15638012041) (lf 15638012041)) (lf 2039929)) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1044936277747367944) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 1071971072872398928) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211535)) (node (node (lf 48930482233367) (lf 1144050653250650152) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261784) (lf 7010528436916257636364) (lf 136352328261784) (lf 136352328261784)) (lf 999920078253801626) (lf 3277119)) (node (node (lf 2080595991) (lf 7822338327135587500096) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 6272631657866327261206) (lf 141300197695665) (lf 141300197695665)) (lf 6913024035) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 9060024331) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1745091) (lf 1044917583902081046) (lf 1745091) (lf 1745091)) (lf 57731273269289)) (node (node (lf 614411) (lf 954865381221548043) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 5903633718300100444168) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 792724799788285990) (lf 121510062301387) (lf 121510062301387)) (lf 2089087)) (node (node (lf 14027071633) (lf 109961363914776) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 5682263784414951669772) (lf 35737416605737) (lf 35737416605737)) (lf 48933972369429) (lf 3195163)) (node (node (lf 828750302635278484) (lf 136350985551916) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559213) (lf 8191246158425383026700) (lf 12953559213) (lf 12953559213)) (lf 53332690034767) (lf 3178833))) (node (node (node (lf 1335443) (lf 10200743947) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 136353133035596) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106405347334) (lf 7453376403172240179226) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 69826438291503)) (node (node (lf 112711552835717) (lf 13422878792) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 7674566185375712411656) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 999890383050309670) (lf 6375989319) (lf 6375989319)) (lf 17249067201)) (node (node (lf 1220629) (lf 900814488306286632) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 6272568601973985820684) (lf 3959840803) (lf 3959840803)) (lf 14899789974) (lf 3309863)) (node (node (lf 120409073868947) (lf 1035944469373550644) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 7674566191972782178324) (lf 140200686117039) (lf 140200686117039)) (lf 14967070927) (lf 3359067))) (node (node (node (lf 1155205) (lf 123151745089547) (lf 1155205) (lf 1155205)) (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 909828290536620064) (lf 57730333810761) (lf 57730333810761)) (lf 1007699)) (node (node (lf 1302673) (lf 14630469643) (lf 1302673) (lf 1302673)) (node (lf 103915728511141) (lf 8781397851398063046664) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 8560226095687728234544) (lf 53331750395977) (lf 53331750395977)) (lf 3211529)) (node (node (lf 10268893331) (lf 981896874993221672) (lf 10268893331) (lf 10268893331)) (node (lf 12819259543) (lf 7305631306099873546252) (lf 12819259543) (lf 12819259543)) (lf 104576584825608357357961290) (lf 3391797)) (node (node (lf 12684796045) (lf 8265096210403906191418) (lf 12684796045) (lf 12684796045)) (node (lf 106115691421873) (lf 8191291198819703324692) (lf 106115691421873) (lf 106115691421873)) (lf 123710025212113) (lf 3539297))) (node (node (node (lf 79790579942186610048679940) (lf 1008900880973791243) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515811) (lf 630578720528236552) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 828755800930730020) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1693419988264583256)) (node (node (lf 3288473613) (lf 900803493189976088) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 7453376393276635529224) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 7674737351848366751806) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326223)) (node (node (lf 48929945329673) (lf 102266124582956) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 828759097855049740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241869909) (lf 3375425)) (node (node (lf 6375596055) (lf 9150539929242110165056) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 828753600967917590) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61029942616135) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 83565568262155) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 136352864600136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1745097) (lf 6272640667264605274138) (lf 1745097) (lf 1745097)) (lf 136904835915977)) (node (node (lf 1663115) (lf 1116994971229945914) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 828744803935240200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832771277) (lf 909828290939273254) (lf 14832771277) (lf 14832771277)) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 6272559594774731063308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 12544308438262509879316) (lf 3178785)) (node (node (lf 1269787) (lf 954865381221548084) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8781559983183671934988) (lf 69823350956091) (lf 69823350956091)) (lf 12913153249393756454942) (lf 3293521))) (node (node (node (lf 1089541) (lf 94567060045864) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 9371927890719907987540) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486189767) (lf 8191264180520473935898) (lf 127007486189767) (lf 127007486189767)) (lf 17114718439)) (node (node (lf 253969) (lf 981896878281670732) (lf 253969) (lf 253969)) (node (lf 59926403964965) (lf 6493992579054663139336) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448519) (lf 999900283755282474) (lf 14027448519) (lf 14027448519)) (lf 1157564758855778496)) (node (node (lf 10268876947) (lf 116553870114856) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 675616915825278988) (lf 12550824099) (lf 12550824099)) (lf 53332287332377) (lf 3522857)) (node (node (lf 12684894363) (lf 15033172020) (lf 12684894363) (lf 12684894363)) (node (lf 17114325179) (lf 6494001592850987663380) (lf 17114325179) (lf 17114325179)) (lf 17114587295) (lf 3539291))) (node (node (node (lf 1105927) (lf 1105960) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 7674737335355692335136) (lf 14027399367) (lf 14027399367)) (lf 1728691)) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 828759097586614280) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396576851988690042896) (lf 909831590682116158) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326217)) (node (node (lf 1253527) (lf 14227767336) (lf 1253527) (lf 1253527)) (node (lf 104465954128022) (lf 6272631652368769122316) (lf 104465954128022) (lf 104465954128022)) (lf 122610379350219) (lf 3522869)) (node (node (lf 990895282853200012) (lf 119859250413626) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197744825) (lf 7305604289999667413014) (lf 141300197744825) (lf 141300197744825)) (lf 123709890896033) (lf 3309935))) (node (node (node (lf 79791760605869320014209030) (lf 105557411659787) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 5903624711100845686792) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980291) (lf 792723700276658212) (lf 13758980291) (lf 13758980291)) (lf 17181909176)) (node (node (lf 5435957257) (lf 7084324427007554584600) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 8560181037701221892104) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 8560199086184591867974) (lf 5704933443) (lf 5704933443)) (lf 3326229)) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 855785093665898508) (lf 105015911276715) (lf 105015911276715)) (lf 6241820749) (lf 3522881)) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 7305703369191469744150) (lf 1597507) (lf 1597507)) (lf 131407277777095) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 112163608428616) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7674737329858134196246) (lf 13624729795) (lf 13624729795)) (lf 130857454854310)) (node (node (lf 900799099506311300) (lf 1105972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 7010429355525432049672) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 7674737337554715590692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007675)) (node (node (lf 10805715085) (lf 8264979098121896673304) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 8560226073697495678984) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1044943972181147718) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 101715094462601) (lf 8265096202707324796972) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221082) (lf 999900281742016524) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305045) (lf 3260743))) (node (node (node (lf 1138823) (lf 900803497686532120) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 116561923440716) (lf 106113677910169) (lf 106113677910169)) (node (lf 1745029) (lf 7453250302382673575962) (lf 1745029) (lf 1745029)) (lf 1949866)) (node (node (lf 9887797121270329483274) (lf 1008911878707740736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550774955) (lf 8559964864919107715080) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 1071957877524906022) (lf 5436465227) (lf 5436465227)) (lf 140754603065566)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 7453151215494289850380) (lf 97318457409680) (lf 97318457409680)) (lf 14967005383) (lf 3195173)) (node (node (lf 10671579283) (lf 1116998268757737524) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 828744804740546580) (lf 12953575611) (lf 12953575611)) (lf 123710025195727) (lf 3473749))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 747685504979615776) (lf 1646665) (lf 1646665)) (lf 140203773452495)) (node (node (lf 647179) (lf 981901276328181844) (lf 647179) (lf 647179)) (node (lf 11068532859376786292748) (lf 8560027915313891016712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 101166881636400) (lf 16040714443) (lf 16040714443)) (lf 3260675)) (node (node (lf 954846693886673028) (lf 1116994970222805032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819308723) (lf 7305604284502109274124) (lf 12819308723) (lf 12819308723)) (lf 53332287234073) (lf 3391789)) (node (node (lf 12684845197) (lf 1144050653250650164) (lf 12684845197) (lf 12684845197)) (node (lf 9371810785588751483038) (lf 828755799856988180) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332689952801) (lf 3318163))) (node (node (node (lf 1122439) (lf 139646432772107) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 6051162634893771505672) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147913) (lf 999887084515426336) (lf 128106595147913) (lf 128106595147913)) (lf 8523817079)) (node (node (lf 1433759) (lf 15436177510) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 891813890416492552) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 1071965575314260038) (lf 123709085556937) (lf 123709085556937)) (lf 3293453)) (node (node (lf 13745439023113) (lf 1144040757645852712) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 8560036924712169029644) (lf 16711688377) (lf 16711688377)) (lf 120410684874907) (lf 3522875)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 7674566193072293806102) (lf 106115557171361) (lf 106115557171361)) (lf 9445746397716005126304) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 9150539933640156676168) (lf 1318945) (lf 1318945)) (node (lf 1646787) (lf 936831191771381782) (lf 1646787) (lf 1646787)) (lf 1908841)) (node (node (lf 106507) (lf 864793387331960843) (lf 106507) (lf 106507)) (node (lf 10920940892388331929636) (lf 666607517547266056) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124504285601153036) (lf 828755801064947750) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2105533)) (node (node (lf 11879456905) (lf 9150449835259330035736) (lf 11879456905) (lf 11879456905)) (node (lf 26941189365801) (lf 1071931485487562760) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 1044949469739286608) (lf 14698569923) (lf 14698569923)) (lf 3490073)) (node (node (lf 101715631349897) (lf 123156845821996) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 7453376395475658784780) (lf 12953559227) (lf 12953559227)) (lf 1810645) (lf 3195211))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 9371927886321861476428) (lf 15100813465) (lf 15100813465)) (node (lf 12027628456416746422278) (lf 101165405241370) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7315497005)) (node (node (lf 112711552868493) (lf 1008916274136809479) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 693629115311538184) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 8560181054193896308774) (lf 5302214727) (lf 5302214727)) (lf 140203706269886)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8559955859918876213260) (lf 1466419) (lf 1466419)) (lf 14899888326) (lf 3211559)) (node (node (lf 14698111123) (lf 1117002666804314164) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 6125039689778361270292) (lf 12953575599) (lf 12953575599)) (lf 15101321375) (lf 3227993))) (node (node (node (lf 1122437) (lf 116557292929064) (lf 1122437) (lf 1122437)) (node (lf 11476967587) (lf 126458467762266) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 7305703374689027883040) (lf 57730333745223) (lf 57730333745223)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 7674593206973476683784) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 8191246178216592326704) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 1252013892092182534) (lf 1008916274136809512) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308695) (lf 8781343810401557757964) (lf 12819308695) (lf 12819308695)) (lf 12691900407449987383320) (lf 3244337)) (node (node (lf 14832378005) (lf 8265042167208377647162) (lf 14832378005) (lf 14832378005)) (node (lf 175926223028256) (lf 891794095985967124) (lf 175926223028256) (lf 175926223028256)) (lf 12986944728738600452128) (lf 3440993))) (node (node (node (lf 1122313) (lf 918828887084204043) (lf 1122313) (lf 1122313)) (node (lf 10847144907794660253702) (lf 828739306377019400) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107132035209) (lf 7305658340891777351716) (lf 128107132035209) (lf 128107132035209)) (lf 66528440295513)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 7305766411889671651336) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 122058139484248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244303)) (node (node (lf 48929945346057) (lf 864785690750517292) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 7453250294686092181516) (lf 1531963) (lf 1531963)) (lf 990912328639266970) (lf 3309887)) (node (node (lf 4228112411) (lf 8043699256020504772672) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 6493992586751244533782) (lf 141300197695649) (lf 141300197695649)) (lf 1908901) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 105562176487435) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 9150593976835685220424) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295867593) (lf 6272613645666841002010) (lf 14295867593) (lf 14295867593)) (lf 66527500509225)) (node (node (lf 1155211) (lf 981886979388424203) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 6051207670890045292552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 8560081975002093977638) (lf 114912724082829) (lf 114912724082829)) (lf 69826438225983)) (node (node (lf 14027202705) (lf 9150485864056349065240) (lf 14027202705) (lf 14027202705)) (node (lf 35737416572945) (lf 5903624713299868942348) (lf 35737416572945) (lf 35737416572945)) (lf 12544308438262711230546) (lf 3244315)) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 8560181039900245147660) (lf 1581245) (lf 1581245)) (lf 69825498701915) (lf 3211601))) (node (node (node (lf 1597587) (lf 10201686040) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 139651667968076) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106338197510) (lf 891797394520850458) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1648378493358686254)) (node (node (lf 13758734477) (lf 13422362635) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131661) (lf 720650713075810312) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1044926379995103270) (lf 7449731143) (lf 7449731143)) (lf 17249018081)) (node (node (lf 46732801155093) (lf 1008900880973791272) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 6493929530858903093260) (lf 1532083) (lf 1532083)) (lf 122059885166742) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 14227767348) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 720657310145576980) (lf 140200686117023) (lf 140200686117023)) (lf 17114587355) (lf 3391835))) (node (node (node (lf 11074183301) (lf 126452897726504) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 936849888300892192) (lf 48933703852041) (lf 48933703852041)) (lf 1007667)) (node (node (lf 1433745) (lf 14630871130) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 6494019600652427411464) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 999895880608448560) (lf 44535388905489) (lf 44535388905489)) (lf 3227913)) (node (node (lf 10268893331) (lf 1008918473160097832) (lf 10268893331) (lf 10268893331)) (node (lf 12013854871) (lf 7453205258689818394636) (lf 12013854871) (lf 12013854871)) (lf 104576584825608357357961242) (lf 3424565)) (node (node (lf 846764701211852940) (lf 116560715481146) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691421857) (lf 999880487445659668) (lf 106115691421857) (lf 106115691421857)) (lf 141302345490641) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 8559919828922833928200) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500821782538) (lf 828759099465662500) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1693419988130267224)) (node (node (lf 5435957261) (lf 1008889885857480728) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7674737322161552801800) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 891817185730150462) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178773)) (node (node (lf 48930482233353) (lf 105564659515436) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957843482) (lf 7305703363693911605260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 6241869901) (lf 3408193)) (node (node (lf 6375858207) (lf 119859653066816) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 7305658333195195957270) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 61029942616103) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 774702707851493400) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 139651399532616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646725) (lf 828753601236353050) (lf 1646725) (lf 1646725)) (lf 16712016073)) (node (node (lf 1155085) (lf 1144016568389681163) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 7305586267904576503816) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027432077) (lf 936849888703545382) (lf 14027432077) (lf 14027432077)) (lf 14093884496544365527102)) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 6493920523659648335884) (lf 106114751783085) (lf 106114751783085)) (lf 12544308438262711230484) (lf 3211553)) (node (node (lf 50031738740763) (lf 981886979388424244) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 936825694213242892) (lf 69823350956063) (lf 69823350956063)) (lf 105785658228184424664121374) (lf 3342673))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 123159530176596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 936833390794637338) (lf 15503794375) (lf 15503794375)) (lf 16040911055)) (node (node (lf 385041) (lf 1008918475777507404) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 828752500516749320) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 936842186887659562) (lf 14966989007) (lf 14966989007)) (lf 3162371)) (node (node (lf 14295408787) (lf 426024) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 6125012663782550487052) (lf 12550824083) (lf 12550824083)) (lf 66526426865737) (lf 3162411)) (node (node (lf 14832378011) (lf 1117015860944044084) (lf 14832378011) (lf 14832378011)) (node (lf 140200551866543) (lf 828753600833699860) (lf 140200551866543) (lf 140200551866543)) (lf 9371954918371161129118) (lf 3162463))) (node (node (node (lf 73735) (lf 327691) (lf 73735) (lf 73735)) (node (lf 10773096719422698307588) (lf 139653412798566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012103) (lf 891800693055733792) (lf 15638012103) (lf 15638012103)) (lf 1720498)) (node (node (lf 1695883) (lf 15033171979) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 7305703361494888349704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292496) (lf 104465953390654) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3178765)) (node (node (lf 1237139) (lf 1008926169741606952) (lf 1237139) (lf 1237139)) (node (lf 101167016493206) (lf 8560027917512914272268) (lf 101167016493206) (lf 101167016493206)) (lf 121510733373595) (lf 3359035)) (node (node (lf 990895282450497676) (lf 9150566947541339553850) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691323553) (lf 7453178242589612261398) (lf 106115691323553) (lf 106115691323553)) (lf 141302345375905) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 112155286732811) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241189) (lf 6051198663690790535176) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698520779) (lf 8560081973902582349860) (lf 14698520779) (lf 14698520779)) (lf 16712007864)) (node (node (lf 3288604689) (lf 94568200896536) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8781541966586139164680) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 936857580050448454) (lf 5704933395) (lf 5704933395)) (lf 3162391)) (node (node (lf 84122774184073) (lf 9150485875051465343020) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 891813890684928012) (lf 105015911276699) (lf 105015911276699)) (lf 15101305051) (lf 3547567)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 792716003695263766) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p33690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381a747c5fb086d3a3601f80a49d1717042d046f3819e1bcc3e387dd0c753a2606c832a9cf703ec2578e7a9d0b129c02f83ff1d093a1e02f8e85889a10c2740ce81019d3a0e02f844d08693a063778e2300f11bd637a80ce8b471a5c2d1414d80be05ac0a64d498b8e352273fce230f3139f634b83a49cf70a342298e0f80be383a6eac16b1ba939e637580ce9b8f371c1354e7780be09f402180749ceb0dc41d04e739c461d3a738c16b01f20a0417387349cdf0f2c18e4e6d8b8e13826e9c1e301aa039c34b83a307920caa39ac05f1c061f1c39a8269002a001c6e94e0380be1b6c3838e029cd7017c0b581508edb1f6c3b64ddd819e377410f4e6981aa039c19547458f8e1d12733c24f05b91e2e3b9878a9ccb0f64195472d8e5a033a731c05305a6398612782648ddb1bb40674d49819e13846a486ea9cbf04241914e5d9c4a086272dc05f01e2028403b8e599c461b8a72bc12102950a5e1b882969cab080c729c2fd078d394604982969c73198471c4e4f862a0f42366c6cd0e7139361ce83cc9c97202c3b0c7fd0ec1375602f80f903ce3752724c7030e41391e089832a8dd31e7c3b986e88dcf1d143e386e69c8b0bec1954e438fd61de2364c6c90f3d390602981de9c7f19cc71ec68b0fd21ff43fd4dd5843237543904e3b8eb21cee3f0873a8ceb198427d85430aea19d2367c6cf0f5138e633386728f6f1ff43db47eb8fda1faa6d2c6f3019d1e8e3fe87a29aef199419883428e7f1cfc6bb83188ebf36943af4e3786620d02403c809100e36c271ac10d0306020a719c4c101d938c626685be9c3719941988e1a9c5f018c3788733019e18cc1384de385321d060678de30e8138b63fa873e9c57091c2fd82709c531f943984e27824237e2712c7211c471f9436b4e1580c60a0470a4e2180c2053270fc16b043137e60308df89c3b040c0674e1b8682364c1ba4e1990121d7a70bc665068236bc339474d8e821d3418d4d6d809635b270ac04100e91b863fb86e08da3370c18d469d8da21a72362c0cf0dde1b14398826e9c271fdc3a04e0980c638226fbc1e5019e028c396c6eb0fea1b7a365c78b0d93033c36586f48d831cb439a86c10d921b4c3c48df69c231bbc0674e0f819e1bac37786c10d8a1b4c3c28df79bee01e2706c7e50f09382e39a87c70f113826123826a9c0f17ec702c3ff086d380e03a8005029538060268d569bff028418c86e10e9b1fdc3a64dfd813a12ec0764dfb9bf6033a381c7e50e0537ee38187e50ddd37e606786ef0d8a1c0c0a947518d921d426fbc00908611bfe3fa86fe9bb701846ed4df582c6020a6f9c0751b83033c6e086d28e331f6c38c4df18f021c726e5c0631b96033a6e7cdcf0e5937be0f6814a9bdb0c1c1af4deb8fea1cb26f4c0670105379e10181dc8e2b1fdc38a47818fea1e026f2c0cf0dde1b143c2842e9bc71fdc3764de18d82377e38e821a9b97372c3794ddd9b821c726edc1211bb3033c6ebc6ef1bab1b14381814c8e0b1c143ed87329ba7052c03a8dd18dfe373e3fa86d29b9b1c7c37cc7f70df1372e1348dc98d921cd26e3c735019e1b2437941b7813206da6e2c24704d106de09581b69b87033c3a58dc18fea1baa044c067011136fe333869b1a3619c26dec0250072099269fc04f1a7d1b4640386d10ff31fe43454dbb813206da6dcc42b0a6534763338d1c9b6f03a41e34d939b261d7a6dac2550cbd187630e867a8ceb14643d486750d9f1b3c3f84db382ba0d7a6d8c6671b2d36266c4875e9b5f1fa43aac7fd0ea936b618683cc9b3b1a2c2e78d9d0ff536ae35c83670cf936a63e886cf0ef60f3a6d3cd610075369636887749b4708541e74da18b96367e3d18d9d8ffa1f326cdc5011b33163c0a185249b2f1a0c34e47578eae0f3c366c6cd0ef136564038d9390121d4a6c8c3431ac71a2c6b187569b1f198433a47a58fda1e926c6c12f0cbd1c3e367870e9b171eec3e987648f6b20243da4d8990121f9a6c3c7ed0ead36161cb86929b070c0c15844f78b961fac3f687ce89db13b406c84f69b03008401b84289aff0944127838a9afb019c08780829a8b101c6a24d7b9af62c0c2258af89af735bc583844f15ed35e618d872d1aef1fd43a54d7587220e2a3b4c7f50ed135ce35a8d71872a1a4a6b7c45508922bf26b6c067021a06240424d6b8012001400084a9089210bc0a68d698f0e359e3ed87049acb037c072803a9ac71fb43ff4d6184a2197a6afc4cd01d935762c484a28d031ae43404d5b894e137a6acc5970b9d063e0868067031e020a3dfc7f50f7d355e033846f010d35562ec84bf09e9354e033810f010d3546033846d010d353e08983289a9b044c6a5c3eb065535263fa87949a8f0bfc3254d45813a130c24345dd8bbe17743494d438bae17543494d39813a100c69c4d41897a01b422e8401088934fe033811108d6021a69ec1ff0bb212fc2df4d3b80ce044423580849a73124c25d84869a6f1a2c1e687fb0ffa1dda69ac5911a670e643494d31872e34be2c886929a5b1554695c68b0f6a20243fc4d2984a60ac2693c6850aee18bc692c2c50d161d243f088009a4704a409881da9a43139427580ec9a3f198433386830c12183430786311a3b19cc34d8d1b8fce346640488069a2f198430b85450ced345628285070075344e33086750ca60d02338c6610ce1) (ReplayFast.packedGroup 6 0x1382798c3c707263cc26e5c2ed048e024c6e54f438e0605427a0c2ff06453cfe17f83269d8701a47614f3d8912028a79dc3df1e730bf47234f3785e2384279ac6b50d513cce1b881ef03413cc619b838a9e5f0f6417e832a87570eac0764f2d85fa082c75a4d5f8416357a795c5c909b53ca602d84289d9f081c0348ece9e4f17cc2224f258436028c791c6e10e3d3c862be868a9e3f09ac00c84309e2b133478a4f1d85ce17dc31b4d5f8616357a78dc6fb0dc53c66382826e9e2f389410d4f158d4a3bf2789c33106e53c4610d87210e06052a6abc1111aad3c3e6f58ea49e1b172410d401b9c42359c00d4f0b897a13ba715c1071c553c262f9862087bb0f743494ee39dc61b4a783c40108513c0e3c686f50da61e2c7814f0588ae01f2781c0791e03002421741398fca04e277fc5c5043639267248e209bbf1e346ef4efd8616192a6bfcd7f04c93bee6e482689df31f1c31c4ef79cf21bda77ac02b04c92e660ba8b989cf739ec03e4ef386de0682778ce2300f13bbe2658eed8802111275bc0fb08ae3ada775c6d31bd609a2774c30b1dcf132c07646a386161a8c1e34ee58252197a771c6ff02993b86085849f01711cfe04982b5048a1cfa76fc6e31dbb1c0c710474d85ca09143a682989db71a2c3be83ce9db3101432f4ed783e21e3276ac0751ba237ba75bc4ad09b93aae358867c9d1b1acc2d686a69d0f01d473dc6d31cf31bfc7104189821a0624738c04b1bd139be173827b1bff03d402382bf1bfd39b63998d6702a5396e7148ea49c5f05ac6f74e2b8bba13d2713c70302a5387609081528e7f0b9439f4dff811e37fa396c08f0e59371e0318dc68d8b018c362469d8d061a7270dc2f51c5d37de0798df69c0b025473d4dbf895e3aaa360c0650d811cc60318730852f024c14b4d7b895639b26b7c2e91cdd168e25c85a29a3b0bcc713480980ca38aa402c4b11c09200e0478e5a90031a0c68e47fd8c1e35ea0a5c1e702951fee0368eb6829b079c0a647f783ce39c23fac4a91d0d1fb60478e8c8fcb1a1c70d47e180ae09923efc6831b7d1f7622b8d6e80f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e45598d0a15622aac6850aa9068604881a084d3018c13440a5811e029214cc0930531068e04881a2834b02440d2443380ca10ca218c0650861028604780a088eb025423a442f80ca10ba21bc065086d10d6032843484db018c136427180c609c2135c06304d509be031826e82a701840a9414f80c2053a0a8c06102a111de04a84768147023c05140a7811e029a1a1c66506850d1633283448a37198c28d451f8cc6147a28ec6630a3914663318518868319941a0429d81260a7223cc09508f119ce33086728d331a0c34c43738d0e0dca2adc6850ab5155e342855686f31a1c1bc43778d0e0dda1bac68706e919de33086768a2f198c28b469b8d061a6a34fc6830d3d0a6e049829a8fb701a470e47398fda1ce2386c7ed0e191f4e3fe87fa8e8f1ff43a347af8fca1eba394c7e50e511bee3f286fa8f1b1fd473c46bf8fea1afa3bfc7f50f191df63bf877c8ecf1dfc3b3475d8efe1d7239ec77f0e791c463bf87108fa31f4c3e847bb8fa61eea3d4c7d30f511e4e3f087928cb7202432d47738ee61f7a3e4c7730f911ece3b987b28f3f1dcc3cf47c78f8e1f72395c7c70e551f163ed87c48f631f6c3d847238fb61c8a361c7f70d851c9e3fb87268d17201434547ff90061a2a3fdc7fb0d151f8e400868a8d8f1ffc345465b8fc6196a00dc6c700351b0e361801a8d7f1afc00d4e5d81f2017c72e4ea580c63a926f7c12100c237ba75cc1e51d713b4e08280491bd138de3328e369c6b019c71a4d838136360a6aac1151aa9121e04e84868173025c05c427980d609e2158c09b056134a604d8d28888b01b4222408580ce0212045c0670115021e03380869aa701346a94e0182223802768c6b30d253b3e1858e328e7f1cfc14c4ecd80d2012471a4e5d9cba01d275cc0911d71385624f84f08daf1b5c3f2874f06391d263f0874883b303ec70a41d783b21a440eb431985d203fc1e583189beb012408280671be9395e0f780631cad3b2e2df8ec58a1215ba73ace030edf1f1c3b74dc585e6018c0f78e7507f63712398c2f303de0dc46e283a507f71cc43f2876a87e70fec34783f29d6307cc39a4d7d809a35f270ec04b1d611c4e3fa87129bc3023c07a82bf008e0282375c0ff012a38742e48de10dd5052e08e81650295020e035810f01060bec7624ec985be3b1e084832a9d8b0d941954ec383f603b2760c15d0a651bc621f8532819f033c37887db0f8a16723a0c741053934ee0278d3a9d7f019c02680869d7b1bc40674e1d894e387275dc04d031d3ae608f81a09d6f045c25e80ec9d6b045c759c4bf01d91cb639680a49d6305fc0414eaf85fe0caa6ebc05f019e017c6eb478587960862377c0cf0dde1f943c28e829d5b1e043694eab80be02543658e849d5304840f68df89d4f12242784ea585da3712751c17704353a8608b8e9e8f1f1fdc3c74e9f81360be40764e9d80be033c37587f50da601e40038dc69d37033c37586ef0fea1f94369878500ee00242174e998f2a138274bc06b05f603b274ace25043d389e0f780911c4d3a4e06c8e9181d60c9a747c0cf0dde1f943c28e8e9c0f033c37787e50f0a)) (q (ReplayFast.packedGroup 6 0x1a4c87ac58f0b2210a2879c0e301a60caa5dcc5850d252ebe035806717722ebc1428a7c97972f2c5418285177943c68398d76a1df01ac0338acb19220a1c63650ed850209f463b50eb8502206a874c06d00d61822873c5fb15bd439607280d309e9438e36c8787089a10bc00480769eff07a47bf50e19ba20542360c6c104d5437e097812703b5437619b8391070d436e2c281e0a1b3090c86bc2f504d53bc626d8ef10f31435602481050109434e6b28444a1a3132c22250cf8c02411a866c49b2197100c24350c9823e068a3bfc5631b751c6e1b882b70e36068400280150efd1c6e38d87190e8a1b9414b80070141431e1c98d2e9cfb07dc17b8e7c8eff0b943bf4e1d83da3872862c06103ea3692861c0d301a2100c02c803aa1830bb413850bf83e6054a85ec105010d42ee3b98636a1730ef47a448e78bc2404c69045e79e923a3418585ad0d6619a485b88e711c6190c2f350b78c7a3a322f3c58b1f3e179211ec23d09d2179a85ac1150bc942ce1cc81dd1efa04946dd505b9d1a15fc82d8f73098e3d24746830b0b5a1acc83190131f3d42367a4908d06aa42a2858cf9f214d3f9e1c78fe6a15f01a4033823b032542b60358279006203b2855c38f0d2542a6280865e9ae31aec6b850778ca2194c83b50a78b16179a852c3b320d5428e0fe9002a143199c3384fd58be2016c7ea509f8542189a248c7e30f26124284ec68d08f6128a84dc5730b2e155284cc399016e0b7284bc40f083e00ea84ac09d013618aa6b1c6651ac5424e21f86089ec33d8403c50918d7219f2847c09d013216142b6508d8a0216b4298508b89ce17aa844c097005e007c04c814703bd421e2c884a2a10b192c31650838c621a6a840c7e90eaa35da724ce49043d41fe3ae87f31b1d358e6b18e36a0fb1fa43aa8e36a0f714f483cc4fb0a3141de28c9075868641ce3ae87aaa0e3007c837c03104c941b601f8074a0d71ad4355506986560b6a833c2dd01ba034419550658d0e1f4a831c5ad0bc9418627a84a2a0bf0cc46c8505d8b2e155a82dc09d01323b1282cc03f00ee39643f65057845a0fda82ac0970132162c11781dca0a73f4c28b50518602094c13c504f85f6411a826c0550171412e12b865ea093024c1728da4a08f093413c504587323f62821c4050a02186c2145041822e13ca35fc06304861afa7a7c4011e9d40fe08983eb064540f62fd8434a0770254258878ca0730a34652503785e607dc708503582de0542819c5c30b4140c608482d1017140be089902d83fa03b2815c113205307fc076502785f20c9a812c4bd09e1408617c9020a04732fc17c8cd2a0430b3480fc24f0561344e1e787770ef21d543f58d12900f201c3f3501d887200ea809c0692025406e80180ed01320e2a80cc3ff095e11447bdcf7b085d405e595816f162540560b3817517fd404e0368534a023132c353500f822a041c594500d89521134759ceb30869402e01f848b01451dfe15b877ea013015c0a3477f81421b9c728400d89660bc407b848b01461b7c716877f08ea11dc00680191f16067c14e50079cfe1372802ce5901413cf6078803f0bb23cf4277500381360c0c07650019a722c9a7ffc11d02422c527fec12f1b753fee0308dd89ff3016c01d4ff78d661a9a7fac2e5048a0ad414c4ff3896e17d42184ff181d6036413c8023010d3f6e2618fda9bf7079c6fd81509fdf0e046c14fed87360a541c24feb878e0dfc798432d821202e2192c32d01ae0c927f4cd870ef13f9e1d3833707093f962c880b703c13f8e68c86989fc31734407c7d1101d3f7e33386749fbb042c279436b8d720dac33e4fdb880e11127ecc10b01713f5e02a849b1fab100c2144fd38f521ffa7e8c5970ae617327e7c5810a0614927e6c39d06ed3f2e0d881de9f8f160c333847f0ad23f1c3124fc98d7617827e3c6310b261a627e2c5f100b610142144fc38b0e3f0628085249f7f1d8c6c38d769f7b05741ae4fbb854e35d27dcc39b070d3ede2c1847f0ad13ece2c28fb29f6b05742984fb3836215aa2acc5970ab13ec604880951f1e13ec3dc87a50a313ebe3338d8e9f5b0c0c1e34fab842a174a7d4c3430ca6363a7d3c53b0a2d3e9628185689f4706c47d0c5090ad53e3e2ba8f8e9f3f08cc11280ec9f3b0e6c1e74f9b854e189a7ccc68b0c9a363a7cbce3d0ce13e5615383849f270cc41bc4f919c7a363a7c7c4fb0ab53e3603187891c1a3724708801104d53e2e04a84b30f193e2604b810701d93e1e01082649f0b1b843c14f8388623ace75680789ad307fc08a8eb2900b01844028d6902a53e06022806101e602840a586ff0dbd3dfe17483cb07413df62c581e09ef73ab403b4f798b6a17a628485688bc717a434685e29e470284791821a9eef043c6a8c04f1aa13dd60f98e209ee714242bf85a50ad11d3615a874c9ee307ec1ef823e9edf07f411f4f6d822e0c9a7b5c58f0d253da676981d69ecf16b42f04f6586961026204865e9ec71e2c217474181260bbc1b887409ec3373c1354e579cae1c141344f5f9db210a27aec1d31eba0fa61f883e90d253d760e885dd06560cb407580b709e53d6e25e84449eb30e641914f5785fa044c1ef83229eab13ec2aa4f5384863bac73b4f51822e0caa7a7c45f08893d36255878c9e970f943494f498d6616b43554f479cb2028a7a2c6dd0f3e) (ReplayFast.packedGroup 6 0x21726fbc16d03ce087a681ca912026350c1c98a912026124c6a180e300560e6467fc2b10c55315e016801d093a148c2144bd781c6034c1934bd183620cdc1c34bcf8aea41e25e6d07f1aed2f0662b844d18a52eee78b8e7695172a2c6454a9190ae2372546c65306852a26036806b195639cc6544a879912115c6434a7f94fe115c22c8d0694ff33fc22d8d0294f729ec0368067151229fc5e68457179d29fe0368a7b17a2111c61b85d9005a00747e185a508522a1c24f81d694f729ec229845117b229ec42b844714fe43942268a8d0bde2eea546c06b17822a2e13e885294ff111c53d8451089a29fa543c0e501c2034c0148dbb072638547be4a7f97ae3f0c2d28bd3005a00742eb85d90852127c88281d694f7019c5428a9114fe209435b8a8f0cf611245438a7b151929fe42b8067152229fc545844721ca4452545c06900ce445c0c94a7f80ce2a1488d8449089e2a345498a8714f620bc2a588e094f7019c223805d005a00742d28fc3222e175c69c85ef085229f45458a7f0912127c8828095095e298c6fb8a7aa237019c5474a8780ce01ac54080e301a60bcc1738a871cca2a0a125c24b0492196a88bc5d9222b2a3c2248a8ca2271e1c7068d671c2244360078e2090af170442b844701ca034c27a910c9bef011c6fb4ae595ca2b4a886c4d3104a019c88a8b0290af443430784d3088e444c22891170cee1fc43e885d10bde215a72ec0f900d601a46078cb1191605ac0f380431cba446c1e6911d85e61cd242bc0e501c6034c035806909ea303c6588c8b02d6079c021827d1cba0f2442b911b80d632c403491198fee303a88bd11308a244342698447104a0394069806b09ea32c42f78c8b04fa218a889c825222a134c2239112a22b151429c88b1119d444e07280d300da4452886c4d3088e0394069806d221a444c22d911589ea33fa889c44701ca034c03684f51a054436228845309a6111c07280d309ea343a877c755068916362c68fc09e133c2422d845119c93c26671845319e130de22390e489ff43b487744d380da019c26984ff15ce115c67144ff89fa115c27f8163186e443407080d321fe08fc0e783ef0d2530de27f84fd08ae134c0368069186e059c6044c3789a613f422b806d179d2eae0b58baa976701b40348be502ce2eca27fc4fd09a6135426c84ff1066116422b806d1a0e17bc036806b00d2019c6048cab179e064c6448041023a39dc36986d50dfe1b8471081ed186e06ec0518b929d1f199c34c4aa584fa206a469c47f0c4913fe27e845908ae134c26c84ff106523161798dfa89ff01b40c58d0718be01a40368c0903ce01ac65585ef1912438473b44fd89a61354412806d00ce13f42a285390a8e172446288cf10722acc2c6818b1f8113f6269806700da2be2269c4d309b22094224844b089a23a433b87e90fce1fc43d18d190fa2444c88a88cb0af2147c28b85cd0ca213fc27e84fb11a62a940b28f0910652a9640c806b00d2019c02e8aa5153216dc4778d970d3207a41798e8e8d971b2c21b4f0982c6111c0f38e210e121e2c7848436a22b135421088c0a227112c224844d00ce2c32887c39d1b61376e0f68ddaa20b038401490c71b7543e63f487550681420684086769e37028c78d813a9f0b15e42e64f838032001c7c14b0b872643e2451c6d30f0210ba427cf85014520966d58824908704dc28f482581c23fac069823f1616443c412884f099e01b40338843220a11c433d88a30d622ebc633510590660384069823f01c64444140861f11460cac628484381c2034c11f80690052007440d884317d2059c8824b0ba21e3fac41280e101a6019c5858baf0d6219ec6d5823f156e187c451510f9fd620944278dab01c2034c11f911310660384069823f00ce2adc0348aa3005200740b2910f151d444e419910d80da01a42268c0902d6317a882d10f176d3fae8098369220920966d5884f1fd644344124feb81c60384035806906d219f41b0835f0d620f1c1be8feaa21b133c03680670c3e11c2884c06d00d6019c566910798de0a1c6494e7380da01ac033844908ae2b32427d10706d2213a5f5c06d00d214ca5f1c27b04fa2b8a5f0ce73063522b6140885c904b209445888ac909f213c4194825905e2094458853910512ebe07280e100da01a45f148578656334a427c0e1221a034c11f806900ce00a400e8857109e2f845d7816d02e6443c53c4baf97c201a40338029003a2ad454a910902d2443c5d74be180d601a40b7817717c22f9c142910917d5215e0369111222644546318c5f221231a487485f9050a215a88ac06902d6210c607828522123052889d11101c6034c0338b03156e44244218b0d05060cac571484f9162213a888c06b00d2019c5688bf902d6311a887c8b1028d442607280d3221144361b39106916301b403485010a6522b645685410a7a22c2456c8c90a8e22b2427c8530a7a213a885c5fb04f6215a884c61f09e9335e7a88cd6a20f404c882c0e501c201b4034867d0d622f8e2df85090a652ec60b28a9c974f2ec40b58171174d2ec65d8816717c539b67368270a2072a840b28a8ca20300a400e8146a1ff03840698397047d210e429821510853f8e7f187caa1fb0f3487dc77d10212b9613d8ae49fcb0e647f250f98b0a06c40ed48a39162209410a88a2975305ac0b88ba8a1ef))) (q (q (ReplayFast.packedGroup 6 0x3ec22380e3005a0074015845918c217bc2148c410912090c051825f16aa0acc15a84a118960ac47f7839303b50dee014806d00d20dec57b84d303ce301c22b8c0889a700a40c5817100da01ac03484d31952301c665811d1521134e014818b02e203e4020806d00d61164269821b0e42388c03a8af515f607642f78cae95f701b42f78cd089a717042694af7831600a457d845715ee01b40348c0895f70dec014818b00da01a46038af7823a43cc1e48dd495233b8c0ec4a718d1e17aa1bdc44701ca038c07080d300da01a453881e703ca07a40f58c0117ba30146058af715220f4c1bd83c70b5213d257bca7103ce01a403681eb1816350c61b4a71888e03940698a7109e92bd662b806d22122a7e13e8c7894e329c454f8447156703940698e14953f062c09a8f7d0052062c0b880f900821c84711871f0dc2111c07280d3153e3a9c0514aab803a3bd254fc69100da038c0358b7f16c607646288b7694e31704014818b02e203e410d402980da019c0c58ae700522be2269c5c709a5233e07980a28df7176c8094029888e00a4289802d003a01b40338429091214fc29c8069153e05a408e813501c6164437d8a71008a2acc4678aab03be07b41cc8e210e021b8405180f51a012ace033806d14e22acc0798c68919f06f434983ef10ae0384069806d00ce2bec2ed823f1fd6238237dc447005a0074214859100d601b40338acd00d22a7c7eb849f15ea2bdc04a84a717e62b7c17381031ff6079c0f68ab303762aaa014c135119e019c0368069153e05a40148a71026a1bec0c9882915b3163c7e046fb83a63f04465402980ce01b40348a9f023a00a455581ed1dee335a014c04500ce01b40348a9f023a038c07080291b7604ec37b86fb0dfe1b8c7ba8e2115de02f40f3838101422acc56c82b3056e340681f8ade919f01b40348fcf0a6a164c2d28825119323242a288ce99af011409d4ccf805a00742c3907898d3019c0368069153e079c02e8f1098bf01140798f1a98a32eec7a84bfd857e02925f9d0f317770fb47a546c98d92137a59ec24304d12a961ec90f28d9f1b3c33b4a9181c200a41c98dba94f71d741a248ad8cba14da0c5c18b10af164c809483d8ce636bc1a1481981f60a04173878d1ff61b4c002807487cf1aec34983e70bc91cb60368d030bab1754228844d19d11756671845719c1148e0368067085a1ff42918449160d10b6228842c8a4701b403387fd161910b622684531a1d062e2238a7b15221cb4291818b088e148c21680e301a61a4c1cc839706510f961238dc6831729ec548872d031611441f281cd08a601ac03485d518d232dc60a87f719b1175653d8a910e5a062c22883e500d601a42ea8bff17f217bc1408bf30732075459e82bf1079175653d872d031611440e6885700d6175464a8c510bde03e40b581e7177631f22eaca7b0e5a062c22881cd10ae01ac07d85d5188e44442f781e718e2010c1438f1700e91756456872c87cb10b4349418b94f62a44396842d088e01b403483e514fe2a242ea845719c2301c29185ef02de17ac643818b154917560368447222a338a1f2ca7b15221cb440c842d00da01ac03485d50bb22ff46718c091956317c07c816b19ae341c3498ccf00da00ac1f28d011912010c036806b19560a1407180d300ea1b54393832904860acc12f4e0985da3822680c2d50fc1335e034806d17fa30245488a7b0e5a20642ec8c5f03ce05ac07c806b1956215c07185ef191239dc36c8723043e0f247a88ccf8fee33325feca9114f61cb440c85d900d2019c5fe819920fd32b607280d309e12ff6396845b152229ec40c85d90baa10b40368bfd18c201a40368c0d00d632bc07180d30fee334434983e51eb131be13e8f5297fb034c22380e509e212245488a7b0e5a20642ec85d5085a17bc24f8bfd18ae2172633cc5701f601b40358c6f16c6010c15f87ed1cb201d262bc30d050244225fec693072e01b4035806921e6324c5fe8c4f16ee31e40b780f9007e3d1c73b48c58dc2028a40cc42d088e01b468284571a02315c2f281cd0d2510b6071806d0d7610b440b88190bae3d44667481980da43cc66584571999205e35d80e3089a11442ef85d721e6334a2efccd71a1910b622380e501a601ac034805d01f6205c226845308a2206414088651a1a304c68885ef0bbe13c46468c670912127c02181e7085a2e82432c0690bb6175c88c8c62903332d42eb8cb0902f01b40358817195a175c544481785ce0a0440c80fb00da21943fb881690cb116c0b78eb10d6e1acc432911710c5206603680691812302c22b85d7180d205e68285db18bd1cb65488a7b088e01b4033872d0ffa340c40b8a8915fa17bc56091150d7643cc7398ade902f340c03680670ffa404c223881716062c3425485230bde2b14880806b00ce2b4412180691546017435d85db21e62adc57181e702020b9c13d82691c52206470848179a0601b403387fd2026111c035806908922b3c5508b070bde2b0c88a86bb0d661adc2ed90f3156a2b840b6827b10ca218c07f805d0cce38e43f38d190d32365c25b83cb102e231288bc8071c71445629191018bd6062c83fc8b12201148e016801d0a4641e62c484289a0701b40338ae715d61124574472d888e03940698d0309e110b61738243057e1cb4052842d0dc638a41354e7384f6) (ReplayFast.packedGroup 6 0x92c5488cd2849701ac658816721d50766014844d08a2219440b405d803a062c0e8816700520104228811d026a01ac034806700ba0f6c0c9881310ae07647e185ad0b4a20a441d882b0cc613ec34185750a2e1e843da85550aae12bc1ff81ed1c421c0438487150d861e2c21b866b0bda092c32d8c47066a3ae20ecc44709fe062c09a8b911566333c1f381d887b72aac00e41d98052114c226818b00821144071806b1a2232d45d08d0b0bbe023c1ff81d90da61afc2f78c8c803b215c01483db0b1a111c0e884510316059c226811d09fe04d4035806900ce209441c8193041e17443ea877d186e32c42eb88ab003a2fcc66981d90da61bfc7ba83ce8baf01ac65883eb19a60a04431401d805a007487a458d91c213f642b882487b7111c07280d309ea07440148453089a114403680690a4614d42c985ef09fa19dc3f887f30fa21df41ed44fd80d632c42f78a8a87b701ac6588c8b04fa39742e841d1831604d40e883db09af111c016801d09ae22c421443db8052074422483db0a46062c0b484ff088e333c2c684fd0d6e17ac2f0806b00ce2b3c07280e30b5a17bc56186191a9a192c570910b161113f6033813500d213f441c458d83a2019c0c58169026a01a429f8fc3105213f6117819287b7062c0e8813507b62aac22380e501a613bc26bc06d00d214d42c68593104a232429c853f11c10f6e0b48135088e01b40348067032614d42c984d70bae3f0c2d2802d003a2acc1ed91050851135e41788250a8a20e21edc13503ad07460c58029026a111c03381d1095212bc5818b91160107460e88067031604d403483db03262adc26b84fe89b303fc7fd44d79026079c033811d088e017426b8dd9020203cc5818ab314e9135e035806715a20b9c1798ae3154a2bca1edc1d109fe00a40c5844700ce2bec58184a9117e135c1ed811d00ce01747108dd90e02023c04a80030df229d4580849b15e9135e03380e30206212a1edc44700ce0f6c66781ed155e06f437d43db89fe00a457d80671606062c08e81d109520f6c26b84d90e5a22fc107806b15a201746ec81f503da13f44128aaf114e23840df8bf3110a214c571827b1a2522fe035806715a2038c173884b9a9a2b8a26bc06709ad1366033872d00d62b4402e82f303e6376426bc4d909ae040c45f8ae30b222fca396c08f012229d40dd8aae87b701ac0338ad100ba0fac1ed8ae315e60b9c08181f31bb20d9440941d180ce062c0b28ab702c613fc22380e101a600b400e81d1047e43fc1f790f68e4f19741b141d1888e333c01480670316059455b884b1606074437dc6fb0d250746254806b00ce2b44071802b03a206f41cc839314ea2abc158808f01ee2b6c1768ea889ff062c03384ff0e4e059c0b48aea8e4f00a40348067153a114460144ff8e5a111c07280d309ea1c9c244818b00ce13fc2238ab314de01140348a9d023a2aac55881e71dbe233a393c18b026a111c07280d3005a00745bf44ff89fe03e407d80f1005211342238727198a2dd45aa8c4c8e4f13fc078802908a2111c07280d30e4e13c424f8b848e4f01b427f80f9178201c407180d3103608b419544ff8052114c226806b0e4e13fc64f8ceb1cee23162f78c8089ff062c020872700ea111c4628a870bde13fa543c0e501c6034c7a884f109ea0c9c24e8d70918b01b478447278e5a2bec36986ff031600a4228806900ba31640a58c028bab0474710437b83ea3882014c02900da1c9c1bd84470baa212e55590e48e4f0dec014818b026a111c07280d300da01a4016801d15221c9c80a8ccd08ae116c6658cd116fe01b45aa8b7701e201ac649848910961b5473b85ef18f1212e078804111891c9e223837b031600a403680fb1672059c393884b16aa2a2414082e70bde3d4c5434af5805a007457b484b80da111c07280d3003a212c53f84ef208a1772393cb3902ce03ec09a844701ca034c036806b00ba1c9c53f8af517222e4c22d8caf19fa0b9c0ec86d30daa1b8479e8b631a112e4e0b380fb01ca034c036806b00ba32ac67d82e703b21b4c36a86e11e7a2d8c6824b91805a00745c7c4931a723f3c2144af5972e116c5c947279672059c5488041088e01b457a8a890502076436a87270bde2a1c5c78b9108ae2e4a5c7c243057e097a57ac13501ca034c016801d15ea2dfe2778fc308512bd65bf85ef15e92dfe249848902ce03ec02080750da61b5437085ef18ce0b9c0518d5500da01745ca8b8f16c707d481d4b3981f60104036844700d601a45fb8c090502115c0ba845b180e01d460686d50dc22d5459c8cad0912029415f85ef17e12d56072801d1c56127c8224afb986e2aae2ec901285ab0b545554a9187d643ca425c49f14fd134e0e8869286f700a40c5806d00d60dec6298c4509a6313c5488bd715f60b5c620827d01a601b422380e517e6212c2c584ef10a6135462e4afb89422fca548c06d00d22f9408e806b188a04d45d98041088e00b400e8b5501e22a4437180a101460acc2448aab188239dc36a86f915ef04ec2898428952301b45aa80f100d6311409a8bb30082388c03a8e77050a31042f78c6089a7062c1bd802900da01a45f2811d026a2ecc0358c4503b21b4c37f8f7518b61b5439386f90dc203ec02084470276144c2698c5d00da00b400e84290912127c0518b5489a701ac0368c450502)) (q (ReplayFast.packedGroup 6 0x289a81ec13715b540de21f847097bb150c5ee503386ca3ef2817c5930d5540562c98534945708541e84a239456288a7cbc19d03ad13de27b8d8e9f23076c0ef810701712e5e0ae836294870e9c4294a39804600e42144a258a52197a511ca250af615cc5114a25944a15dc51c4a178ca23762508cf970eba0d0432b86531f2126fe27d905c935f26bc48b49b98a7614fc2a1891293670f6c4dd49af8a7a150450b49ab9486151450849a9862a0f3248fc91f135e26fc29c89b8923f247c5cb85451351247e4d5853f1365245e49489170a72247a806c097013a034406f9060804f02640138fb8982715e460942a99f4e0e12015c02b04b20aa40765005898a131c7884feb87263e641c381fd03b53f4e49f861713593f3e30989c0976719845d94fb9870e0e2404d8fa69f63026404d83889f4f0cf419f803a9f47026404b81de9f3b08fc0ee4d918cca36427ccc1db03be041c11f4f978fe63e626e6c13b1b9a086a7c1c65d077a0d727bac33d0cbd2f5e5eb85569ee313544be4f598c3219fa7a9c23107f13d2e1cd8f3da1fa1a6a792c25d06813c8e19b83bd070d3c6e19b83bd07093a6e3428e9a9e2f1f4c3bb83d09e231ac43534f098a0214ba77fc1351f813bde3308f909deb09d43064ef18cc23e5a771c3372151313e6c7825b189d3b7e19b83b9070936c66d8819d1f7128a651e857714513ae619b838c9b7f0c346df4eb1881614ba754c7c70f11146609b85189d471d747394a2f8aea15f45174e9b89f63762739c653068128ae2ba857d0af228aa5eec13717b9397614a82de9caf41d428f4e498afa1f8a71ec20f1f3936b61cd8dac9c571de4386817a9c2b136432f4dfb8a1214ba6ecc66320a536fe10783d0847708ec2f248bf8b0a0e4c45f4a7b94f61a2a6d7c38f066e0e9c1c34d958a762f726c9c4bb0bc12f7683b8bdc9b13142429b4d7b8eb61d743d4868b0caa14726b7cbd70a39356619b865e9aab0cdc694c3bb0709344e24985e29a2306e42f24d0f8d621aaa685c3031a13080c1e34d07833a3e4a666c53b199a19da682c6b70d25340e285803a8ceb04dc33a4d0182ba14d267ec659068133ee11080ec99af04d40ce81de999f0ef43574ccd8fd21e8c7d34ccb8d6a1a9a65acd931e2532b6343866520bd32361ce8e391b123c4a640cd771b5e38e263ccd2b1f1d301e12785f0901b301c4064c698a7614fc50a4c679b2a1a6a5eecd8f0fd21d543d18bdc98c3196428c4c5d822a13d262dd0f90ced31661d6906a98031a0c6004a8d8fa61b1c3f48d87151a19ca62bcfd30a39314e1dd835c989f43bc3f44c4d89f6426a625c03b067e1f76286865e885b10b43ee4c47825614da622c15f0a1a04ca620c597222d30de7f483d08f971ed43e54c138a76147a606c32105c1302e073823e98133e4c6c98e36900f201c6c74c078fd638e2602c6610cc626e2601c1f901d930063e987e91c712ff60308dfa8fcb0e743f24bf78d061f4c3f490a097e30be41954be58a3e41cc1a24bdd8a322f5e32c834297831a0c3338f90976738f433b4b978a7214ec4d74b9581fa3bc25c9c58b21651c6e174871a972303cc7914b7f83d63bfa3a0c1ef0e81204e07e8812849703cc1254b7781fa438a5bac10306392d8e031903696ab03e47514b39895640ca584c0fd201920160fa880496030bcc72b4afb81fa36fa57bc1131ee12bd60238bfc95b715d483d4ab3896e40f2557c2fd205d2aae3599062954b011405045598ae6156214bc2ef052d2a860808d7a953f03fc6b745a383ee168a404c2f11011200e01f8802900319844004a9d8ae63562464c5851191218e2c088628bbf08142ef48cf808a233a54bc2ff1a992a462c28fa2951715d47d8414b80c2052a3f6c0f10fd92a262fd88e490771ad441d477f840a1dfa543c6b10cf529fe35b867c94eb012485e4a6f8d621aa2532c3011a5123862fd86c0919306c42b648bf836222ae2b5865d0715229e04880931f2522162668865860a03b2431c1b10e51215e30c867a90a70cdc1ad484b875a1aa241dc3b30d5120e674d800300263dea417c013085d09b67c1826c905705ac88e48298cba0d7a412c2b506311b067c186c0903f091c860481b8b6e3e823fec6b30d5510b621687fc902f043c19547dd885a2c1c3ee8b0c885b10b453f46c3807e1b0a3bfc1310efd204e22b85c909c11e8638281508e5b090c17982688e53140c2b546fb8bfa4342361c0f1200a01d235fc1310ace36ea2f6d10705022a7a2efc4c50aca16fa2ebc47d0c49174615382d88b1b08b41cb86b507ed135e706842e8317013c2368084805317ec86b401d80d2111c0c58029003a135c228844d181e4394034806b003a00a40c584d708a22fe42238067089a303c5438bff050204d442b8c130bb2064c5f481711035135e0348067026a111c5518449089e2a845538ab3150e299454d84d7202601a40338aa3026a17646a18193152a17bc0b98a97057e0e6440f45238b22078227fc6e30e52097a26cc4f90a2d0f6e2ba84fb0a2d01762ba84fb00b90cd634c8d1b1b1d092e0228f2483b3079c26c41d183ce392202ec7a30a2d00760c58029026a01ac0e88451089a059c00e805d0a4632c40ec90af21e6334c07d828105ce17bc7a98c8a83b3111c00e802903a21134228805d199e01ac658818b09fe215c68681d90bd6) (q (ReplayFast.packedGroup 6 0x39be6638c83170a39bc65051afa2e60c9a7cec099012e3e728d6c15f0a66458c29851ab82be0d7a8d4cee10fb9469e0ae8fb513e319741ae475786620e743ab40278726026404d80db01ba3cc401349ef820a02e24f6c9ed13de15f44f848bd8aea15f445e518581aa08ac8c2471b81ea1c6a8cec58523393a6e2ba8e9aa34b1c5436a51a389f614728d0c5930bc9467e10583c6a33b437c2b78f79040a03b26f3cfad03fa379a8cdc2610be1302e06b8c0aa33307e46dd519783c2077409290089f7300ec0d68fb8a32b0cdc6d95075828608bc2f281d70efe1492633d07518992ec61ce8c671c6d2e9e2d28ab1037a1792558c5a51f4127b62ba857713d92a165d38ab117622a128c9c33122f9457e12e915e93471a1c4d15191856a3c4a8c7c2951e2546360fe9147047d462e04c809b0715462634781e0a30f0e744d44f9d81a2036c7ce51859b7607725d5c09d1755460e2df85df2303082c1c3517f852a3f328bec39d06e925064a0857d128545ee2bc85d2a2f30d6c5cb836ca2ef3b8482e512b835e44aa8bacecb0ad90c8e0758322a2e70be417f8626a2e30be4158513f8be2016c89f432381b20c8a8b7c251217945b60ae81989f0f080c6dd4bf7806a3e1a5d5c4030075273e24384c50a6927364e689cf0a7e27524e6c53b13992a8e3308bf68ee32a8c5db8bab151d18e631c87730ee12fa6710800f0f19241629d8904954745ac551817117d145ae0b28167156d102e20584868eaf1d5c1a0516995d6331c1408ca0980b19946025013975e404a8b3c15d1b660d748b2c30704f1458e2648444a2c30e741e7515f93523fa471b515d890a18928adc37111e54566677869719e5455e770865ea2ab010403b5153823a079c7fd50d38802434a8a8c2151c9d43b612e8c0895bb2b7455f90ed18d9453e12e83150585453612e828e939b15144e6514b84ba38da8a4c20b0a69451e06b80d5078d45161a58532a287112c22c8ae692f325ec29d8978a27f18ac73085f09dc30ce489f4991a1be36ea4c5c0551dc125fe4bf89910a72262a8a0c1570a1a14da68ac50921bd2b7668a8adc915722ac313513f867600ea898c4bf09dd211e00e8846a1d30c2413c4911a1d224442a48a0aa1d3150c29d89129a37199c68d43358cce0cd240cc0631031283e10a857b141d29068748f98941f13542e949af9942320c13e8aea922f26bc48b8a0f14813456143827b159533265768cc905023292510d09714331434898413f8b1e345401d813f0a4926ae5108a19135544f605b908686c305741b0513b8a5e296e32e835a94432884525853914b5286629f853b143144e611785e286e70e741b94add992243b456e483980ca20e289bc059028d392e1ce83731c961a7a89ac58b1a09049e0938ee4a2670364074823e99f708ac67d512f83fa0f1a406c80d19220a1456e50e983fe076a86fc5850ad1414e71b839d196928be83e8e38915728bc2f8826100b618ac20184c7013a0e6489788ab21be44ca518ca310af2414a86fc5850c8243a432f803b024e437c09781df0ad607fc7c451338c5628bc2f8805b04c244bc20188ab098e027432580e3007644c619d865ea25f100c263809d0732121c866859121320bfc19580d3022600ec7f2812503b944b60b0820c825b197c0968532945f17bc517512b8a2215aa893c5af02c214da517c39905be0b640558eae9157131c04e85110076038c874864a901b0a0c1468aca87570e641538627005a0eac0d8858511560e2418586a504163cc21d5c2a70c4e18ac26383ab090e102c6ac43ab805a0a9c315809d0c4e0e6405b8591084a426423e82df05fe098419580d3022600ec0d681dc87532034747402d854e189c315809d225244b41d59129054e18ac31384c7145e449c32e8399013a3514243802d22560ea41c485df0a5d0eae153862b0c4e131c5179127013a0e6405b8591084a426423e82df1ae63e9c6a385ef21d10ea61d483aaa25b28bc1cc81b10b0a22ac1c48d73175e357a895c645075a03b40d48388a253162c6b85127813a0e646ba8385035206c41d480ed005a121c86383e1213128be1cc80ab06420b72514ca2f145141ee27d857520f544960d8856ea2470afc361512186da0d7a88fc16718dd446e51d8577144d44661178aaa9ecf1acc7b34a918b4a2a4288ac6bb046a44462c585eaa21715d44c6507ba0f61fe287dd0fb0d35187635b861ca2131adc84544e389d2138c0764db189f61fa43f387b71a3236c42ab51078a7626da403c667100d44160d88dae924b165c49251018b761a9a87fc54912390b1614a82c4a0e741cc28e4f539ea603b24afc9570aee257a87ec0b30a4543e6307867aa1ef06740ed4fe18b263f846cb4c618a7a04dc3638d910f4a31825ffc16717fd3f8e7f185cca1eb0da433e505f8af2417a388c7110fa943be1828a6ea1d7368c872cfe90685438e0118035028d3b9e0368ee6a1af06c47f550d183b607740288146a18304dc5f250bd80b60992859c61f150d346e6c78d1b0d35283e2a38a0ea15f0c1479a50a1822a08fc07484f2a0ff007445a4bc18cc22f0283dc7b50aad41e66d083daa0eb1ee43d283daa0d713545064f919f22418e02a81de95b704dc83a8adaa0c30da433f505f8ae628ea518ca31147d1a663e9880b0d3128c62be8a30a0bb142432f50538af6) (ReplayFast.packedGroup 6 0x38343e384b700ca4aac2f99051208e2c74183904916464ac60f992af96264ab61a88b20a5571134954c4b708694a9e1a68b20a54b0ffc59292a388c249d21f2c09307c94a86141827b05022cbc58c8a631d7638045944ebb8bf612dc081929d14c62c8475d8b2b162e49ec224929fa5121e6294ec10305ea0a0494dc44d11c14a4607f81eb1ec142ee9488b1d21763822948c4c90416019c801810d162e079c9484f618bee0a0c1738f61002209ac85dd0bb0e6d3d86173806325163692635c5f71ec231aa94ccb13252f14b45965295869e2c827b0c00300223d82949c095094e3a72948c52d16254a3e589928da02e1cd21accb2306b22c4a754c2eb0bea112c754528b8f8e18da944ce0d08694a1e531928588a22caa3ecc2f7095a111429685f3165a2cac34b81f70c762ce43e287d8a5073efc1ba4e1f85ae262a4dcc45f0df5246e1cc80ab03c1245e4d48fe91e49244648b89111372152c2a2891a9893171c6244bef8a4e36d25d2c16f02ea05dc5d24b3781f2387a599cb3305760ad459b4b3396660adc5f752819dc20d7293fc371053949f6381814aa4f712a42e4844909c149e60128444a0b3079c0a84cc981e24162642c78f08e931ae17a82851d392f2e07e845709c239fc03b44dd8dd213725e2d051209e0b7a5decffb22262b1e00b842e957f2afc6428ca504fa2bb255fcac7050a09fc55f4ac798da0a2c565422984521792406c80d19912a4e2df917501d92a065e58a8115260a045e24a81977a0a0c5404abd958e49ec6359279158e49ec6358abca4f72b1c144828b04fe2b2293cc28315710b2631782c8a4ef043c93ac04f010d49ce087808aa4e312642ae922a901f203c54e458d87661632463c58b1da122f61988ada917722f44638577117545d606f80db013a02648ba4f9d8d1a1a3c7ce4bbd850a0a345de518b871e462a91ec3b31e91439619890e498d70a14146828b18d5403670691e89c7710648064aff8bf22bfa6bac09b01320cdc6ba4abb9c7638da536cabb247a299c15a8a6ca47b0adc15d8abc9d73026c04c83bd1d71421606f80dd013a026c8424f5b9c1a10c256bc78b24792aee5358abb057e2b5a7a9cfdb1eb6128a19fc3991ea506d601b82a7067e3e6c3158d75098e06d4243526f8b6e1a9a87dc39d21f64582936c39d23aa4582935c30b0c4d49a62638efc829f1b4c37f814ea4cf04740a74249848609241a047ad8f021eb2932c04f1bd13d4e1908f529d5312a47548434a4c73ab48f445b98b7249860b08530a4bf0b9c135525d9d5a01ea427c0f723d2122c427525b82260b8292cc53b0a86249a92bc10903c1495611c85ea96eb040c5ba52538c7a189a928c3991ed5321e5618451190d493e02c8fc090af1ac442b524da35200ea8dbc4cd236d232623f88c8a30316f43554c97899a13143124c7f840a4602639c63d0c0d2b96284840a958f31cc5728ac698e731cc140827d18fd31ce6398287192d08762e3821ca497017c07d82e51d793a3e2cb8e8e9b9b04740f38dcc93df01244f752498a023ed2923c0591f8549161b491b49af30afc07a8d78a373026c18291b8a4870bcc13748e1896e2382920c3eb1d5d48fe0788078a47b07a408086f4a4771ad41db86aaa16b42d42f044ff808e0afc27f8af4a443010c9105239851a01f291bc04300ed48d601f80a0a46704840d15231872e0772917d04b056148b62628565219548ae26290caa45311442298bd8a44f094c2ff8278a44b412c6c152239ac217c2910c28700e9487e01f80769b87024c0488b4096eb0bac6e18b748e7f2c7c58c873f163948761cc9134a43704340fd823ea4331adc2f54f0d82023c3290bc6190be148560878e449f333e640fd81daa427012c0a35211821a08fa907cf8d0862483600980191b8d482e17f8e891a8d3cae2248f2a9d533aa431b4d938b4e364c2b44be181f62f8403c5209894e1372903c163026e14f45e48127028d48162208608a4071a9c2db9201898a121a3e0c59d03461c543e047df8c621f7a113c22723ff0ec41f94fc78a123f1a8fec4850ad147ee1b2822d07e547e602d8baa9fbb125c7ee51f78d6e19ea8fac5b71a2935a66b484bd0a5d134e0e984d29d03017c74051f38c023d3a8f8c041023e03e40d191a500ed47be0fa85d4a3db04342f551eb81360c0407651e9895e0ffc21751e7823e07940d143e38b8a07ac5aa43d787c60f5c34951e583ea054a8ead1d50eed1ca62c08728a05f0e6c81751e381f601e28f0c5791b29477e17983a0a3bb040c1e850d78b0a435a8edc1b123b30e4c1c351d788e618928eac76106eb0cc41ba51d38b1e36128e8c06d00d214242db8536a39f1a1c198865a9f2b0e447ca51cd86c6197429951cb8c0643a25bbc4a916ed2dd61758b74a213162488451258b0a44922e8c3910ba12bd607a8af4954b03cc55251c98d6246fa558c57f156144ae2c2912aa38f1adc87a4edd82d23b726e9c2f71ba53d760858f5ca22701848894e0b9c1609ba8e2c7330db201d4003826a9ef705ac5bb844d1ace053400b80051ef5470e0488dda986f30dc6bb432186420c7c07651c18aee1b1a8dfc6a706161aaa8decd81226d192632486a8a377016421451b9822a38ca8dbc2ff20550ede1db83b501d943968729160a36b05740cb4c0d815630328d9c04f011146c63138a650c19))))) (q (q (q (ReplayFast.packedGroup 6 0x38406d825504a62c741c6837119f623ca379cfff1c410c660b18b13031e2c5c03881e3032a0d345918319258638bc598808305ee2c7c07f83cb063a3d0c3a74319831e06540b18b13162e416438087150a6a0d3403882051ffe0c6412990511c5e1bcc3024319840a2c545918f33163901c6957831914c6374c038431981aa1bcc18c4d4b82da2caa379c0d51aa10c660a4818f162e2cbc0418b1f05122c640268ebf1bd2058c59584611a7e2c949738b28841b12dc598407183c6039c5318071208e09e48288b1920022c7414392cd1662024c1788b1f16262c846a5834d1ea20c645948b1725ae03f40fc8fff1ff501c61068b2f14c6017c0f185f30bfe18045988b25096e01c45898207040208240fd8b23162a2cb458b82f70d2e024407c86f280e3083459785ff1662180459284b700e2298a6a5ca6316420a1c58f83eb07b20c6458b4071964a2cc42f981e302a21c243c58435086e01c400980171ff60bdc976420d94c60354073828d16422c7c1a8834d162608346a58b169c5f039c13c85ff165e472c59285f303c62cac2278e2f02b22c4c0a887091ace1e2c36c8433086a0024254807b16523a1e69f8a629c5f472c07382790bfe2cbc59580d511ee38bc596820903fe2c4c58b9265041938be8e58b25096a3dfc0b08b1291ef081c8a4482594c6078c1268b19008640044128b2303fa081c1018b1716263ffc07c8e86904b298c126900104a62c7412a839b104a2c5c0fc8b15071a456a412c253163a0bbc1cd8a63049a40040498b190086017c0f180f900ea37cc36c86db0e461d444128b1f11ee38bc5968b2f0412083458948f783c6171447b84b5164a087c30183c91e92482a800cb1905160a1c5978e2f163d3dfe0f180e704f2472c2f985ff164a2cbc0a8844f0e121e2c21a4f1d9656374c531818f162e05b4589820103ad374e595901702ee07ec58b4bfd9ba62c7a18cc20d165e298c07c8b2301ce0c6458c8287163e38bc59882f71c062c94300827920a22c745f78093165a12e45fe4e2f81aa039c2ff8f3f065641449634e0383c60bdc25b911317fa024c0098b1d086e17cc8284319841a17bc597420d94c603e459180e101b6083459883191c060a2c58c8b21049a413c97983490be62c9432f845325e22cb41028b151c5e1c246b3878b0db23fe403b851100121fd42188b29095e4002701ca6301f2078c7018b1900864b8403a4e03841a2cc453180f916464bcc592845325e201f459686d3040a1bfc39fce2f16290c661068b3114c603e459181e301d2039c58f82e907960a3473a8e030d2a1dbc3a88f7f06320dbc1598a650c962c743018371164a1cfc58a92f1040a2cb2106ca6301f22c8c0f18f1d041a2c541028b2d0d2e4bd473a8b1ea5ef488458c52f594c603e41068b15040a038406d92f505162c64590824d0692197c0988ff8a5eb2c8c59680f903c6380c3b78dd29ceb03e41e5828d1cea0e8a979c0e70c06411a978c0f903c603540738453096a20e417482ef163e2c748d4c2cd064d083678e8a63041a2c9425b8dd6841b083c0a4819d041a2fbc78e8a631bae12cc59392f1080e038484a805b23522eaa6ebc1210122078c6eb4f1d81d203540708a63017e0bc417b82eb163a2c8c58f90a3040e080c58b8b13162a05ac78e92f19632010c1458ed49e3b0eec8104e1d80da4254076900305c60c1c17e8b1d16362c7c1238e1d04d61cdc3b98f1c8b370bd414284a5099212f4261863b165a2ca4593845901fa4a4c2cd84e0a4bb17d4229925d08694bbe07e8e80a5db4a9c59152eb85d20bdc58f8b31022e130474b426d88a60a142fc826c9d0717cc74152e9898a2cb2041c18f021e013c6f4808303294b9e080905925cb49ec3cf8708a517413c9668b18a093044c7614f199a7e2ca2774cf1902a139b62238eec9c3b42542fc85f7164a3ba459847d9966212b408185f305c603ac21f87d9162601840f98df916360c0458e928b209137e60f98061002238446fc8e29002a09c2008c00f002239b23ecc4410fb11c1613887051c394b8e0f381e906b10c6e17282b506354a5e08b8b29095212ac94b8b24a5c3374473552d7895212ac5928bef165935262558d4886a70e043bf806d0416132480180ef25ae2c7c087902114c62c640b5835318de2c6a1a9c3530cbd4b7e0878b1f08ce4b6c597828325bb4a9c58d52db821a2c5c0408b2b02da23e296bc3810efe082c96b8b270aca4b666c68dbaa5af2cac030816d0dd54b563c38d6702a12fa63cc87950e062fa2969c4670c023fc422252d180ce043c07652cf83d20ba43c64dcf81260bbc708426f9b9e09ba750c2e705da2c7c7508b1ca59b09f4590835116353fe676c8ff8a01b4ad4080900d0f3249ec595522785c60b9417382eb163a2c6c9138b309df709ec12182e7098e2c9c95a8efb23d14b2e58f828702060bac828831b056a2c72964c10d201e298c95a828700864ae290ac253049a4854963c39505bd4b161ec8b20a42b094c126921505b54b0e1268b19126e008c2308086926f094c12d80d9021a04440878b1f05b611841298b1d056a2cac5948b170b9200e42228bef0c02178c5978289126d3bee77d8788a58311bc04552bf9c8e4af61f58b20a577063c53152b981fa01e20c7c04f031e2c8295bc10309c14ad62248b2aa5673aec58d81030fae) (ReplayFast.packedGroup 6 0x12a40ad806500e217ec59884cd05fe351c78a8695164620ac74f80ed163a02641238741162920ae1798069162607cc5908a9721e62c5c1e4816b07461dac3b68703221a3af2412c071031e2c5c84a900d164e131474b92d116360bfc2fd8b308de7444c2174353880213240c78b1722c614b45958b1306a62c6c301860116622cbc84a87a11e3212b437947a180e20b8c17587a08de7079c030815b0b9211545f484e086a714b4589852722c6019c69f8b290de6056c1a98b2f0bfa2cc417a91c3162a013c04c915686a71bcc69f8b290992063c58b8071212a01ec1a982e305ce1e869688b1e86a7458c2f9852d1626079c12a8b2302b60f948e18b1d06a62c52379cd3f1652063c58b852d1626079c8b185f3019a12b459886fb165e01ec77442558f42490a03dc27f05062c646a98b1e80e301ec5318071088e035493a407b80e201ec59481e388ae2caa038cb2b00f62ca403884ab165a082c5918209162607fc58b82051ffe056c2e4816d10560742038c07b1652078c12a8b1700e22c8c103820304162c4c7ff8b2d1a96388438480e18f3e2a82038c07b1652056c07086f304aa2c5c0388b1b00c6078c1798ebd0e4620945898209165a171c4158f1d043d20ae06a80e707920f2c1958b1e904b01c458d807b1652056c396c2f31bf11bce03d8b2902b601c458d8091018a2c541008203162637e4591425580f62ca40ad80711636078c0c781fb03f207f45318b13162a3ffc591809105e6374c7fd415b81fa040441240e18be60384592815b14c611840708b2501d23bb20adc15b00e22c6c17982670de5056e2f980e1164a01c458d80e91656374c7a78b2f050a20ac0018ebe829b188c59340e1829a01ec59480e1162607ec58b8209165a171c59585e31e3a11240ad8912829b01ec59484a901c22c4c1008b150122078c0388b1b00c607ec58b8101040e2c8c1798ebd0f8a38447068209165a03a4073844716562ce421a8ab30d2a17cc3258b3081c32cac03d8b29095201c458d80e1162e063c0fc81fd14c62c5459180fd1a39038603d8b2902024b940b6905880f73a1c3968b2303fa081c1018b1716263ffc03d8d67029901ee03d8b2f0e5a2c8c1058b2d1e86080c0fe8b1701f211a40708b2512662c5404880711636018c0f186d91cee2c6412a8ebc926712e42588b311c062c9a12ac0711636039c17682e704a903863968b2304062c5404881fd162e03e41058b2d040e2c4c7ff8f4300e22c6c0f180e7096a0dec40c8ddb1ace2c7c17686d9163a39dc0708b188e5b01ec59780711636078c07382f30e5a2c4c100820903f62c545968b17012203e46e98933163e2ff470d871d1601386e0388b1b00c6078c81d878d164e12e425a8b31164a118c701c4070df52ff61e48f509267374c3968b1303f62c5c07c8209165a01c458d81e305020f2c4998b01843e171459549338e5a2c4c0fd8b1701f2080458a809104122cb40388b1b05e6018c0f1871f0e3a384c3c68bfd12662cc2396cdd303c605440388b1b05e6078c07480e70e0e359c3b78dc90e5a09f41408b19163e2c847b68f511a9a0b341e48b17163a0e8c07c8093048e207c34a8e1b0be6351c598472d80e22c6c0f180e7223a1cb475280fb1632095658e8b1f01c30b347b6407b80e22c6c14280e101f22c5c0fd81f903fa2c4c58a8b231ba6095458087071ace001c6e486d900f617cc92140e181c201c458d828503c6380c59285f908a6483c17986f396463d0c3798dd100f9380e6e98e029e8707f41038b1702d62c4a701ce03164e02540708b2b105701c458d828510562cb422d807d0da6388c37f8b630de62c8a701c45d1c053cce3118b1c9d7f374c0388b1b00c6078c6f98091162a08049474e2f850a0bd46354e0381d203546eb40e180e22c6c14280e901aa03044158b2d09622c9c07084471baf124c27840e197fa2cc406080e10da6374c03e482b80e22c6c0f18209041607fc589882b16452ff606080cd00e22c6c0f184b9165a082494740e18dfe38b406080711636078c0708b2312662cb410481ff162620ae4158b169267030406680711636078c2588b27251e080458a8623163a091c93f48f381fe03ec412d2bb162d1bce0f1820704061bcc589473f85d60c7218cc0fb244101ee03a807b01fa114c5948d41164909560fd81f9162637bc58a40e183fa081c1018b170e7e2c4a038d2ad01c201c45928319104901c612a8083163e2c8459882eb031e2c5c03881e3069a0d24591865f07962a7c3a5876907461a5c2938b2c904b063c58b825516622c4c0418b1f01fe380c976438d8c0209e2070cb1300e2078c0738a631ba6038407c8b2b206a359c36c807d00ea116c2288043165e2c948678b1884ab2c4c03880e704aa38bc18c8a6302d62c5c59081f903fe07f458a8fff165a2c8c47991e486332c4c0c78d4b162d095606a802304aa0c646f4425584aa298c589820f02d62cac0c9882484ab09341298b1d04aa01c406a8b1703f207f458a838d16462c841b89241163a2c6458f82db056a24ca479c7010e12384c3c588f3048209341298b19163a0a5c15982b5207e2c7a479c279239617cc2ff8b25165e12d4229843481c32c5c0fe8b2303fe2cb40fc8b1500e203847178b311bde12e417b87071bae1dbc07d8bfc81c32c5c0fe8b2303f22c5403880e901ce)) (q (ReplayFast.packedGroup 6 0x4e25481e702da11243758013177900467bb8b1f244e355c594815b031e2c5c75d8b1303ce01842568011164a2cac0b68be924f51bae0b684490de500467bb8b1f244e063c58b8ebb1626079c2338b2123962c6c3758095164e3f6c2f980108dd7119c75d8b130dd62cb41a98b2a8dd7355c594815b095a3aec58980611eee2c7c913818f162e079c37a87c91642472c58d85c70d9212243758d1d164d1bae7bb8b1f1aae2ca475d8b13031e2c5c3758b2aa3974b4c1a484089aaf013c6ab4efb898e0bfc9684ebb809e11b45908187011137960c78b170b922caa379c1e70de500a60c78b170952133459692b50b8e4ada003cb251636001c58c8efb16624a740148a62800f0b9c032815b094a3aec59884c7099a2c9c596809507fe4ad46f281eb162e063c53191e90f121e2c6e486dd000d443659884c7164e133459692b507fe0254032815b094a094c58e82e506b2379273acb1f11e609e4126825316322c74144874c86b307d40fb835897df054459684ab02b6413c58c804317de132c1c68b2f08b20a2c03c86dd0f3e13842e18b2a871b39d41c64bef9cee01c4856415180e213240a882fb1cee42b20a8cb2b08ae132458f852d17de2c4c80b910d0da61bfc13c830702a207cc5914f0f80e23a5c73bc113162e045c628cb2917e72c841a8834d162639dc5914a97808603bc4998079162e0a1c0898b1e91eb0b9c7118e29207d212647984e0908f2c4c0f9928e8ed72cac228834d16460d44589901703e62ef221ac451164a12f47a7426f90922cac59785f3108e04445318435163e13045908c510ed62c6c14082e7162e23cc0bb91cb04de01f2424c8470222298c21a8b1f165e13045908c510ed62c6c1408b1710922cac0bb84690c420da447a4849a3962caa3b5c0d70bfe192c1a8876b1625211e5958b2f086a2c7c54b8d3f14c6314458b88f3098205dc8e5807d0db21c8c23488f3098201c427a8849108e1704076830b164607a45f94a97898201c47568b1b05022a5c5314c51898201c40c7811514c631441408b1b1d5b0c242ff90ac98a32cac08a88f309823ab49148b1d0da638b47878b1b06123142914c18f14c613048e58079241f010c906c5ef1631472e2288b250bfa3d3a756c18f14c60454260807101360c148dc8ec300da0074592901700fa3ab48f4814c98a301c403585ff23d6411c58e8ff516312ace20089b8886b2cbc260811705fe11a40608c5116410306278858909e902f680b8b13212a23cc58f815b165201c403782550ff62c9422980c1017a4b54580843500d617e458d425594c623cc58f82ff05f60be45988b1b163a17dc1428e090e6e1e2c12a8b2508a62aca12aca6311e62c7c17d8b1b050a0bfc59885f705f22c7470487330f8a1db417e8b2304aa168e50c80710a5a2cb434b8e7d0b461cc41b7855123c50956589901711e62c7c17d8b1b05fa2c8c14282ff166217dc05e8254960301c4077815b165242544798b1f16022cc43fd80ed164a12ec8e583ff164d47963c091e8a3c736ec58a51cb88a63fca5f9c3cb043d0b5608b8b0083a32c5c531816b03a2472c58f806d164a12bc59380c1019a01ac58d8b2101a612946378b1905aa2fcc6a1849509e5074684a807103a20bfc75a51cb80d6472a0e8cb1714c62c7c8f1816b0182032c252807101da1fdc58d91e516460f2c3b5920d0b82074410f8b2b0c96001439086030bfe388c59292291265483625280710b7e41741a48b20a3cb2c5c53187f725b9478e18491cb8fee2c6a7c6c5fb254210de7c6920d086d458e7428b26a2b712f4594514987022c72889c16b162d0d4e0c7835302da2c5a886c8f3247241668f98b2e800f001c03c503f8502376c003c00704d140d6097900d8262197a800c4c909862cb42a98b269d3b116c5954e2f9d3a38bc2f98fff9e9e2cba7bfc07105060a1458f92d114c520164028b129d430bd4598807109823a827a1d295202d3ce60fb8f1d869e2c8a774c79f256d39fe73f92b69d7f07d40fb8b131d0f4a545914e838b8612ac5e54e7584a647cc261862c8ee707ac6a4459b8bee0bd4142826b0e6e1e7c3b9859a8feb12b425b84b316522c94593809d0ff51dae34a8b1703ce03bc0688b1f061201c4037816b02322c841a68b2325d60f2c73a83a3165e1dac2ff8e23208e4bda041c1f31c4601840ad8dcf163a1b4c3c08149001e005c3c682f305d22c6c58f808314c641442f986030fea2c9273bc1f302d638cc970815b03c601da719c1f300c2056c0018009000a010c7108b190e121c0c827878b0be61fd459286031662386e25682f71c21380e59181f703d22cb458b8113164607cc58981ef162a04ac0f48b1700e206141f5834b047e06f41c285a51b75376e14091e29ba71e645504d4b89b6122468ecbc51a892ff6265807105fe425496846eb82da018c0f582e70dd52f162a8859c80532c6c1218b2500521cdc3c584b70bf610d469f92b516512c0617f8e32952f09ec1418b191c022cba499c0f902ee01da377c6ef03ee07ac5918b17258a3ce2377c44d02b612dc03282f101263af43c686f51ace1b4c3c589330dde17ec58d904f1632010c03c928b16262b1c8f246ef81260bc425b806502b61bba499c06502b61bd43c58e8290570bc414c47418be61d0458d82fb06560c9c412c39517891d064128a630be6) (q (ReplayFast.packedGroup 6 0x4453186ef0e822cb205ec2fb1e7e2094195407b8022298c84a807b0be6063c05e8b1b1e1e413c2328b190086038c59285f508a62cc403c84c70da6479459340e385f600445318bef22b502f603d909500e217dc2fc8b31164a0bfc773407b964201ec05e80e31cc902f60088a6300d62c6c1428069017a2c8c179884680f742540088a63143201ec142828b16362c64590824d06923fe203dc07b16624254307801114c601c4144859b1636182c1368e9f01da2c7412a82fd1c122c8c3998deb0eda1f1436982b500223a74531459b851201ec84a860f00e23a5c221c4430c090e861268ff8851342540088a6300e20a2458d8f0f05f6413c58c846507422c943fd8bef165111960088a63255a02f21d0c01114c6114c02184a51d650a2603d8b31212a0044531807105ea09b474f80ed163a095417e8e0916461ccc6f5876d0f8a1b4c1d08b25096e0a221d0ce6d0022298c15ac07d0b46405a136c2f5212a0044531807101d612941368289164a1fec26484c316522cb459384592526166c0f881f7048e2c545918b1d070240841218b188513114c360426d8022298c7058b0080f7425403882ff00f603b20c7c01114c60a141458b1b209e2c6203dc071212a0b54594801114c6131c59384cb164a3a143c586dd0f1237242668b2d094a11640ad82ff00f62c6c0c792ad00ee2c4c5908d4d2225063e0088a63143200140218b19049a3fe41ab880480f700441368a6280530f7c58b4011831e17cc144801108ca2c7a008cf190512063c2f983a1164a01ec5988011165e425403380710952112c368830901da131c0148b270f320ffc7ad4289831e0044597810f163e044459483a1164a112c25485f31bca4a7c95b418f87422c940088b2f212a0a2458d818f01ae036408781111efe2c7c5948de50de5063e1d08b2500222cbc1448b1b0bf201ec5989095031e2c5c03380710da20ad458f46d196360e8403d8b3100222cbc84a806700e20a0c36880ed0982001c59446d180222cbc14183a1164a17e403d8b31031e2c5c182830b163a2c8c68e8e0888cb0e84592807b166200445979095031e2c5c0338071056b0b5417f8efb06562ca40768b270792056c254844b099a0ffc596843103d6171c3c38723043e058c932428980f62cc484a818f162e019c038830920a243a482392e3163a008c58c828901da37a40438163088e48540c78b1700f62cc42608b29099a2cb42e3815b094a024c1d08b2500ca13846a4879b05ca1c8c58f821f07920c8a144c09307422c940328011165e03bc0878111163e2ca417282b5051212a436843a180f62cc423283a1153e2c643758b1b126e43a2375c011165e01ec5988bfd163e2a7c58c82890dd61e6471482e716792a7e1d08011165e01ec5988bfd163e11940888b2901ae23cc0c78b17009a411c58d806305ce0a0c375879d0ea22a7c5de8b231626079c96f8fdb01122c9c0b184a717d11bae1d0807b166211940888b290996063c58b8401088a111c96d8aa125310e860088b2f00f62cc45fe8b1f212a019c50c85f30c062c6c17382830dd61d3c714826b0482090c58c804d07411bae03d8b3117fa2c7c0088b2f0c062c6c141846502222ca40c78b17177a2c4c59585c90dd5119603d8b3109964254033807108ca03b268ece290e9e2a7a232c18f162e01ec598830b16460c1458e8bfd163e0044597830916360a0c54f8e5b0e9d01ee0088b2f212a019c50c807b0bee17d458d8b2508ca0044597807b0bea2c942fb8b1b0be6347406b893704f134760088b2f00f617cc2fa8b250bee2c6c2308b75810e3fc493c407b80f63c623d0cb1f16321cc617c91a888f30c9c159882a80f72cac03d8b2500222cbc225815b096e063c58b929f24f50d4e9748b2680f701ec06c835300f612f4594818f162e132459685c70bc629521a9c43d24e901ee0088b2f212a019c50c835300f62c7c14182891636119658c804d049a0e86200803a80f70d4c0088b2f212a1e840c78b1700ce01c40878e9f25a23a5c58e82fd1636024c1238b2300c601ec0f48465165209c40ad8e291c350d4e84a807106a62c6c1d08b1f021e3a5a1d0c3531636063c58b92a7164607a41e58d3f165212b4594885f10b62dd21a9d0950f42063c58b8353165a07ac1d08b230e622c7c4798479153d1cc61a98b2d07422c8c34b818f162e07ac25c90950f42019c038810f1d3e2c7470483e50e66056c3e28b2908ca3a2c27a43a1897200445979095031e2c5c0389291163e0bf49684353a12a1e840c78b1706a6032c0f490bb16450d4e0088b2f212a1e841d08b1f11e611e45de8b131ec212b45948b2b08ca0d4a23cc063212a019c50c874f0e9638a47c5826b21b22c9c1208b19080e013401d43a1a12a1e840338071021e3a7c9688b1d05fa2c8c70487330eda1cbc3c7810f143201c41d08d1d0e6211e41d24d1d879238243978e13048e0e7472882b306490e8650c80711b8a0e8423ccb1506de36ec2a88565164e12cc9528478977b063c58b8a9f1d0d1bce17384a9089617e495b87991c1a38a478f46eb8dd6063c58b81e705ce018c0088b2f11e611546a48b2d08c20d4a375c18f162e079c173806311e6004459780c7165611540b68be9256d00460088b310dd62c9423384010df51bae7bb8b1f244e355c594815b031e2c5c75d8b131656) (ReplayFast.packedGroup 6 0x9bc2fc84531c0a2c9c3118b1d1c1237ac369901700f9001e215802900f62c6c173801114c60a044798071253a001c22684a916621b042f980bd163a026c18280ed00d22c4c0ad88150181056e0f98b2303ea3c5459640c180be3c0a05ec07b1636091c254801114c61134014807b16360b9c14082690e6e37ac3698ddb00123d8a03dc01114c600a4479807b05c60c245988301163a02f459480c1164a12b4049876b1641030603d80eb23e6030401480bd165200445318b2f051a11644a840c180f60c245988029017a2ca41808b1d01260c1c59182e301ba23cc0088a63088e09b458c815b088e12b4479801114c60304126806b143200f4207803a82b700445318029051a056c597426d80860a1c03c86db0ea20c6a05ec07b06022c7401488f30022298c05e8b2f051a09b43a68b1884db01ac50c824d23f201ec18083090c59056e0088a63050e4832060d2b11d0102f603d8309060203ac2cd84730c5901ee035802911e60044531805f00e201ec5948dfd164e02540608b25017a12bc1ff828d050e09bc58c8b211662411c1a6835105d617cc5918b1303e61b2a060c07b165201ac03884bd018102f603d8b2900d601c405e8b2d097e030684a80ec817b00445319285095e025403d8b2900d600a4479801114c602f41378b3105d60d647078e810be6010c8238b18817b00a40088a6300e2425407684c1166217d41758ebf1c0901ee0358029061a01c403d8b2f212a03b473a801114c62cbc22c8029051a02f4592843d12a102f60148ea90c7e2cc203dc0290022298c03d8b25095202f42f985ff16620bac060815b050e2c64959863682b70044531920f031d03060088a630da61e0495540bd80f62c94014830d0022298c03890471632010c143818f0db61d449658279221a42b203dc38d0c0201c426590ac805300445318b1f00f62cbc01480c1165202f458d82fb0c022fba05ec0c116522c7c014806d00e20a2405e84ad094e2cc459382ff013a03b205ec2f504da2c7417680930022298c0608b2902b62c7c05e805f06a6384217ac26d16422c7c7978e02851309b458e824705da00445318b2101822ca40ad8b1f0052017c07584a50992132c5968b3105123ce40fa8b128513024c6d2874508f109b60088a6304da09f43d0426d81822ca40ad8b1f005201b405e807116420a2474f826d094a132426184cb16322cb45938b310486025486c82f51b9211946e3428996420304594815b163e00a403680bd00f62cbc0088a6300be01c458e809305da38247148dc907460a2407684a50992369459684659e7243145894289813a0a2442c43a3963a024c0ad801114c6017c17f82fd16622c8c7018e1a851317f4316426d8e622c7a060cb1f00e201ec5978029097a09b458d80c100da3a7c58e824704de2cc405e83250566207c3978e13105509b617d86012159030603d8b2f005212f423180c0805301ec597828900520e8c23480c1818209b21d1c46500f62cbc01482890746166e593849d88d2375a1d1cb2500f600a41378b31096e02f41ff831f08621e0c709832b064a0be41598b1d048e20aa18fc011250d00a61448b25017a01c4594831f164e127458e809b1d3e3a5c58d83a300d22c4c0088a6300522bec179859a8053079c0f98028893b2c9405e801114c62ca418f8b271d0a1e246e4849d103e2c6a24ec295063e0a2403d8b2f00e23ab431644659c8a2c6a18fcb25165212a40088a63089a056c14480bd00be0c7c1d18b1d06562c8417e8b231c064a246e743a380e243cc74f431f851201c404e8e9716362c9405e831f16623ccc254801114c6056c02f829516420f645918e031b9e0d4e714881e863f12a40088a6302b6017c17a846504fa2c6459083eb07b22c5c59181e90e622c746e78e2910110a2659280eb05120cac74884a5017a01ec0088a63063e2c6c95e8b1701f2127459483531662133426383a3165a2c9c706809516c6166e9628b2286a7004453182f508ca09f458c8b21059a0f6458e8e030dde2bec1a9449d8022298c95e8b1701f2129407580e501be017c038826f1d6a12ec7508b31165a2c9c0f580951c0d11960088a6302b64a6a1d1c01114c609bc263916316510c7e03d8b2f063e2ca4234849d0b1613b218fc0eb0022298c95f82b597e62c5a144c0eb065609b65dd8b20831f113495c402980522c8a071c4570b863d1495c40bd80f62cbc0718eaf166202f458d85fb164a17cc7a780eb0655038e05e8b1b0be601ec59780e31e7e0c9c59880eb0bf63d3c59240e380f62cbc071818f08be2c920c7c0e3088e01ec05e8b1b063e063c594815b0566004453185fb09521d04598826d163a188c1668b27163209f4021926300f109b6596815b0022298c02f809305da091c9628b2303ee378a071c07b017a2c6c18f818f16520acc2f98b2f0022298c31080e3164a17ec22687411662095458c82cd258a343c6a3825f898e18aa12ac27d0486010c95c825f0e561b6a071c07b0be602f458d818f165201c47ed80e3099209542658b3084ab2cb459384a7012a056c1e4801114c6017c17a92c516461a5c0fb8da50ede0e8a071c06d01c603b20c7c5f3165e01c41378b310bf62c9425e87fb08c6038e0198444817b17cc17d904f20a202f45948f51258e0c9a05ec5f320a22c7403880bd16620bec85680e3164a)))) (q (q (ReplayFast.packedGroup 6 0x4b24740819f964a116482c40bd800e00445318113056901ee0148b13164607cc00380ef0022298c03d911d18de0a1405e407b8022298c80b8029800e0044531802902262c5c03d8177165501ee9568b1b04d6067c003802902262c5c077801114c6017c03d827d16322c841a78b2303d20bcc3c68093163a408413483c9034909ae0039297005109a69568b1b0022298c03d827d163200a40a6c2cd064901ee9568b1b02ba067c6f580070052044c58b8117165203bc0088a6300be01ec40e8ea51c462c7494a8b2303d20bcc70d878d1662129c0a6421f8b8e16820d2d2ad1636067c3b480070052044c58b836f074e2c8c0f491de833f001c0088a630052067c73b8b1a833f1b4c0088a6300f60a14060c27d017b4834597407b800e00a40898b17022e2ca4077801114c62cac22b817700f900a65958b1f255a2c6c173801114c60a0400380ef0052115c22d8b29201e2cbc03d8b17086a1c8c0bb85f3238900a60148b250a5a2cb4595801114c62c7c9568b1b000e03bc47a87210f3201ec59484ab0b86138203dc029164a14b45968b2b163e0044531800701de045458b817703d6171410f8b2107963c72014cb1f255a2c6c173801114c60a0401486d30f0237ac18f807b018209ac00c843280f700a43698781063e2c7c9568b1b05ce004453182811bd62ca4254842f003209a2014c01114c62c7c9568b1b000e034c0688a1900522cb42948b2b08a22a5c58c826f1ac23fe2014c2e70022298c1408007096a00a40f58b17201e4ad40c7903f00123d8c39b4029800e03bc0088a6300be10dc0608b29089a3c0c001818e800f001c59281a50052132475f8b2c8053067c5948007164a01b40088a63005201ec58d828111e601c41368b2320062c7405e85f31c1237ac3698b2b1e863c1205ec26d1646069405e8007164a01b40088a63005201ec58d828100e20a2458981ed03ea2c5459680991abe2cc470e8ffe8513067c59480bd000e2c9403d8b1b00520044531852d16562cb422b85c311ea1e64424426d834a001c17a8b24834b0a2458e809b033e2ca405e8007164a01b4014807b16360b9c0088a6311e6017c0388401034a384404a8b270986400c0768b23060a2cc43ec8007164a025459384c300f62c6c7a788e50bee2cba0d2c289163a026c0cf8b29000e2c94036802900e209b40d28445200603b459183050fb10696714801114c6017c01488f3017a01ec58d82e7000e2c942618b27012a1bb438a828109922cb481d874b063a0f241448b1d00e20c6c591829d0d2a3eb41b7838104d22c5400a900103490a76014807b16360b9c479801114c6017c05e8007164a130c59380950dea1f240cf8b2909920a74596431b805201ec58d82e711e60044531805f017a001c59284c3164e025437a87c909922cb40cf8b2909962cc434b829d96722caa144c0bd005201ec58d801114c60a044798dca84db0044531802900f62c6c22388f4833f02f40038b2500da00a403d8b1b05ce0044531828111e601c425e819f212a03b41828b1d04da0f942f98d4084db067c0038b2500da12f4038909501da0c2c18d419f800e2c9425e806d0022298c014807b16360a0403883530636400c58e819f1cb61e420cfc289000e2c9425e819f0be611141fe826d164e02f47538474833f09b45938007164a12f4038806d05120d4c18d9003163a01ec58d8247017a00a4173801114c60a0450c8e090e5e384c3c7829d06de13c424484770aa2067c8f1435384da2c9c04a8359005201ec58d82e711e609b459380950022298c05e8b31000e2c9425e82811c5e0d4c59785f3086a2caa1acc0bd005201ec58d82e70022298c14088f30d890d4e1368b27012a2cc40038b25097a02f4014807b16360b9c0088a63050223cc03885f71c3a1b1418dcb2305eb07cc0fb9298851309b459380951662001c59284bd017a00a403d8b1b05ce0044531828111e601c4223846311ea38bc597874f0fae17dc70e873f0c760e7c591426d966202f40038b25005201ec58d82e70022298c14088f304da2c8c1448fdb088e118c597884718d614b40fb8b2c851317cc598826d1646001c59280bd005223cc03d8b1b05ce37e4589852b0cbe09be1a58b2084db001c59284bd017a0044531802900f62c6c14080711c3a127459740bd80e2001c592806d04da1294014807b16360b9c479801114c60a0405e88471646400c313426d84da2cb4014807b16360b9c479801114c60a0405e88471646001c592806d212a357a136c02900f62c6c17388f30022298c14080bd108e2c8c0038b2500da01c425584b909622ca45988b27061637f205ec007164a01b40088a63005201ec58d828100e214ac2968b2b165a12ac25c84b116522cc4593826f212a101c6fe845b060a2c747528deb0da6376c01e9156800f001c06580bc800f01ec58d80071652030401482e70022298c14088f3250a1b020adc4bb093903062fd815a817b02f4034826d095e0304593426d800e2ca4014807b16360b9c0088a63050223cc21b8f8d02b717e41378b308183001c594801114c601c46fe9285000e2ca4014807b16360b9c0088a63050223cc4708b3104de0c142fc8b1d1c121cdc6f5878b0da610cc0048dda817b00a403d8b1b05ce23cc05e8b31096e3e3205ec007165200a403d8b1b05ce0044531828111e6) (ReplayFast.packedGroup 6 0x201e1ce8806963f2ac42d28d10963b16ec80847f583ca1fd23a6c1150e9918160f28604802704040094b1b83ce39aa58cc10124f52c5e049924a962b03ec91c4b138afe364a580c397181920962c588248e3707bc38d4afb850240e23d0c4590f411d1608b874488f3019c23c4a9f822e3d0254bc0f1243d298e01f923e9423060c90d49bf89763f724dcc16923dd089e03591ea80670d94113401f8066007a11ec5890479168e35985a2926f16047d248f5811e370a0dbc201036d00ae19e802a91e7047476e48e1898a460a432c3931f71218e3328a1090b3101c75848498cc635ea423c58b20e920963478ba6903f0ed4857402782d245aa00fc01f004d20662c4908a902b15d44df423d8d7608f2404c6250c56132c432480588ba3c2a3fdc0571b4d1fd6079821a8fbb0adc91a47d980ae00ec20a90088faf01a404d824f0246015c01d8d8306fa3b623e5c60708891eb625d8dd68f43010c14592b887c3080c80143d587aa0f84349479182da2dfa3c7c59310c50fd635a83f4893b0e5c24e4789a0a20e123c1c2150a7a3e123b7c27504b11db60a1819a8ed716247684769826a43da3a8c43f1e111d3e3308c008e9b13040d2474ba16a13c42f04745898213d23a0c27b1af11cfe8ce84830b7203b239bcae50cbd1cd631586250e670c1432547318126378a2d0c5a116662cd2397c113047d1cae15782588deb1ac487a46f398862fd40b58aca87eb0fd435546ef874e0cdc7de46eb8cc238fa36dc3ad07ea316236bc5b70a123eda368c64f2106189a365d07d1f5d1b162bc866518c11b0635d8d848c8f12a47bd463b83ce086a305c1731e1918160b891f08b4716c432386a687ef14c4297815f20390fd635a83f707ea46dc35445a1813e2ccc5f682bf17f5166e35d90aa893b0d9482b4479821a428a23bc4b50b8a10bc3d6854c88eb1a3c2f244658976121a21ec3e31c4a24ca028c1dd00a2076a21bc0571c8110d60948d02886716ac2f184bd0a6910ae2cb8fe287cb17343e58554874718ac16f84c721990e8601c82b1060a175a1cfc3810efd0e36026808886b30a9c1c882de86a7199469b415982b20cdc629431f8732076a18ec67702f21c3c3f8431b8882181217ac34904ea1f747fc42cf813a131481442cd840a36ea15ad0e90c4d0a761758dfe851301ac1d0426fa1e2147a136c13d1fc909ae153862a84bf11fc315420d87263daa0f1c6850cc641ea0e8c4ab03ee1e320d2c30b205905463469188818304047a640bd80aa2eaa041c25f0c9501c604b839300e101ee08482d1204d01c60598fb8805311ec312401189364132003c0bd00e22c6c9768007022e2ca40388b1b02a200a4589801114c6030458b816b00f6033406480ef05ee38cc59880750da6020c73c419f87023fbc6dd8585123501c659080291626004453180c1162e05ac00380ef033e2c64021807b05e62c8c1738b1f07b20bb458e8151143201c419282cf1daa2c541c090db1b75067e03d82f316460b9c58f83d905da053458e415180f60044531815116360b9c17982ed04fa2c7c5918b1d16322c841ec814c82a3030458b807b000e03440088a6300e24a9c59182e925d6314458f40c1800e044c05ecb1f00f60ba459182e725b901ee03d80c1164a032c0148b13000e03bc06c80d701a2004453180bd1636054425684a716622c9c203819f02262c5c0b587351efe26e4597419f80f602f458d80cb00522c4c00380ef0022298c58f8281251905460148b13000e00445318b29201e045c58b87f7163d02f606580291626001c077801114c602f458c81511652403c08b8b17163e05ac870922082a30304592801114c612ac2568b2d1662180c0a840bd800e035c0608b25017a0934014801114c609e43018b31095a403c80b819311f103060148b13000e004425484b7096a2ca48078b3103a22cb205ec24d000e035c0088a6304f202f458f828d165e433c2ff820d164902f600380d700e2045c3fa8b29166212a43018b2480f702f458d92a700f502f605e80c11632090c77580c1163200445318043017a00a400380ef202e01d2060c0290022298c80b80bd000e03bc0608b1f033e0f2436b80bd000e03bc0088a6300ea078c00181a4833f030458f80bd00f600a4589800701ae00445318071033e06940f681f503ce2c545968b17201e078c3698deb04d62c9494e8b310d4a0f1c752914884d7001c0148b1303ea2cb406980d11432149c02d84011b4d078e00380291626079c58b900f01de004453181e300f906960608b1f00522c4c008881914c5067e0148b13000e03bc0088a6301861cd2060c0bd00522c4c00380ef0022298c0898b1703ce1cd205ec00701b2035c068801114c63dfc060407b80522c4c59181f3000e03bc069801114c6286403d8b1b034a024c04a800f163a2c9c12991f9163202f4594900f022e2c5c58f816b04d102f650c8093163a094c04a8b27000e034c8fc8b19001e000c0148b130022133c05e8b1f0232067c36986ff217d067e0088a63050e001c07780d900f24b240cf42699c42374491041a580522c4c0f9800701de0044531805f0f1a1c740d28029162607cc003801114c62ca48078117162e2c7c1e58b36834b00a458981f30022298c02f800701de1e3436980d901a6034450c84cf017a2c7c08c8b2106920e8458c8043050e)) (q (ReplayFast.packedGroup 6 0x16840b78a6c9d5b4954076474d8e9a1a9a754c63d0d5d3a9e828862a9d4b16ec0764ea18b661aaa14bc29703bd3a7e09a8dbe9d3b1d347884dbf9fca36fc7194bc987322f22707cec905b124d615f8934908f163c4238d99028608bc2f585e500aa127c3bf885c803b00747074885803a2212601c01d1805379600e8de49b9700746e54dc9803a37221d6c01d07591d3600e874c9ba300746e84e07803a381a60bc01d182d1fee00e87fa965f00745974809803a202259ec01d16792aa600e8aa88e7f007439f43e1803a0f821fac01d07e91f6600e87d8859f007416742f5803a0bd221ac01d08693a5e00e90b087ef00741fb4071803a01c26fec01d1bf902f600e80bc9d2300747fc4e8b803a47e216ac01d05a9069600e81a4867f007419f4e87803a455a549c01d1525312e00e8c4a9d0b007491d4e7b803a46e2154c01d05510c8600e8320876f00741db4d69803a35a273bc01d236d219600e886499f7007467d4bab803a2eaa73ac01d22ed04fe00e813e89c700742714e6d803a3b82735c01d1f4d399600e90969cb700748514e51803a3a7a722c01d2055390e00e90029c5f007480d4aaf803a2aba714c01d1f11387600e8f9e9abf00746af4dd9803a3cb2076c01d01d9348600e8d208077007401d4da98b1644626cac3911b29236600e85ad11b136561538f1a9b130f3414a830d213135be6ec86511ded34b62db90a49a3f08bc90c4c598b2202b48c24bff8a4e48ba019c0e701aa0c9c0194bf18d6234d25f5d0f512292f361178fe4979302dc16f405d80ba1fa2505d06b14152ebe04f81d691bb0cbc32f48d98e9a3a32465d1731cbd22fe2668eca916b0e4c5dc48b1803a37248fe803a913b0e4c7e548878b523fda419c63d0d4d0b1e14a82c68dcf04dc29e8c59068517366d485d289fb007445f8fb30546372214bd19903c109a63428d2c81cb03ec13440d3808e0aec12280a10dce0a5a036c11317e101a613a8606803b01a4036801d06ce29fa036c4fd00d101ae09b8bcc80d31734419888701ca01ac03488b1116a15c446e88cb0a7a04dc6ca889d16522362035c0e523a22ebc0364069803a01ac03480d295872b3c561827b15c101b603680691b1122d600e839701ca404c35a869281cb162c360801c81a70cdc1d3836280cf2ffc5e4401da0fe00742e68e290c3e0db200ece29003a22d403380d30b9a0394036836d08e247dc7174bd18c3e47da477c39317a123a6254842e91c7154424348c18aa2068a42ec1db208a075a2e6ce2906d223a447788e320fe21744438c0d0fe21f443f487a30eaa01b40348067083a106446588c10afa35bc09a8193041e08bc46e853b202a1732477ce2917d60da4036806b11d2387468f88ee97d701ac034839b06c619745f54e4187362e5a71fc685238138ce1cc80b705c138be20c84f29c5301b40358069105214ca712c1eb04353876036806b1c3718f43064e13850e2b42707c65d1b92382e157838a9c13016483146db866e3eea1c1c65f070648ba1d6c38f075a3ec436d4c578c4a18ac182922e909321241a186570cb2315a703cf751895381612685f09c07122c3f64dff8096021a601c099180537e652b8c69147d37b61cc82e09443019c026824d1442021c0688ded080249326f6c24d009a288404380d100ce3794510815d07192d260478095169115862b084c5081537ae4cb831514013796299865d1ba1378e18a89948dd3129c24584db0dd202926edc093011e02545b74dd7973e2f4c7c08c629ba33b649264dcb8cbe3726288850f0075371e29d895c944309340339095144137164f885329b8712b427042b5a0a20ad227acf5101d613d26d3c5eb03fe17825b1cb630e691d36359874c9b4b09ac2638f9a9b2708e408c4d8b93d6287450f89ad191a27426c2d1e7234a35226bdc2a50c4d35e60b78e7a9aaf1a5c4784b7587220a9c16e497b8c3e19fa233c46725a6180401c8b7501ae09e2442c09b110918b60488ed688f314fc29d897a846b0674033810d08f208d42c28d57013a069431342358b0a355c0fe856d0c5a0c2c0d286a522ea08d47984d5781be120c2b68d5f0c5911e62c2810d00ce026c23c84830ada357c3124d1d9a3a075a6a6c1d703c216147c34d49808203e40b880749a3b436c0db4d1181260b9470844f5822e13d2681c4c721951ff62d487fc97df06745f74c6f854a0962635c5f108321882630c66b0b2e365a62cc75517e52ede29c8bb6933f1a14343899e98a710048a245599b161562628c401163a1112611c53f0ced2a363308a8c983b18f43124c179dc242a2606c6690c2619ca600c61b0be12ff61ce8bbc97e71f343bb821517e6368a5fdc6210be12fce81785cc97df47541e74bed898e121a5f4c5af24c129e60b68a7897b70c2c1e34bbd879e390c71c4ba7936e15044d64b7f880e1bec3134b638c82189259ed19b212d2ce66a2840b0a652cde2998b3393e20c1c4144b2f81ba3b845974b318122154c25880ce965f37b49404b2d81e241b2595c11125811d363558f670e9a2aaa3bcc3cf0eee1de43aa87eb1f512ca68788bce964f16945914b1f963e3f0a592c39d0d061fe434e8e190ca645f2591c5090a612aa619d90968fef308c60b8c1d17b61fdc5544b2194ae14f45234b1388be17c2177c2f305de323a3f2c25b0fc91d2e2d28b130e95) (q (ReplayFast.packedGroup 6 0x3bde53a8aca946f15f451b4ee581fa01da75aca751eee0b82423c68f0726211a752c5bb12293a86719806d17913a5e2c588d88b7b16f47524d6381d6358a718c665239d13f684784fc9b87040c6e147dd81e21f7210fc4ab043d25fe080897e843b040410e464781f2191a290c61b212504a629081289a3f162c68f489d8b0a2272666c6b31d412d260488b488e8315e466642e785ce1d021d1c3a30c4d38163418eda9be7017c6f943e58ae60f92215c5730855067e101819e9ad312dc92e40e381fa038a6b1c0df1ad11f060f887c0805700c4015473f8a121cfa4c3c0ff259d03060f580c0843f07ac10f497f89523caa10ec1eb043925e63438d6288f311e44bf42a99f620aa223cc97908f215144c34df98cbe3b646e3c521237519be336866e8b7714fc2a5891c8783059c60a43bf87820efc71743b79e6a16ec1db4d6f81aa3bda689c68f05b10bee2ba82fa98ff12e4067432d85ae0cb2639d1071379081e10482070d5506ce0d98c730ada197463f4c73836615ba3c7c78f12c1114e8a18ae908a63382627c25d12a12f365548d6e847b3d242d6823d076d2aa632a8516949f105409f4a338c4e18ac321848684f3414413c461392ba184c5224a0b80a6015c0f0474d99f60782114c2290b621d324f1ced90075259e7e7893e8a373584294836284ef146c13b46118a1a46b213bc611212a255c13b461789c63a5a13bc2770c1e185c7ea8c1c8d8309744c44617a12a09dc50c860f084a104c78e8e6d051231ca2f4c5b70bd111064d089c51d6a26921eec58b0d810bd692c90ff147d09de17a8277212a140492384408107020c31342fb8afa28b213bc2f505f6184c13b8a4514be199c30989c10c1e0f744958543026e282a1eec6830c22184c4e090950c1e05745938a4f0aea106451983dd23362aa479985f087bb3c3c4c989fd04ba18bc18a8d6306a6278c1cd83930f1109de17d861704ee146c4d642778c1e0bec13b861707ba146e84a860f12ce17c21eeca0d122a287c2a181370cce282a13bc2f502ba09dc84a860f0be2016c28d919b07b9282e62785f085f7282c78e82fb1b8e1842505c2fb0c22425419c8aa885f7282c17d412d8a1a04b217dcbcd11f238c478e825b0c1e0bec7e28df885f73c745e6866d1a260db447c8e3104b60bd42c4859b05f5344e5e688f91e3a38c412d8d13080a37e66ac82fa9a27425402d8e6d0c1e3a1c68982751ba1344e7658828979b3c7484a860f00b637e45e68d8108521004304834905112f3630782f51e3a146c8cd805b212a104c736803b1dca2f3228dc60f00b642546de916f1cc209942148e0500d2146c3048b970c5637ec32f85271a2537e678e860f00b60bd4785919b1e5a10a42008609144237e2796c05b212a104c7368f2d00753c2e02d916f1e1504a609491369c63150c2a5894c9bf308bc8b64dc788323cca68dcdc712c50bd678e82f50c2242544b3c41f081e10647368f3285f724fc4b586cb128909e613c82fb05b1259633489668c2318444a886131435184630b861112c90bd617a8a0ba12a183c21f860904ea0c6e50c8e6485eb0bd430785f104c6425418d84998a02110620a8e8686370bd430785f104c6466c84a8f4106350f766f2844114150bd684a8f1d1b7a0bd4280805b1d0d0bd678e860f05ea182413a90bc85eb0bd478e866d17ee4254307913f22de3f5424c82890cbe38c4295835f06c60f4e1e983dc92af105478f469b92ae257217ac60f0be2016c17a82650a37381403484cb0c110bd630785f10a3642546de805b1cda10a473a82f51e72492228dc60f0be22fdc84a860f0be2016c2098e6d05ea0e6c0ae866d1e861af4210825b00763f4c03486310616197c89f84f909321a4c28d813519f6064c93a8393228d19be2a28df88a3719b41a287530eb634643d4851b0cde1a6c4d5451b9a36146c5244f43a12a183c2f8805b1cda0d94785cf0b04c93d062098a0a9e7f14045f44f39841616fa799d0950c1e286459e865f083e44fc7308ae51e63131c3134f2f84f243a484f49db8d0e276a796c15506be2884772819697b7080c5ed4f1f884e305a787c3651e323c3a78ec60f0be13c668b785f09e1f459c785ce051b6538c684a860f0cbe28641448ecb22410bd60ae8fbd05ea0d8a18dc4291f8a481418d84411c6214ba750c3c51d413c267d787f30efa1fa43b0839d0d9646447264f05826a38f671e88ee881b103409f4789866e1e22781c57f0d251e263c48b969df714046a0852e9def088c1cb85850356014405c92308b7314242dc4eeb832a06640a080869dcf0e5c86d49578af215f44ab4ee181aa03642df4edd878603b276bc3b9077603b276ac65d06ae14da4adced512b538c6301853302c20d5c82e8e3089ef199c2b9859709ed3b562be8bdc9d9714ac3044ec9841603b23b6c22f0ed938f671e8b0a9d5b4294266883a8b1b0d942c64dfb847206920afc15f1bc934862d28dfa84ef4254307843f1a0218242d785ab04ee03b46908081206d08a635982291a423ab275fce371fd239323a6c6b30e993aee13a86089d6b0e7468d43b1876203b2505ce6d1ba128165058a049b9b05946e64eb38aea13ec8398d76963f161c58f4eb187323abe05b859103b901ae2a1806a94db1df46df46d1852a1b422d9c63f0c8203b2221c63f088508a62d982288b43) (ReplayFast.packedGroup 6 0x20c15282d11cca06bc7a243d9846e0e5401e841f212a103c73682d9054a374211bc03d083e42542078e6d18020f741ef823707b21ad41d98a330cbe41447e543d9944617c413b866d1bba03ac0419051207e3fe41ec8aa312c90f7e84a83a71fce0abc83143d98d363fe44a143218c8a3f8a11bc03d212a103c20f8e74807b0f7484a85f10cda28e46c083d9046e0acc1ca8eb50c4213b458083ab10a645cc19083a31f620b441f583f104460fa41ef81bf067e16cc2528c970c4a2eac01e8b8519c633a46798cdf185e33bc07b80a100ca0bdc31686de87d736048b691371a3a0faa429cb01072a42541708fd70c4a16cc11191fe832305740c843eb89da2a1457f8dd7181d08de1ec8d81147217c43368621046e45cc5fc8e93064e0fac32090cb074e214c27bc5ff0c490fae08483eb1dce45c4861862a846f17c433683d907ba08dc3208337075a3d7c0278277050e255433b4237872e17c41ec866d0c420fac6b785851b0228e484a83c9033644dc7c88237046206ec2d9862714ca39ba11bc39703c20fcc02a8d831911066e2f883eb23f6066c6c181411911066e2f883eb033608dc6a891b483370fcc0cd8d83009e32221f5c337074e36bc429865f0bfe159c31243d99b0217c43368365226e13dc1ca862107b22eec17080b118a50f661d583951b0217c4346858507463ec467f83d907d60b4482f8d1d1e8636ea67fc39505c202c42698cfe98a710a47af840518a513de6c08365226e28e427b83971f221a4c1f781e1209a015406b8429191210141c144f797f617c41ee82770cda1a3434885850c820e9c6d781bf07f23a4c8658c1d0cee1fa43d184f697f719b45fd4a25944a0d72810c62f132d12662139095093133fe1fc83471ebd0fd61d983f48c83188451c90210c7e19048658cfea0c7107c2078864a0b3258c2bd89589ed7247c51e44f7944613dc7b590591ee318bc3a74a3d8fd226ce3d189b292ab25547fc87e90f461fac3308a3c9c7f221c4dd8e3f13612f3644389b1136e15f45e649819b36245227bc98f130226347b884f7132d3dae7b58a2ca0bf0e640eb82d107f1416652983db1491415e4ee83db13ad0c862dc8b010b0a0e647a6873f06420a8416c503f8c4237742368e9317c526ce4d989b697672ecc443c9730c5e26c232ac6551765168e2d1863d183a221c8654cc7821e0b82143cc8315d60a1c66349498e9e2ecc3438948917722ec81f504fa4ea04340ca503f8ae2236281dc51713a62a8c5244aa995521f4a81cd05104e6383a817c2a511553ec62fe8d450c49157605580b10b663ec21d4c5930aba0ea431886249d4b1a4c0f0822f0d7916ee75285bb0a8628327ffc5f10e563ffa816c5f108da0c945f182b5a0a20ad4815c27301051f7e3ef86269e071aec7814ef98a7e0f6a383cef90e0d40a62bf856aa043189c31282b101d6432a324c64912e932561428c94a03b0a941d1501b931e15e44c44de39bc625a27e5ca5b1f960d8a80bc18908e1405604d809701a203748345013a12a257a808c3c51db9403e2f68acd04f62b7a6f1cde313fd400e23d80eca003494c9128ea892bf191432180ec865b014c19649058a9224124aac95512bd274e513862f1311192631789d2876b1ad41da8648920f150c48346a186f23e3c14a84730c55160e23f85830ada1a844694fff9cca18827fcc9390c5e2562778c41d0c4125562b9857b12a9250e3388ef10fd21a1c32a87a30a2e250a7fbcfc513293fc647f89198c5e246240fc81f203d119627384649fd3138c6ae4fe381da16f41e2912c9f6f0c2c7db4fdd9ec203ac6ee4fd38c561894322901e9f9f28cc201862a97532ea48814fcb8a520d3c3554fc58c5e28d2240c4811f73190c3124f6b87b6289a57fcaff1229063e021818e886b016484a8a391b0210d47b546ad890e48ac3564fb79a12467c2b54fb18c4e026c8ae803a9f53133439a4fa793a615f44eb4fa5a0be29342ba8a3e8b9b08542e64a3d8d8e2f3451e4f9f84b232227c6c5ab1bb93e2e209803a9f1338747be4eef9fb63bbc3124f8188d217aa5eccbd90bc93dfe0fe921087430e8423e4f7b81ae036432544539442114a7bcc23903311a663418698947b1a0c3428a3c9eeb18ac18286249ed72eac62b4cf799f22bcc2268cf69ecf17fc31346ad8c861ab27b1c6432201277e342868713bd3d8615880829eb742146e8447d88fa18aa4f7c9ef03b92c86590892c9e9b120c7bc4f458d1a0fc49184409881214ca216ceef08592f6625f84f087832f641e08b0c9e87081429a4e1384fa32c26eed0cb0e69339e4b184d512b133960ca90d495ff2bfc4934c7198e22b2a57fc4d5123105be650816f17e917e69778e8101e22e0a2fac5f50bee17e467345f5993617d46534ad595fe2b342fa8ad499132eac3154c719936113464f4bf9822646ba182c30505612f8e5fc8be3158a0a0463e4bf9992a384c6384bc3958a322c2268c8880cf2f0c140806697872f0c0b38bf895ff17dc57f4cab81e6377215dcc6d16c20aec6474ca999522b3c2248acc9953114422b8ca895db2b44655844d1961114e2298aed19d611346724f3589aa28d2799c11509e53cb639d82928e231c440bd466f98d219ba795c15d164d19be3378a0c85f70bec88d4f1d9c3a01423fec3bd0ff9038e25580e29e1f026c785c09720cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c31382af00751d360a090fc8c530164291447d8c4e18941569002877f164423f88d3119206c40d988be8723241448389d4854f35dc3b48374803b06c42c28fb300a2007205ac74d10c9004689b801102a102be1c882a706b202d4057847d012e39ac1548d29077e257c23d86288e9b0abc154423d8d763d8c11e472b9d1e2a8c84d45b1867a1caa114c6b30452035c666895f0d4e1aa42d88edc8da332341ce86d08cab0a541b94641951a193432b883c8c2300dc30845af8a26481a2aec5751b6113de7d1874c89d707c4598443582021dca1efc7511df508ee11d88b0875303ac5b143a384d63694243428795ae10ba13cc4eb0102364a11dc099013a15b211cc6bb0475067e1cb8bb880db00f4143806d084e105480a8c1680db0894143803d0472300451c8d810c7a494c60e909f08063f5c8dd839900da0b8474490ca80db18f493783990a1216dc34682e11d5215ac195806d033d08e621a8225050e300451c8d81007a40542f8866d04720e6413c83a31f620a841d491370b5e24421d4c15d1d8214d432e856109ee0f7a13cc277180240542f8866d0a1209e489b89111ee634845f48b7f0542157213cc66d02ba0e647958b2313561af41d48692847300f43368225086a0a1c6008d81202a17c413b823906da46cc89b82791f6216bc33b866d09da3dac5118ce919c62bac57f844d17ba28122d7c3991f6236042c5829701623f5c05590430c4a449c2d9455d8b0a0e642ae81e11c8e0b8213cc225050e30046c08239226e28e401e90150cda0e642c288ab177216e47a682a10d7a15747c44239807a19b411282770cee10d414385f10b5e3ec411c865d1d8108e63f48761180228e42f88f5f1bf2015411c83991ed609e417082df06620a540368f9706f116be795803d0cda1af414385a387322ee221ac225050e300419b8f5f00aa0d62143c499044a300401e85af0cda10d411285a309da2444192836d236633a41438ce712a116be21a8225180216ec1128c010be200f413b876f007a089421a8c010cda09dc33b87e90eaa1e8c2f885af0caa42548de836d0fe61df445a88e70c821d848d9832520ba1694197890115ba24fc4a087df11f6256c52449018c023b52473cfa712962f348a58976916b15c419b83931ebe1a4c7c880550d7a05440d481b1041e08cc2ed8a2913da0f3c2d991588ce315f429f86708d5f0e4c78d4435844a300451c85f1007a09dc3578435047219bc3b7c5af1462195221ac435066e37e2357ca390c7a494c60e84031fae46ec901868d0d1e077c7f786af0b6e48aa32ac6770fd21e8c32a903a8b5f19b434489d3110e3fe433b87e90eaa1d843d1851709f2196432f8f25066e190432489770fbe16bc2db90008b5f40844c1423982ba42542d18b271f6234046f28c970b5e48ac0278b6301da08e40c9422597f6107c207803d044a0e6484a8e6d02aa1ba66378dd087bf057429a919f172d08965fd841d07be2fec20f840f044a17c422f86e905ea4254736865f1a0225944a146e987be2fec20f840f212a39b432f84f9007a0c9434d822504ee19dc3f487a30dd23f3c51190510a2e2f8c4ae46e9950a0f7e112803d17f6107c20790951cda0f7c374905d1bba03ac07482f501060f1c5328b968dd319b44ed43df97f600f433682250d7a09dc33b902d1ff20f7c45a895484f31fa43d1905682ab40e413c4133866e06b409e81551a4604ca18dc0f70dd1089611282fba12a3a5a112c5f10cda3bc43b790950be200f417d8225205e0c6c2c58d331dde36044c891370bb62402112d0950b16286448c9137044a08cc8268a37081e107c73a8ddd052e03ac2d5868f11cd28de7778a391a423f7217dc2fb0cda1dbc2dd841f13b70cdc50c8aa91eb50bee01e909505f640bc18d8bfa92030e6484a858b1a4214bc14b865d146d0bee3b785f1170a08cc0c582fb007a19b413b86770fd217044808bfb088e11a422f836d205a25746718c8319d2276c57549919b0244dc4c84b85807a17c43b782fb1231276e25480430afa2e5248cca19226e24644ed846908be34847c685e293b7162c51c8fdd1ec23d347b985a501ae13c47eb8151214d246684a902f1cca2642480c76113b6274c443864917ba0cc448c89010fbe23f217dc27707560cdc33b87e90f462a4432f84f905f640ea3b7c5f10b1619b4117876f0d663e043104aa9a12a0cdc55449919b020e642c58f7d03b602c47eb84290c4a1cd420280e9099a2642554cfff04a640aa551c63123ad276e33086711546276c3e94a178c5e28b2338c66115521fa4338864d142d2aa63d18aa88fbf0dcc1ce82950fbd2a1650c90950b6e142482e83391cca3bbc2974a3780aa37424b2cf150ac218924a4c6250ac21aba4a1d0951cda41745cb90511465214e0758db68edf42545fd841f081e39b42f8845f20ba3e3468046ef8bda403c56046df84ea0d8a34dc46d0be1129626784908043163c0108145052d0fc651b8a4887d70d9437743df8d3625221ecc3390edd08de0ae81971d82013c869419b82ba065201ed09512ae0f742f8803d03363ddc11b419b8cda00f41ee85f1033611b411bc2f5045a08da0cdc5f1122228e46c0862106ca47ec42983a70336190211bc36522d900f61ec8237072a00f460083df083e42542078e6d203a37421efd173072a42542c28bb91ae6) (ReplayFast.packedGroup 6 0x741cd839d13a20cdc1c98385075a01b4278c425055e12562098864875b0e744e8839b066e47640d68393070a162c45c824f075a098c4f143ad87360e744e88393066e0e1412791d9035a22e44f18a0b041e2a6a00ec36b0b820f240aa8a1d1c721fcc3be86670d2a22dc45c88b31002445c5de83cd0c620bac25c8593041e07ac07f8ddf0c4e0a544d68d8b07260074509867517250dae0aa8a1d1c721fcc3be8a150fd226b44a8815507921a5435e87e71a321d5450e836b12fa0e642d18a130b2e443c4e88337041a1574506436b82aa0f2434a86bd143a198412e83151352461c792839b13a20cbc1c990c711de0e145038a13052a349a1b3c68b1d461baa16dccb51aed08de2c58f730b4a209424a85e082ab05541cd8367122a0b6c1d68a1f1f7a0dac19b89eb073a27420aac3ad143e0d9c48a82db0b0e43d41b58f5913d6254450d84f10cd6365c40588110eaa1df44d4897d02aa26b48b28237232a04d46bb89d08b0f0d9c48a82db075a0d847ac82b489e3164c1d68a1f0d1a1adc50a8597142614242978fdb0ad10d9e4d6836713a213c450a8dab117a27aa278c2db14fd0d9e16d8a7f05b628541b3909113d50d9e1d68a1f06620e7410a90eb026e28342c784f085b70eb450f89ad06ce0da44f589150b5627441ce858706620b6c5068a15026e43aa2d5c369122a0d9c4f589ad0b56285445ec215117916ae58f83ad06ce27ac4a889ad143e16ac4be831504ba3afc4e88393135a16ac5f4913514292fa61b389eb12a225f412e8369122a085454d87770eaa0d1409a813715b228322d5c5ab142a0b6c1d589d0917b0cdc1d68a1f1dc641745068a13026e14f44d545ab86d224541b385ab0b8226b41d68be9069e0d2c47d905d2152274450988bd14192fa615a8611093244dc5978eef004e47345988f6e8b570eb445c919b143217c44ad8e8b1dde19741a585830a6d0eb64d685ab13a20eb44f590b917d10eb61b383ac97d31ac45f58a150d6216ac4e886e717273b8c50646e78af204dc29e8bf30a331d543d185188b571ac445c89ad06620b6c50a86f5122a0fd42d589eb141a15e43734b1f8c3247da2d5c9ad0b0f161c4be833105b6285445c85ab143e254479287550eee0fd48a889ea87eb0d9c1fa45ab8b1e0b6c2d58a148b0f0b6c50a858f0bca287c92886b90b0d179635892508b5736ac2c3c9eb042a13c677f90e485b729fc16d836713d50b6e35b836f12a226b416d908d0b0e3cfc7e08b1f143e04d41ce90e522be083c4be8b930bd6179469a80ab0b5613c216dc8b905b63a5c50f42db935a471c48a8a0d026e35dc3aa87770ea6386419889510d6e43948c983731c9a461c107819d052a0c344be83990b1642640ee85eb0bca0c7c54a82da8a330d0c32c8518979b3fb46924bc39786321c22b844915811b7e32e86de9777263418a896095372a6c4a84ba584c6098401d4adf80b64134130823a959b2b7c5d28afd05062b325d2c28d050232ba56fccd115be0a146494b858cbe35840978e8a80fb03e403e4b7f80ca02542578e1085cf048c76c87fa8487090c173827b24bd2d8e0b18b2e966707840ee812524252cc629985350a123b82597c46d2365232634783251cd2394416f47518a4e197a0d9c3930b0a11fc46481b31a861d421d4c62b0752407a595c6631c9129ee3328a7a964f050c423822f1ef92bbe2948d60958f149c6b04a9580a641146a1472b8fd21f9c3db8d190e5529f607a8d1094f30dfc7fe437b8dfe1e0425a8ac706f5125624a86928ee32bbc59388fc804f1dc45d28a79004e05cc54a4a79974a29e453e4b27862a23fa578c989062a27ca577c31512192b5e15082de956b2bbc2248af09537393c4be42db8b160b6c0e580ab17b12a660758e889503022c595810d243127560f089d503bd0f0639780e71c8d019e54083c100ce05a40ba8a9b05062a62033c06715a22a9e1418ae287830f040b48175154d2aa676c8486951b3b4c663808a950b022c08891ec946f44cc62e4a2985fa29ba511c44915c128165da8ab502ce2f9a398c68f0d1a05440ef81f924211306260864a8677326c25a8ca2848f09dc400406380c6091a151cfad1ca60b7214fc2a304b1091e12382ed0e6109b6209826d13d905561cc83392336098430c815504b20d7c1ad82a3053e058475583c6846f459c19d865d046d27c68289165070927b68cd803b04c617c24edc5971b422f3a4d5c9ab1fa127560fc872e9357367c5e749919c6601b24c1c33b18890d760a4835c91cf142447349778822305a1fac39707e9257e02d803a9013187c83044c3898620224adc5f100b637424aaca651ecd250e20984251cd9250618a897292330ce4927840c920f0cec8d5490594ae15ec51a49018b0614ba47dc3371f29239e23f8c5691a7295c79a8a1c917f0ca46a79256916b0a9411d46f1a09e065a010c0b1004101fe0ae86f1087e27c44148b331a0223dc13a85ab1bca03b403f8f789163175c01d47df965e10e459b4133872616440994769816e0e642c88fe50ed207723b9c2a517911dbe2d980288ea33574312862b015a22122c1cfa90c490cae05b83990b223a845e48e331fca077415082a51ea2049419590c3210d0efe2c18393077d160e2c883930b061a4a099c74d02661d422c1c1b10b0508ee2c2912b04751da609291368ea3)) (q (ReplayFast.packedGroup 6 0x1dca432c12b0a5632843fd8175177d1f9601f84b70222327c07786d30f2a01e46e18afb0ee72acc65341d1959600fc02f8c91011e044464f84ab096e03bc06b848b0636136c5ca82b3056e1e5456e8c8f0c5a074480f8c1f07023262364cca303d6023c0888c9f095612dc07786c9022f1e3406787950aa2136c244848b022d1b2610784b70222017c56584610bc622ba25bc111193e328422b844908aa2b2c64d8ca5021e04140868ab319222d846218ca70b920bac3b98ca30d9207ac32f84b70a5601845fa47738222327c65084571596043c6488449193611546528ab3194e0bac256810d188617240828b61011e03bc2968bf500c205b40f38dde8d93044464f8ca108ae2b2c0278449193610040688e6c896f044464f84ab011e03bc36480cf0912122c2a881179a8a3272088c0ef022e042c0888b61159600fc25b8ca70ee61f9403b8b2d109245a23f2c4b7194e044456587e51942212622d8451194a2acc64d47e58daa1b8425b8ca702222b2c0858b61022e32443f287dd10012046664880b856e20063118c8e8fcb32749318c9b08ba00723b9c1111596045462184b982ee328225bc11719220bac0888acb00be042c5b0803f011e045462180ef0972326c25b8ca108a224cc36986d5130e1e343708c9903d607940f38ca3183e2fd43b98de118d91dce09580d106aa2bbc748476f919e2efa25cc45d022e324417581111596042c5b0803f011e04546218ca102ee12e42968bf50ede12cc64e84931a721694276476f83ce100407780d11be6076456e811b158e257a25cc111159604546218ca102ee045c64882eb00be042c5b0808f01de328c2e284b903d6377a3b5c79510251cf635890c68597194c79e4171862a097434487e90fe61d1c3aa8171059516ee2dd8a308d770fbc0ed469988fe0ea22ddcfa50b760acc1df88e68ceb077c14a8d068c7306c436d45b3866219dc8408c5b0b661fca314cd770ea638641988399179238cc14a830d06f230dc0ce820f1d5d16ee80d8227146115e68cd861f147113061cc82e105b202c445a43e981620b82125c94320b905c6792834506660c543be873d1352393c149817103d2317c2bc824a84db39b41ad42278732089c7f28eaf024a09b2113c227024e09b62098425212a2e943b9803a844f104c1cc8591016e077c84a9035044e2e9475042278b2235cc05b83990d2642542dd84210be209b4113919707d208c41119099054203b423d909d098218922ddc425212a0e642dd8fe51d5e04942f78bc9054a3e2a2ddc59107d217bc7194227a12a02dc2c88399084217c4136919707d208c41119099092a1dbc113860684db08b413645b384b61df474f45ab8d1a0e64055925b1235168e2d181351aee1d4c3aa8e190eee362478945a38b2202dc1cc8fe503be083c5f74375873a02dc2d187770eaa1d846bb8cd706e9168e8b08e4d041e0c347578e33033a1f922cdc6631091161e2cb8c4d15461a622c1c7550f6e2f5a2aec66520c9127607c8dde892b42542d9447d9ef6022a1fcc6b7150e343c75583f9069e14d21c7ccf7071e2ad2221ccb119a60a0458143f98df619f42858f650a610fae2b29200875b12fc76443a781263cda1c7c45708a233d2132cca915d906fe17b84b91cfa1a5c31c4155846203b2054c5830ad101c6505826480d7109424a4011871e3f9c1578337002227c41f58a4300d61a4c1f7918b0cbe374402a812902a1004619b83a720660042016c42500d9004619b865f025236bc19b80110c4a01ac7f382af23160e3c0d485b3046207840548dd0802301ac1c786931b5e0cdc32f81311fce0abc8c58ed900760ab401680710c4636ac0d4847d01da37f422190a90bde1aec036841f11a6244400883ef19d101c67f39105055e0cdc8c583a7071e036432f8ed9081601c405a82310c5101ae882838f074e36bc016868d1fce0ab41578337231636ac86383dd23a612740e281bf07f20c9c7499041021e01ac85e806c80d71a3486390bd0be2418c865862111a6244460e8c6316062f4c77081711a1a24a44928930807b104c036401d82aa287413b8155143a007450f89ad00d62744198803d04b638dc62d875d0fe619cc2f38a150cde15244c0403d80d627440aa801d143e00f44f589ad143a01b42ae83ad073210843b58a0d142a19bc8f08677026a29b43f9455d80da0cc471b8c5b0eba1fcc21086730bce19ba1d6c97d189e26b2035c01d143e055450e88b900d601b41b5c393077a13c478d406b8726007450f88c7003a287c0aa8a1d07263c6c1278f23035a0cdc45c8a15055a278c1318383215213e43a08a0c807b007450f8155143a0e5c35a8d2f007a096c4d688b90b1a245403589d11c6e1d743f986770a9216ec8468a1480d70e5c7918f1b066e06b41278e90803b00744f583dd06d6281c4d68155143a38e43f4875500d6096c71b89d1142a15ec1d58f7112f90dae00e89eb135a055450e8e390fd21d54035825b1c6e27442c8859b142a1fa43aa8e3713a2055450e83bf142633f4395406b803a27ac4d68155143a38e43f487550cce01b41b589d1190204d42108a0d00d624541168fe512fa452c4a8436b82aa287400e89eb1c721fa43d18155143a01b42c8859b142a26b42108a0d0cde304c09b83db026a2454509822d161500760aa8a1d1c721fcc3be88b906d6) (ReplayFast.packedGroup 6 0x33406584ad0952329c64d8ab30a5a32845fa818f061e2b2c0b78116861f326425b810f021a118464883f318860f2c4f541178086197425b80ef01b2035406b80d11596045c6218e291c8a2d84648880d007e35e45f0812105660adc60f82798706323a08bcacb0222327c2e4811704632b2c25b8a9700fa2d84084880c831f044464f80030952326c2968bf5194212b46538ab3194a12dc0c78acb02de08c413c8c430e1217243d9828784ee153a001cca10006010c0c78acb050e0d540b7418f80861974068804f031e14cc2008e6c850f000c0218acb050e0d545fa42878222327c1188c4304f21c243cf881284f308c458d8c428463010c25b80d901aa035c7148b61152e1b4c37f818f17ea37bc60f837f14f208c42db8d08831f0d5402140038086197425b8111193e036406b80d11932000c5b08279188604347228acb19220ba4650828703de07cc60f8bf50a5a326c1738a970da61e0447491e907fa32741f58b850912063a173c17503722efa143cacb007e324404784b701de3a0457d85ef15b909e664c820f05ce2b2c087804f07e632841738acb021e32441e582e903d2000c5b0808f008612dc0888c9f01a2172413c816d17ea14b464d8e6d00ca0ff41434279811e32ac45288a104f2208a173c1e900062d8425b8111193e00fc65085c902ef24cc08bc6d90e462d52001c4b70222327c07781050212041c5658c9118860f2c0f48ca1022e000c18d41178b9205dc74a89328087044464f8117008612a43a88c9a80870c3c5b08ca10c5a2b2c0838c4302ee044464f85c917960c3c5b08107188618b456581170222327c06880050082010c5df8c6d09ae329c31a8c9b0c8e2fd429482e68c6b0c3c5b08107188604243168acb1942045c25b80ef0a5a2acc5fa880d03ce35e226bc0050012000c650862d15960c3c5b08107188605dc0888c9f0b9204246488117096e0bac6e181d90f322fd4706852d085e326a18dc05f130e1daa187c4d701a2036408b80d70636310c7228c910c5a2b2c65084b70222327c31a8a9719921b7415f82b70f3e31b46478eb7194e17bc311830f0e87129c64e463589ae034406c811701ae0c6c6218e450c5a2b2c6508111193e05bc0ba8bbf024614b42948ed90ff6063c64d44d78912045c0888635193d0f5e1b7837119320f5c7db431b8c5a2b2c01f8ca1022e12dc0888c9f0b9224cc0bb86d50db21b8439187f5183e135c244848b06351b262968bf48c5b18b464d84b708c20072316c10516c2045c0888c9f0c5a122431ac48b193a158432f462d8222327c254810d1886328425b897f0f321e5c70686e11e0204145b084d781de028a0c7cc9118da063c72c8af4886b307c18dd22d1939045e0888c9f1946087c08b430f896e044464f80ef200e1e8214ccca3043f170c65041178222327c65184ab096e1b2464d876f16c2045c621810d02262b2c648803f0032327424581d106360c3c5ca4019821a2b2c0898c91043e044464f84ab096e03bc00c84db0f2e1b8440587ec8033044c648810d0222327c25584b701b203442448623191e100c86580190e86388c0c7805b1ce9006615b82e500ca0a647fa8241003231b474584d714fa07c40fa8c1f02562fd208bc08f00ca044464f84b7086a087c0888c9f095612dc3168acb021e32441728c8f022e1e64706862323d23272316c1eb0222327c25584b701de036431687990f86136c244848b193a2f14865462d807e12dc7118772843f329c3168c910226310c03284b70222327c3f28aa10f321e5440087bf0c6a087a400c4b71c1a4aa23f2cc43011e044464f84b7086918b604780650222327c25584b701de036418682eb1b8610d43cc87970f2a310c71186e10f1a18b4086818f03ea307c56581d117ea00fc64e812b014612245728d611d151dbe3648c9b19461dbc6518c9d07fe041c62181eb021232440328111193e12ac25b80ef0fca323c26b8d108fcb327408481050222327c3f2818f05a617bc89f418f95962b740c78c6c8fcb0ffc0888c9f095612dc451476f821232440888c9f095612dc95b8107188601940888c9f095612dc3cc87951c1a200441780c08d93328c364876f193a1f945b08801821220023f2cca30d921dbc64e87e51596043c400c80119211f963b78c9d1002324408987e490030bac1728801194d1f963b78c9d0192044464f84ab096e03bc3f286d30dba1efc3cf8d4a8fcb310c01f84b70ee51dbe0888c9f095612dc3f287990f2e388c370876f19220424089810f16c2310c565803f0ee724cc650476f896e044464f82e905d60b9464c8ca7191e1dcc5b0848b15ea31b41278ab300b61e84565810d10ca1dbc621486581a210043ebc12700751e8657d8a628ee7323c18684b70222327c08281071596310c3b98ca5101a2c543d08d490de631b45df82d30fad1f9625b8111193e03bc26d848b16c2042495b8c908d93044464f8ca3095601e45b081050212041c64881171596310c0888c9f096e03bc25c805f0f321e5471180c1000601da08bc4b702224adc64f40798222327c65184ab096e03bc047807917ea01840fa811680f3044464f8ca3095612dc07780d901ae03443648c43021a41245658c9100be00fc0e88c9d080e1f943168c1f10ca39fc03c48659596324425b8111193e034457d8add10ca2a5c36e879f1b86))) (q (q (ReplayFast.packedGroup 6 0x2fd40a280030b92310c0dc8c1f1bde359c36c821f952e045a0c5c41d02ff00046ff41458002115c6ff8aca819732840888c9f0002032c22a8457194a2b2c0bf818a819732840888c9f0196326c20e8513000614b465185c3122615340be87af1ba6310a065c41d1942044464f80030892140414e821f0b92310c6b681cb02fa2b2c5b08827007e05140658e86853b14046dc427980062ddc3238d67188609b66f782318372307a10fcca10222327c224841d0a26000c489854d02fe1ec45bb8aca843b37bc5fa41cf800205ba088c421000204440b7c4bb09e50446088846b1596111c2108001100a326c6508513193a05bc65184bf09e505be1ff800308ee0294621811783962d82088c42109d903be0bf8d3a81a737bc60f40c1a3862fd2052c451001b0ffc25788a3152d000e00081630006310c0068c9f014a2b2c650816f03f60304069823f1b5624442808d6318b9034e0018c43001a327c0528acb194205d45df81cd0bb903060018c43014a2b2c6508175177e06e40698c910006310c0528acb02de07ec0068c9f0222139400080ef1c86323c17285d9194617040608b6101e2017c60f8ab109d63274201846481df003464f8003188604442ec8ca309ce17040698c91014a2b2c0608b6101e2017c64c8a5b22760ba407741118002058c0018c43001a327c0608b61014a2b2c0b781fb194205d45df80d31922048c11f81b90792307c0888c9914b61c6c6b18c8f1e6639ec20b8ca7201231b456e829c8223000c62180a5159632840ba8bbf0002058c0b781fb0372073c11f8123001a327c1d783b31bfa3b1469e83df226d034e0018c43014a2b2c0b781fb001a327c00080d309ce13947288f3b001a327c0018c430bb2328c2e080a5159603045b080f100be326452d913b05de03be08b90291a8a307c2758c9c81a7000c62180a5159605bc6508175177e048c0fd80c116c203c40068c9f02c6000457b81b91932296c60f8d631ca23ccc647841701a6402463640c98312310a060c003188637d4060400d801a058c769800d0006310c060c0c103962efa006c0a5001a05bc56540a582c60004932400d814a000c6218f3b019242545b080a5001a2efc02289070006310c1ad833901de10041368ca1009e05d456540ef994a42540008c9b0896213c64e8bab1d16013c55f8acb161217d4066c2ff098e3b0a064c00d177e058c000818b01830324565400d8006310c0528b6102c60004066818b01c6030404c809b013a307c6478c9d159600fc07b84cf201600343718ca71c1a2acc64d8c7123d1038e565803f099e100c2008c9d193631c442740cd80b2241c0528b610006310c0b18ca5212a09dc06080390806100464e8c9b226e122c225867f081a104450440c180b23cec13640a596c2058c0009265159600fc650845701960304652880d0cfe09dc05289528197100c2008c9d109e326a060c003188600040b19265159632840ba8bbf039a016422b8b61007e030422f8c9b109e327404e8e6d0252197a060cc9116c217bc6368add05c224d2053c0730039029656584cf194211c407180cb194501e611f82f50d022c82023c0f709ba028a021c70b02f5006625684ab194e39dc651400382c6000425c8acb00062fd40b28e71177d000e25c8acb000232840b987db177d00060008b61021232440018ca300f2310c0888c9f0b8e12ac25b80191dd21c9200cc00116c208c40848c910006328c03c8c430222327c021821d07960d5464c40018006328c03c8c4303d6044464f85c7095612dc077808f0032136c3cb87950f361b84391821d0436028c0b18001008e00fc0608c6d159635f46488311014d006600c8111193e0364244848b2196327203cc0031946010c06c80d501ae38a40898b61192201e45df821f0e2e029415982b7019a323c60f81f104ae0ac408f8ef2814b087c37180d501ae03647148b61021a2b2c01f80190222327c0778e03014a327424490ca843f01e45df80d501ae03647148b61021a2b2c25b8e23152e03260ba8ca080f304340898003194606e460f81f100f203240e8c5ef10190326021807904a2035406b80d91c522d84047810d159600fc0898c910222327c0018ca3095612dc53185f90daa0ba417582e50dc232646538c8f06fa0ac431182b31c06327203cc0d501ae03647148b61011e0434565803f022632440888c9f0006328c25584b715ba31b453185f9057e1b5417582e50dc2329c6478e030c46327200cc5510222327c0018ca3043e0b9c6218113021a09e45b0800319460c3c064807903a2326c00c8c9c861f03bc0888c9f096e000c65184ab0b3a1f143cd84e085cf044464f8003194612ac02180ef0b8e07ac1738c9906aa2fd42ce87c90e4a086c0b68ca085cf000c6518111193e09e45b082e7043a0f2c648810f15960f8c65042e78006328c0f58111193e171c04784ab096e03bc38e87250f7e1e7c2cf84db0d2e122c6538c9d0c460bbc03c878d00ca326a13cc111193e000c65184ab008604240838c911886171c0f5823106aa32641e5821d0e3a1efc2ce42318222327c0018ca3020e310c2e381091922041425b80ef01b22fd4379863b0e421c743928e2306f61e7c1188c9b1b863d3c2fe8ca6831f122c2018c9c822f0b9c65040cd8086197406b82b3056e09e2065c52d02dd000e0888c9f0006) (ReplayFast.packedGroup 6 0x1b5438986e1034600040f881ef194632642628e5b155e038a0a2c14b17e903fe0028ca101fe2b2c088c403009e11ac5c740ff800a2efc0f2860b193e03fc1f18ca30a5a34e464d855108a2181207fc1e5000a2efc08f8bf511e61c5c03e81a281eb03fc3c240cf8976170404e80010222310c0fc8c0305c6033c0fb8c990606069431340cf811e12ec04e8001019e03d464882d51ca2189a067c4b500ca01f40674111811e12d40328005177e000c00081eb01e6377c10d82e30e4237f438182010baa2fd2069c5c1000a2efc08f84b50f8201f62a88d3880df1224245842900aa2d8201fc003041207fc5fa863b1885001601f8b610396310c0e08c1f03ca0014000806f093e028c03e80cb9a7e2b2a03ecc9b0b82000c07c821b0e421c8c711807d18da48dc064c451194101f64c5849f1c3e0b4c54a8c91191e0cec58b406f807e2d840e58c430382307c0f280050b82000c64f810104361c943cf806f193612a403e8c7109c101f664f806f193612a401f8b610396310c00285c1000604040008ca108920442037c00100de4a8c565406f807e2d840e58c430382307c0f280050b82000c64f810104361c943cf87211c4601bc064807d246e31b4065832d03a1032e244849b0e86136a064c0cb193d00fe00285c101922b2c0698c43007e327c06580e181e2000c54b818b0db2328c3918e24807f038460f81c301a6310c0648acb000a328404c80f10b82000c000803f0146326c2288a970daa1b64370872304360f8c0f48ca3193212fc1f08dd901c7323c3ee8c9081471174812403f807e03c424480a31a861b94651872307c503860698c4301922b2c01f80f1013e00142c585c1000600040ce87f503ba1c8438f868f1c461b8454b80a3088e12245ec911081a70324565803f00b20014001822f0372307c0698bf502462ac40708c9f01c6045c009848b193a027460b8146822f327c0658aca81c308bc078805f0b82000c2ec8d391946328464e80a509d6154c64d82e3105a12f470e40d3800607b406985d9194637bc3808715246615442a98d391939034e09081ed000639e464f8acb00061b4c54b80cb88ae3282064c0c901a6327c00280cb0002328404f858b0b82000c10785e30bd61a3c0ee80e119361124254811181de1f6c5fa40ef83ce18ec10e871c81c30164230852d0222050c04240d3800a032c00085c1000611ac0778d3b1ada2fd40a18c430c761c84381811101a5032e07b80f3193e310c1178d3a80272a5c0788f4680130b8c0764005800a0024223800308d611745658c9b00262fd40658c9d001a47a45b087871ace070406940cb9596326c650829d039d004e00280010026124c0b740138012001422e8c9b08d62b2c2238003193a004c0e0800d16c1004e00080cb0012001484a817d1886307c0f2845d19363274257846b159603e465084470006004c65184bf041203b41718838802705141f140058196327c65080590026172462180e1212a2fd464f8009000a326c08b846d04f22b2a08bcbf5194200140048c9f0026172480b8c42800b002464f8013194217246218005088e000c25684a9094e134400c8ca71936327464884611596204408b4013993e0024065801302fa2fd40bf84a9094e326c64e845f08c2027400c880d12c5038609180e082ff004c0028c9b02fe07b41184005800a328c0ff8c9f0012000c000846109922b2c84a80fd01da0b8c8e1823082ff328464f8009088e000c6b5821d0da605fc7728aca82ff0624009cca1193e002422380030002310c080817f08c21f6c64d8bf50952004c0f382e3043a1c743ca8df7256e0f2440b8c90843b1e0437f842f002e38820bfcacb193e310c0028ca319420024223800303162d840e08c1f03ca3c34390870302fe08720c5c101000600fc54b86d50db21b8439180a320161fd4244843482ff2b2c0028ca31942327c00181c1183e079478687230a5a2ddc64d40059942327c0048001000a2fd43ed8acb02fe00ac621417f819600145fa817d82460164070c17d028d00ae22383e301c21c92002cc9f19420024223800303ea05fc565818b0dfe00ac7108c43000a10f20bfc1490b2605fc004418b888e062a015c0030055062e07e84ab0b863a620bfc4610a6900ae37f826c801300ac64d8003194205fc56584510316122414e8c9f09520b9407e8c4300121e2c36e821e801312240158c9b0196000c8f4842f193a00247eb80771e8e2d82172c4a908a225fc3cc8e0d1c4610bc0048932853b000c24f849316c2029464e418b8056326c22880cb000600048dd8403193a02948f48b610f0e072c0e087231886307c1f181e519463c348988c9e828b37c48f4402b8196016420084290b2238ec09380cb00b210042148145183e000401d8087044e062c2f88ab3194e3284120829d0be231b46508001064e039c07582f905fa00ac7a78c8f19323d641b88479123e273412e8946853b2b2c63684890006324456e831909fe1b745b0879f093e3adc64f418b9942100400085ef194a49d4565845b031620344a6894f0a7619fc4a9418b864e03ac17f87ca828b328400080cb00b210042148099024a06e4088803b0b2207041138f530a563d6482587fb057611e2088c059024a3bac0a340cb8006044464f8ca1083a051406581431225032e0888c9f03162b2c650841d0196)) (q (ReplayFast.packedGroup 6 0x327404a8005177e0bdc03d8b61008a03cc00580130196013e02f80a0802700145df807b16c203cc00a8c9905ee07a46508ca30056327404a80131596017c2288e11193623cc3644013888e01ec5b0800b000a2efc079801519320bdc0f48ca11946083c0158c9d012a00040278085032a14b464d8065089e1bb465286e11c02004c552407b9942328c107800100f6111c0518acb00f2327c25f898b093e01f2051c00108ae114464f8c9b093e028a03dc01519320bdc0f48ca10056327404a8005177e01ec565805f008203e4050cdc1126501ee00a8c9905ee3284651820f000a00040238c9b00ca01ec64f84bf1316127c235807d8732350c277407b83d200ac64e8095000604042e48dde808f11842968ce4802b011c0658ca30416000402384bf1c86323c650802b193a02540028bbf000603e400a84511092326c653852d05e2454c5fa401581f200145df80411946082c0008047097e390c6478ca112661b54370801516c202843ee82b319220bf47b640158daa1be43698e2d1c4603e40028bbf0082017c1058001097e390c647839b0006025c4c58d5f075a37641598ca705c6324441583a705363fd400a81e50271011e6508005177e000c64f85c9008e2b2c0208bca808f328464f80011946002c5b080971abe329c10780790b9201ec64d802b193a0ffc03e8ca508da011a03ec07d1fe5011e005804680fb38343cc8b1880f7000404b8d5f194e082c26480ed05c60bf46488dc30f3a1f1c31b840108c23c9a03ccca1000a111c22490d502fe326a023ca7516c100660738c9f159603f402f800100f232640f98047003239446e78c8e808f000c023407980062abc023c80d11f100ae023802b16c1011e03d800b1946011c60f85651a71011e0238c43000a2efc005811f03ca03fc38f8d390e2a2302023cca1013a000c03c8acb019e326c2288a97008e307c071807d0015011e03c8473008e328c2b28d390015033e2398079008e328c565840702de05f2066c0012545021e0008183011501ee239804700f30014088800a808f2b2c0788ca1193a00145df8acb0082000c0238e83193d01d65658ca1193e00145df800300823a0a023c0010976011c24984f2808f124c6508005177e2b2c0208003008e01d436986ff0f7e26e45fa85c1159634e42a88593013a00145df8041000600040ad87ad194a117464d833b1ad2167465381f71d9e3262023c00102b61eb44068abf08ba0cb464d8b61019e034c60f4017800a2efc0208003097612f464e90191935004e1598c6d057e324404f82bb05f20004193400b8006005c02d80471596002c6488013101a1b0c15981ca802717bc00b400b808e045c023813b05662b2c00b805b000a2efc03c811f183e026408e8bf50016046c64f80f7008a000c0008013152e12242458e23193a100c5d583eb049e328c64784ab01c2310c0668f57194e32640fb83a6808f327c000801700b601e40028bbf023a2fd40438461193612a46508e351886111c0228157031e011a00bc09f000231b400b82b305760afc8138c90802f327c07b8005177e011405086e31c1a062c652807b009e01e408f8c1f013204745fa8017000600040438e35088e11846218ca1193617245c884a9086207a40f585f51932357c651418b80f600046a8407b80f604ee5658003022e200a03cc003193e32840c581a500f22b2c40182b300f6016c09d8c9103970adc7308c8e827700048d7407b8566027c000807b204e0aea03cc0012546327c650818b034a00145df80450006072c244807902761bdc37e87130f66073c65185c30a99073e2018005177e0fac9158c1f0aa2479c8648c4303de08d464c4079993e03dc0c58403193612a40e58489009e144c214846d00f2329464f8c9b095232840c581a501ee000c27087990f5e0a1a03cc5130912328400180010b8217242e18c4319460b3c0ff83eb05c601e460f81830181072e64f8c9b095232840c581a5000a2efc0228046834b11240b78c9a8317328464f8005177e01140018001193a122c0c58acb034a111c93a41a5800600145df8045193e328464e848b03162b2c000884f2546326a0c5c457002505fe296819482fb02740028bbf008a000c54b8013091235141f5855101c6307a0abc4a9000a2efc0228449008e122c64e848901ee000c2e48b190f361c8c10d87f503d6307c1f58ca280f72b2c636800319222b74891402b800a2b64000800502fe327c0be8ca1093601ec0e9858524e2310c6818ca30056189c5658e630d3501ee000800502fa015424d840312f61484650809d209a000c03d818b1cea351468185350c4e35ec73180bd044a055c496418b8002126c8268403013a001400183eb0ac248ac60f831f10361cfc1d582a1213e323c45583d7045a0e44485407b8936027446c807b0b4a48aa03dc00109364134002817f222a05f44bd8003227222ac03d8e63132224b20bfc17d093612ec69c84690be213cc54a8ade81c3171c070417d95b23f5a0b7c447000205f493a816e82fb111c201800102fa35142af817f0f5a327a0bfc4cf088e001408b8fc1009e10a20bec4470002124c93a811682df2b2c0b7844702fa124c08b417d9fb6100c0008d4515621ca44028429193e016c90b806d11a505be22380011942115c64f8d3909261594558913081c700145df811f0da6) (q (ReplayFast.packedGroup 6 0xe6405b86751791005e1c68a8c801b0e74123400b8d6a212a004c5f11442013400584610012026c83783991e160d94760815d105100260048e65001a004a00ac3b71995004e1278626801b10642078009174a013489f8e751a05002e004804d1bd2034406b8a210a4210642078e6504a2093c041905d146500260268461005e00d40af4003800604b400191f70cfe2a1c004800b16620da4932400ba3ee19fc20e867b0012002c35c818714223b4c0a8400b809606340a34009800619ec20e86b9150e19fc8fb84710832002c29a85f1001a00240c09008801b0614850400b883211c425f84f301a22cc473285292445002633d868f0d72002433d800308e2106420f8fd902a100165688aa71619000e0018005164619fc1a5905c800b2a1c21d843f000900267878b3c800b10646ee40038cf61ae434784390a4e17c420f865f22de3c3c73640018006000465140038016004c22e800d00e900060048c43000a002c009845d193e00ac64e848b16c2000c0068acb01fa06ec60f9095094e00040ff84c901da14b417180c0800b000c0068acb0026111c0028bbf0082002c22e8c9f01fa01dc36e879f0056482464e40138056002c0098ab30c49004e0068acb001600046528013193e00545fa801716c2013c0028bbf023a00345658003029e2a5a00bc49f204900560058d41097a42540028bbf001a2b2c0208009188600ac64e8095000600040fd852d1d86328c17184b1002a32640fb860705aa324440680fb1be5005684a80011d9e181a009cca5000a2efc0068acb0082002c0158c9d0006129c07e845900ee1b743cf801317ea14b414c84e08027000c0068acb194a11640028bbf008203f403b86d30dfe388c2679095001600246218001029217546f781f5183e328c2648c03032e0062006c0cd001700246218013001600340c18d3a801b326c56580c9000a2efc005802b193a326c0048c43000600348f48b610f161b748aa80fb1eba3242005c00b0012310c0098447010e31c2005c0091886002c5b08c9f0026005c07e8014802f00ac64e8c9b23d21e2c36e80091886002c5b08013000a2efc0019155002b3b345654013802600ac64e8c9b07fe12bc00a8c850e0100565fa8005177e000c933401397ea004c64f8489193600246218001002a2d8400b8acb08d614d42ec9130802f00ac64e8003014a328200acbf50026327c0158c9d193612bc0048c43000a2efc00181bb183e07b47ae8c911a7e2b2c02080fb1942114403b821d0da5004e2448005177e04740158c9d19360ffc032800918860254001800109162d8482681bb183e07b4009810319220b4416b8ca1191e31b46b582450035004e0f68005177e047464d8009188600ac64e80130e021c0c38a8b7f03460b8c2a98ca303fe38a42668ca705d60bc464882d1191d004e0f68005177e000c2ea40098006004c0f58009193e04042e3821b0e4201840098009193e171c080800b16c2000400b848900aa02e400a80970b26083c0158c9d000a2efc200806f0a26163c49b831f007e2fd46e680411ded00fe0db812b1cd604fc5d2829e802f00240058b61002a005c02f8ef6802f004c0048c9f0b8e04040158c9d096207ac04a80031bbe00240058b61012e004c2c9800105c6005c5fa804500c2011c65382eb007e3242030c009193e326c0308449194101860158c9d07fe383400488e9193d011e26580ed0a564982022c0090026327c2e38101005632743cc8d5a807f0b8c004800b16c2015400082f705e23264647903105a212841ea8328802f00145df80130012327c2e381010056327425884df24fa1e6200ac0171936111c0048013193e171c0f58005177e118465080151595005e22380090026327c0f5802b193a000c1ff8ca111d21e1c3918f0c8013004c0f58005177e000c0048bf502961c0c6b387210db2005c17180bf04320f2469f8acb008a352200bc01300122fd40028bbf023a00fc223802b193a12c40f5809500063fec0ec80f9192249dc56540099a7e2b2c0238c1f0132080465080f900be00ac64e8013096207ac04a80030002171400b80090939013e22d8ca0808f2b2c07c8005177e017c0158c9d002612c40f580950006154c6c291e70e321c4c75e871d05c608641e4804586263d44648403f9942004c0f58005177e17140658015808205da009c20f005632740028bbf1946328400984af094e12cc64d8c9f194e00fc00a8acb008224cc36986ff0a5a051200ac20f194600ac64e8013095e326c2538c9f000a005201fcca1000a2124565801582fe34ea009cca11946083c0098ca7002a2124565803f193e002c03c8b60807f004c6538ca1002a212406540158026329c00a8c9903d23284651802b193a02540028bbf0002011c565804101f224cc02786d50db20ba417786e10e4632444428045007e2d842e482d11316327a023c013194e005464c8ca3041e0014000807d00c201ec17788850412065469d80051946004c6538001002a326403e806100f60bbc442820917ea32841078003193e002c2e48b6101de011c64d40619946019464d80610d9101f60808d3f193d01ee0098ca7002a326465081e90056327404a878d0e3a000c6ef80f51e1a17046488c9f08d61d12022c1e9000a2efc001800b154a03d410c82b319220f2454f4013802a32640f48ca10056) (ReplayFast.packedGroup 6 0x4407b89690e7a25ac49f894b01ea04d44b180fd12ba16ec080907700ba23e410a89ab01f625841cd85091fc23eca02ec01101ea03dc4b48861027a05041b483370e7a05746d98fbd00ba0c1c01d825304ea020a080c00d12c614f429c88f91012007207ec00d002203dc4b4873d12d6252c07a8963028623e407e854701ff105c00e40fd801a258c07a814311f2085449f813501f60e6c6d190eb0eea1dec3298d190fa2365c7e8878e81f70cdc1c980f5026a24fc006896311de0e1c4b0819d0ae6165c7e885830f9903de49f894b01ea04d400689630cda47844ae814311f20db42a482150ef20e6c19b827706ba0c7207ac0f10b1e3f04078c00d0b7624fc078896912ba03d44a58bdd11f2346c13b86770fd21fcc3d1877d01ee38f41ed896081f30eac7fc40f792d209dc33b87e90eaa24fc4a2855d1c6e096c036893f12d209dc33b87e90eaa251471b825b0fe61df44a588610b6624e416085f1009a0f344a189551c8103d649f80f112d200344ae8d1b0b760e5c13b86770fd21d543b08011128a2f742ae8e3711f2096c116806d0032164449c81db057a341a078c00301e103ce37386f511f103c6078815d06d21bc2078c95d001a258c00e85390b7624fc47c813701e208544a586b901e625ac0cf896113b62ca467390c7128903c647c80f101e7257449f800d12c61ac4373894b10c20fd2078c00d12c6257400e8539127e23e409b896b1356258407885b901e61ae40cf40f3927e00344a5823f21ca041c44e894481e323e44ae893f026e00345db896281df0da40cd402187320082071c547141d034e2ba8f54819f15d48d140cb83da48ca064c1b3077d02fe01589c2814b080c53c40298c7e00a2040c65d1f9501fe2368eb480bb142c204400d817e0294064895d00ba23e41ee894b01a625ac03f85c110be216c2a1827700361fa43b08fdf12c22ac4548819d128a3f345fe8807001a0bc4109821118fd01fe09b893e80bb034c4b580bf10c208bc53f89690cce017413b893f019604d40a0883d19020cbc4a2815d0332020403f8db30fbe10cc0ac90ac819702fc117819a80bb02fc53f8969019e0074064895d01a625ac333805c819302fc06480cb0eda29d459340cb819200740658969017e23e42a58277084233c4070c5ef00d9032e05f8a7e8193162c43089192151017629f805d1b1d02fe05f895d019624fc064896906d223e4069896b026e1adc1ee894b218e25141988d7721ca1d4c3ad820f1c321ea48848373003a0a542a0825f179e2582069c8611d2d032649f80cb07ba032405f858b0cda0db411780d3155625aa069c22f04ee24e44ae83dd1296218400d87e701a625141c9833702661d3431882470736057476c8dd11c0e1b7c3c440d39a32199c6408f090da2145471840cf9e562582065c93f017e25744ac80c91ff2162c065896906d223e44ac8ff9026e15f42cd40cd80060072065c57d07ba218433682770e9e19c41b6896b04520072064c58b073248744b48277044e3b4449f806d12d6096c51780c18756251205fc86112ad02e66d58968814b29fc4b440a38a121adc2bf82370e9502863308366803709dc71c400b8c7a002c00d409981d6121a043c68f0d1a22fa042cdeb12d501f63b888f880f70abc1ec4079882627b203bca61073a27fa03ac42100d901c63588d59077a0cdc7e540038c3e000a037c05b0be1011613f8a6880832d7c5b3827d14ed00fe3358f3c8057011401f802b18e628f40204065842e47748bd402b8056222c74b40618f721d8c350401b8d6a18f41da801b106501363368c6b00d9011e3229181067d00ae01589c51342011c026839d07ba2692026c9c5008e01844b982771c721fcc3be83dd009a2692030c9c50056268402391291156162c4d28227052a0e6403682d304ee38e45fe87e9041e1d840ee819d1f99017e13b867280570eac022803f0cc20e4c02f88c718e601043f5802b1a5e38fa015c03f0cc200ac71f405f872601144db888b138a011c2c5805f0a7e150c00e8903009e08bc5058dbd00e2398405a824d0c56189c290926880bf2714022803f147a3eba023c03f137601144db89bd18e6011c7d7404f883201b2026c9a9127d00fe022803f00be0e547818c73111601340368263009e2714032859300c20cd2032c04d00da017c13082630475017e02289b7009a26c42be804f138a00fc4438bc1008a26dc63985430afe169411c8902807f013c4e28045136e01344d8857d00be221c01f405f809e2714026806d1116017c4d08065134a01142c988070b4a31ca032c88b009a01b413082631b9201144db80650a7e0fdc00e406591160134036805f04c6013c22080618c62457473a404f809e15fc3598d33009e1acc2d488330bce01144db804d136215f4443806113421a1c4b386ea80c31ff4027c04d00da222c02780610c56093c0328dc922490196026806500d90186026806d009e0184032c05700a62272030c4851116013c735905c80bf09ac1308263036a121401d404f8b0a26843438277008a31cc4db804d136215f4036888b103617a482e8485025e2e945d9404d9116092a025c39d1341011e27d872a808b222c4ab403f84ee1d3a015c02b0d6631cc01f87e9008309dc33b403f8dae1acc63989b2805f250449f402b9116108c4bb401ba4a62ffc8d840198b22))))) (q (q (q (ReplayFast.packedGroup 6 0x63c78883ab0152028c0488095011e2d2c5a78b450d2e12640ab414f831e0eac3118f1101460e64048808f032e16446f3819916962d3c0ef8b450d2e04d40a741998732175c6bd80a3011a07e40d385230076015c19541978152102c6a2852f031f02a4051818f01d208140ff820916923ac459c418f81520eac0518091011e024c0c78197098a48042df80371db20b345a08b430c460d1c5374197969206567fe877f0cbd063e5f885bf098a12fc843418d8f222dc2054c6390151053e44f8187111902a611380a8823f047c45440a9873202a40a0c6b1177102a62c280a3073202440478093115202a45a08de7023e2d12054c8a9014602540478093035602a45b78fad1716047e478839d113502a62ef8509035616140518399011a047c39f80a9213d047e68a85851e9a14241cc80a303560a8c0d78499011a023c06b811f0282188c39b853106962e1c5be8d57171105061cc82df05ba40244ea411fa1be12142c2839909ee050411d82a50ff60b7a054c4950152120c3118d4705b9028e0a786b1014602ac05b83990566024404a85e50af2134c42b8f2f031a0b4c2f8861f00fe13b47eb8eef155a047c61c8c2104aa306a0c6c08d0c56189c802832082af227c46d88d11f1e1ef43b388a71119053e051814f11be1b6c0c6414f814602dc46f88a9118623c40ab801d09aa053c1cd839d21ba226a0abc0a311be161447888a9015602c40468091012618e444d8fcd0eca1f4424c8fa10b6a16e4466859301da1e0c41a836902ba1f7a0a7c585029e02ac0588091012a024c61c8c2918660b4c168830302ae13f4262820b1525055e8cf84c0829f26fc76240a381461ac40a7815711be06c4454889b11e206ec0e0809101263f343b287d10932345446685930f0603bc41a415781461ac40ab88df031b024404a8093115223c444d88d50ab23f320abc26b029f053c05186b10bbe02c405b81570476120c128873682af028c35885df016e055c35885df031706dc6a288ad0a6e2aa407486be82af02dc0ab80b1011a06b442c803a829f023405186b10bbe02c405b84030316344c0a7823b1532121a0a7c0ab016e053c6bd81ab090612546a3418b837607240588399054a00ec6918d8c81470724699400da43a028c006861d226a062c0c6818f0386065c0ca846f23ed065e1c98825036d063e1c9861d1316063a0cac193004e20d20c7c8e50122023c0498b41169229943118b3f169e17ec2fb8b4708c62d320c6c4e5011a162c89a86b70122023c04985d909a606f470e8e9d16962d045a483030c462d146ab8b4e831744d41c988e50b161adc048808f012648642f08da70466134c0de8b41169222145328b4f167e17ec5a388251a89028e44486b7001a20642738d1f011e44d426981cd106a105c0038137119900364449135238e0e4c41a800d026e061c44885411516028c44b400d87260244049818b10e2003444a418b904a162c35b8fc1039a07540e185eb1a722d22006cc0904ba00320c4c25d10a1061e7df88a6830b36ac47541838bfe43a20c0c25d10a9008628385030a0a055c1d18021007505fe2fd824282fb0ebc1d8411d823a26f20bbc38f003905be5d48a0482bf2f0c132827b04fa2f8c51186ee82b7399c17041599a8a273a0abc039029d054604d814a829f0a940a5c62717da18aa0a4c3c5230105168fa8f868287425404040fd81fa26f209fc341017d04ee1a0802a810304ec040413d883e103c736843f0c363aec6e84081883e103c7368419216639d432f8dd114662524129863d010245e209dc41f081e39b4859841d180a16ec20c839b07660ef473a865f1ba204ec519824f054a3004589806d12ca277c7fb8de31a0234dc48789f513f616bc4d3413b9432107c2078e6d1ba239d41d9813b174a0c9209dc32507324072040c6b50d5a3a9c0404009887e186c20c812d081e107c75d80091aca399481b80d109e500567568e85002a19142de4045819206c44f7404180820114533828516b50116145804482733b4c0c48b328267115c00e412f88a20072095c50b0a1a2e941f4803a823f2ab461c844d186904766bb89e0822f076c42e8a7082230bfc5144103957a0172080c05d15e214f44c7831513f103fe09b859a81fb38dc4f04073862a01cc10a82930d9a393a07dc65300bd03e6332835312f21a2c186825b0ece463c16c40f78a8e150451f40f395ba0172060c58b1a650176060805d0d6202e44a2839301ea3c8c0e2869280bb02e44a2800d00ba416407a8135127e25a413b80f90c8103064b58683001a02e44a2805d20b203d409a893f0cca03047fc87d30d8e1fa46c3801b068a25a412d8d590be2101430f8dc68183030405cc00d00ba416407a8135127e1a1c19880b9129635dc6c887531ff23864079896b0caa22aa079c36f01ee25a402e800d20b203d409a893f06621a1c05c8963129636447fc85e50d6203cc4ae40b986de03dc05c405d927e01744a283310d0e164407a8135001a258c6bb87530eaa38643bb80f712d203ec35c86b10d1e252c4b5837522c239341b98939042a0ae447c8d9b0b76364207dc05d01ee25a487a805d127e03d409a89451aee1d6c3d4800d11f203ec210895d0b76210a07dc00d12c614f42a380ff12b903de4a280f5026a24fc006896323c209dc4ae90810286152447c405d801a) (ReplayFast.packedGroup 6 0x3c16140878e8e0024047809310e20b0c18a885080b321bc434809501221edc7c788730ec2229c064886a80831edc3b080070122025403680410e8e0024047809300b222048a7885080b3001c03687b7012202547c780590dae235202cc8f1012a02443db8f8f000e01b47e388d4806f1fcc3be80070912021c01b806d012a02443db8f8f0ec21d543a3800904b601644398869114e0d14782886a806f122401b808d80da001a01bc0a30f6e1d840468091012600dc13182610756372443d88dd06f1028e3b088a70756226a043c4890ec21d1c003806d04b601644388881114e0eac44a4059811e024c1644049803623c2004c0090092001c00d805f0bce23c2004c05d0092001c46f8d17181a007400488e48093012445440458f6e1d840488095006e0164453804480b31edc3b08895114e00da024c01111361fa43b088a70056001a022cf8f112d00de0488095006d01064348871114e3e3c43580c910e500de4408f8f1105009e12e805c801f0c5402e400d8756224a003c8eb030a0034051800f00920e04013862314de177c0038369234d001e06380a3004e003c15780bd01460e4c01b80c3001e01241c08027018e0cdc76c804500b20abc046803b008243f455483231152023c0038835010e2d645c683cb16f5021e080817316a501060248027001e028c1c0862314de177c02282af011a031c19b8ed90076030c1b7808f037644cc554841b106a010402ac0f7003901065d08b8d037e2e8a013c00f014601241c081a900b222a401b8095011e009c0038b8117160da40208b57242229cc5cc88348083025404780a8804f003c05180490702016415688a9006e0e4c04a81c903761a4c043804106d2009a020ccdd18aa0f2c6614027811e19e47318ed3106a009c1a8804101e9012602c800f01460cdc05d80c5012202548ec8049175a2d246168369069a0d3c7318ed318422f7c60d911f1559012602c80a3066e01141c98091011e01240ef8b4303ae16441b491331551012606380a3066e3b64022800f055e023401d91d900b2012405992451fd61a3433e834f00a9031e02c80a3035a260a061c58f00b23f02054c3cb064a2de202cc0a3001e0abc19b808d1db2049c02c803a80ab3b640ac400f81460cdc0228037072602ec007808f01260e2c357838501520d3c02a81c10372376c59a8b5111c206345b9405581460e4c19b8385006e01140548369011a023c04980551b7a189c315814b098e106476b838d015a2dc4535800702ea20d202ac0a307260cdc1c28037008a02a41a6838b035a02342d889e301460e4c19b8385006e0114054834f06d2355400780c3011e024c02a8007166a2d74063872f24222da4535816701c9031e6ed90fd1e622aa2054c33707260e2c0d686af012a023c0498cb916d623840e481c1037632f40778055012631d404a8cb9011e2dac05480c710ea06044de40ef81262f1c19b809519723b640478b6b011a014c054803b018e09344de91951f8220c4075c137147d011605183930282028c0d88037019222a41c9833711de03bc1c5839b07760d341b482af21ae1f8402280eb107e210442a881d109a219c33282150c5e15ec70240eb811e010433c8bb880832af40758040808b16141c99211008903be19b8393011a024404a808f0b0a476c0d883bb077230b45a1838b090638a415780511b9503ae17c8e5e8147028c01b8091020a03ac435886924da061c107813501dd041601b886d111e0244049810481d7028c075889a820b21f4604825d108903ae1ce80ea81df21d4436821501de2082075c09101260ddc3b080b98eee461c05c40c7989232ea051c0a3006e21e444f80910126223487688668153125c7ec40a38146401405480c71a1e3c448e48623078a02340768091012623d46128e29020a04241a7834d0fed031e05180370152031c47a90050b6e4332063d0050122023c532862314de082c9128e430ac202b459f8b4f0a4e18345448b468153028c01b80a90c463c44537839f244902a605180a9018e15941028194818f023c0498d0f04061afc5b580a5868e197a051c6b1006e028c0528625012a02440498c27006e031c6c1824f1836299461086b101461a9461e84d311963064615827b1876171442a40c7806e028c3588091012a024c53780c7184e30c453283051842093c26988cb18363064615827b07962112063c037014602a635880a5838e072434940a39692028c687877f18ad028e047809501262dbc5a48d83006a051201bc0a301520eac0c780371692031c6878f87014a4032063c0eb014600dc5a4808f012a024c5b783ab018e2e2c8a383e0818f025401b808f0146047c5ce80a907562d240db8b3b031e2e6c00780c70186031434b870702a5047e07580a90756028c01b8b49036e063c04a808f17b62e2c29a8095011e2d240db8b3b01262dbc39980bb018e025404785f30c061cb45b240eb81520eac0518037169203a46dd813125b100de0c783ab015200dc07580e9200a131c1e3815708f6062a01bc18f075602a4051814f023e0e6447a8197024a42647348036824b062c47a40379b7600dc0928e471fca121a0cbc2ff05b9047e05188f5031e0eac1cc8f11023e395416e411f811e028c049818f1e220eac08f8b6c829f063c1d580a90c463c440a78fad02ae3ff435f865e82af)) (q (ReplayFast.packedGroup 6 0xf4016807b1895054e5ba8dad11f505461c984371afd0086281850502a200820a7c1351d49052e23981458ad2002a0a0c6610fa61d3c4d1413f8732174469985ab05b206dc150873e82632c0400a401992f2096c00c410581da390c87740e391de002a066d05b001502d68a2865e811f14fc3678ef88083007407a84ed1e0e114a005c0411b56002a00bc399002d01064fb804113750236077835880e7457c02e404180822634039921d001501ce00580cd001601044c68227145a023434a8399149a0f2445583ab052a27741ce82db1e26414c09a876504b61f442f8807f01c649144914041816a041452982b30792002c52680410c1e187c30c801d011e017412e80731d7e248c4ee8369066e0ad46d9404191ae041452982b30792023c02e825d1d7e277489f85f100de100c73080410c4e0e6c31882cb122d02d60828a530566002c1e4808f00ba097475f80b513b904160058695011903ee12e83150cca2f3469b400b8016294402f87e90eaa089c1d5806d04b626ec71b89dc80172634005808f14a2017c3f48747020a01b412d8dbd029603ec162410594a2017c09f90950fd21d540988a5306d6017408289ba827f002c4fb413194a2002c84a808f00be1fcc3be8e4d079a0e6c4ee8393066e13c41c2400b801600444ee400b801626ea092cdbd0133052c80f80990751002e528827706de0f7484a812514a2002c5298e39145e1fa412d87a300da013c03a802d074200742dd80af004e261426c8e86824b2944113806d04c6098412d800b14a6235c4dd83ab07ba277452686cb0a76293c51d411f8c56100c0a54019803218a2084ce270e2d04168a589dc8203425478f40fd80921f3207dca17131903de4978137149103c61ce8eda816b162c05a4019826a0062077c0ab11f6369476b40b7873a0a9a054c499000d021e336804d0c4202a2040c33d1c1501964de8f1313c1001e00386af055a0cdc1de800b0cda016403680b7208e45e202cceb906d5001e043822701de0e8400590950102017c3f9877d0fe21f443f7873b0fd21edc3aa82770b761a5401580f704b63f4c07e8e3706820d14239847f0a7622644e489750cb20ccc09a89dd00ca034c2ad85990b2a06840788719062a45344d4805904ce001a07bc05f0fd21e8c016804f1cda31a470a40ef80be1fa43aa802b131202844eb404581fa017c3f4875504ee01141a04087810e017c3f48755010201b412d80fd0a7616ec84a80ef0192098c130802b06820cbc6e840ef84b6218c015408780be1fa43aa866d017e275c0438e36815f14fc05740a1a2960172040c58b01020e6446c858b20aa4222040d0b900be09dc82d800b014200ac040848901de03ec07b89f681f7017c13b857513e603de0b8805c81df442c4c440818102028602f87e920b61984077899f0fa6028444340ef808e02866668f4907860282023c05f0fd21d5413b806d04b6011a050c5ad0d6642547b186168103416c45d404781920282005c83b07663ab400586b5212a011a005c83b0c8a002c33680ef18d6411c85283b3212a08f4040862100de45bc28d8f4081eb3c1c30440ef9a5a01b4008881f1b7a28ca072c6ab099a1aa2064c8871c6e1922063c32f027d03164078c6080372b5400d40c3a2663b0a05ecabb052102d61c98d0480830e4c05a40058082001205dc5bb147e26f44f0813704dd02a60378e60814719b405180a8816f18f419b83bd1292197a02fc499016e017c33482771c72297c05b82770cee38e484a8a490a7e04f400e40b780be179c13b8677028619ba050c0a10c9a195c70b40af8a8a28fa003c0071d7902a619b835f0cbe3b2c00883250bde02a407940a3816e17fc0578011003e028c0368425007a09d462540b7866e2fdc8388288815f0cdc057865e8147265419b8011014602fa057cccf0a523e0a054c3371b662cba051cde3064a23b402e825d18ee2fdc144409588e6034a049c203040a343a048ca810d22005a046cdab13ee294c4dd86b112c2024c4c6825d0122248c0468447012a293487c8072812b16b41fc8e8c8127294c4dd809112461ac424c8a3b0dce030452640918dea294a047cbbb13ed0236529801d011a235c040408d91ae3a5a043c25b00d9006600c875f1b7d01661478e3704920bcc1d283fb04e1012609b8518808b19643a0404180820a041468cb68083325466c40378892007200dcad315fa17ec588400d8a820072004c6631e41001e006800700121fa402f866911ca126485b800700121fa413b867711be14ec466400d800e00243f48048801300240068007006e096c02080451b2a006c19b90a911a1011601b825b00821d8402288a709322252022c499110100de01b8009001a1d540038d950036017c739888c806f0034003803700bd010604a80910f6e3e3c004800d000e023402080450036236a022c513001202bc02080448013003400380090126016404380a904ee013c04740938012024c43881891101024e003825b009e09dc006808f98460072004c747000e01d412d800880b300343aa800710d203ec1a040378ec21d5404880930ca60de41a0887a801300240478093014621da006c4990fce346401b800c808300241e4847f016e38cc1cc913d15ae3d42006c0410ec2089c43f88a700190106020825b010e0164054c25b0e8e002404780930147) (q (ReplayFast.packedGroup 6 0x2a8c34f401187260cdc008909501a2007c08080810059007e0cb804d0cc6007c2ba8685066e0e4c008838707360eac6d780a9019234da008c3371db2004405481c9212a00a400883931a5e1af40cb804d01a202fc03583810772020c2128c4b00f20f62014c19d003e065c02686630d0a0724068801101b60554239862b0052066403580be833300440544197817e065c01380d0832f03440cb84210201065e21081971b5e007c0d69095084e105406f4197803e10840cb85770145065e10681c90d7a007c3428fc3026a29ec05f409d8d0a1ffc3dd809c82e700d401c80de82ab15d463c40df80760abc313862b098e238a06dc3ab01c103461d5802a813b193c2c3406b866e0e4c1c2801f0aea1a1403580fb00b901ae84a862f055e01ac051401f82fa07240b88155013a034406d80dd01be007c0cc83dd152505561c981710d2605540e28081032e073432e8173070e0e2c01d83031e3907361c98171032e002c2ed80511d0d07160b88187038905561c981710d2607240e68155031e06642668624839b0e4c156926b071105560b88197072602040aa81db00a21f5a0aac6bd044605520cbc1750312065a0e5c1a1009907267718393118e0eac1de85bb03923aa402c80e10f12001c02680ff017d07261c983ab1e4605f40ce859300b203840f1804c838f068474d41c581de002a0dfc59700f506f6053805c833305f40b881988377004402b41b7820a35c2074c0e901b2037c26141b58afa003428f415f804a057c29241b3834a01720d8c4bb11c506be2f6812f17c506ae077814100150076226801c8353115400e41a7889e00720d2c6150039068e22d801c834314e400e419f8aa216fa0cdc5511b75002e2b5800a833315b400541978ade002a0cac47f0015063e241800a831b06ac005418b8ace002a0c4c4850015061e2d3800a830b158c00541818b4a002a0bec1b1001505d6287800a82e7144400541718b0a002a0afc581001504162bf800a81df142400540c39816030a04dc09b020902366ba808c812f025c07741598aea276a0abc6d70015054605585bc829f10b400e41418b6e002a09ec4d5003904ee0d7800a800f001c4964077800e01da092c0071209047e0038a5c8203001c7e240f5800e234a070c0071fed03260038de2818f001c47640b3800e272a057c00713f502a600389fe8147001c51a4099800e269a047c00712d9021e003899880f7001c52b4075800e280a037c00714c101b600389e880bf001c5254057800e2792029c00713b1013e00389c6809b001c5234047826e32b2019c365033500ae003899480530e0468540258a06002a003c02b0932011c0148033000e0094113806d04b628bc4eb4029806600a43094047804a089c036825b0152001c4f38e370eba1fcc02f4045a4a2030451f403380be1fa43aa82770a260094113806d04b60e6405480070cda00cc2c583dd008e00ac45582d317ba0d140a78156806719b405f802500be1fa43aa8007044e01b412d8044804b013c05480070052425402682b5075200942c883a10d3211ec5fb8053072e34c40199009052e02cc0568e631cda05f404180e71b761aec1ad4033872e00cc62c80ed02fa45cc8fd40538052013402d800700520134054802507420ad484a866d1cda39843138083061645e2012c007015200a40268125000e02a4014804d0752009484a84851ce9011e05480071f4e00ac51783f0804b00a4026825b01520ad4027805f0fd21d5413b80070046009402b80531ec20264064804707ba3b9c1d7819f0b760fbc1ad832f06820502023c0a90052013400380250132013c02385bb104a19b40548029009a001c012809900463d84047858500a6015c12d82b500be1fa43aa8ea506da031c1ad404f884e42540a88074800f01bc027841d000d01be02780291b2a021c357404f80de106403d806f009e0eac84a811f055e2fdc732407b80de013c1d5807a80df0e4c014866d0756056404386210106189c037830b0551023e0738fad24d500f64c9831513f900b66e885911c1100a684a813d005201b401690a91db23ca2016c029065e017c3f4875500da096c09d4029884a19b404780290b1242dc84a8a1900ba028c03c802d007a250c743803b1f3e0aac0578ab30a561d4431288290dbe124c1f3912f0bc502be84a894318de0aac2c490b7027a007477a8623015e05740b085292366138c7f48fc91196057a057c8290dbe14d410583d3078d01e62f780298052162450c909500de104c03c8f411d0e44fc13a80691d763b2c39384930a4e20a47e485e31bf60db2047d095027a007402f87e90f6e286413b85f3011e17c403789570b7602bc020841300f23d047438e75227e3984120827509f23b2c0058473182a330465b855b05da1c12020c0411ebe0d2407a404780be1fa43aa806d04b6032413b80470281023e0708227011d028e2ff82751161023e08080070052425409e808f0146239c4aa81711b660d840ae865d1e72489445685fd0c4d05c600e80af00ba46cc2f789ae811f425409e801d020202bc02e866d011e0db48d9801112aa17bc5f183ed1a61023e84a8943020217bc82e800b000e425409e801d04ee00b44aa8b97011e0e6c5248c41147d05666de803c820310440804157921238dc48141519b7a305a03dc58503620542016d095009a) (ReplayFast.packedGroup 6 0xcc403581b700f6013434481a109da03d46c08e5700c204d4116807e80d702fc03583ab00ae013419883dd00f62b6c003822d1d6604d4019407f8be20e541b2807f032101ae1d58057009a00a404f807b017e00a400a80770d1222ac14a82db00d6020204fc5c1013b0e6400a86bd003e1a4a04cc47318ce0652016c20b033d00a605f802d0052089c008804d00560f7404c8419013a0f6c3d5875d014102660ca862b013e3dd2016c029015202bc05f802d013201ba057c0bf015200a4198802d044e00ac037802706821d6c3d48157009a050c04e83da805b089c1ce802b015e0b0415e802d1c9902be82982b91d7d027e12b8074813336a404c409d839601ea04cc099018e3a5a04cc007009a004409b808f00ae35dc3ad87a902ae40f403d40958d8e361c050802a811f023c0148687002a02fc04a8099009a1b14003814101de3ed204cc095011e170405f8029024a005434383311b2204d40af4095811e005424c804d038e023c2e08142811f031c03d808f003e2362047d23d00f5021e09b8eb2810304dc003407983420f6a00ac0e1002a0eac02b4015802a038403c81711ae501e605180bf0662038400a8087019a031c04783430eb61ea403c8081000e12640268143036901e605f8331011e0d0c3a98e19003e005407080c700f20e6409380ef028206ac0a2819d038206247c98ba51cb9023e00f801501c2031c09a808f00f30e6403c408f81c2005404380bf018e126402681370102001a043c18f1f710206115822119f6404c84f4079863e246c0f0813b031a404c05886251af6062401d40618a26001c89b813717a500b63af8f12802b038405f8499009a00b43ad87a90732231c03d903d000e1634016875b0f52126402680bf01c20e64463807b207a001c1d580570662361c030819d003e020409a801503b6077c11582211cc601e2040c04d09f61a2428e402d81c200b435980c0805b03841cc80bf0022015c198807b0932013427d868915b60d041a1800704b604d400a819d00c21e940168516802b038406380150262007a00acd3303b616ac110801500f3404c313407581de197a036c4251ba1017e0be800a80a742544ad402583fe067a010c3dd026a08bc2c580c709120084066801100ae01dc02981e103b600940c6813b01c2246c05888ab05420a940768bab0076061c0ba814480a7122405480530732211c05f802b01c201342be800912f20d4c3b39190804b0f7401080a9026a08bc2c581e103b6027c0be8057033a0334037858b00a600946cc804d0cc615f45958b250f26164c0a5848e804b014c0128185009a44e4331857d094900862448135045e162c008805f009a211c5938d9903b600843bf898b2271017e0088577091208bc2c5866300be01ac03680750d1e01e40ce85eb045e04d44c581d680f313ec2bb91a10aad01d601583dd00ae02a402988c70fa602e4037406d87ba004402b80a9026a08bc2c5805307320c7c463819d00de1a2c3b39193017d01ae09a84fb00be01ac239822f0b16031c0708399063e18ac0f0819d054a0b4c1688557027e164c095853080bf004402b83dd015204d4117858b0f7a017c3b380e107320c7c463819d00de45fc455406b89f608bc2c580d30ab6164c0ce847503b5017e3318d2b00a71a0c34280cd00dd013e070802b024a017412e89790053004402b40158732231c03d82b301a2015c05f80c705420a9424c8015009a007c2de8029035603bc0c68145031e03b2014c399118e007c1988adb000e00a40ce80610f4a0f6c016c143034100a62de83991c1200a467d8fe2805303a424091410075007e0b88591005a02a400f86270c56190c20188e2803f007c2c8802d01c20a8414a801100ae031c05f858f0052162c0b8868d009e0e6c072804d00f61b9c0038cfb00a6096c1698c09033a075c09a8eb280a71a340728cfb002205c434885f11d6604d402982e11a3a3ddc0c940538d1a0544355404f8b1e05c434882db1e261d8c3b287611b0e1eec3bb8e37079a0f3c12d830d041e0b84055804d0be204d4348868d026e034c00384730c4a404c103807f032500b600f80290022163c2c88171017e0384037804d0152015c455839d06620a547898e4b0eca18c43dd80950c49007e2c581710d0a15c42c78c050ff20044035805309f6007c03a8099016602bc19889791d36027432d825b034219ac016401f82e2163c602802900d6004400f8057073a01ba00fc5710d0a1a2c3be8691003e0f34036804f011e0c5407c808680a7163c6028029002205c402989f300be0e7400f406b8b1e01342c5858f02e201ac05f80790ae23014014801100f6078c0ce86851b3a083c02b8cad026a2ebc24840798ae2163c02680bf00f203fc003407982e21a142b8858f180a1f8c3a487f90f6a00a4035804d01a611cc24580810c4a031c32286430d8e1e94067813503c606743468cfb03ae02ac80880790d550206064802b058e18aa03cc1e3033a191467d815103ad01ae2c880a2805b300408f401f8d0a15c43fc8d190d3a194400f40298b1605c401481bf00dd00a62c880a30b260044346858f237e1a9c355858b0b2205c42b880c7017e0134054805700f6190c3738331000e33ec0a180f503423acc1ed81350f4e1e94014879300c2027c2a9848c8053004434881d7206a353200fc57104d2)))) (q (q (ReplayFast.packedGroup 6 0x35fc0ce81b90456156c3dc873901760174002806701f201ac0d18cd481770174002806701f206a4099829280cb004c01c80d9020e01a437d844500be044c03286030be23584295868f02b63c64065836280d301a406c80390026025422240698072036400980690889004e0868115020e02ec062814f0026017a062c0bb1d75004e24c868d0be228e400984a2817702540328115021a17bc08982b50076017203cc1390175019605c804d020e04540868113041e00e401880230bde3a1c27c849900c900ee097803b17c501960118039006239b405882fb0b7628e41138059210e11cc032825906a20d3405f81950b2615543dc87bd1b0e1e943be8079023a0084493407980f202841e883e500fa16844c4406588e60bec2dd82950c46065405980c50736164c2aa87b90f7a1e943be876700ca0f3c03c80a08027016c0968013175504be22186ef025e2b0a052c0a5017d04ee2fe80c501660d1c3a84139801a28fa04dc68d0d1e04e200fc01f1c1d001e04d800682230444003403d803e00f2061c01f0185024e0498006826b41840034131803e214a048c091000d04ae00f8c0a810b007c042407d803e01f2038c071000d049e2bc8006824b007c4644123803e4282090c01f146d047e00f83c08237007c7634109803e2a62080cbf1000d03fe00f8af081f3007c3b840f5803e39a2078c01f0e6103b6540800681d7007c27a40e992f6001a072c01f1f39038600f920a81b7485c00340d3803e3e62068d219000d033e8e38006819b007c45540cb803e451a064c01f2265031e8598006818b3c4400340c1803e3eb205fcd0f000d02e65438006816f007c35140b394de001a058c369000d02be33c800681531ac400340a38d6e001a050c01f13e5027e00f890c813b007c4fe40958c32001a047c01f0649022e30f8006810719f40034081803e23f203fc01f13f101ee00f8a0080df007c4e4406b960e2b3c1418ae080bf19ec003402d800e354406c86191e9d000e00180068017002c51f802d000e007c000836900ba24745e880a700562bc4192898915c209741c68c7a80574874003400b803e001c4f9802d00020da4015839b123a08540058da280570004016800706d2247400f89f3042a002c8b08a2b00ba007c57888fb13ad002e00f85c10b7627cc3bd87d1153a173c07781710b2600ac005819d24da275a016c9b7000e00041b48903005a017c29e8cf9003e017c01685c10b762694003800106d2240c29e839d1f561f343db89a1066e47640ce881502f900b6000834f000e007c03d805f0b821a54000807f00d627cc1b48903042a00b40be918d00dd00b6003801f00be170403d807f00d60e6c0008369120627cc10a834d005a031406c9133136a05bc290808a80d7001c0008369003e170434a890300d644cc8c6802d02f901ae481853d00de01ac607407f803e01ec02f85c10d2a01fc481808f005a05c4077800b14820e4c8c68082805b170434a8597005a0202047c01f2266020e7b4816e8103007c5ea8c1102ca059c6328f7f160901fe0038369000101ee003800100f6000403f805f012a0d3c09a8c0f136e0564040808f187d01fe02f807f0106025629e89b68107007c03f813500be17042dd80830b2e05642e589f3127a1f5410a877d22c2393c4ce897121ba06e4631408f83da048408480ca810701fc0408171026a017c2e085bb19f230fc041820f0ba61f3c38681790242032c38b8703217d020e00f8c3f02c6438c631821501060e641c981d512de1f844cd8b9f19160dc415f8cbf20460ac2041cc6321a204e408d8123160637546074081803e058c0b8800100be070c0e081b90272465c5818c8b18c605ac10a8c0f12760d44709407f800e000403dc369120501de38885d280df2f9c0378c6280e7007c0a6406f82d205b45da406b82ca2f4a02fc9bd000e2f444db800700020da402f4061a3ee001a02fc903001a017c0de8b0280bf001c2c586b71509015e00f89a48003001c4bd8000809f19fc003404d9d56001a000c0071eb23bbc6748ce1025e2ba453a800719d2069c0978ae91d562e0c93a8ceb1eee331406b8f7b19da23140bf80010093414404140479eb2001a021c00d15e500ee01b86ee806729fc003402b8b26165c0b8805e8053066c2868c46804f06cc4e0402181d626f200fcdab000d00660be91d8802b04dc02480428023049c89b40099966007465740078932004400a804d0cc6001c02b80090b76089c3438095017d00261ee8008800f017400c800905660134051857d002a02fc0688057008e32b40038135045a00cc0044019817e0134051857d0cc60054047806f0d061a2c3ae80090056452c0dd4009802a0134054800900de023c01480bf0022015c00c800900de02fc0268029002a25e405f80270055002605f80a90d2a1a0c0268663003e0054008805700ee00ec051857d0012011c0788cad0eba1d9c003820f004202dc1cc804e8077015c2d18073005500a62dd85750199005601480e10052005401d83ab00ae01bc054839d018e01ac1cc80ef143202fc04e810503021a4c0058145033a06340c4818f11564a0c5d282a1026a16ac076403b8052031c0358015036e0184130826301de286401d8189080217bc2078041120101860148015018e0184600840f083e0ad473686e880c300a41d58057017e) (ReplayFast.packedGroup 6 0x4c0024023938a012c02b40058932058c03089bd136e015c02e853d042a000c053849900be01140118027000a2ada022c49900be008c586403d8932018402a403b893200ec05c805d138a26dc02b803d1342000c053800d008e38ac8b0403d893200ec02b89b701722714022833700c226f410a853d135600f2023c21500c226f2022c0030932018402a80b9007626f44e289b700ae08544d580088077018401d4009893244fc0048fd4807b05f47dd403b893200ec050803d0a7a16ec2f8825b2181010e2f8913f1db2016c5fb865f0132037c0c58d7e807b01fc01dc00300760854030805d003b126402a85bb014e00540bd80770e1e41ac3bd801d044e289a01dc49900c216ec51f805d0076263c12e800300aa2f9201dc49900c2000c1d580788027004c03085bb017201745248a590a7a085400a8003014d004e05c807a8013065489f400180120004009803b006a17cc318805d011e189c31291b320a23f6c01e80a7001a010c24c80248087439c564403d811e017448188ff04ba17bc0d780468077022c004401b9282015a009c0090116000401a80090026240c01a805d011e23fc03e825d0bde31f2009c0350be618c402e80a70c4e18948d990511fb62b442fd8af8800300242f986310036010401a80011f362422000c0350d2a42546bd836f073a022c31386251e5e46cc7ed80010026197428580ef018201b40d8817680370174004801b0116029a00dc63100123e6c34a801b1342015c1ce8f9b00ba35ec01a85f30116189c3128f2f23663f6c24c8013136e030401d401b8c6200247cd85f3003601bc04586251fb6126400080a1010e03ba00dc05d0c620acc00480390c1e18cc01e81370086006c7cd925113ad010e01e81370012096c0468043073a126409b80390056168c022808b0b760154513813d0b99010e24c89d6807b00d40048631007a096c24c8043011a275c04591b3009300340088a8e80870e7416d82950c4d00f624c83450eaa1ddc31980090c1e0174159801b007a275c04b8152807b0d143aa87770c660024307805d0566006c318802b0b76010c7cd803c808f2ae42fd8ac080373afc8298757017a0c5c1088062801301740018499006a06942f986310c4e18942f8905100e63f6c8d98fd500362b3424985fb0011010e02182150a7a03f47c240438d2e368a020c035013d00f601589e08077029c0214001816a000201cc0af0001001604a8004806700cc00040378142009478b4031814226dc3ab8a48800b001411380010062017c05180b10932008c09190368063126402f80a3000a089c06d82630081001624c8004804b0284007c00f1311002e0058920803b02844c4800f07a10016000805f014602c40728005069209d44ad40059e32000402f80a3016204ac0648031003a0094303868f06c607f405b8e2f000a014a012c0010696009200ec00100be028c05880c9017200741a886088063000402f80a30162008c07280c9017210fc81b801d022a030a016c0a7151e2a0c00680fe800f00c40038e1b0002001c09d80b8800f00b40268006805b012402380a9011e03d401b8d3302e240d40cd4007817217bc063802d07320404018805d05f602a427680391bda00ec16c80ab163a001a016c0b90116184400080310162017402380b90152022c01e802d18a200ea016c2fb024213b44c5802d03ad013600080b1165e02e2024c03100e1011e00080b109320042018c001069a02e40598183017e00c418485bd018e001201ec001028203bc05240398152052201bc00105f602c408f81110236075a01ac0b1000100ce058807c805b024c02c819a805304c477e40239da6026c078401f807a0172000c047003e00040268048803f00cc0118b3702ba04ac041868f00020c0476f835704e60c1c06e801f0d1a197c6e88a2501de00a402840258a56197a011c04f0002180402682b4803f0004026804f01ce007c3008048803f058447b8dc4802723dc0b091cc800303a40268033009e00040169275006a46ca000c04f000217bc0794001810600cc08480e901d6000400f80470025007e084810f1aa629d4092401d8a6614d401280ee8027004c575801d1dda338a009c133006e3bb45734005800a008c00f8013007200c4736808900ca119c6d940658066013401ac15d1661007e02780050046004e0588088800b126400980d914720014249801f01521cd200fca39218e00d2002ca39000a007a01ac005093200d400f8a38806b035401a8039004600c40328e8701de066c24c804d0162051c002810b03ad019600980d900ce008c01c80311cda00d432f849900ca111406a8b3101de0d440ae819b0106051c346868f01a5019e0118039006239b400980d90196197c06b864b093200145cb80ef00ce023c3b4812680cf00e406c862511c6126c249811880cb12640328589147101960678005004600d424c814701aa019c0cd8065022d019e0518105030242d2032c4e901a1007e11380ad011e0462009c09500be1a3c0098db52096358406b801f011e040a009c005002603bc06a80350336017c3478031004605cc05681350252148a009c65d00be1a3c34681db03ba02b46fc4005820e044c06c8013007201a437d805f0d1e056c24c80610b7611143018023022a04342f88c071e3218ac12d8d6100ea11cc27c852b00ca)) (q (ReplayFast.packedGroup 4 0x27a00cc499011e000c2f9801b0032096c12e8081001a029c0138009005a2c3c5f190e321d1006604f8499011e000c2f9800d014e009c004802d158a438c5fb90710fb1003e02e84990032003c4eb8023218d006624c80a100360e748af8988801f006c0128019001e12644e9401989321b0400d400f89320284000866b17621a0c007803f0736275c4c48393066e03ec2bb8018804b1264513402380720012010c035125d006e02e801b000a02544e0401b800600844de82fb003600044e2401b806200844de82fb0be60094002801b006a240c04880a707562c3c014802315e500c601089bd05f617cc01289c5000200d4481802f814e009e01380e124e62c3a013ccdb08fa2b8a010c021004a015c3358001006a240c10a842b21f626841d580e3005e3d2a012c0050932022c01a8ba71205008600389c48027165c83c400980662d8c002c03500c2126400480b9000a240c2dd892f123a20dc4938683002623fc02e807d04ba3afc4848337072603ec0218ff108320682009c005017224bc00489030be2096c1d5890920a60a540664009813e0016030849900261a0c002803b026e028433285bb004208540138025006e28ac4e9877b083200243e8803d1fa1009e24c803b000a04dc0508021042a02e41d589d70062096c2f840138932) (q (ReplayFast.packedGroup 3 0x3c015822715fe13b400581a1124d003e24c80010012000c015805480030024015805d0006006c004800f014e001c2f980110002000c0028027061a005c15a85ef17c5004624c85bb0006029c52c8215002a2922007c007125e1264011802b0b76000c48e8927044e34cc57f801302e100260038009132e006c004805d006a001c042825d0932001430780f700420d140018759014e3cb2004c05d0046003c00086950d0617cc00d8019000600d4004803f07360e740088909218e0e4c19b80e31fe215d407d88fe8023003401740098932023c001801b01f2002409b80110059006600780010d2a006c01a8019026e) (ReplayFast.packedGroup 2 0x600d40028095000224ac0048005012a017400080a7000e00342c580ed0056007c0478ae28013001404a800114aa00d4002809500360174000809d000e24ac09b82150039001e24c8a448003126400080a100ba000c004801b006a010400b8137014e0122000c0350932001c00480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33690 : (runProg 6 (evenMask 217) (s33690,get4 s33690 0) p33690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h84 h90 h91 h98 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R (R Z5651 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7250 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2649⟩,⟨⟨Z185,(R Z4275 u90 90),Z185,Z185⟩,⟨Z976,Z6735,Z976,Z976⟩,⟨(R u117 Z1909 117),(R Z7526 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u7 Z343 7),Z4783,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z6870 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7824,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3424⟩,⟨⟨Z575,(R (R Z5265 u56 56) u120 120),Z575,Z575⟩,⟨Z1487,(R Z6995 u28 28),Z1487,Z1487⟩,(R u126 Z2380 126),Z3642⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),Z5707,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z7326,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R Z268 u14 14),Z4421,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1053 117),Z6759,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u98 Z1968 98),(R (R Z7593 u28 28) u108 108),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3245⟩,⟨⟨(R u1 Z398 1),Z4867,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z6891 u28 28),Z1222,Z1222⟩,(R u98 Z2171 98),Z3471⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1574 u27 27),(R Z7031 u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2426 u43 43),Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4127 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z5772,Z811,Z811⟩,⟨(R u107 Z1805 107),Z7404,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z4542 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1089,Z6799,Z1089,Z1089⟩,⟨(R u71 Z2013 71),(R Z7683 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3318⟩,⟨⟨(R u78 Z477 78),(R Z5104 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6920,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2257,Z3519⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1595,Z7102,Z1595,Z1595⟩,Z2454,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z897 114),(R (R Z5872 u56 56) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u98 Z1848 98),Z7472,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),Z6834,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2055 u56 56),(R Z7749 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3373⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6961 u28 28),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2332,Z3591⟩,⟨⟨(R u78 Z704 78),(R (R Z5569 u56 56) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1641,Z7189,Z1641,Z1641⟩,(R Z2501 u108 108),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z5661,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z7274 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2663 u113 113) u123 123)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z983,Z6741,Z983,Z983⟩,⟨Z1924,(R Z7548 u108 108),Z1924,Z1924⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4823 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z6877,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7830,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3430⟩,⟨⟨Z583,(R (R Z5274 u56 56) u120 120),Z583,Z583⟩,⟨(R Z1497 u125 125),(R Z7000 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2388 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z5716,Z791,Z791⟩,⟨(R u98 Z1760 98),Z7338,(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z284 78),(R (R Z4459 u56 56) u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1060,Z6767,Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z7613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4887,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z6896,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u107 Z2228 107),Z3491⟩,⟨⟨(R u78 Z628 78),(R Z5353 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1581,Z7048,Z1581,Z1581⟩,Z2430,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R (R Z5787 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,(R Z7424 u28 28),Z1823,Z1823⟩,Z2869⟩,⟨⟨(R u7 Z314 7),Z4562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1101 u30 30),Z6807,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),(R Z7695 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z493,(R Z5114 u84 84),Z493,Z493⟩,⟨(R u91 Z1369 91),Z6926,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2261,Z3531⟩,⟨⟨(R u78 Z687 78),(R (R Z5518 u56 56) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1606,(R Z7124 u108 108),Z1606,Z1606⟩,Z2472,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u27 27),Z6718,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u98 Z1856 98),(R Z7484 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4722 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z6843 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R (R Z7759 u28 28) u108 108),Z2071,Z2071⟩,Z3380⟩,⟨⟨Z550,(R (R (R Z5190 u56 56) u84 84) u120 120),Z550,Z550⟩,⟨(R u91 Z1430 91),Z6971,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2342 u125 125),Z3606⟩,⟨⟨(R u7 Z713 7),Z5586,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z7198 u108 108),Z1646,Z1646⟩,(R Z2505 u108 108),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z764,Z5671,Z764,Z764⟩,⟨(R u98 Z1743 98),Z7284,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2674⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4375,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z994 u28 28),Z6745,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1950 u34 34),(R Z7578 u28 28),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z367 71),Z4839,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,Z6883,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z7849 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3439⟩,⟨⟨Z593,Z5296,Z593,Z593⟩,⟨(R u126 Z1535 126),Z7017,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 (R u78 Z2394 78) 126),Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4023,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z798 78),(R (R Z5735 u56 56) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1788,Z7364,Z1788,Z1788⟩,Z2825⟩,⟨⟨(R u78 Z290 78),Z4486,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1070,(R Z6783 u28 28),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z7623 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z431 65),Z4903,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z6900,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3501⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1585 91),(R Z7072 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2435,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R (R Z5835 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z7440 u108 108),Z1827,Z1827⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),Z4587,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z6814 u108 108),Z1105,Z1105⟩,⟨Z2032,Z7716,Z2032,Z2032⟩,Z3341⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1375 91),Z6934,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2295,Z3550⟩,⟨⟨(R u78 Z692 78),(R (R Z5529 u56 56) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7155,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2479 u64 64),Z3762⟩⟩,⟨⟨⟨Z160,Z4215,Z160,Z160⟩,⟨(R Z943 u27 27),Z6724,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1869 u108 108),(R Z7497 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4727 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z6851,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R (R Z7764 u28 28) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3386⟩,⟨⟨Z557,(R Z5198 u90 90),Z557,Z557⟩,⟨Z1461,(R Z6978 u108 108),Z1461,Z1461⟩,Z2348,Z3612⟩,⟨⟨(R u7 Z720 7),Z5609,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,Z7208,Z1652,Z1652⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3963 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u14 14),Z5692,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z7301,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4409 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),Z6751,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u98 Z1955 98),(R Z7588 u28 28),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3232 u64 64)⟩,⟨⟨Z386,(R (R Z4856 u56 56) u120 120),Z386,Z386⟩,⟨Z1203,Z6887,Z1203,Z1203⟩,Z2159,Z3446⟩,⟨⟨(R Z597 u108 108),Z5312,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z7023 u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2405,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,Z5761,Z802,Z802⟩,⟨(R u107 Z1793 107),Z7383,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨Z296,(R (R Z4504 u56 56) u120 120),Z296,Z296⟩,⟨Z1080,Z6793,Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R Z7646 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6910,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2253,Z3510⟩,⟨⟨(R u78 Z679 78),(R Z5380 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1590 91),Z7080,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u107 Z2440 107),Z3737⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4172 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z859 u113 113),(R (R Z5851 u56 56) u120 120),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1837,(R (R Z7449 u28 28) u108 108),Z1837,Z1837⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),Z4642,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),Z6822,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2048,(R Z7728 u108 108),Z2048,Z2048⟩,Z3355⟩,⟨⟨(R u91 Z525 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1384 91),(R Z6942 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2319,Z3568⟩,⟨⟨(R u78 Z700 78),Z5549,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1637,(R Z7168 u108 108),Z1637,Z1637⟩,Z2489,Z3822⟩⟩,⟨⟨⟨Z164,Z4251,Z164,Z164⟩,⟨(R Z966 u84 84),Z6731,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z7515,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3115⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z6865 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z7787 u108 108),Z2083,Z2083⟩,Z3413⟩,⟨⟨(R Z569 u28 28),Z5248,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1472 u30 30),Z6986,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2360 62),Z3616⟩,⟨⟨(R u71 Z733 71),(R (R Z5635 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R Z7223 u108 108),Z1656,Z1656⟩,Z2623,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z7253 u28 28) u108 108),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2658⟩,⟨⟨(R Z188 u84 84),(R Z4283 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z977,Z6737,Z977,Z977⟩,⟨(R u117 Z1911 117),(R (R Z7527 u28 28) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z6874 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z7825,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨Z577,Z5267,Z577,Z577⟩,⟨Z1490,(R Z6996 u28 28),Z1490,Z1490⟩,(R u126 Z2382 126),Z3644⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z787 78),Z5709,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u98 Z1756 98),Z7332,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u117 Z2761 117)⟩,⟨⟨(R Z269 u14 14),Z4422,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1054,(R Z6760 u108 108),Z1054,Z1054⟩,⟨(R Z1974 u118 118),(R Z7594 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3246⟩,⟨⟨(R u65 Z415 65),(R (R Z4880 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z6892,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u98 Z2180 98),Z3472⟩,⟨⟨(R Z621 u14 14),(R Z5339 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1578 u27 27),(R Z7033 u108 108),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R Z2427 u43 43),Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z5773,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R Z7413 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z308 7),(R (R Z4543 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1097 u30 30),Z6801,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2016 71),(R Z7691 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u78 Z479 78),(R Z5105 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6922 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2258,Z3521⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1597 91),(R Z7103 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2459,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z909 114),Z6713,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1850,(R Z7479 u108 108),Z1850,Z1850⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4698 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z6835 u108 108),Z1129,Z1129⟩,⟨Z2058,(R (R Z7750 u28 28) u108 108),Z2058,Z2058⟩,Z3375⟩,⟨⟨Z546,(R (R (R Z5175 u56 56) u84 84) u120 120),Z546,Z546⟩,⟨(R (R u91 Z1393 91) u123 123),Z6964,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2334,Z3593⟩,⟨⟨Z705,(R (R Z5578 u56 56) u120 120),Z705,Z705⟩,⟨Z1642,(R Z7192 u28 28),Z1642,Z1642⟩,(R Z2502 u108 108),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z751 71),Z5665,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z7275,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u123 123)⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z986,Z6742,Z986,Z986⟩,⟨Z1928,(R Z7557 u108 108),Z1928,Z1928⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4824,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z6878 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7837 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3433⟩,⟨⟨Z584,Z5275,Z584,Z584⟩,⟨(R Z1498 u125 125),Z7003,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 (R u78 Z2390 78) 126),Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z795 78),Z5725,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1765,Z7347,Z1765,Z1765⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z287 78),Z4462,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u117 Z1062 117),Z6772,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),(R Z7614 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z4895 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6897 u108 108),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u107 Z2230 107),Z3495⟩,⟨⟨(R u78 Z629 78),(R Z5356 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1582,(R Z7049 u108 108),Z1582,Z1582⟩,(R u107 Z2432 107),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4146 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z5788,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,Z7427,Z1824,Z1824⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z315 7),(R (R Z4578 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),(R Z6808 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z7713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1370 91),Z6929,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2262,Z3545⟩,⟨⟨(R u78 Z689 78),Z5519,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1614,Z7126,Z1614,Z1614⟩,(R Z2475 u64 64),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,Z6719,Z940,Z940⟩,⟨(R u98 Z1857 98),Z7490,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4723 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2074,(R Z7761 u28 28),Z2074,Z2074⟩,Z3382⟩,⟨⟨Z551,(R (R (R Z5191 u56 56) u84 84) u120 120),Z551,Z551⟩,⟨Z1439,(R Z6972 u28 28),Z1439,Z1439⟩,(R Z2344 u125 125),Z3609⟩,⟨⟨(R u7 Z714 7),(R (R Z5595 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z7200,Z1649,Z1649⟩,(R Z2506 u108 108),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3895,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z775,(R (R Z5684 u56 56) u120 120),Z775,Z775⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z7287 u108 108),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,Z2675⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4379,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z996 u28 28),Z6746,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u98 Z1951 98),Z7581,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z368 71),Z4842,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1187,Z6884,Z1187,Z1187⟩,Z2136,Z3441⟩,⟨⟨(R Z594 u108 108),(R (R Z5304 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z7018 u108 108),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2401,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z799 78),(R (R Z5744 u56 56) u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1789 u43 43),Z7365,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2842⟩,⟨⟨(R u78 Z291 78),(R (R Z4501 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1076,Z6786,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z7625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3293 126)⟩,⟨⟨Z436,(R Z5059 u84 84),Z436,Z436⟩,⟨(R u57 Z1245 57),Z6903,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3503⟩,⟨⟨Z641,(R Z5375 u90 90),Z641,Z641⟩,⟨(R u91 Z1586 91),Z7075,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2437,Z3732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z5836 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z7446 u28 28),Z1828,Z1828⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4638 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z6816,Z1108,Z1108⟩,⟨Z2035,(R Z7723 u108 108),Z2035,Z2035⟩,Z3351⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5136 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1378 91),Z6935,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2310,Z3563⟩,⟨⟨(R u78 Z693 78),(R (R Z5539 u56 56) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1633,(R Z7163 u108 108),Z1633,Z1633⟩,(R Z2480 u64 64),Z3763⟩⟩,⟨⟨⟨Z161,Z4223,Z161,Z161⟩,⟨(R u91 Z954 91),Z6725,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z7499,Z1871,Z1871⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4754 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z6852 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R Z7765 u28 28) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3388⟩,⟨⟨Z559,(R (R (R Z5205 u56 56) u90 90) u120 120),Z559,Z559⟩,⟨(R Z1469 u30 30),Z6979,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2351 62),Z3613⟩,⟨⟨(R u7 Z722 7),(R (R Z5614 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,(R Z7211 u108 108),Z1653,Z1653⟩,Z2613,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u14 14),(R (R Z5699 u56 56) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u98 Z1751 98),Z7314,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u114 Z2695 114)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),Z6753,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u98 Z1957 98),(R Z7590 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3233 u64 64)⟩,⟨⟨Z387,Z4861,Z387,Z387⟩,⟨(R Z1205 u56 56),Z6888,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2160 u34 34),Z3447⟩,⟨⟨(R Z598 u108 108),(R Z5327 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1553,Z7024,Z1553,Z1553⟩,Z2411,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z803,(R (R Z5765 u56 56) u120 120),Z803,Z803⟩,⟨(R u107 Z1796 107),(R Z7384 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z302 7),Z4516,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z6794,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z7647 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z462 u14 14),(R (R Z5075 u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6911,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2254,Z3512⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1591 91),Z7090,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u107 Z2444 107),Z3739⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z864,Z5852,Z864,Z864⟩,⟨Z1838,Z7454,Z1838,Z1838⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z324 71),Z4647,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R Z6825 u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,(R Z7729 u108 108),Z2052,Z2052⟩,Z3357⟩,⟨⟨(R u107 Z526 107),(R Z5147 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6946,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2320,Z3569⟩,⟨⟨(R u78 Z701 78),Z5550,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1638,Z7176,Z1638,Z1638⟩,Z2490,Z3823⟩⟩,⟨⟨⟨Z165,(R Z4259 u90 90),Z165,Z165⟩,⟨Z971,Z6732,Z971,Z971⟩,⟨(R u117 Z1900 117),Z7517,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z3118 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z340 7),(R Z4767 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z6866,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z7819 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨(R Z572 u28 28),Z5251,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1476,(R Z6988 u108 108),Z1476,Z1476⟩,(R u62 Z2362 62),Z3618⟩,⟨⟨(R u71 Z736 71),Z5636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,Z7227,Z1657,Z1657⟩,Z2632,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5653,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7258,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2660 u113 113) u123 123)⟩,⟨⟨Z189,(R Z4286 u90 90),Z189,Z189⟩,⟨Z980,(R Z6738 u28 28),Z980,Z980⟩,⟨(R u117 Z1914 117),(R Z7529 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z361 71),Z4816,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z6875,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z7827 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨Z578,Z5269,Z578,Z578⟩,⟨(R Z1495 u125 125),(R (R Z6997 u28 28) u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 (R u78 Z2384 78) 126),Z3645⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z788 78),Z5710,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z7333 u28 28),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z270,Z4441,Z270,Z270⟩,⟨(R u117 Z1056 117),Z6761,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R Z7595 u28 28),Z1977,Z1977⟩,Z3257⟩,⟨⟨(R u65 Z418 65),Z4881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6894,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2185 u108 108) u122 122),Z3475⟩,⟨⟨Z625,(R (R (R Z5349 u56 56) u90 90) u120 120),Z625,Z625⟩,⟨(R Z1579 u27 27),Z7038,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u107 Z2428 107),Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4139 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5780 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z7416,Z1814,Z1814⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z309 7),Z4546,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1098 u30 30),(R Z6802 u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),(R Z7692 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6923,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2259,Z3524⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u91 Z1598 91),Z7105,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2461,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4186 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z6714,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,Z7480,Z1851,Z1851⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z329 71),(R (R Z4699 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z6837,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R Z7752 u28 28),Z2061,Z2061⟩,Z3376⟩,⟨⟨Z547,(R (R (R Z5184 u56 56) u84 84) u120 120),Z547,Z547⟩,⟨(R u91 Z1426 91),Z6965,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2336,Z3595⟩,⟨⟨(R u7 Z707 7),(R (R Z5584 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,Z7195,Z1643,Z1643⟩,(R Z2503 u108 108),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z754,(R (R Z5669 u56 56) u120 120),Z754,Z754⟩,⟨(R u98 Z1740 98),Z7276,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2665 u113 113) u123 123)⟩,⟨⟨Z194,(R Z4311 u90 90),Z194,Z194⟩,⟨Z989,Z6743,Z989,Z989⟩,⟨(R Z1946 u34 34),(R Z7561 u108 108),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z4835 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z6879 u108 108),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7843 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3434⟩,⟨⟨Z586,(R (R Z5289 u56 56) u120 120),Z586,Z586⟩,⟨(R Z1499 u125 125),(R Z7005 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2391 126),Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z796 78),(R (R Z5729 u56 56) u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1771,(R Z7356 u28 28),Z1771,Z1771⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨(R u78 Z288 78),Z4474,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u117 Z1064 117),Z6773,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),Z7615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R Z4901 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6898,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u107 Z2233 107),Z3498⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1583,Z7062,Z1583,Z1583⟩,(R u107 Z2433 107),Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4147 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R (R Z5820 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z7434 u28 28),Z1825,Z1825⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4579 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z6811,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z7714 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333⟩,⟨⟨(R Z515 u43 43),(R Z5128 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1372 91),Z6930,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2264 u43 43),Z3546⟩,⟨⟨(R u78 Z690 78),Z5522,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7153,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2477 u64 64),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u27 27),Z6720,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u98 Z1860 98),(R Z7491 u28 28),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3071⟩,⟨⟨(R u71 Z333 71),(R (R Z4724 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z6846 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),(R Z7762 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3384⟩,⟨⟨Z553,(R Z5192 u84 84),Z553,Z553⟩,⟨(R (R Z1446 u84 84) u90 90),Z6973,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2345 u125 125),Z3610⟩,⟨⟨(R u7 Z716 7),Z5598,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,Z7203,Z1650,Z1650⟩,(R u57 Z2522 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,(R (R Z5690 u56 56) u120 120),Z777,Z777⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z7288 u108 108),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,Z2676⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z6749,Z1023,Z1023⟩,⟨Z1952,(R Z7584 u108 108),Z1952,Z1952⟩,Z3211⟩,⟨⟨(R u71 Z369 71),(R (R Z4846 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,Z6885,Z1193,Z1193⟩,Z2140,Z3443⟩,⟨⟨(R Z595 u108 108),(R (R Z5310 u56 56) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1541 126),Z7019,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2403,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4039 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z800 78),(R (R Z5750 u56 56) u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1790 u43 43),Z7377,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2843⟩,⟨⟨Z292,(R (R Z4502 u56 56) u120 120),Z292,Z292⟩,⟨Z1077,Z6788,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z7627 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3294 126)⟩,⟨⟨Z440,(R Z5061 u84 84),Z440,Z440⟩,⟨(R u57 Z1253 57),Z6905,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3505⟩,⟨⟨Z644,(R Z5377 u90 90),Z644,Z644⟩,⟨Z1588,Z7077,Z1588,Z1588⟩,(R u107 Z2438 107),Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4163 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z851 65),(R (R Z5844 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z7447 u28 28),Z1835,Z1835⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4639 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1113,Z6817,Z1113,Z1113⟩,⟨Z2041,Z7725,Z2041,Z2041⟩,Z3352⟩,⟨⟨(R u91 Z522 91),(R Z5140 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1379 91),Z6939,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2316,Z3564⟩,⟨⟨(R u78 Z695 78),Z5544,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1634,Z7164,Z1634,Z1634⟩,Z2482,Z3764⟩⟩,⟨⟨⟨Z162,Z4227,Z162,Z162⟩,⟨(R u91 Z958 91),(R Z6727 u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1894 u53 53),(R Z7502 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4756 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z6863,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),Z7777,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3390⟩,⟨⟨Z561,(R (R Z5232 u56 56) u120 120),Z561,Z561⟩,⟨(R Z1470 u30 30),(R Z6982 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2354 62),Z3614⟩,⟨⟨(R u7 Z723 7),Z5615,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z7217 u28 28),Z1654,Z1654⟩,Z2619,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3979 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u14 14),(R (R Z5705 u56 56) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z7320,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,Z2700⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4414,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R Z6754 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u98 Z1961 98),(R Z7591 u28 28),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4865 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),Z6889,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2161 u34 34),Z3469⟩,⟨⟨Z599,(R Z5330 u90 90),Z599,Z599⟩,⟨Z1557,Z7026,Z1557,Z1557⟩,(R Z2423 u43 43),Z3694⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),Z35,Z35⟩,⟨Z804,Z5767,Z804,Z804⟩,⟨Z1797,Z7385,Z1797,Z1797⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z304 7),Z4524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1083,Z6795,Z1083,Z1083⟩,⟨(R u71 Z2010 71),(R Z7649 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u78 Z467 78),(R (R Z5078 u84 84) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1279 121),(R Z6913 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2255,Z3515⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1592 91),Z7096,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u107 Z2446 107),Z3741⟩⟩,⟨⟨⟨Z88,(R (R (R Z4178 u56 56) u84 84) u120 120),Z88,Z88⟩,⟨Z875,(R (R Z5866 u56 56) u120 120),Z875,Z875⟩,⟨(R u98 Z1845 98),Z7469,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4662 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R Z6829 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2053 u56 56),(R Z7735 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3359⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6947,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2323,Z3570⟩,⟨⟨(R u78 Z702 78),(R (R Z5563 u56 56) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1639,Z7181,Z1639,Z1639⟩,Z2495,Z3824⟩⟩,⟨⟨⟨Z166,(R Z4263 u90 90),Z166,Z166⟩,⟨Z973,Z6733,Z973,Z973⟩,⟨(R u117 Z1903 117),(R Z7518 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R Z3120 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z341 7),Z4771,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z6867,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z7821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3420⟩,⟨⟨Z573,(R (R Z5255 u56 56) u120 120),Z573,Z573⟩,⟨Z1484,(R Z6992 u28 28),Z1484,Z1484⟩,(R u62 Z2365 62),Z3619⟩,⟨⟨(R u71 Z739 71),(R (R Z5644 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z7241,Z1659,Z1659⟩,Z2645,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z5660 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z7273,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2661 u113 113) u123 123)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,Z6739,Z982,Z982⟩,⟨Z1919,Z7547,Z1919,Z1919⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z362 71),Z4819,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z6876,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z7828 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨Z580,Z5270,Z580,Z580⟩,⟨(R Z1496 u125 125),(R Z6998 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2386 126),Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R (R Z5714 u56 56) u120 120),Z790,Z790⟩,⟨(R u114 (R u98 Z1758 98) 114),Z7337,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R Z271 u14 14),Z4442,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u117 Z1058 117),Z6762,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),(R Z7596 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4886 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6895,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u107 Z2226 107),Z3489⟩,⟨⟨(R u78 Z626 78),(R Z5350 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1580 91),(R Z7043 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2429,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R Z5786 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z7419 u108 108),Z1818,Z1818⟩,Z2868⟩,⟨⟨(R u7 Z310 7),Z4560,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1100 u30 30),Z6804,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z7693 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3323⟩,⟨⟨(R Z490 u90 90),(R Z5113 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1368 91),Z6925,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2260,Z3528⟩,⟨⟨(R u78 Z686 78),(R Z5417 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1603,(R Z7108 u28 28),Z1603,Z1603⟩,Z2463,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z6717,Z924,Z924⟩,⟨Z1854,(R Z7483 u108 108),Z1854,Z1854⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4700 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z6841 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R Z7753 u28 28),Z2067,Z2067⟩,Z3378⟩,⟨⟨Z548,(R Z5186 u84 84),Z548,Z548⟩,⟨(R u91 Z1427 91),Z6969,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2339,Z3596⟩,⟨⟨(R u7 Z710 7),(R (R Z5585 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,Z7197,Z1644,Z1644⟩,Z2504,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z5670,Z758,Z758⟩,⟨(R u114 (R u98 Z1741 98) 114),(R Z7283 u108 108),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,Z2666⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),(R Z6744 u108 108),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1949 u34 34),(R Z7568 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z366 71),Z4836,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1183,(R Z6880 u108 108),Z1183,Z1183⟩,⟨(R u121 Z2126 121),(R Z7844 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3437⟩,⟨⟨Z589,(R (R Z5295 u56 56) u120 120),Z589,Z589⟩,⟨(R u126 Z1530 126),Z7016,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 (R u78 Z2393 78) 126),Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z797 78),Z5731,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u43 43),(R (R Z7358 u28 28) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 Z2792 62)⟩,⟨⟨Z289,Z4485,Z289,Z289⟩,⟨(R u117 Z1067 117),(R Z6775 u108 108),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),Z7616,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4902 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z6899,Z1235,Z1235⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3500⟩,⟨⟨(R u78 Z632 78),(R Z5361 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1584 91),Z7069,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u107 Z2434 107),Z3727⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4150 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z843 65),(R (R Z5829 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z7437,Z1826,Z1826⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z6813,Z1104,Z1104⟩,⟨Z2030,Z7715,Z2030,Z2030⟩,Z3337⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5131 u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1373 91),Z6931,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2267 u43 43),Z3547⟩,⟨⟨(R u78 Z691 78),Z5525,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7154 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2478 u64 64),Z3760⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨(R Z942 u27 27),(R Z6721 u28 28),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1863,Z7494,Z1863,Z1863⟩,Z3079⟩,⟨⟨Z334,(R (R Z4726 u56 56) u120 120),Z334,Z334⟩,⟨(R u7 Z1143 7),Z6849,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R (R Z7763 u28 28) u108 108),Z2078,Z2078⟩,Z3385⟩,⟨⟨Z555,(R Z5195 u90 90),Z555,Z555⟩,⟨Z1447,Z6976,Z1447,Z1447⟩,(R Z2346 u125 125),Z3611⟩,⟨⟨(R u7 Z719 7),Z5600,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,Z7204,Z1651,Z1651⟩,(R u114 (R u98 Z2602 98) 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z5691,Z778,Z778⟩,⟨(R u98 Z1749 98),Z7295,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2686⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4391,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z6750,Z1044,Z1044⟩,⟨Z1954,Z7586,Z1954,Z1954⟩,Z3231⟩,⟨⟨(R u71 Z370 71),Z4847,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1199,Z6886,Z1199,Z1199⟩,(R Z2157 u34 34),Z3445⟩,⟨⟨(R Z596 u108 108),(R (R Z5311 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z7020,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2404,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z801,(R (R Z5751 u56 56) u120 120),Z801,Z801⟩,⟨(R Z1791 u43 43),(R Z7379 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u78 Z293 78),(R (R Z4503 u56 56) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1079,(R Z6789 u108 108),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z7628 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z456,(R Z5066 u84 84),Z456,Z456⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6906,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R u107 Z2241 107) u123 123),Z3506⟩,⟨⟨Z651,(R (R (R Z5379 u56 56) u90 90) u120 120),Z651,Z651⟩,⟨Z1589,(R Z7078 u108 108),Z1589,Z1589⟩,(R u107 Z2439 107),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4170 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R (R Z5850 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z7448 u28 28),Z1836,Z1836⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4640 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z6818,Z1114,Z1114⟩,⟨Z2043,(R Z7727 u108 108),Z2043,Z2043⟩,Z3353⟩,⟨⟨(R u107 Z523 107),(R Z5141 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1381 91),Z6940,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2318,Z3566⟩,⟨⟨(R u78 Z699 78),(R (R Z5548 u56 56) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1635,(R Z7167 u108 108),Z1635,Z1635⟩,Z2488,Z3821⟩⟩,⟨⟨⟨Z163,(R (R Z4243 u56 56) u120 120),Z163,Z163⟩,⟨(R u91 Z961 91),Z6729,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1895 u53 53),(R Z7512 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4761 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z6864,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R Z7778 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3412⟩,⟨⟨Z564,(R (R Z5244 u56 56) u120 120),Z564,Z564⟩,⟨(R Z1471 u30 30),Z6985,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨(R u7 Z725 7),(R (R Z5629 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z7220,Z1655,Z1655⟩,Z2620,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R (R Z5706 u56 56) u120 120),Z783,Z783⟩,⟨(R u114 (R u98 Z1754 98) 114),(R Z7322 u28 28),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,(R u114 Z2706 114)⟩,⟨⟨Z247,Z4419,Z247,Z247⟩,⟨Z1050,Z6757,Z1050,Z1050⟩,⟨(R u98 Z1963 98),(R Z7592 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z6890,Z1210,Z1210⟩,(R Z2162 u34 34),Z3470⟩,⟨⟨Z615,(R Z5332 u90 90),Z615,Z615⟩,⟨Z1563,(R Z7027 u108 108),Z1563,Z1563⟩,Z2425,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R (R Z5771 u56 56) u120 120),Z809,Z809⟩,⟨(R u107 Z1799 107),(R Z7388 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z305 7),Z4526,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z6796 u28 28),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z7678 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3317⟩,⟨⟨(R u78 Z473 78),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),Z6919,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2256,Z3517⟩,⟨⟨(R u78 Z682 78),(R Z5401 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1594,(R Z7097 u28 28),Z1594,Z1594⟩,Z2451,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u50 50),(R (R Z5867 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u98 Z1847 98),(R Z7470 u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4663 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),Z6832,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2054 u56 56),(R (R Z7737 u28 28) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3372⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5165 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6957,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2330,Z3589⟩,⟨⟨(R u78 Z703 78),Z5564,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1640,Z7182,Z1640,Z1640⟩,Z2500,Z3825⟩⟩,⟨⟨⟨Z182,(R Z4271 u90 90),Z182,Z182⟩,⟨Z974,Z6734,Z974,Z974⟩,⟨(R u117 Z1905 117),Z7520,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R Z3121 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z342 7),(R (R Z4781 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z6868,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z7823 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3422⟩,⟨⟨Z574,Z5256,Z574,Z574⟩,⟨Z1485,(R Z6994 u28 28),Z1485,Z1485⟩,(R u126 Z2377 126),Z3620⟩,⟨⟨(R u71 Z740 71),(R (R Z5650 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z7244 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33690 ok33690)
