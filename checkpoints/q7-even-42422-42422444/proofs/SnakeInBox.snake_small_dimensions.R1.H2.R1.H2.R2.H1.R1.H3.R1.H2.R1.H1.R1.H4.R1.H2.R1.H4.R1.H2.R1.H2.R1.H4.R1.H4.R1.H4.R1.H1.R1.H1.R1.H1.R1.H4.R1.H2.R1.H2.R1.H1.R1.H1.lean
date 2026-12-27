import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s39544 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 8191210135125922136086) (lf 90117)) (node (lf 11476967587) (lf 1035953267949748324) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1026915279751872556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 1035951066443415624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 83567715745803) (lf 8191120071929467584550) (lf 1138699)) (node (lf 129205167055019) (lf 981868287690866712) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 139646432968756) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796782) (lf 9150666053121420951658) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 4295393291) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8486457122796149047324) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 7527109351664846848054) (lf 14967038151) (lf 14967038151)) (node (lf 140204310388959) (lf 909818389160312840) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738740763) (lf 117657073008704) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 128649974579240) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 123151745351744) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162407) (lf 6272613637970259607564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3457381) (lf 999892582073188378) (lf 1597573)) (node (lf 125905692565637) (lf 1117024658312331376) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121478) (lf 9371900847131911159852) (lf 126458200121478) (lf 126458200121478)) (node (lf 6778593321) (lf 1144050653250650184) (lf 6778593321) (lf 6778593321))) (node (node (lf 112710479093893) (lf 85770967187484) (lf 8781541983078813581350) (lf 112710479093893)) (node (lf 97318390243469) (lf 8855446045267516456984) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1080976068271767604) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 999876089398525960) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 126450682724363) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 1116987273641295912) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950551) (lf 1080963973643763766) (lf 16711950551) (lf 16711950551)) (node (lf 3252619) (lf 936845484885409800) (lf 3252619) (lf 3252619))) (node (node (lf 10738704532) (lf 136348770959424) (lf 10738704532) (lf 10738704532)) (node (lf 140200551833775) (lf 1117012562409111592) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321425) (lf 1080980466318344256) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 7674737324360576057356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7674593220167616217120) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 83567179005976) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 100059853537332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 9150666041026793046100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 123154362794024) (lf 891817192172601406) (lf 1433745)) (node (lf 7449600047) (lf 8412490002516081475612) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1080981565829988404) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 891795194289242120) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 954863185621057590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 837769590141796392) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 918836583665762362) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 999906875724562440) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 1080976068271767563) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1144050653250650152) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1053965465221333056) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3383707) (lf 828755800930730020) (lf 319495)) (node (lf 26940786647049) (lf 1080947480969248792) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1026922976333217844) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 8855473106447699329120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 94567060209708) (lf 999913478834339920) (lf 5436088337)) (node (lf 26941055115281) (lf 837755296893321244) (lf 26941055115281) (lf 26941055115281)) (node (lf 186922681647172) (lf 1035953265466703924) (lf 186922681647172) (lf 186922681647172)) (node (lf 2039929) (lf 909815090625380360) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 954865381221548043) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 117653516058664) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 9150503897146556252218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 1053962166686400523) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 819749694476828716) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927751) (lf 1144050653250650176) (lf 7449927751) (lf 7449927751)) (node (lf 3490125) (lf 855766396733440022) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3211615) (lf 765699900402040858) (lf 548871)) (node (lf 12013854883) (lf 1117018061242564708) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1116987273641459756) (lf 1630279) (lf 1630279)) (node (lf 6913040425) (lf 1080989262411497544) (lf 6913040425) (lf 6913040425))) (node (node (lf 614411) (lf 981868290710913048) (lf 7305703377987562766374) (lf 614411)) (node (lf 8633913990596238000266) (lf 1143997876692123672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 119852807815220) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 675616911396012040) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 116557292929076) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 8486511165991677591580) (lf 3691405331) (lf 3691405331)) (node (lf 14430036119) (lf 8412553067204515938358) (lf 14430036119) (lf 14430036119)) (node (lf 1148553160883421374) (lf 792726996127137800) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590957989897410068490) (lf 123151745286155) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 954875276826345512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621446814) (lf 131948912115776) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3391851) (lf 114361557975066) (lf 1597575)) (node (lf 125355399856260) (lf 702645108243398680) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 8855419034664868462636) (lf 40136939708425) (lf 40136939708425)) (node (lf 8120770601) (lf 8486511192379956658252) (lf 8120770601) (lf 8120770601))) (node (node (lf 7526974222789667537028) (lf 1008892087498440732) (lf 999900283755282474) (lf 7526974222789667537028)) (node (lf 95119165653132) (lf 9150638986443679940632) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553901350691461298487312) (lf 1008922871206674484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 747678904554258440) (lf 2023635) (lf 2023635))) (node (node (lf 954846693886673028) (lf 128652189450292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 4832264232) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 8855355989767643299894) (lf 15101239449) (lf 15101239449)) (node (lf 3350935) (lf 111063023042568) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 116557292929096) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298398) (lf 1080987063388209192) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101206689) (lf 1026938369496236096) (lf 15101206689) (lf 15101206689)) (node (lf 3424565) (lf 720657306387431444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 882806692772347936) (lf 2483200005)) (node (lf 127005875364007) (lf 1026904284635398168) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 1008906378532012084) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 8412724221582542372950) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433735) (lf 126453166161960) (lf 1071961177267748926) (lf 1433735)) (node (lf 16040468655) (lf 85766739230748) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1026940568519524404) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 90162369609736) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985504407) (lf 1008906378532012043) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 1008906378532012072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1008908577555349562) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 999907975236206600) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1144030862041055243) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 94562832252972) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1035953265466703936) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 855785094202769428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3506559) (lf 7453277329477995986980) (lf 1630343)) (node (lf 1400875) (lf 819738699360550936) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1144016568389681204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 9150666047623862812768) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 94567328710700) (lf 7453376426261984362564) (lf 14026940557)) (node (lf 62126769446953) (lf 963856087936139292) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 1144039658134208564) (lf 14295916741) (lf 14295916741)) (node (lf 2039993) (lf 792723697592205320) (lf 2039993) (lf 2039993))) (node (node (lf 88520954929301) (lf 1026922978950807610) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550815914) (lf 126450682822696) (lf 12550815914) (lf 12550815914)) (node (lf 69825364451407) (lf 8043744288718243676218) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395))) (node (node (lf 123705863905425) (lf 1117012563684425818) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 1080980466318344264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293521) (lf 6493992586751244533782) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 792723697592205338) (lf 286739)) (node (lf 8338730055520019054755) (lf 1117019160485757030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1035922479140896812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016393) (lf 1080990361923141704) (lf 8121016393) (lf 8121016393))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 909828290939273254) (lf 1155085)) (node (lf 26941055131661) (lf 8486457120597125791768) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 128649974579252) (lf 7449862223) (lf 7449862223)) (node (lf 7583965233) (lf 747674506507681800) (lf 7583965233) (lf 7583965233))) (node (node (lf 83417800140907063963435012) (lf 117653515960331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 94561490010152) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 918834384642506806) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040049) (lf 909820588183601160) (lf 2040049) (lf 2040049))) (node (node (lf 2214830107) (lf 126450682822667) (lf 2214830107) (lf 2214830107)) (node (lf 96111964126363120197550110) (lf 1117004865827602472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818512) (lf 1026932871938015296) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7305703363693911605260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3539307) (lf 936856480001851418) (lf 1335443)) (node (lf 56628003282983) (lf 8412417942723020161048) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416069) (lf 9150593961442522431532) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 8855473095452583051340) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 9328558120) (lf 882806693846089776) (lf 647185)) (node (lf 3288719399) (lf 85766202261532) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 1080980466318344244) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 909808493555515400) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 136348770959412) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 119852807651368) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159665344664) (lf 9371909859828724056118) (lf 123159665344664) (lf 123159665344664)) (node (lf 3383707) (lf 882809985133166600) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 126452897726536) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 1080989262411497512) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 1008926169741606976) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 6125039689778361270292) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 999900283084193824) (lf 11074117765)) (node (lf 1035927981531652230) (lf 8412490000317058220056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053954476615417994) (lf 1116992771199516724) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856929895) (lf 9150666042126304673878) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 136348770959400) (lf 999906881764573252) (lf 1140957193)) (node (lf 12819226791) (lf 1008892084880834588) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1117012562409111604) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 108856348983304) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 1080963973643681803) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416630936) (lf 102259413696552) (lf 12416630936) (lf 12416630936)) (node (lf 14698561738) (lf 1080966172667019322) (lf 14698561738) (lf 14698561738)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1053959969609433174) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 981879282806980652) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 1053968763756265536) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 1071957876316946452) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 702645114081869848) (lf 936849888569327652) (lf 40133852274697)) (node (lf 90068884532267570048622602) (lf 83567716073496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 117653516058676) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 9371981942711529554020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936845490254913676) (lf 1026915282369413164) (lf 7674755369545411149892) (lf 936845490254913676)) (node (lf 91882494649641645491159056) (lf 1035913683047809052) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 117112082825364) (lf 1144040757645852724) (lf 117112082825364) (lf 117112082825364)) (node (lf 1720444884563640382) (lf 909817289648668680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780631) (lf 1080966174479351866) (lf 10805780631) (lf 10805780631)) (node (lf 483373) (lf 139646432968744) (lf 483373) (lf 483373)) (node (lf 105785658228184424395685918) (lf 9371972912422530613306) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 7305586270103599759372) (lf 3293467) (lf 3293467))) (node (node (lf 1008894837821505680) (lf 1035951068926492768) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311491) (lf 8264979109117012951084) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1026938369496236104) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 828759098526138390) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 891803990382395418) (lf 1106053)) (node (lf 55528894308389) (lf 1080992560946429963) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 8265060173910305767468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129097) (lf 1117021358502264904) (lf 7584129097) (lf 7584129097))) (node (node (lf 95118293082253) (lf 85770967089180) (lf 8191210143922015158310) (lf 95118293082253)) (node (lf 3288702989) (lf 9371909843336049639448) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192783) (lf 1008918473160097844) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 882782497342062600) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 125353386082356) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 1008900880973791272) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 1008906378532094006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 101166881308680) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 131948912050187) (lf 2214830101) (lf 2214830101)) (node (lf 105015911309487) (lf 1117009263874179112) (lf 105015911309487) (lf 105015911309487)) (node (lf 193520556703776) (lf 1008922871206674496) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178801) (lf 936849886958714892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309935) (lf 828752502127362080) (lf 1089541)) (node (lf 56628540203047) (lf 9371648634557661675544) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 9150620983040286703660) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 8486529211176512684116) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81605370723245044590002182) (lf 9328656424) (lf 1071957878195994672) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1026906483658653724) (lf 4228243499) (lf 4228243499)) (node (lf 131955422757008) (lf 1008923970718318644) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147495) (lf 720658405899026440) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 837769595577647158) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 128649974415400) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475966616) (lf 8855473083357955145782) (lf 136354475966616) (lf 136354475966616)) (node (lf 3260681) (lf 1071961172301299720) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 981896874993221643) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 1117019159478976552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1117012562409111616) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 2751782949) (lf 83567715975192) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 918836583665713204) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 9371954915616207143002) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731785) (lf 94561490010123) (lf 999907981276201030) (lf 2214731785)) (node (lf 26941189365801) (lf 1080949679992504348) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1053965465221333044) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 792721498568917000) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 102263910039610) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136351858475160) (lf 1116994970222805032) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034767) (lf 1035930175722291258) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 1144031961552699403) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336097181763) (lf 1053936877918650412) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369781412) (lf 1117021358502264896) (lf 15369781412) (lf 15369781412)) (node (lf 3342667) (lf 8191246162823429537812) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 83572212269080) (lf 828755801064947750) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 1080947480969347096) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260748) (lf 126450682822708) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994799) (lf 9150639029324633423974) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 102263641554996) (lf 8191291228506517274698) (lf 1812127763)) (node (lf 131953275027628) (lf 1144000075715313692) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672278) (lf 1117024657037197364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783967) (lf 101166210138120) (lf 17114783967) (lf 17114783967))) (node (node (lf 12416393365) (lf 9328721984) (lf 12416393365) (lf 12416393365)) (node (lf 532509) (lf 119852807815208) (lf 532509) (lf 532509)) (node (lf 140202833862871) (lf 112155286896704) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 891789696731136012) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 954857684640202796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 1035947767908483144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 909828289865531414) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7305793441184017317910) (lf 155653)) (node (lf 12013838499) (lf 1053967666459263076) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 1035922479140831276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584145509) (lf 1117015860944044104) (lf 7584145509) (lf 7584145509))) (node (node (lf 106507) (lf 918817895927611416) (lf 8781415882289246978086) (lf 106507)) (node (lf 129205167022243) (lf 1008889885857742872) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 112155286896692) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262788374702) (lf 9372063010803357253738) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 9328656436) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8855392004271011168284) (lf 3691421747) (lf 3691421747)) (node (lf 16577716439) (lf 7822257256844736544822) (lf 16577716439) (lf 16577716439)) (node (lf 140204310388927) (lf 936839987327189000) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85231410240267290920763402) (lf 119852807749643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 131948912115752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479638) (lf 125351037042752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211559) (lf 828750301761896460) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3309929) (lf 936845484885409818) (lf 1138823)) (node (lf 94569074278532) (lf 1144046255204073483) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035945575395639430) (lf 8412679162496524402732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098313) (lf 9150539935839179931724) (lf 8121098313) (lf 8121098313))) (node (node (lf 112711552835717) (lf 85766202163211) (lf 8781559997477323096102) (lf 112711552835717)) (node (lf 792728653582860428) (lf 9150593950447406153752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 1117004865827602484) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 675621309442588680) (lf 811091) (lf 811091))) (node (node (lf 702645114753925252) (lf 126453166161972) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307581975) (lf 1144008871808172072) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255833) (lf 1116992771199598646) (lf 15101255833) (lf 15101255833)) (node (lf 3260675) (lf 104465953177608) (lf 3260675) (lf 3260675))) (node (node (lf 10738704524) (lf 139647037456448) (lf 10738704524) (lf 10738704524)) (node (lf 140200551833759) (lf 1026943867054456872) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025113761) (lf 1117009263874179136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 8781541968785162420236) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 828759099197227040) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 83567715876888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 100060390408244) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207851638955) (lf 9372062998708729348180) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 125353386082344) (lf 909831590682116158) (lf 1302667)) (node (lf 11879702699) (lf 819740897712701468) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1117010363385823284) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 909809593067159560) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421443301523) (lf 963870384875814966) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 100059853537320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 954865381221597242) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 1071964470836232200) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 1117004867103031372) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 819749693805723692) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1080987063388209216) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 7305658332095684329492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3408255) (lf 828759099465662500) (lf 581639)) (node (lf 3288670245) (lf 1116976278525083672) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104516) (lf 1053944574500094004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110621361578709332567834670) (lf 9150621011627589025888) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5436219409) (lf 94562295316491) (lf 1071971072872398928) (lf 5436219409)) (node (lf 62125695672361) (lf 9150422815860589019164) (lf 62125695672361) (lf 62125695672361)) (node (lf 186922681647124) (lf 1053967664244621364) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924214) (lf 936836688792256520) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 981886979388424203) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454634) (lf 119852807749672) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701855) (lf 9371864826031473524794) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 88521223381137) (lf 1053962168901124186) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042086981) (lf 819749695013699628) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1026932871938015304) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 999881586956779542) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 855771894291628058) (lf 155659)) (node (lf 15235080355) (lf 1144039659006836836) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1144008871808335916) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098343) (lf 1117018059967332424) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 1008889888475185176) (lf 855785095410728998) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8265060162915189489688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 123151745351732) (lf 7449731147) (lf 7449731147)) (node (lf 7584211025) (lf 76967558873096) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 116553870114827) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 8855446047466539712540) (lf 12550856883) (lf 12550856883)) (node (lf 16577650839) (lf 8486340043499488362550) (lf 16577650839) (lf 16577650839)) (node (lf 2089209) (lf 101166478606344) (lf 2089209) (lf 2089209))) (node (node (lf 1286173) (lf 125351036977163) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 1008918473160097832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144036915530088606) (lf 136347495497792) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326247) (lf 6493992581253686394892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3441003) (lf 122058139484186) (lf 1204363)) (node (lf 1026915284114751620) (lf 702645109048705048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416071) (lf 9150566939844758159404) (lf 5436416071) (lf 5436416071)) (node (lf 13282160192310947151912) (lf 9150593979034708475980) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7527046280383705464964) (lf 1008892087766876188) (lf 7674737340853250474026) (lf 7527046280383705464964)) (node (lf 96768634421388) (lf 774704900767809564) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298454544) (lf 1026937269984591924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 101165002031112) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 131950724382772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 112155286732840) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852185) (lf 9150503894947532996662) (lf 16711852185) (lf 16711852185)) (node (lf 3449251) (lf 114361557975048) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 117653516124167) (lf 2214846491) (lf 2214846491)) (node (lf 1144019321196232862) (lf 1117015860944044072) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843361) (lf 1035945568885194816) (lf 1843361) (lf 1843361)) (node (lf 3424567) (lf 765693303332225044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 891813892027105312) (lf 4630683653)) (node (lf 819750800901554310) (lf 1080947480969150488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1026920777309929524) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 9150593984532266614870) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433759) (lf 128652189450280) (lf 891820490707484740) (lf 1433759)) (node (lf 11745452199) (lf 954848888547082268) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1035947767908483124) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 91262015455240) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782161559) (lf 1035927978913873974) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 1035927976698888232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 1026922976333267002) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211535) (lf 1071965570347876360) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609750) (lf 1008923973335646294) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13624729795) (lf 918828887084269612) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 1080989262411497536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 891813891221798932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541666164741) (lf 85770966892555) (lf 855785095276511268) (lf 22541666164741)) (node (lf 58827831877675) (lf 9371765728147973521432) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 4832362548) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 9372063005305799114848) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879587985) (lf 918828887084204043) (lf 7674737355146901635140) (lf 11879587985)) (node (lf 62125695639569) (lf 981870486714056732) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916693) (lf 1053968763756265524) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 101166075904008) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 1035930178205564986) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454634) (lf 128649974513704) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364418639) (lf 9150566947541339553850) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163))) (node (node (lf 725166411895472272) (lf 1144034160575987723) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681115941660810297348) (lf 8633895976193365557292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 1117009263874179144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 828752501456273430) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 765703198936973338) (lf 548883)) (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1116987273641525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016361) (lf 1117019159478976584) (lf 8121016361) (lf 8121016361))) (node (node (lf 80999653353768227677749252) (lf 1143997877296545816) (lf 936849888703545382) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8855392002071987912728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 131948912115764) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 765688905285599240) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980732527781374738436) (lf 119852807651339) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 837764092583575592) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 954863182198341686) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040033) (lf 936842186350477320) (lf 2040033) (lf 2040033))) (node (node (lf 15944730714125) (lf 126453166161984) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 1026937269984591912) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 193520556818464) (lf 1117004865827602496) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260715) (lf 882806691430170636) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3162479) (lf 936857579513495578) (lf 1597587)) (node (lf 56628540153895) (lf 8486204919017992585240) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 8855464070661142249516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 9150666036628746534988) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 100059182333963) (lf 891813893100847152) (lf 385055)) (node (lf 4228259887) (lf 85766739132444) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1117009263874179124) (lf 132506252353681) (lf 132506252353681)) (node (lf 135255098540210) (lf 936830091722391560) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47830836387863) (lf 139647037456436) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 123151745187880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253227672) (lf 8855446061760190873654) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3178761) (lf 891817184522125320) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 136348502523976) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 1117018059967332392) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 1026940568519524416) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 6272613642368306118676) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1071957877122252832) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173263995018) (lf 1144014369366392884) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574827) (lf 9372062999808240975958) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 139647305891880) (lf 1071964475802632260) (lf 2214731789)) (node (lf 16040452263) (lf 1026906483658752028) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1144034160575987764) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 111055640674312) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782210711) (lf 1116992772475125814) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644513974) (lf 918836583665713192) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244874) (lf 1116994970222854202) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 666609712409772044) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 1080981567373705302) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1008900880973856812) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1080990361923141696) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 7305793440084505690132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926016521) (lf 83571943735320) (lf 999900283352629284) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 1008889885857677336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 119852807749684) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 9150666049822886068324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 8191291225207982391364) (lf 1204243)) (node (lf 132503030849709) (lf 1053928081825726492) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1080992560946430004) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 936838887815544840) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416393367) (lf 1116994971498381370) (lf 12416393367) (lf 12416393367)) (node (lf 483357) (lf 112155286896680) (lf 483357) (lf 483357)) (node (lf 105785658223678075989245982) (lf 9150620990736868098106) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326235) (lf 747674506507796492) (lf 3326235) (lf 3326235))) (node (node (lf 1008894837821472912) (lf 1053965465221333003) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 9150422824656682041388) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1080981565829988424) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 855785094336987158) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 909818389160312858) (lf 1138821)) (node (lf 55528894341157) (lf 1080992562758418538) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 9150503889449974857772) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584129065) (lf 1144042956669141064) (lf 7584129065) (lf 7584129065))) (node (node (lf 112710479126669) (lf 85765396856843) (lf 7305793449980110340134) (lf 112710479126669)) (node (lf 97318390292645) (lf 9150566928849641881624) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1026932871938015284) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 891789696731021320) (lf 16174948529) (lf 16174948529))) (node (node (lf 86321931657349) (lf 125351036878859) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072917) (lf 1026915279751708712) (lf 3557072917) (lf 3557072917)) (node (lf 15101255893) (lf 1026920777310011446) (lf 15101255893) (lf 15101255893)) (node (lf 3187075) (lf 882802288551657480) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 131950724382784) (lf 2214830093) (lf 2214830093)) (node (lf 105015911309471) (lf 1026938369496236072) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321425) (lf 1026937269984591936) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 999900281742016524) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3342703) (lf 7305649331493499338784) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 774702701744554008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 9371981911925203976236) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 9150611997831264501844) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187979) (lf 9060286504) (lf 7674737344151785357360) (lf 1187979)) (node (lf 7449468971) (lf 1035913683047612444) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 1026938369496236084) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 747680004065902600) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 100064618348598) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 131948911951912) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 9371981917422762115126) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 891820483057057800) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1008918475777507404) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1144040757645852712) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 1144034160575987776) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 7453205263087864905748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3219847) (lf 828753601907441700) (lf 1105927)) (node (lf 26940786663433) (lf 1026904284635496472) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 954865381221548084) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 9371972930014716657754) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 94567328546860) (lf 1071965575314260038) (lf 3288473609)) (node (lf 35737416622121) (lf 1116978477548339228) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 1080987063388209204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 101165807435784) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 102263910105146) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16644513944) (lf 1144016568389681192) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701915) (lf 1053944574500208698) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919820304) (lf 1008926172358901850) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 1080958476085526572) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909249589412) (lf 1144042956669141056) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375437) (lf 8781541973183208931348) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 819738704125280280) (lf 7010528451209908797478) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 1116976278525181976) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713499443340) (lf 128649974513716) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485231) (lf 9150666050922397696102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 102258474123275) (lf 8781650092559614853200) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1035913683047874588) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967038163) (lf 1144046255204073524) (lf 14967038163) (lf 14967038163)) (node (lf 17114718431) (lf 855775192826560520) (lf 17114718431) (lf 17114718431))) (node (node (lf 12416458905) (lf 112155286831115) (lf 12416458905) (lf 12416458905)) (node (lf 434221) (lf 123151745351720) (lf 434221) (lf 434221)) (node (lf 140202699612375) (lf 116553870278720) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 909804095509053452) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1144037459715145824) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 963864884029161516) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 1117012562409111624) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490135) (lf 936849887629803542) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7674737329858134196246) (lf 286725)) (node (lf 15235063971) (lf 1080989262411497483) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1053936877918748716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016421) (lf 1144037459110920264) (lf 8121016421) (lf 8121016421))) (node (node (lf 221195) (lf 954846693215076376) (lf 828759099599880230) (lf 221195)) (node (lf 6862972516324592599178) (lf 1026904284635660312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 116553870278708) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788341934) (lf 9372063014101892137072) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 945853788350218387) (lf 9060286516) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3959857203) (lf 9371900838335818137628) (lf 3959857203) (lf 3959857203)) (node (lf 14967038103) (lf 8043618185729653817398) (lf 14967038103) (lf 14967038103)) (node (lf 140204310257855) (lf 999890383049900040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590831888008332066826) (lf 119856096297024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 136347495497768) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973726) (lf 126450682888256) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3342697) (lf 107764488110106) (lf 1204359)) (node (lf 125355869642914) (lf 1144050654123114616) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 8265123224305089069100) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098281) (lf 8855401037858544992332) (lf 8121098281) (lf 8121098281))) (node (node (lf 112711552966797) (lf 85771235622940) (lf 8781587019075087368230) (lf 112711552966797)) (node (lf 96768634470564) (lf 9371954879332323426328) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553310987325458780586000) (lf 1144026463994478644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1666396739890462770) (lf 81365605449736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822122132367603810436) (lf 128649974415367) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578646) (lf 102258474123304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711868569) (lf 1026920777310076982) (lf 16711868569) (lf 16711868569)) (node (lf 3293443) (lf 107764488110088) (lf 3293443) (lf 3293443))) (node (node (lf 10537304204) (lf 139646432968715) (lf 10537304204) (lf 10537304204)) (node (lf 860289795624386718) (lf 1035951066443415592) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321377) (lf 1144030862041055296) (lf 15101321377) (lf 15101321377)) (node (lf 3375413) (lf 828744804740546580) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 7231916398394055458848) (lf 2483134469)) (node (lf 100617059360931) (lf 954846689523728408) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 918834384642424884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 8412697199984778100822) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433739) (lf 125353654517800) (lf 936853188446388286) (lf 1433739)) (node (lf 11879702695) (lf 837755296490618908) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1144031961552699444) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 936831191234035720) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 981884783653765174) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 100060390408232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 963872580610555962) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 909835981346619400) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 1144026463994478603) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 837764092583641132) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1117015860944044096) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 828759098391920660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3441023) (lf 7010555471708161441828) (lf 1237127)) (node (lf 2751766537) (lf 1143997876691959832) (lf 2751766537) (lf 2751766537)) (node (lf 12248998395249496195084) (lf 1080966172666970164) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110620845065368920025317422) (lf 9371981940512506298464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 94567328645164) (lf 1071978769453793374) (lf 10805715085)) (node (lf 62126769446957) (lf 85766739329052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 1080989262411497524) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 1071944679626637320) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 981886982677020730) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752216242) (lf 123151745286184) (lf 12752216242) (lf 12752216242)) (node (lf 52232909938767) (lf 9150539925943575281722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 123705863938201) (lf 1080983764853276683) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042021381) (lf 7822239236948668891180) (lf 55531042021381) (lf 55531042021381)) (node (lf 6912794663) (lf 1117004865827602504) (lf 6912794663) (lf 6912794663)) (node (lf 3211601) (lf 828750302432985110) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 891800691847462938) (lf 286731)) (node (lf 12013887651) (lf 1053968765970890854) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 981879282807144492) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584145481) (lf 1144039658134208584) (lf 7584145481) (lf 7584145481))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 882806693175001126) (lf 1400971)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 125351037042740) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 720652908340805640) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 116557561364532) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 9150593952646429409308) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 9150422830154240180278) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089201) (lf 855777391849848840) (lf 2089201) (lf 2089201))) (node (node (lf 18143888236565) (lf 125353654517824) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 1026932871938015272) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 139646433034304) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3457387) (lf 936853181466918938) (lf 1335435)) (node (lf 125355869642884) (lf 8043483061248158040088) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 8412724198492798189612) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605658472488) (lf 9371954907919625748556) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 253969) (lf 1035913685262712860) (lf 8781541985277836836906) (lf 253969)) (node (lf 1433647) (lf 85765396955164) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1035944469373550644) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 882786895388639240) (lf 1859795) (lf 1859795))) (node (node (lf 954848893111279748) (lf 136348502523956) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015777091751) (lf 116553870114856) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950489) (lf 9371900852629469298742) (lf 16711950489) (lf 16711950489)) (node (lf 3514795) (lf 122058139484168) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 117656804573256) (lf 2214846487) (lf 2214846487)) (node (lf 1144019320927797406) (lf 1035953265466703912) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101206689) (lf 1080981565829988416) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 855765297221812244) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 909828290536620064) (lf 4630814725)) (node (lf 1035923583015338118) (lf 774702702281457688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 1053942375476805684) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 9371972927815693402198) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 783713206245867654) (lf 131950724382760) (lf 909834889216999492) (lf 783713206245867654)) (node (lf 12819226795) (lf 963856087936040988) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1053962166686400564) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 12348243976) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 1035927979182309430) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1144014369366392872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14899962066) (lf 1035930175722225722) (lf 14899962066) (lf 14899962066)) (node (lf 3244303) (lf 936859778536783880) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1026938372113596502) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 954857684640104492) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1117018059967332416) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 936849887495585812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852209157) (lf 9060024331) (lf 882806693040783396) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 8486340027006813945880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 112155286831156) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 8855473108646722584676) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 954857684640038923) (lf 8191246189211708604484) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 1008892084880932892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1080990361923141684) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 855774093314916360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893333) (lf 1053944574500093963) (lf 10268893333) (lf 10268893333)) (node (lf 532539) (lf 131948912050216) (lf 532539) (lf 532539)) (node (lf 105784551419033653416149022) (lf 9150593969139103825978) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 8264866511433774596240) (lf 1026943869403299936) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926681115943860034904068) (lf 8855256905078282829868) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127008828350631) (lf 981902372551442504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 828753600967917590) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 101166210138138) (lf 548899)) (node (lf 29140078370853) (lf 1144040758250029158) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1144008871808401452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912811049) (lf 1144040757645852744) (lf 6912811049) (lf 6912811049))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 999900283486847014) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 9371900836136794882072) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412361) (lf 136347495497780) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 792710503452475400) (lf 16175194321) (lf 16175194321))) (node (node (lf 86321931657363) (lf 119856096297012) (lf 86321931657363) (lf 86321931657363)) (node (lf 837769598262853778) (lf 94562295316520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804653068439) (lf 963870381587300406) (lf 135804653068439) (lf 135804653068439)) (node (lf 1974497) (lf 999892582073188360) (lf 1974497) (lf 1974497))) (node (node (lf 1946378261) (lf 128649974513675) (lf 1946378261) (lf 1946378261)) (node (lf 96114251527134608588390430) (lf 1035944469373550632) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457250336) (lf 1144026463994478656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 891813890684928012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3244399) (lf 936859778536783898) (lf 1597603)) (node (lf 30239724199971) (lf 8855139800492854706200) (lf 30239724199971) (lf 30239724199971)) (node (lf 4899512329) (lf 9371972904725949218860) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545429098538) (lf 9372062994310682837068) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 102263909990440) (lf 936849889374634032) (lf 647199)) (node (lf 7449485359) (lf 954848888546983964) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430988) (lf 1144030862041055284) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023543) (lf 999880487445102600) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 139646432870411) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 125351036878888) (lf 135802102669479) (lf 135802102669479)) (node (lf 136353804877976) (lf 9371954895824997842998) (lf 136353804877976) (lf 136353804877976)) (node (lf 3211529) (lf 909831583300042760) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 139647037456456) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1144039658134208552) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1053962166686400576) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 828750302298767380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 7305793446681575456800) (lf 11074183301)) (node (lf 26940786663461) (lf 837753097467363352) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 102258876825652) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574823) (lf 8412724223781565628506) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 94561490010119) (lf 909835988728627270) (lf 3288473613)) (node (lf 16040583343) (lf 1035913683047710748) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1026943867054456884) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 114354578210824) (lf 17114783959) (lf 17114783959))) (node (node (lf 6715326495144419672198) (lf 1144014369970962486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136351858475160) (lf 1026922976333217832) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 1144016568389730362) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 1117010364392734806) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 1026915279751774252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1117019159478976576) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 7453376399873705295892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926082057) (lf 83565568262155) (lf 1071957877390688292) (lf 40134926082057)) (node (lf 102816082665643) (lf 1026904284635594776) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260804) (lf 123151745286196) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192058031) (lf 9372026978707803340900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 100064618266676) (lf 8781560015069509140550) (lf 1543675923)) (node (lf 132503030833297) (lf 1080949679992602652) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1117021358502264884) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884026638398) (lf 765703198936973320) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349909) (lf 1144016569262653498) (lf 101715631349909) (lf 101715631349909)) (node (lf 532533) (lf 116553870278696) (lf 532533) (lf 532533)) (node (lf 140202833862875) (lf 9371981919621785370682) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 765688905285713932) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837687255184) (lf 1080987064931844192) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377247941) (lf 94562832351276) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 1144031961552699464) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 882806692101259286) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 999890383049900058) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1117021359509012586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661100425350) (lf 8043735273822407524396) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121000009) (lf 1117024657037197384) (lf 8121000009) (lf 8121000009))) (node (node (lf 112711552868493) (lf 85771235524636) (lf 7453376409769309945894) (lf 112711552868493)) (node (lf 97318390292621) (lf 8412724187497681911832) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 1035940071326974004) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 909804095508938760) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525703317) (lf 125353654517812) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387137825643986964) (lf 1035922479140667432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868629) (lf 1035927976698970166) (lf 16711868629) (lf 16711868629)) (node (lf 3195139) (lf 891809487940616200) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 136348502523968) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866551) (lf 1117010363385823272) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 1035944469373550656) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 7305793435686459179020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 828753601639006240) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 83566373699608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 9150638997438796218412) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 9371972926716181774420) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 116557292929064) (lf 8781650074967428808752) (lf 1187975)) (node (lf 4228243495) (lf 774704901304713244) (lf 4228243495) (lf 4228243495)) (node (lf 131956429430928) (lf 1035945568885194804) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147447) (lf 101165136265224) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 100064618414134) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 136347495333928) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 9372062982216054931510) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 909834881834975240) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1035940073810214988) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1117024657037197352) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1026943867054456896) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3416479) (lf 7674593222366639472676) (lf 73735)) (node (lf 3288670247) (lf 1035911484024455192) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 981886979388424244) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 9372063002007264231514) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 837764092583575563) (lf 936859785516154954) (lf 5435957257)) (node (lf 62126769446959) (lf 1144000075715215388) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1117015860944044084) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 882793492458504200) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 918836583665713163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 4832362536) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 1116994970222919738) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1026940570868416602) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 1116987273641361452) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369535652) (lf 1117024657037197376) (lf 15369535652) (lf 15369535652)) (node (lf 3391821) (lf 8191264177221939052564) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869319544422404) (lf 83571943931928) (lf 7305676356389798494246) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 1143997876692058136) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968211596) (lf 131948912050228) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773452463) (lf 9372026979807314968678) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 102263909990452) (lf 12013707411) (lf 12013707411)) (node (lf 131953275027600) (lf 1116978477548503068) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134471) (lf 1144050653250650164) (lf 14430134471) (lf 14430134471)) (node (lf 17114718399) (lf 882796790993436680) (lf 17114718399) (lf 17114718399))) (node (node (lf 828750302635278484) (lf 116557292929088) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434205) (lf 125351037042728) (lf 434205) (lf 434205)) (node (lf 122610245099679) (lf 117653516124224) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326241) (lf 999876089398640652) (lf 3326241) (lf 3326241))) (node (node (lf 2886000675) (lf 1144037459110920203) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 981879282807078956) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108012517094375590) (lf 1144034160575987784) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 999900282413105174) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 8191246163922941165590) (lf 548869)) (node (lf 11476983971) (lf 1080989264223535204) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1080958476085624876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6913040457) (lf 1035953265466703944) (lf 6913040457) (lf 6913040457))) (node (node (lf 352267) (lf 963853892201398296) (lf 7010555472807673069606) (lf 352267)) (node (lf 8633859947400709554314) (lf 1080947480969412632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 117653516124212) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696983726) (lf 666609712007053320) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 112159514787892) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 8412724189696705167388) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 8264979114614571089974) (lf 16577650887) (lf 16577650887)) (node (lf 140203773386943) (lf 1071947978161569800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897477251082) (lf 123154362794048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 139646433034280) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479582) (lf 128649974579264) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3359083) (lf 108863999754266) (lf 1335431)) (node (lf 1026915284114751620) (lf 702645107438092312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 8412697176895033917484) (lf 4899528773) (lf 4899528773)) (node (lf 7583899689) (lf 9150548943038434689100) (lf 7583899689) (lf 7583899689))) (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 828759099868315690) (lf 6346382602072256233604)) (node (lf 96768634470540) (lf 8855464059666025971736) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 963886874261880884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 720657306387382280) (lf 2023651) (lf 2023651))) (node (node (lf 954848893111279762) (lf 128649974415371) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091763) (lf 4295393320) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950549) (lf 8265060179407863906358) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 108863999754248) (lf 3318163) (lf 3318163))) (node (node (lf 87971467526284) (lf 112159246352456) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019321196298414) (lf 1053965465221333032) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843409) (lf 981902372551442496) (lf 1843409) (lf 1843409)) (node (lf 3391797) (lf 7305586274501646270484) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 855785095008075808) (lf 4630618117)) (node (lf 127005875298467) (lf 1008889885857480728) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 963870381587218484) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139946) (lf 9150566962934502342742) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302663) (lf 126452897726504) (lf 999903583229689918) (lf 1302663)) (node (lf 12819243183) (lf 85766202359836) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 1008926169741606964) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 87963077918728) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 1008906381149601846) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 981884780365135912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 981886979388473402) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 936857579513495560) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1035944471588290644) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 94562295382060) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1144037459110920256) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 7305703368091958116372) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3473791) (lf 7305703376888051138596) (lf 1368199)) (node (lf 3288670217) (lf 6863008534118911098904) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104460) (lf 1116994970222805044) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 9371999954911015813216) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 94567060275244) (lf 7674737351848366751806) (lf 11879456909)) (node (lf 62125695672337) (lf 954848888547180572) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681532436) (lf 1117018059967332404) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130745) (lf 765702099425329160) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 1026922976333217803) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752216234) (lf 125351036977192) (lf 12752216234) (lf 12752216234)) (node (lf 69825364451415) (lf 9371900854828492554298) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 123705863938193) (lf 1117012563415990362) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 8043600165833586163756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1035944469373550664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7305631311597431685142) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 909815090625380378) (lf 548875)) (node (lf 15235113123) (lf 1080990363735162982) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1008900880974020652) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145449) (lf 1053968763756265544) (lf 7584145449) (lf 7584145449))) (node (node (lf 1663115) (lf 1080947482513244184) (lf 891813892429758502) (lf 1663115)) (node (lf 26941055131685) (lf 9150503878454858579992) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 126450682888244) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 738667307118723080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 117656804573236) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 9371972895929856196636) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 100060390490166) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089185) (lf 891806189405683720) (lf 2089185) (lf 2089185))) (node (node (lf 18143888236557) (lf 126452897726528) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1080976068271767592) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1008918473160097856) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7305658327697637818380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3506539) (lf 999903577189629978) (lf 1597579)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 8855446056262632734764) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 9150611993433217990732) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 94567328481320) (lf 855785096081817648) (lf 385041)) (node (lf 3288719403) (lf 837755296490520604) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1053958868151468084) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 891794094777597960) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 136347495333899) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 117653515960360) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475983060) (lf 9150548930943806783542) (lf 136354475983060) (lf 136354475983060)) (node (lf 3547567) (lf 130854232637448) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 123154362794056) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 1053967664244621352) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1859683) (lf 1117010363385823296) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 909808493555564564) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 936849888300892192) (lf 10000375941)) (node (lf 1035927981061849222) (lf 774702703086764056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 1080963973643681844) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 8855473100950141190230) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 136348502523944) (lf 936856486981271620) (lf 1187857)) (node (lf 16040452267) (lf 981870486713958428) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1080983764853276724) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 107756703137800) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 1053942375476805643) (lf 118208171532435) (lf 118208171532435)) (node (lf 136901614297241) (lf 102258876825640) (lf 136901614297241) (lf 136901614297241)) (node (lf 14899962058) (lf 1053944574500143162) (lf 14899962058) (lf 14899962058)) (node (lf 3260687) (lf 999913472794427400) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 1035945571099918422) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 963864884029063212) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 1144039658134208576) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541666230281) (lf 123154362793995) (lf 891813892295540772) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 9371783742546483036184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 116553870213172) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 9150621013826612281444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 8781541999571487998020) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1026906483658850332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295802005) (lf 1117019159478976564) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640414) (lf 891802890870751240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349911) (lf 1080966172666970123) (lf 101715631349911) (lf 101715631349911)) (node (lf 483381) (lf 136347495432232) (lf 483381) (lf 483381)) (node (lf 105785658228184424664121374) (lf 9371954898024021098554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 675616911664529420) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505688) (lf 1035951068658057312) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 117111747289283) (lf 837764092986343468) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1008923970718318664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 7305658333195195957270) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 855775192826560538) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1144040758518464614) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 8043699245025388494892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098341) (lf 1080992560946430024) (lf 8121098341) (lf 8121098341))) (node (node (lf 81000834017446539126980612) (lf 774704907143184412) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8265105198911463276568) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 139646433034292) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 101164465094664) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235091) (lf 123154362794036) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187621) (lf 94562832187432) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 981884780365217846) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654621692128) (lf 1071950177184858120) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 18143888187405) (lf 131950455947328) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 1053958868151468072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 981901273039798336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326251) (lf 909828289194442764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1071971067906097178) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 9150287705672744402968) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416009) (lf 8855473077860397006892) (lf 5436416009) (lf 5436416009)) (node (lf 1630363545428901930) (lf 9150548947436481200212) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647215) (lf 9060220968) (lf 999900284157935664) (lf 647215)) (node (lf 3154468903) (lf 1008892084880736284) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734800) (lf 981902372551442484) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523817079) (lf 1071938082556772360) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832446984211) (lf 139647305891892) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 126450682724392) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354475983000) (lf 9371972910223507357750) (lf 136354475983000) (lf 136354475983000)) (node (lf 3227913) (lf 936853181466918920) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 963882479503720524) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 1080990361923141672) (lf 4362477601) (lf 4362477601)) (node (lf 6913024035) (lf 1080983764853276736) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 7010483405318030360596) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 7674737335355692335136) (lf 13221666949)) (node (lf 22542605918217) (lf 83567179104280) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 102259413696564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856897071) (lf 9150593986731289870426) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 94567060111404) (lf 936857586492899398) (lf 5435957261)) (node (lf 1450033) (lf 1053928081825628188) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1035951066443415604) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 747685501624123400) (lf 17114783927) (lf 17114783927))) (node (node (lf 7895918115861830975622) (lf 102258876825611) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136351858475160) (lf 1053944574500093992) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034775) (lf 963872580610621498) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 87045020344130017658339344) (lf 1144031962157006934) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 1035922479140732972) (lf 1613893) (lf 1613893)) (node (lf 15369781444) (lf 1144040757645852736) (lf 15369781444) (lf 15369781444)) (node (lf 3293515) (lf 7674737328758622568468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79790579942186610048679940) (lf 774702708119928856) (lf 7674737337554715590692) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 1035911484024553496) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 125351036977204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 9372063007504822370404) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 100059182432267) (lf 8781587036667273412678) (lf 1812111379)) (node (lf 97318457409680) (lf 1116978477548437532) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672326) (lf 1144042956669141044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783983) (lf 792724797103849480) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805780629) (lf 9060286528) (lf 10805780629) (lf 10805780629)) (node (lf 532525) (lf 117653516124200) (lf 532525) (lf 532525)) (node (lf 123710025195679) (lf 9372062984415078187066) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 855760899175301132) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1080987063388209163) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 918828887084367916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846534) (lf 1008926169741606984) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 891813891356016662) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 936842186350477338) (lf 1335429)) (node (lf 125905692565667) (lf 1117021359777448042) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 9150539918246993887276) (lf 126457193447558) (lf 126457193447558)) (node (lf 8120999977) (lf 1144046255204073544) (lf 8120999977) (lf 8120999977))) (node (node (lf 95118293049477) (lf 837755296490422283) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 95119232770189) (lf 8486511163792654336024) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1053954470104891444) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 936825693675814920) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 126452897726516) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1080958476085461032) (lf 1499191) (lf 1499191)) (node (lf 14430150809) (lf 1053942375476887606) (lf 14430150809) (lf 14430150809)) (node (lf 3227907) (lf 909823886718533640) (lf 3227907) (lf 3227907))) (node (node (lf 87971467526284) (lf 136347495432203) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200551866527) (lf 1026940568519524392) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321377) (lf 1053958868151468096) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 7453376395475658784780) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 7305658338692754096160) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 837753097467265048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 9372062976718496792620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 9150639019429028773972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 117656804573224) (lf 882809992917844030) (lf 1302673)) (node (lf 7449468967) (lf 774704902110019612) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1053959967663112244) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 882787994900283400) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 918834384642424843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 139646432870440) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 102259413745722) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 936856480001851400) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 1053954470104891403) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1144046255204073512) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1035951066443415616) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 828752501322055700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3359103) (lf 6494019616045590200356) (lf 188423)) (node (lf 2751782921) (lf 1053925882802372632) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1008908577555300404) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 9371972933313251541088) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 837764098019508268) (lf 999910180299456586) (lf 3288604689)) (node (lf 35737416605737) (lf 819740898383806492) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 1144037459110920244) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372063017957162926262) (lf 891800691847462920) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1253401) (lf 918836587893719098) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 116553870213160) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 7896125300132025040954) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 88521357631641) (lf 1026940568519524363) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505183301) (lf 1144008871808237612) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1144046255204073536) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 747680004065935382) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014209030) (lf 83571943997464) (lf 7453250308979743342630) (lf 79791760605869320014209030)) (node (lf 129204361715875) (lf 918817891968155672) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 136347495432244) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788374758) (lf 9372063008604333998182) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161191059) (lf 9060220980) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011216) (lf 1144000075715379228) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134423) (lf 837769591081353270) (lf 14430134423) (lf 14430134423)) (node (lf 17114587327) (lf 891803990382395400) (lf 17114587327) (lf 17114587327))) (node (node (lf 50031738724379) (lf 117656804573248) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 126450682888232) (lf 368669) (lf 368669)) (node (lf 140202699612319) (lf 119852807815232) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 1071933684510310412) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1008900880973955116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720617126) (lf 1026943867054456904) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 1071957876451164182) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p39544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482c3c44785857a06d41af9195072e1e1442587b29ff342441918ff88fb31ee43ec476990b21da2933c08301aa0a5c02280928e4b005c3928788a4cb03d40b0813aa4c706640ec5261837e033292fc14502091e3e3c782728e9f0b3c34340b98e9e02e2909c061242548b607780cc8ec31ca404b475b906e1d6a3a6c05d017201743a6884b0ec248b409d525d885a496e34784a6a4b31f14399525780ba02243939238a4ab1dac3e351c1a38202e2929c2b723294946077924ca49f1f1c3e9c85b0fa5493604682c30199114e04784528e93017405c874910b21ccc03d80050459492e17a80cca38702e48e1813ca493019c16280cca48f10cc252523f836a021491f52458b1a12aa921c4f323b9490619191a2a47f03e419191dca47b00ec04b522981b6121c914523988fe01741e09238a477017491cc42d082548de06d848d0bca48a2919d233017148d63f184a6a4671d3439b807a8ea71d4c05c523189de05b429c522f80ba059409e522d863e092a88ec58f223948ae39b87e6a453099c217872180ba1c82913c749017108b6116823ca42b485405c484590ba21143524b41870a2d02912c05d04ae00fc03b52238e6e1e72910c16501b2096c15891a2a43f0174020843500f148761da82f0a437163c2555219817e032c3768669242f1a2417e51a380ba472c40787890476004400291a2a397017439d8765239547068e08240a42b1d3c3dac8370f6946a605c91a903b9484e07c81b3010e0d7c191818323fa48468e2876c8f2b203c3ca520f80ca071c28281568f83212c3e0520d8452080415347cf8f721f3a905c80f0ee11ca639480b8a413014414f92078402088a3a5c74b017146be1af80b9235e060a88ec0b9095644743a44757807a017406c818d00f21d5c0885205a3be075a8dcc1ff2371480e0ba835aa4030174068809300f247fe39b8742a3fb03e409d426d86be09b28fdc4c50aae150a8fcc5571cbd4636033918ca3ef130c27051f5810e09b28f9c36d18c547c63f587b90e8d47be07382a105ed475604580e705424752392c80f0e4947b6162824a8e5b1cb43fa518d858a46323ffc85d0ffd47ae8e28790a3d3164c8a386e290a3214c42847518ea202e23f7c85d0fdd479e36085610de5217e430885f23011d5e3ab885b0e6946b60ff82228f1f02e48d6878e8f1b21643c651e586ea302a8f1c1fd0bce090a8f0c84b0f09477e3bc873790961cda8ebc06104b6475a8eec05f0172470c0a051db8382476607685a903e51e6e3c7879b05dd475e01e80768e83216c3a05193a3260bba8eac051014d473e043806103fa473c137878323a7216c3c751c1a3821e128dec061239d1e060d5818f01720254394c74910b21cfa393c7cf01721ca43a9471b8f021e2438d87270e661f348de47c98e9a02e2390c0b90e921d3438d87210e661f248ded1bd00f5474642587c8a39f07f411e51cd878213d420c51cb80ee000c09d479b90b61e6a8e4c08f0199471e8e180b8a37f46fc05c51c590961d828e1c7612383212c3a651bf8e9e44bc09d47a18e4e1e828dec00708251d7642c875ca377017c01f80d902ca464603b80b923221cca8dcc2d100ce0cb4125476f906e1dba8cfd19f0f0146de0d9813aa36b0b441a451b390b21e023b5c85b0ed51f1642c87c4a36302e48d7c76b235b216c3a551ab8eea07628d4d1910ee9469e05f82f6a34b03ec0aa47638ec620dc3c351a3827601dc8d0c75d233f2164399519d90b61d5a8cdc18f112d115e0478456a3331c9c3c4519790c620a642e8828845b1e2405c87270ea10896112801f045946560fe823aa32702e43cc919190b21d228c7c06705a246360ff824a8f5b00841d4c03504450e9e1d480cb074d1cbe39787aca317082410586b2a313138c8c3c7f50dc61cb639688548e631cc442f518582960d228c1c09b08f9460635b86f28f4f21743d347318e622134371517f894216428bec6c5081e13da8bdc1c90b1145e635b86e2a2ef44b401b517580a2089a8b9c6c30de545c62c887ef10ba20528b7c1e322d545b60e6916b823a06828b4cc0122cf0dd45ea51658986138a8b1c655081e43da8b0c1350649211e42386a48fe3214c3f847fd90c21ff28afc7fd10c221328aec0eb05ed1cae39587ab0649456e352880110a6211a8acc4f70fda1fde43087f6a2af0d941b38311050d1ea642987a8a2ab026c0f381a2a2a7083c1678286a2a31b2427cc13509f1453e1668284a29b0b2c143514b87ea11d241ec85f10c220f28a4c591228f21444298816a28b13042705143803a00cc1ff5141840608041b4513f86ca0da40468201059a0a1a89ec5130a1a041289dc0fd024544e61e5844ea26f023c1e58456a26b05a407d8122a2670bbc3c088590f311ebe42c87ae883b01a420f86d9083944c63e5912f906e1d8a896c203040a1aca895c069083944a60e18584a24f05dc29c480790b2201a892c16901f604920fac0bd018e07c20f7c1f5017e07ba891c5a30979448607582fca23f12943e2911d90b21f8a88dc2c90d09113e047844ea233070c0f55115811e0f1488a511780d20f0c20f511588da113a889c207050944462f99100a21f03fc0d0510d8de2442e426910990c2217a883c6bb0dc5441635e86e2a20713342678036a203081c1658252a1ff155c87ec4c50a8138ae24e84a11c55) (ReplayFast.packedGroup 6 0x1d043e3534f878210bc9a6c4132697496403d534983864d1e07680cca68b017c27a8859226205029a1c75d0e7d4d060cb809287230acc1da8390a67f010406d8267086a01ea99ec5c10c894cee15983b50ea21edc1c8476181aa117c0238760a67301042148413266f496403c533585921a64340533389a2152a954c0c125524cc62e08682a65f1a2c2f08664a65b1acc89680370b7a08aa995c1b9064604ea994c50502b94c9e06b804708c2025a3cdc28f03f61e6a392c725047948a615b81fd06be0c8c9145319833a4c62195c50902b20cac89553258076063c04a51d78b92475a991c2c9263d4c862f485ef0d654c7e34c82fc86570cac19b83cf879e0f34359531d8f9e10428d7c087057246ba3c7c08705720d7c3c7519fa33e08f28fec32323fa1d8c11d531b864603d4929876302753fe67fc90c2a63316b40f75317a4ba0ffa98ac5ad0d360bfc05284baa62720cc4008540a6230b248f751eba3d609ca914d22904e54c3e2618540a61b4504114530b8aae07628d3c0cb234d4c260fc9225260f467c11d530586f60442981c48310354c061e192ff8a1244aa97ec2c705ed4bee01d843308c201e497cd1ff01294bde34d82fca3571d748d552f58b76175a979c66f0c914bc616482f6a4c3019493052ef8e2a0bf2976c53b03114bae2d181f0a5d30d7c0da8182a5cf0eac1d692e586160da2971c1c924e54b86342868325bf170432552dd877a104296dc05907fd4b660ab92d7806644aa96ac1d9012a1dde3a08776a5a7497420152d186820cec35952cf8562178c3468664a59b16ec32552cb8eb21d0a964c5c10bf94b1e8ce8112a58b477c0ec52c38e0e4aa2960c46101294afe9509252a57b00d411452bb82f20d6a95cc5510b154ade280912aa56b0f0c1ff52b3806a1002958c81b0ea61ccc3e7807b255f001c20851338562178c346913304794ab627a8140a557206c8d55235903648d2954c2d50d094a9e8a08222a54b04f49088184a547203c33352a1863e0e9294fc50502b54a761e18422a537009c111529989e6177c21152978e0e162a94ad12d04554a4e39b807aa45348a43c85291877a104a947c1c5251b03ec0aa479b855e1e6c137420584460814325528b85aa1bf41d55289a3c21f9a943c7e309494a1638382d507594a0e3fd86a4a5031d748db527f81f206ac3a1873f238a1da409d8183063e49f61ae83a4a4f703a423980aaa4f30f0c2015265a34201da92ec3c9078e1aca92bc1b71035491e03b91a1236d48fe16a86fd075948f640c8590a47703b425b523789860f74270522f831607ba914d1e124a5489e0b291b6a4430dbc088434b8dba0d121a1c3430d560d2a3a6c0670e9915a60de8568a433124490c476181061d82116c0610459470603091c08f03034c3c0521d81c6497290dc089245148061589236a3c7121c92b471b80c61c6a8ddc1ad23751e16030878484db021c13651cf81ba491a8e6c48324352186159921c90bb0af491f485b80c6478a42cc48923991d5e07b875690a7020c900484b835a4992424c0692459211e0d6922e908706b49104841890248ea41dc083247920e615b91ce80f7017403d407780ba01da03ec05d00f901e602e807880ff017403f4183810a060a11dc0610475025e041809684df021c1374185810a06120c4c0850311105603184148827018c20940938106024a220c0890881104603184108833018c20c441780c6105a0c3c085030d08fe030823e84870184121423d80c208f2120c0610481050602f8140827b017c09e413f80be04fa09dc05f027510fe044843e8887022422140958106025241bc49f08c509ce0438272888b02242224271810e09c2419c853108d1fe642987f88f57214c3d5481f90a6207a3eec85d0fb91c7e425871e8eb3212c3ac481b90b2489a38cc8590e311f4642c88328f7b21643e847bb8f7a1eea40cc81b1031201640d88048ff7206c3fd47f590361fd23f0c81b0fc120b6420882c8fbf21043ef482190822082391c8610e45209e43088268f731ee441d48258f722092408c7b910211fae3dc87ea8f871ee43e1480f901e20e2411c80f1045203641b880c8ef720dc3bd471d90b61c723dfc85b0f7d1dfe42d877e8d4b2124352472390861a9200bc723002d1c7e38f80168e3b1c7400b47198e32005a902c0d900ba481293bc35f036a0ae41c8525380c2494a8dbc0f900be46da937c1ab24dd47b603391eca2a702348a9514d811a45328a7c08d229d44ee02a913aa24703b489140ab811602aa888c0672221092e033824a88a3023c2284455811e1152129c06704a5093e033824e849b019c126425180ce0942145c08d05150a160468284850f02341435113811a444a144c08d0511107e034841e82ab01940aa415b80ca056a0aec06502b902a604580a8814f022c053415980ca05620abc06502ad10860348420a4eb0f2c895510180ce4402939c2d5019949c603281bf02de0552902d20500ed46960df806502d24692937c08501ee06340c151d78b8e00da7ddc0db23ad3e267c4818f031a3d9a7c4cf8903263eea90ac2b301be0ed417651fd836a018419191fca253168c89445698aca47740a085690eca1edc1cb45658ace159490a8396a4db16a425e526b8b3e07ba211c069084549a62c38589241713442a85195a3961ede40787b68f13)) (q (ReplayFast.packedGroup 6 0x1fbc3fc914522fa0f8446388c3299316e42fe54c780d23c9c12d90b2a5071b14941917ca98b13048be85910fee204aa61c7390f9610b4208800700f1190e32086430bed0e460d78390a9830ac4116471b8e3608f2a5fc0fd034152f614594bb86160d92a5cc2bf047952de2529293a5261f9aa5ac0c10e0e1a1aa59c47129630f1422754af81ee064c0c254ad856a03543e454aba316092aa54c53f031151c60d980f902814a9602f81bb0ea120e61e986b282d305a40ab4797856e090a175c1b902810b9e0d980f9031a058495242e1811218c40fe82e1045a08f441c878b05ce1ee433242e185c209bc3cb91d30f721d2c175866485c30b8c17094710cc9529e1ba8c64a94b18f4a51c3d308a1209e41688028f4b209c3d254a18992527e36e86b2a93707049f546a38ab6526c35186a1293b18cc8cb86eea937156c9e5949089bf1a8c26f85d2a933112c23d54978bb2175c02c93aca92b16ec13b8646a927169c23e54918ab61502a47c6510b6a18caa46c0a5054d4b7e047808d25bd522e77c908d0852423aa3fca130c1e23428cfd19f00f551de7f89085064642ba46fd47f28ee237aa43c557290d5226047854ea90f04d47fe5485805a092aa3fc37128fd520e35287f509c1520636a8584a8ff0dbc46d547d8116006c046802d04520aa2a3dc08b011a0a9aa3cc08b034951de1bd88fca8eb122ca39c66928e3203c3a84fab811e022c25684788aeb023c2ba854e9f0302347d58f81031e064c7d94f819f56022c0468f5b031a3e02a37c43b0c6551b621d8540914f023ca344885914e51b443c810f110951b608581091219229e438889d021a229aa2cd45912e551ae21d8638a8d3132c2a85467811602341545465803600b4111544d8c3623429a7c03b00ed3eae045808d1eea40240cb8faaa017121c9a74fb7803600b41144fad811e3e16268857b0aa5233630f861711991cbe7c2872e864b1af41924f85a89a3edc0c98f848e571cac432472f9f5a402a192c3250dc61cbc42b54638fea518642a9104a8b712f423c5455a8b651541b9836f1139482e047920aa8bf00ec03c91ff1075517604581e50345516e0459457234a0692a2cc36f1261515e04581a2a8ab2564a29c37511f9514632990e4a89f20cc4324fad9f5a065c7bb544d831a063c7b0544b8e4e1042a24c2cb040e0932a23d21f234204eaa22c2c5286d510e02980aa97132e4c5c483df16e95106106820f0d6550fe188943d8d66083c1b4543ba1fe155c3ff88150b2550e604382af0ea150de0ff824ca86b02fc25d54338b3e1622a18c0ef097550be03081f90e3150b62f38416a85703e48e15429825a115aa13c0890912206aa12c2bd037a1f22a11c0d501be3a32a10c0e7053a02aaa0fc6bf0de15076075941b83820332a0cc0eb282f070c066541585860a6ca09c2010509504630586110c0a382242fc85f1099503e2d985d2a81b4fac1b4540b88ba116c7b15407a80e0d62a04c7f11055501e0e09406a66f4cdc20854078e2607caa02c0ed01ca3da29a5c481085a4d2c20b5403863e05ec1a854018076117404a53ff885a105a9fec53f087d4fee02a8128a7f317cc12953f7818207ca3a2c76f0e8a02529fac1b301f2060a004c48b0c620aec06b845d012a1cfc3c687bd0882110c004801526ae060413953f3a456129a472c8e506ea236a9f8d1ff01254fbe0ba81a4a7db18c433353eb811a0b3406653e9a22a3d9a9f3c647226d4f96168824aa7c703d407c8f52a387017c8e153e18366060c908813ca7bf016401b53dd8b864f6e36d86b2a7b303043838682a7af0abc0fd828f04dd4f5624785e108254f4e34782f0a7a3140421051c7835a471c09f53cf8b2220543f7842709cd4f361c0826906c54f2e4028869100620b432986330d3e1bba9e4c51b07fd0bfe07380aa85f30bfc06082f8a78f02940d353c3a7864f169e28b3d0c36339a9e2c6250c2e2cd29e1ccf91676187c67253c1a2121bba634cd5506ea31a29dfc4c109c54ede26093b6a77b15848f393bb8b264ee640c8868a76f479c27187f110c904b6268854c824f04b400e8126a76b194c37853b3859a0eb29d8c0e909754e0e1e5841e880f4e0c23443fd87fa008420353af80a611c49d6c3c507fd4eae2ad8592a7530f8c23453a789821fbc27053a5899613c29d1c0a503494e8632786ee88cb126c232539f87ea13c29cec7dd10294e6e0a593998dba14629cbc6dd068d4e569c1938aa7271fc42705391905a18e29c7c6ad0bb2175c02c83c707fd4e3613e8368a717194c31b53898b7619129c3c38106c94e16225854aa707209c3ed5381902a16429bfc5bf006d15162ad8544a6fb0b341d5537b909e1b8a9bcc12109e14dde2df85bd006d4dd6265854aa4970bcc925537383ce0784066537190a244124c8c27d0c8d24864c8837512414dbe0bc81a0a6db16ec2ec536b84fa0d8a9b4c7df10054d9e1008286a6cb02240418466a6c70224043935ca6c321444154467893e119a9afc80110a21b8a9aec5b30c714d6e2618546a6b31b5438447cd80c21f348e891990f92003411e53578112122c40d5355811603940665353803a088a817c3c322551dde0eb87770125400602980a89fc70d7c1cb4fe19fc206cc8004fe19fc63f840dd902e9fc706e40da81bd1fc54bae07692eaa00306dc0da9000a6a3) (q (ReplayFast.packedGroup 6 0x18744f784a313d9131e2ce84c71d6d220e75a89c71106166c75b49c79d56271c0bd8ea6938f3ad42ce8eb50bfe031c363886f139616242c2852f081e132c4f784f1138e3ade4d48eb2938f1bac0328ea3035a019c75480bd00b612f425b86890ce611b42398eb71d623a1c15f80d328e917fe06380bd0b1a08dc2ff86c7279e3acc75a84bd096e116426389c70a5e161426584f108da0fd4a7449c780ce3aa475a80691d5e00a400c851f0a06109c2f28ead0806532c4e344c7817a12dc22c84bd0a7214dc26384c909e211b4a74ceb100ce3aa40348eaf1fb627fe2f289ff14214f3e2c686c70bfe01a49e792bba5763c9aa73c64f00d2019c2f085fb142218a44634f43884e3d0a9e7d3cf29ce1b1c1ad54e782f24f3e2ff823700ce3be436380290032109c2f28f2509de14bc20184a3138f4f3c4e354e58b7217624ffc6110c3a27fa79fc4271e7d53362dc85da8f0302143c045ff8bfe1b1c95d94cca9c74d5c3995241857a4902927d4e120a917fe21785fe9fb70f0424380c70bbe4f042c4858709e614ec92784188bff08dc05e806900ce3f5c7e184bd04be17fc34a8fda8bff01a40338fc30c9e178c46385fb8bfe1a9c2fd54e1818e02f49a854df9eaa06b47a854cd80d25334a6ec42f1f953fd67fa816520915336a6686c700d214bc27794db886a10bc86554d58852433aa66c237085e4e7e03490d721b2140c9cf54c780d2019c12f908ea73f02f425e806900ce423c34d86950bfe531c86d85e3118d08de034842b046e4a0e21b8f26846f10dc11b487d832e21f2806d283201a064c7c35283832e06347bc472d8e5a4512446c75d0275220e36385368ccf01a40328fe702c63ee2263c4c9273d128e36c94ca86431adc37742e78896191211bc4a1093610ac0348f49111a019c77f80651d82125425186c7018e016c014888302be05e40bd8eaf1dbe03d40d682e709e614bc2c285890a76132c37584f1299a46fc3e4874b0ea60c8419187d30f723ccc3838f4b0cce19a431785b5046e4a0c263871f087e010c7a28e9b08e21142a66c06700d23bfc15f82bd1e961c1c79942e780d2019476081ad01ea019c77f80c723860afc15e8f4b1e661c1c2c3853b05ce3b42446c069010a3b42441c0690856031c05e888303e63b7a441c6c700d210ac29c80651d82126c2188f3b28563abc0b08891110618741fa888ca98b029423e542b82f213bc29c53c18da653529a8c17b03e5493e927843ea69b0e148c05339878210fa965c1b32855150e26184e10fda1ff42a1818d244348849374fb1864646fa745ce8b1d1a064c7634e8b832e063474549b5818e02f40af81f3128521fe386858890fb0254965811290f73e9479346c78d8e21fc43d851d10f926b6034842b1e4d26a603489a890fb031c05e815f03e601a40128019025221f421b9331127a05844d4c42b1d5d21f6012815f003204a406380bd03e626bc4d4890510fa22ea43dc87b298924ee00a8005269921f60868fb090f7031c05e887f02be07cc363806900ce01944d6887d0b1210dc99894d7127a04d449d887b0bfa17fc3578707069924f6034806508563b0243dc0c7017a057c0f989b5127a21ec21b9330927b031c05e815f03e601d499881d512794cc6034842b1dbd26d645b8615131d268e460893d8c2a27ba43fc6c710fe26b4063870b0e22162429289a290ff032406386e90e16536c1d689b5127a25dc43f83870a4a1624863523d808201e41f487bf0e693f960348fe5085a10cc7e94fe580d23abc2128eac928701944a14fa5885a10cc8654a15a6a202524d6c069085610dc7a449a3911612844474987a44a1ccc11c881a92fb0ef499c490992fa0dd44844955a4460bba43ec0c70d9e21f24a5c7bf07cd21f636585888d8f21f436349439282250c7558065128f058475e494380ca3b6c4a0c94102ca059c7d249419f6a058c7f2493384861d8c0a0491f804a0064094487d8dd221f245ec711097921f60af80c7017a1c440f984bd299921ee46081d5116d1b1e385806900ce21ec29585250d8e1b9c1a788bd10fa250448f85ff1266193c4eb89cb0d865362499c6c900d2019c2ff864f1286268c1ba8932928753644c38375122d25060348067128e250c4aa894b0d8217fc2c8864f2782204a43ec5df13591b1e292852b0e16536c99886c71282252a363c70b2662536c06385250b12032443e83ad218e2854a6e86c7081e48f2a6ec9b5070e25da50ac98f070e2852998c0c900d2019c36685fd0bfe1c44998523d93ae272c4e78591102644242f086ee90fb01a486c487b8e161ba4a6d887b11161c2c449887d070e48f48b954db8192031c033806506861b441a4830b07555366377923da47a21a249dc94703aa24ea4d7c9af10fe07544bb54d7939607544bf54d580d2019c33985fea9a701a4033842f04be427a98fc0c9017a4c7a7d8c0671f62097c75354d180ce01941ce830b0699417603394d120ba097c77954d180ce09641328f02a99f096c12b9062a99b01947fd8f2b02ca413a4d6c9ad136227bc4e389cf129613043648591102a205c3f787f909c2109c27b49ada99a18544d654cd8c2a26bc4d485910982205c3fc917d298b25dc1ba8904928324f44a38943298a250248fc98f06ea247aa65c06900ce532245ec06900ce230445f88bb117a13042c88815102e) (ReplayFast.packedGroup 6 0x1a42638067211e21bc7c78473086a426a437c06500d2019c7f780f5017a12dc22c816701b200f448f887d0e8613748e2884709e61ba429745ff886a43ba24ac019253508ae03484c71e4e17fc4608edf045627542c6806900ca3b040d680f502c204f48e2877901c2276a115c06900ca3b042638f270bfe230476f81ad01ea058409e91c50ef21d943d0912f0ebe08ac7a380e1092e07640c58197092a3a6a24bc58f046d1256070806900ca3b040d680f502c204f43b287a1225e019c77f80bd00b6006405384951e1e275c14e84a1092e3c7443782b101711256070806900ca3b040d680f502c204f48e2877900ce3bfc04382b7238612544edc1d9031a3b42115c0691dbe02f425b84bd0d1208ac4ed804300963a6c2398f3a93b711643a0806900ca3b0407a80671dfe016c48f8e9b08e63cec23789d71e8a3c3c1df89ce93af02f400c80a7051a019c0348eff13ae0a747778f1d04aa0ac406f82ee923f065c48f49d7817a006414f80a6845711643a0806900ca3b0476f80f500ce3bfc08380c900b60064013818b278e268c74d847308de3cec7a2804b077e273c04480171e1e07e41438eef25ea08aa4e7c08703fa1c724d1c043123f034c04a48c18b565382448c6dd0699223e3ac876c8bff01a42ff84c700ca3b04447816113ad223e46085ff09e6247c29388910e2a188c447491f8e2614d2460c4c700d23c9c2ff88c102f63d1c76f80e100ca3b040d6858d01ea019c77f805b134607643bc91c510964cac18f891e93470664263491fa73e3cca467c19725a923062d385fe9107034c43e45ff8bfe02f425e84b700d23c9c27986e90a5e220c46048c38bae1ab427848c1919e187430888c3118e224e1fa8888910701a40338eff0c52185412e8a111e3a1a642fd45ff80d23c9c4fd817b1dbe00a400c8f470bfe163c44186e70a56271c20194cb1345220e0348f471e4e27ec0bd8edf0bfe163c4fc8629118117fe03484f3018e3d2436382370b1227e431189f50c224f044f744c780d2131c2ff88931106276c4ee89cf1d5e05e448f89fb89e61ba429b491f80d2538476f8179123e0d6c28e94d7110d273e05e84bd00d2019c032848d084e3ab477e8ebf02f253840dd84f50bca3b744fd8f1b0d32247c2fd8f43139e1474a7349fb8bca097415880df0f9a106400780152981279e26484f093bb224c2ff80691d6a3c9a4edc5ff1126271e03489c71e7610c47a349d78b563b7a441c8930bfe01a44418f271e4a10942d38f2a9107224c2ff806911063cec034843113ab169c7a349d380d2019c36c85fc9107131c2ff88930b4e274c27a888293a7019475f84251d89271e2158f3e9107274c2ff88930b4e271c01281791105274e38a86e913aa188c4e949c79fca3aca449c435112526a61918842917f0a5c04b4893885e17fc0348893086e43aa449c0690bfe10bc8658fd300ce426c03290031126097c45f8165249d22fe0bc8872912701a42ff842f21963f4c0bc80672136019480185a920aa059412f8872911316e42eb4883803243b22ffc4c7110617fc217802900320ffc27780bd00ca3a8c4d484f51d6612dc9e4852713aa18a445f45ff8bfe009400c89c71112131c441842f08b21234033806500b63acc7518ea908da3ac41e085e510b21f1c3e9843f0a7e3a92444c42b110701a444488831fae01a421b8eae9107220c2ff488b80d2019435686a70a3122262d380690bfe131c2aa80bd00ca12f425b846d11063e9c7ea81bb09123f0c274854b0dd2222428f888b1396276c2b3870d13f5222e26385550bfe01a403280bd096e220c7d381bb08da3f542448fc3097a13a42a586e91112147c1fa888b13ba18744f3488b8ab6155c38689d6911301a40328fa71d5e1554a7085371f7214640b286d51112222c2ad88929f8701a405e84b7110611cc7b2808300d201947d380671f863abc05e84bd00b61ba434d85390a5e3f1c0af84f3261117fe05e806900ce51d4a688f270b4e12f4a6387110d2a233c2fd85fea9a351d4a6884c7085e00a400c83ff08da3ca422c83c100ca3af40338ef9091a016c2f288590f8e1f4c21f8ecd8a7e3b32a68c06909de53747555475a8ea53442178f2aa9a310aca3ac06921ae01a4941542b8d624f3e3558518a73f0324063870f07594c2606d825b0562206c8e18733000601da97bc0c9017a4bda8dec1fd04593f6615b91bc9d6f095c98449ed863e0eb22ffc611118d131e2ff85a713da131c7ec939f1e9e3cb421281791d6e3d029cfc59d0bfd4aee36b94d0a1db146c0944fd993da01a42ff859d1e9127b621a85ff098e16744f64eb789de247a441c4ef110527b60348025003210bc87690d9138f13bc0bc8128910705e448f45ff910617fc263842f0d8e27e44f68eb502f2271c29b4eb5884e3c924f6c9f909de271c297491784ae41c2441c4c713da220c36380690a5e14e40bc8f271f4a4e7a441ceb5098e17fc48b88829d6b131c36380692575271e30889c693db131c4f686c700d250ac94149ed8d8e131c4f6942b273e14ba4f6c4ef098d245e08e88a906fa245a263c069098e3abc4f684371fad27b62ff84c700d23f6406380bd0b361b1c4fc84bd0c2218744f789ed2782128c2c444c7885e131a441c88b00ea2302263c4c70e261b1a263c88300ce3aa475a85ff098e148c4fc85e5138f)))) (q (q (ReplayFast.packedGroup 6 0x6424b80830086150c7a68f031dc6121c1e081ad032e034c205845907fe1374294852b0226250c3aa875d0e3208d44254543892e0f5c0bd815f0eb2116497b804301ea019c4dd8ed71e02034c2a149bb8122016c2058ed928460ac44dbc9b703663b1a4dbc05b0086024404180f5081a1d0474580948817010c04180f5035a034c205891e892f05ec0af80f5018e019c02d849710de1d6474e8e8d1d2211640448487078206b497b8e9501be0ac4508840d09e613d43e98ea1087e268e2cd88cf8a76161224bc17b02be03d40338f4d1e063b8c74f8487078206b44678f21092e04f43b387cf0bca106224bc17b1dc606b40338f0302be02f400c84f309ea3d3c2ce86c7092e14bc79b83f5015650841508f1320ba4c6a467c1ad1e9a121c04480671e06057c07a805b01be0ac450891bf09e613d418f83231e9e3cdc9cf8497818e1bfc2c4423790fa21ac443817b02be131c08380bd005200644e3849707fe113c22884dd0a52147c11b88cf1d3e0684054423783ea268c4dd89b709ea08da4d1c06900ce126c24e89cb13ea103c4f7866d0bf5233e021853b01ea3b8c0d6819702261d543b481851da9125e43e89c710d6221c0bd815f098e03d40fa806700b6116423889d7139e125c7818ee3035a065c06989a308171d0c3a091c5081a04f405b840b13a9125e263804310d6221c0bd815f01ae4cc40d68497119d273e43589cf03e9275e04189cf88563a7a4e3c46d0eb121f6435888702f6057c26380f503ea02f4033805b10fa271c4eb89cf13f206b42d384b708b211bc2138efd1e363a6415880df032e268c3a0840c93f3109c76e49cf83ea21ac4e389d710fa221c0bd815f098e03d4033805b139e27e424384271dfa3b7478d8f31056206b406f8fb093bb162438684bc939f07d443589c713ae21f4443817b02be131c07a80c900ce016c01389dd1dc23c0479e8f1f035a0ef402580df056210343b587410e3a273c0fc8f111de23a6c1428ed306ba06349fa4e9b851a0a7c9a08e9c942306b406f91c293f7088c2ed49dd83ea221c43589c713ae21f40bd85a7090e02f425e80c9018e019c2138efd1dba3c6c2f281ad01be0974158870d13da47024ebc9d70112277423789f9884e3cf24eec0bd0bfd275e04184271d3110363af840d0e95271e43589c6936b063476a494381ea470c40d84f30eaa250a206c40d02791dde069877690fb21ac97b89c68eb302f40148019096e14a41ff4543923e21f424383c10e861cfc3ac91c50ed21ef41ec8543087d26b627988469287044c26e852e91831c341d64887910e131c08389430b5626d2443c86b110e26b4795488790d607d475a84c700ca21ac75e80f500ce3be40fa80bd10de3a5c02188c108b211b479484870782221c25e89dd0ebe275c0dd8f2d0d363f6c78c85e504ba231a4eec08300ce3be4064805b004e1f4c3a0871d139e11040fc8f0b0c5e3bac143828d0536025c06a8f1893af21ac02d84c700ce3be40328ebd10de3a5c460845903ea11b479484870782275476d80f5018e4cac09e8f2309e613d479686ff28652756021808301ea06b448f80d30e861cfc8e2871f103608d409d488791821164263886b10de3a5c02180651d7a03d42d48edb110e06b448f84f30e86471409e48c1817a00a400c84b707fe146c2d4888780ca21ac75e81f5098e041c0be888709ea166c796486f817a21b623985fe90d710bc0fa46678b5212da2afd0e521be18c485443d9837608ae27a813c83eb01a4115855f29b608ac263806500d2157c7fb816300ce423c1ec803d017a10dc12f90d70b5212dc22c84731f2a034403b87350e8202540c581f48abf23041ec449586ee0bba1ecc22b098e157c1ec849500d202f421b90570bff169c25b449580d217fa1ecc06900ca3f9c07a8067207e041c333803d00b600a400c8f8701060344436886b0e86024c04a828d08b2125481d922503f21cd438e919d07b2044c82a84dd07fd21ae0348f8701a2019c81f81070cce00f4435486d80d24032435c73704be01da2ffc437086a415c23990548abf17fc4eb886b0456131c0b3806900ce01944ea909f200a42ec7dd825b056221b42af486b93aa21aa24bc58d092d21ae43589d70bfe08ac263810700ca01a480280f502ce036401e80c9017a00a400c82f7278e10d4a6990eb00ee0ffc39a84dd258d21ae4eb85ff0456131c034806510d62754802903313ba4fd41ae806500d24014033909f02ce00f406480c700b627e4399855f0eba0af4437884a93f30194034900500ce427c06c80c9018e02f4912907705ee0a84a0a828d1f4242ac049921324fe439a4eec1ad01ea059c06c803d0eda1da43ac87750222276e1ba81d68abf06b407a816701b200f402d87330e6a1ce43ae881b233a1dec423811303b213cc26e858d0abe1b1c29749d78bfe131c034818d2066275621b822a9153125c454486fa542439a2ffc5ff035a019403481b1200e08ac26385a100ca01a40338fef02ce036401e80bd096e116421a825f200601dc23987351ee21d0448f45ff8456131c05e85a7096e12f443785ff08b2059c06c803d00d2016c34d8695086a097c03b87330e6a1d0448f8f911f463e74158846d26ae3e7a2ffc0bd097a12dc239846f02ce036401e806900b61a542ff82bf086a097c87494e300ed21be05e84b70456) (q (ReplayFast.packedGroup 6 0x9e49d1812d0346153407f81690d521ac48fe83650e1a1c54a4d81c103e6019c1d681750691217e42f86e28c7716d432d863aa5f71b04327874f0dde17f443284091fcf1fe427b4ae18402176a44cc89915c222647f352efa25618024fcc9f91c2d3fbe1458af3819200da44cc54d09b21ac435684bf025a09e41b28fef15e61c543898447011e226401b921d250b0df41ba8aef15ee185c57a51898d764622579c27904d24a14977837506fa2bcc21c8aed07022be457a8ae923ce465c9c552f780b211f2977c447011e1c2c1ce837d06ea226457b8af315d22b7c01b86bb060648743718aef109e16cc422528587021c34388837d06ea2bdc5768af915d2401e35b87318e62479a7f7c54d0d620d941c0827909b21ab4096844704d210e49428fef200e1c4c450924f24fe4e2c329882d10ce1bc435b86c1198549fe56c837918f9401e2238fef07022b9c21c88a1249e49fc1bc914d200e2b3441692eb90ce479a96ad38b0ca64b1e41692c190ce1bc27f7c08f08721c2c1ce88a1113200dc90e92a106f22b4c56d8ac30b663fbc88252a198ee31fc94dc61718f94a162a686b106ca0e0413c827509b204b4223808f0e2a1c3438891fd15ce2264066839b249e49fc1bc8ad115b62b3456191e72217442c882527f98ea2b1c63893b703324ef2927cadd06f2320290ec3f9242308842ed51fd817a02748e38036a3df0c0c419882aa3c71954a0f51cd87f211f28e3c4b105ea11f402c82aaa35f45348a9c37d06ea2bb28a6cad106f231d2899c05f238d28be086810f145d444e6718c9121df187467a490580b62412876cac906f231aa875c6d50a5d43a616182fca1cf2b847f350df83a229d27e7cfcd1f6a163c7e750bb98ee42ae1bc8ad2a13708a41554ae7a1360df41ba8ae6a1372b2c1bc8c6e91432b5c1bc8c7a9133228444c507798d631dc30e8c7ea0bb081c165828aa07f33dc6798c9119d632fc2509162a0774e4c41548a186fa0dd44504ae186ea0df41b78ae0a0670dd41be8af2a01b0b3c341500795b24e2c56e4fe79fce2b161bc836d1589314e8828c52a00b0db459250038c3e2c9a7f7d3610c713f9e563837318a93f96635836d18ad226644c837911fd3f8e06e94b69fb7071c994432b82e60caa7ebc1b5235d1e3e0da878e9fab0374a614fd3810652b27e3c0e327a53f0e03094249f7703749a54fb983764d127d8c2b91fc53e9e247932e9f470af48fe4fa184ba44ca7cfc485243922fe06e91e2808b011445f46a38ca61a8a7cec1b729513e46247942c9f0f035c9604f71858e50727a3c1c328653d0e07c93e09e7f010c9a04f3781ae4bea136c2b904d93cc607091cc90c3037c430485b8576216a42cc06310b11d5e0b3875690a700ec429488788fe221a48fc043123d05a60df81689e3f0b4c9fc4f1d870e45ca78dc1c925093c4e0e192ea9097017c425483b81a220ea788c63f22a53bce16591129d7f3afc76980aa9de3114c22884cb1dcb0f142784ee188a63b6622883d10a993b4e01084509d8f179c38d4ec58a9a3b0635883689d7f0304143803508a13ae616780cc9d6b14048174eb3893e1642758c37506de255a471c37506f6238a757c1ff04953ab616282509d4700c400e82289d4307fc1274e9f9036003c2084e9da6c21b8a49dc93b047d3a6e35785fc9d3305949204e8d81b61c6a745c6b106913a2614792149c1f0b3c32086808e3724ec38d4b7383921c1c2c3479783fa1e5a2bdc57b02592b061f1940e939f18644e74aab8c3218343118e6e93ff27e470a86511c3527e632a86531c1d27d636d85b90bed27be4f7860b0c4a2dfa4f7cb850c1e384a4ebc369053644fa4eac9cf1c1618945be49cf8c4e188c5d949cb87c60f845b949c78c06186430b8e129377382ca088e0690d700ec43549b78ec604fa4dac1f9057a08ea4a1c201044d24f6265854c915b1acc92e88a98b8a00da443c3bf08b610fa441c369075d21f6103914c90d703449f880768eb31d644358abd04322b02435c215042e2b4a3accaab1572086c556472581d64bbc0f94543838a0eb2263c27d0549125e162824c881b48440c441f58bce52e202dc06500b6221c0fa8497081a10bca708eb8881b07d421784c700b601942068e89032e073424b81f5020e02f40d388a91d8a12f403280671d7601a434a85fb0bca22b2206c05b00ca07d4206806510de109c75f44978b4e019402d886b081b24f4762440b8e621bba02dc88700b608de374835a80b707d4263888710d621f411b842b00b508d6383859d0b11016e0bd815f01ea032402d8029003208d4201840109ba14a4295851f08b2102c24b87591e9a3b8c74f80890782103405780df1e4247bc779905d0bca01240fc8724881b0f0404480f50192103479091ef1de60124a178755136a044a206c1ad0782121c04480c700b60ac4508840d09ea1f4c2a18f4e8eb3057c0bd82350052006420185290a56147c20584970802116407a80c700b621bc74e8e8d0112121c1e092f7035a3a5406f82b11422103427a87d31d42150e467843e892f019c781886f1d21102e00c80290802116420184dd01ea019c021840b11063b5a205c091003200a42008459017a016c2058ee3097a125c2a18ed9284626da2a1c06900ce1a642fd89fe892f0ac415f8ed90d323b9211ac17b02be03d4033805b0052) (ReplayFast.packedGroup 6 0x5dc0b6951703960e6c1b086b30d6a42ac1ba837d15de2ba456f8aeb0b664d7426291eeaa37045c92f551986ea08645ae50dfa1be2bbaa8bc0cd2496027425880f0aa2b00a489b851f2a06048c04784f1078a00dc1898105265e150c1b25513a4fe4fe61ba837d15ca4fe43118af6a4ff49fca0495118c4643b26e8cdd121575024876861d215539162b08e44a15742ac83b550fa9b600daa86c02108ad3f96a868fe4a6f30fdc9bc550d86ea541e1b78d3ea9a34f1c27794c492ef016c4d9419580b625da00cc019032a0294a689503034a068c0bb9506aa171b8438b550986ea35461b78d50aa0f4fec09482ab003e5416161828aaa0700cc22b55018ffe4e0247ac36f11e953fe0198021025153f662f836d18e953ee633836d18fd53e61ba8d54a9ef0dbc6a94d5586de3552a7ac3751b6553ce1ba8db6a9e30dd46e754ef86ea377a6e6c3751b9953b6181831c805300a422b54eb86ea37026edc3751bb553a62698036a9cf0dd46ec54e386ea366aa70c3751bc153761ba8db8a9a30064a6881949b6b0dd46da4ad199e62b4467a54db87a6175aa6bc6c3070e1bc2a69ccf30c362ce2a68c275014a023c22b8029006600841e294c5034a068c09480ed298f077c06654c3820e138aa5cc61f166152de0f18128a91f493c9cfc5d726bf0f4c22b4af9873a2be2927c3f108ad40ce9c9855b100a21a43774195832a439a57cc6d70e11265e1e98ac29133083c10085d88c7700d422b4195803209a421c8997273e22640ca8ae7250a457c31d903315f24e2c74ec6b71d39454e35b88a1a6be4e4a31dc8a1249e4e2c41587f128c6130c31d948f0b72454aa47cad506f231e2a31d42d159d457ea0894088c771afc32d863b22be4b0641683812581457e26185b50d7e18eca31882aa2a713841eb85d69e870e1c6264ad18c4632420cac4390e1e50840ca837d06ea454c5738af715d6130c5688f430e124d6435a86d70da62ba456f8af121fe0c0c2da915a9e87130c1ae8381073a2b7c18186bd064a1b8c42787ef0ffe138c9ad90ff1e852b4670784570b722b0e1e285d68c6f03b425e4195a8425024573870f04f209d489b8269087249fc0ca8acf15a218dc36a86d7159a2b0c87f915f220918de89b8269087218dc384839d158644144278829291e18e4a5b8ad48c6f09a421c864f1c1e18dc22b85b910560f4442886b3220a0c2c561419586f231cc0ca948f0c6e18e463c864f296f16bca5b4195898620ac41787f1100a0652a1dcccf28763302a5bc6d30c021c241ce824a9e8704347a14899a73e265c00c8898a8230df41ba8af6a8132b6c1bc8c7ea50b504493f4195a6b60654271489984d24a1421c8ae7114249fc44c8adb0c2e2b4a44cc37918ee31cc44c85b30986065431c940909c552b60e98592a95316e4a11549186ea367aa3ac38128c720cc1808364a8671afc32a86eea85f092c2fd539f8032265c9cf846f08ae0f141e985d708ae008413c827504520aaca0ec0ef05f94e7e389870b08724e7c9e0d41d229a493c93f93c10d4650b61bc8c72a73f44dc385845707a64e7aa12c39b068d4e7e80694230e264e7aa11c6cd0bed508681988a0a83b454c57c94110d464fc61be93f0a8230df49fcc37515e94fc61ba8aea95f30df41ba8af8a73f40cc9cf53e1a16a410c2c790b6a7a7194c32d8e10a7832b3c3518ad89473043c0868a38a73f33cc67b8ceb199a336464886550ab6128487d53938986524227bc4e109ee10942c85391806e0c4c9b8c4d50d654d8628c81470a714d2e88491e6a68b31fc9a0cb270c5231aa998c61f15614cbe26a815127314c6e087810d1455462602c8228932f00648c4899695db0dd457691fd0b6618e41be882f15d62ba491ac80521fd47f61be8aeea313115c1e2829d0d3611f24cbc01908ae0f141e985d704f2006422b8021045210e400c913708ae00a41e88033004204ac38882ab08de023c13a809d019a1c544cb4fcfa2123c724cbc2ab013a265c0e6949b037e0d9435585191f9e454c1ba837d15d650ec5744fcfa29a41dc1bc8acf28762b324cbc2692312072c1cf839b06a63f3c4cb51c781c648d24cbd077238e47f41bc899715b547f66648ce923fa2b4a8c4c27904ea09a409781c506ca52f4386830106a646247e7cfcf15cd47f60e9855b20a13f3e819837522a63f3c2d9863906fa20ac57b937115bd3f3e577810f1f9d46268c49076a38f0de45685189a49e0de456d8ac3070e0c926e8c37523112dae6ec8dd10c262daa576c37d15d946261be8af71fdf2b9430e8aee943b1ff440949d195a6265e30e8ac892ff00841144899913231ba487c7fd26b522666398c7726b616cc9c888028033006444c4909969e184c6a648f586ea354a00cc08f088e029400c81a50346153426c88f50556080402a8fee91eb05d416180eb0516493400f81df025105d601380c9051500668e380a5088e023c21c827504f24e8c09681a30a9a041c07f8169097e1aa435686b106ca07048fe801900ce01a40948175069248fc1d686010e16242447a890f06ea25fc4cb9409277d265e4cb948f131d243e50e918913a123d6496890f11ea518c9df51fd806e3dc402a82aaa38f111c04791fd014a06940d1854d01fe1c5498d801f238e046c1459329819607ca98dcfef0252077c013820124960aaa8fec0a504ea))) (q (ReplayFast.packedGroup 6 0xdd48a9548f8032454ca4783751b46006430f8b5ea9cf0c2c1b5548f8032538c8a9c7fb291e00646598cab0032187c596503baa22465ca9540198e1a006255fcabf158d376e10d821916292b1e81d8ac6957f0dd41be8abe97af31e41bb8bd69b6b092c30040198e221c5400c4ae18b7e2b8200cc7fb003210e46ed95331b6a53ac6ed953322a6539aa99cccd19ea454c66c4ddb9bb633da00cc711003154c612585fc9b1f0dd46c740198e2a0062a93c3752a4d54be02c8402aa5b53e422b4fef9fde31d2a95c65b0d7e1bba00cc0190ff6523ea47845507a6525aa94ccf10c22325aa47c7fb291d4dee1819077908a4dea00cc0190ff641daa93c37b181141de21c8c0b20ee53c41ba837b17fe454c60454f186ea0dec5fe50779b6241dc7f7915329730ddc5ee4fef86ee2f4a6d8cc7306ee2f42605c82111430dd41bd8c0a90432f7c1bb8c8080331feca7894b9003210e441088a115830dd46e248a19b9a53749c98801103e0dd46c98fef158120864508db10986549c1ba88211b1d549e1ba8dbc9b630dd46d848a18d6e2284a7a83750c3e2d8aa5cd4f10ff60064a5c551399aa187c59954b9887252e46738ca32a4e3342a5cd4b919aa3264a938cc6a9731adca8988a12971544e35b88a1199153c6a8994e129e20dd430f8b70aa4f130c410551399d233f49bfc61f167d20861f184e10fe620843ef882d158211a49ae8213012209a41544a6582162992975c30106d13b6627a8f6a9d3b0ddc63b4d9b84322c8a653c37718d92b2e2b086ee8ff71c345658ed90ff6329ca928ae6994f1c5438884390ff6329c6cf8ec504d2366c6d18da51d3a4d72653c4390ff60dd46578cb5195632a40968ec50a9a329c13486b126ba0d94416838125d524662ee85d907f24dfa3fdd5271db22b2c48c95252a262afc1ba952689ef20643fd87f50d8213042b084f6aa4f3b6456589192a4a544c5635525a7f23b142a686ad0d6244fc1b285db059a11c41fc8287034652dc013949aaa471abc89f55218616547e36d834892331c5448c52fb81d60bdc06581ea9233246476c92fb0e225476604951586f631fa97dc9191db24bec3888c3d06f633d297dc91908724bec0968ec50e22153413486b126ba0d94416838110ce0dd466e8cc323ce33f297dc71106ea339a569c37515a5246676c891925f6530e1ba951ca5f74bec48c951315964fe476c843926962afc762854d04d212fc358935d06ca20ac16687f1050e007c01394b72936530c0d0534b86f6300297dc37512333b6448c8abd97b20ddc63d49199db2246438a8c77190231d40968ec50a9a31c443e84bf0d521ab42b0860525f617e463c4919aa262b2c76c843912321c541bb8bdf178654545e9812d070e21349a58bce923324641bb8abca2ab039c34e4abd8616235c5ef8abd025a3b141b28bcf04d20e041cd935d281a20b48aa886723ce2f4a48cc30b27f22b4c48c8ec506ca0b341cd8287281a007ca5bc09b034652dc0d255179e8631eaa8ad10517852afe1bd8abe95972b2c7624ac7957a0ddc563483987a220e2a7cc035004253e2a88c5b50cb618ca81dc3792a212b2e76c903b2a2a2b2ca87c3751da70dec5fc4acb9db2543c7698ebf1596068c0d28177025154561be8ed920760dfc5e6503baa263b64a818ebf04d210e4a8b903b2a2a54761bd8c04aa2b0dec5fb8c012a2a2afa81dc12d2075545ea898ed92a063afc13483750872545c1bb8bd8aa2f0ddc5ea8bcb157a54561f1935d034a20ac2a681070fe212fc27255139db20de41be951186fe2f1aa87c03308a1540e7698451006a53e61e983c513f5524e02880a89fdf08645b749d1a9263fbc4e8549386f20df4a31d00318ed3fbe1ba8fee8f4b1e9431c4a2b86ea28aaa1dc3c508a14fe626c854ca79f024415553c18936118a76cc0191db14a8636c85f6a4ff0c2c9ee4f439e8633da81dcc6d18ee31c463d83e326ba130481d5235879611428a6c6b106c9006600c914d226e1c4438a927f08ae0f4491a527fa4fe1c3400c91ef06d20c2c91f83ad05e61a7293fc01906cd48d62978367038a4f3c1b451ef88de1a6c153514d80323b12855d4f91269227e855837d06de227a855c89b06e623ea84dc4bd29893b9636a86b2959b18a43088bac953b074c0e78a9c938f24f456680a515be115c1e985d7138d2aae3888536938f24f456680a515be5314a498aeb097a03b40d149bb9dca271c55589ba9cef180c73b4ee59ce638743038e7a95db046401b4aeb814a09e4a868adf298a1a6c84d4adf89de0692566cacd07ea2b7ca49829f0bb92b7e49e8acd15d609e45768adf27f210e4a04951118fa336c56c81d328752bae13c808f00525434881852b15d52bb604780292a1a440c28f8aebaa063b9256fc279011e00a4a86910307ea13c413a870d0e22545429b81172a1d2b3656687150e26544a566d42115be09e4047893d00525434881826908722bac8558aed229a42ec950935d06f2518c4179235159942ae13c808f127a00a4a86910315d6508421c870b27812b7e13c808f127a00a4a86910304ea44dc28f851d0a363b945758313265e0d941c095150daa1464097915f24fe0dd41be8adf06060c92772c08f006e048c7724aeb84f209d449e870d0e225434a1095150a6e09d413c951508ae09d40148269011e10e41e983c509e2) (q (ReplayFast.packedGroup 6 0x241288ac0232ab93316aab8362994f55a4aac4c53a25617ea0cac37503292bce016953c91af235c1bb88fe925b03b48c148c38d6e1af435c8d3a8dcf14bc251c4a30a3a128c38588c307ea128c38884b5273a0fec1f98af30b0655ac6628cb7102e1b1c27484ef28f25564aa586e721c1128e461939d07f60fcc57984a30e1a45bc26486d50a3e552caad9559194e24b25eac43b1b61205e24f84a11905128e57988c307f60fcc1fa911522de132428f955b09463fbc40b8fe68947539425186d9225a556240bcbcb0936205c67a8cfd19a233bc2ad94b8902f521c2c8881710a2314c3088bd4a90f20842ad8db0a73f33dc2ad8ccca2df230c1fa8537023a45bca2181a4a22b0c2c88a84c90dba552ca9e511591860fd4a8685369187230c38588c30e1a2bcc8768ca7aaca188c7f34bcb994e2f2a87cc6bd0d76311a7f3cbc906ee31aa70bcbcf06ee31c264fccc1199e2984a438c4e93f7445427848c39186132c453893d09e24dfc09089fa9913188c3068cee9187230c579851d0e224e7cab58cb72a9a12d46628c9f1912128487984351e9d327e65b8c9f192233dc6668cbf1c2e1b0426290f30b22109c7f38816998b32dca488cc50d9a44dc7274cc59942333c6798c93087643e265bccb719a6155c6625491998232846678cf319f633b42ab94b8a1f7194c87d8cb78ac2156c65b4c899906321ca918c88a73f1c449cf914b08f6026c25e48c39186147caad85d7099213c409094912adb031c2c3888aaad7331c65c8c9919b2337c66d93cb88764f2a588cb2706ee2c42ab4c0c9050d559e1ad83430dbd55965ed837718f9558e68b83652ac307040d0555f9a2a188c3128b289a2b2cec3148c92918714dc08e88c295e72bcc68a939d8996553c2a84d15a73a1c2c1ba8af307f60fcc9ce8d152abe132436a954b032a556caac555f9a2a14daaaec36506ce0234aab52bb811a0d9a68ac375273a2bcc1fa83fb07e6047428f94092a4e51e43868d1525760c2c1ce955911320d8aaadc0bb018607cca2b5559aa7a555e1888313006d53ae2df821095e74e74a7584cb114e24f42bf84f10aa2046408e812115e61bfc75fd15706ce030475f81f3034553aea7584f1023a4e7438585370daa552ca9e95538d5e175aa75d39d0e16549c9ce92ef0e1a1324aa9940906ea345268bc1a1034a03940f94d159a2a1af4a754d159a2e344468a8d211a3e548e24f9522aa1b04740d2953d22de007c05554eb86f6530ca8694eb17f9548e21d9522aaa7554c9ce555588ae11eaaa9c4cd0e1a115c8a5847b287f03a425e4af3888e1be437f943f15e6455aaa8c3d5006d4e769ce84cb0aa224f4aa784f10242229c9bf89fb8b12140caa5953d0d5e27eaaa7c3f52875553628e8582aa970c442df86b2aa8f10ec351539da73a2282a91c5572a0243faa6cc6c129b1385e24f849b1c2d4e76a1083f507ae5024a6194f10ab60dd41bd8bf717ea10ec24d8463273a1642a75c43b17ed43e624d90f8a2931adc2ad91490dc5369e2b08da6a97310ec81d54918d5a16fc2de8aed09e150862eb95230bb9504689585fca6ff032c0e491569c9f16e49bf469fa49e479c34f8e4ea79713142b393cb0a8150261bd837517fd4dfea5485fd05a61a0a34fc6530c661a7c3785331820e07340d052ef86160e741b251ef86160e741b151478d9a04b476284470a9a21f480686ad25dd444ea928ee08ff31fe44005051809e029a563c71119e900a6014949108a500a68a38ac700521c448894ac7a0a22b1c8f752c184f20da28f7c0292985451ea4894eb00320fd4014952d298a5082828c0292841392e82390530dda4142014c711005139162ad8e44938f086c10c8b188053524422980291c9600648a389c723de50240528adf2989451e0148e4b21db52e463f4e4b9c9643b4563d491158e53141e28456958f00649cf8ac6a22b047429b50ed8052549a74ec6db0b8a1aca725c029282133862b3855b1c95332e674924f19c100a6a48802908a52f5635b8c7919ae332c52e855b03aa47a231dd14722f100a638694910c7600a2575d37f19d12aae2df85d680530064a488029155602949cf8adf08fa2b1e57591ee95570064a489331155618748764aaba73e42ea014c0192662524438a8029011e2b1ca96954715562f5441095452206181435b85b325822f5a555d137222a1a5422b83d107a613c408e8aab17aa18149508bd697ab3a745ea52c1a58211c456f52c1a6f200a489b808f087213c408c803707a6552432786750c664b048ab5549aa7a1aac3008db510fa0b441b35547861654f2aa2c0a107ee11f2a9ec36906ca0b341434ac7a6622b1aa86c6e3109e0dec3ff8bff17fa43fc5fd5331a922114ca9e85cd003252441be93312a82543405289c7261a0aa2aa0c3752a81550e30e8b5caa831874a9fc37b17e94cc61ba9330aa7b0064a488375273e2d9ca9dc6291b054e7e1fa939e9c93159c72455398d5e0d8aa9bc217167d54d636c86b2aa6708545d1552b86160e641b155118db622b2a48c93d0031523e265941f80b2015427847fba70e460200cc0190ff65244657524f8cb654448cb941e8ff71c443fd515386161b443594ae195c20a1a6cbc6ab0bf91fee38680190ff610e4a47871522a6365c6d28d990ab6114c927903b1b3953ae88a939ea49f16e492785d6a2a7) (ReplayFast.packedGroup 6 0x1a7c5f1871118511a7e34f837518351a7e3bb85250d3d306e30d8b108d3f3b843bb869f18562ff460285b30a3a2fe460d8be106163122615c61b06f62c4260dc4c309ba156c3618c1b10c621141808c4898530dd4ab24bed86ee30a25f1d50118f91eae1bd8c728eef4ecc3d5869f17c61c2c34f85830f563b843bb871117da0e041b2830106ea369c1bd8be117f6301c5fe8c050d86311a5f6c70b0d3e160c3d58ee10eee1c441ba95012986369c2d986530dea218c4328829114209a41b4830106f62f845fd8bfd0d86131441947778eee2f8e18586d10a5630aa3bbccb70e222f8c1c0836506ce0c04188828705860b3c5f68f430eee0e1c81f4bed97da31cc63d8c4118fa31c4623c5b318361314a274be3996e1c4455e8be306ee1dda5f6c6c10d86311a3bbc5b317a22f0c5ed8bcf0d861ddc78e4be38b6631cc6208c7d18e21b0c8b987778ca613144318829108a1ddc45047ab88d644fc34f8ccb0616556c188870b0b061c442358ee1193e1eac1c0836722ae0b0c06080cb03e612f40d1917506a24f84839837b076a0e1c5f1904f09422fb23d5cc9f1dc21a7c665830b06021c441ba95011b4e530c32986f510ca1eac1bd8be117f6293c3619160a0e7369c6ed90729b4f156c6d34c9f9dc2332caad830b0e161a7c2c18711196e327c1c0836722ae0b0c16780c1097a545c87d8387178640fe85e8c4e993f1c2c34f8ccb157a3b84189830b02b2556c3888c9f157a160c06580bf097a1a0c87d8377179240fc5ed50bd8ca60b9485e50fb98fa31ac81fc4a121f5327e65b8583181e327c1a890c6993f0b541a89451193d3b863858c0a9c7b068468b80cb0382455a71cd2c71141332e66586e50fe5332e34f95632a7a00d401884eb09b522862d986348d8f0dd46e9469f8e161a7c36386cf09a215443f984510626008461d851d0a4a04a2363d5251dc11a7e385869f0d9e482c09684d10afa15542a886c7088e1fcc18595570142303cab793f703451fcea1e953c8d3f1c2ca92870b2a9a1ac4a9e801f09961364a5b836507020da41348027097e11ac2a784390032451c70784bd29360684083903f0d3e153c083843926ba20ac3f884e32a1e55a234fcccb1c72138c3f987ed105a442434f88a09c7338f49278e38a07f49d4a61903e9dc33b842a75571888e555aab7c11b01420692ab5cbdf276e2f3aab4ccb5195e493c656554d8a9a54969bf8588aa47085c51e550186f6301a579caf32a7a0da41b2801f004e00c41669441073e033426594b698933124a9e5487803e00c409454619072115a413c8270c65508603480cca76711ac89f539d991a0dd46c1534ba73a4eca89fd13f269631da9d9d53f18d54e761ba93b2a70353c46d85167a9862af289fc37722cd44365fb837b18d930aea9e8369006230aa64cc3cf084530ae01a84db2881306661383771b652b860d081a3009e04a2373c2d32955128e2eb8059044511ae23584a30dce1c44570939d0aaa30aa570c6e708d61c2ca9184a318324dfc5708c989fcf4434371446ba70211aa772c4d31dc91fe63fc90fe904354042a0446b904211aa5e5c4d30d65208689f8fef179644fc6d88711227e20842ad8c2b8d8e30aa5e5cfe7227e2f2a7f3d13f09463fbc6d8945b181a3f9a9d9c377179145c61ee849b22e247da9cfc56128654e0638586e6a6df30ec975c0530349461e262855722a144fe373837b06ea1c446038bf50c4e2c52889c49f0d25329e32994d6875301641d483fe99333134358855108a200841e2954c989b0da49d9836495c3128c1858ae09893007c0189486986305ec9b74c2ba8420fe48b79524963330ac5ff82e9163130ae17282e316c9306e32986c30ddd303e1d6915695c30da41b282cd15c11b9e251846b0dce303a60cd1130a9d305e2689410981f548c5f5d497271e15425f4c10d22c91fd6169824a8eef09a4975446b8dce11ac251913f17d21ddc6518c95196633445f38cf48eef11ac37384a3227e2fa45f58db117963f9c26183dd0eee47dc21d87f528c23132606c4c307ba126c3bb91f708761fbc9cf938097d711ac251945a97d332646458c4919ba32a48c38cc688d744fc373818b194e2fa41bd846b185630f460d8c1317cf130c60c477787ba126c607446b86ea0dec5f58c1717ce303435e83dd09361b8c42788550fba1fbc40c846b09ce16442cc8043021a06c43bb4beb86ea0dec5fb8beb0d7a1b8c42787ef23ee0f745fa4beb89862f8c5f58c1987ba126c21d8c0f89c2118c3ef87f297d30dec6188c19181e2fa4612918787ba1af48c391f6a27f0c2c89f550da6d2118a61dc1a1034a039405548918296224260acc150c2230ea570cae1050e52e600f803507fd44fea91913f0bb14f6e2dc93daa54f5434308861316e9329e251950e8dcf329c373857b2972548c95385d8aab30dd46c0554da54e176aa92d5230bae17641f891412ab143b6a9390ecaa1b379c3148b94a39b02848e654b9804202841fc9554a9230c441b14ca78dce128ca1083f107f2329ca9185d9227e1ac4355950d07f20fc4a4884732971548e35785bf2a7954362688551275e52e60d291270345329e1b28367222a0c4465354918d660d8422b84790116555c06380c925cd521e0949562a8b72f341bb8c6ea6ff030c9bf539daa4a153a8b7c08b011e02eca2d4195832a))))) (q (q (q (ReplayFast.packedGroup 6 0x421412f8f18931f070c0d048ff834605dc0d248f9832a00da47acc8913dd2386a948cfc916f07cc0cf459591ce16ec325808f0bae17641e28059043e16543368671049a1c4447a844f0d2e0a9c45b8099006e033426c854d0afa4b8c0e381c3297e068435981152acd22de4708375133a22dc309898e91eb1a5ca4648e191f20db447f45958b76176410f85d700b2192c1e283d711ea023c21c864f11ce23842258bdf0e2e2cac34285950192032c01b854d0aaa162436786b3061e301c607950906ea308436186ef10c61f741b788371a81308668e860f1685303ea77837516e2183c6eb4c0786ea36fc6e1860f16c92cae2dd86cd0cf2532c359803701fa52fc0d2854d03864d522cac8f50b76192c2eb85d900b2087c4708717078a2f7c225808f0872193c47386852236032406582a7006e02442a685550b121b3c359830f297e0734a7e8c07181e30846208595093e2cac3078c9c9883205440987dd2212119ca6b8c4498430db46324c0f98fa2c9c3078c78980f33c459f860f19f523861e2844f2966523416488e0980b45c46ca4be19b2636e46d191711b151e3e0fe878e97af31d46358c7318da31bc2ad917091eb239c38a871317c2542447a862517ad2f865f094fb0c4a40145934be198ca0db463e4bdf811e1aa426c80370192532c3424bd786ea2f361b78b4e97870dd45b64af384ba099c77c48e78b7609f432388e71d8a0d9c16a87071587072497348e791ce16ec13e864b1586113a55ecca10936324a482d4e119f9239e2dd827d0c8e0294a4682c90d2e238617e80eb0345151e262854691af36ec1ba8cd291ab135c228485f8c2e187c58f485786f624123f9c6d90bf11eae1ba8bf48eb70dd4a9f471f80b6239a352c35b06851a7e06080bf075918ce2d986328abb187430f8617170512be2b384ae8ab30b1c1d6453d8e2a005a27cc6db0bf1138e30f8b6c895f131427c430787c60c1a1edc6c10d8634ba192c39f06c90c1e1f08de48223130c2628e36803312bc0664017a766327c00b94c3157a005e192907300320f6c00b9541061604446d884e3178e2f7c5e183870ab61c12088c4dd09e616cc18583010eb62f1c5e888d911aa2f0c3f991050d7a0754427885510ae20a442288190f76164c2cc85550aba156429e86330c9e4d641c0870d077255941748fee802f006419283db20e60c2c18380170d3e53c48f2855b06ea044438f469f86f6005e1838019064a0f6c839830b03161a7c5ef801717991a7e00c832507b60c1c83983010f5616cc60586b706ee31bc261948307c231aa1edcc0707b50c9642f8019061641cc19286a50d3e43e42d983010f56385c26290768d3f1a7c5e846a58d4a217e19290730b66006418594f106f6217a352c307064a41cc2d9801906160c040c5945b1816005c87c87ab06ee130c63886a509ee31aa192c01907b61ac4aa6854d0aa2301408e830b11ae15fc45390730d560c041bd837517f623845f08a4f15e604d475f83810649235e00c86b12a9a00641ed86b10a9a1544602811d0afe229c839830b06221abc35588d715e63afc91a87072a9218145eb4c078a3e556c185831306221ac449e85510af615f471e8c0f02420324060803703e6111c05581a2980b13c40d284711de12fe636c86b31153170c45447fb8ace1fea00cc019193d2f961f784f097c71b644564bd986ea0dec58a485f90be1314770837517c1217e1ba8bfa8ff7213488487fa8fe72f3c5e6851f14991d6e1bb870d18d6188cab244e386ee400a00cc01920e6138c2ad8731a70e1c1635b885e8d3f2f3c5e18557098a441442688550fee20648a8859322da293200bcbc7002e0e1c5e1401980321a7c36e870509921fca382c69f2702366c268812d06ca54f42a8857d003e009c01a8451296e503234fc4e30d3e41cc1b2838106f61adc1ba873117f51a7e5ec84e30dd60d941c0869f179e2f349de93312ad51a7e1b2838106ee385c5f18c6e8033138c375869f00321d6ca7840198d3e1c1434f84e30dd60064a78469f89c61bac34f8db10eb71d6c096469f97b2138c3758db100331a7c626937f0a9e006438b47058e0a53c25ecc7051b612c8ea6e8cd08eb715f4626470586ca132c49e954d0e0a1fca38fcbf917ca442c78e44e3a0e60c1c271861f06f62cfa271c61f164511ae610837b19690f9618186c310650f6e18386b106160c4caa6854d0aa2482c2be8c0f019203046208c4908a2008461d80ab02ee068a183cc0708d645a42358c0706ee0c1a184c37518950c1e1bd8c76822330145fe8be10b66130c770401797a22f6446c88d5178e2f0c26185b30d7a4414427885510ae1fbc42288190f7618748fb84e3060e0c241f183db07ca1c7c00b87e70eb604440ea83b90b2616642ae855901c6129c16e87c88f570ddc3d550738d3e41cc1bb869f2a2941cea938bdca07f1ef439f4fef81c61a3c15a91929dc31af49bd4c07980e0dd434f846b0e1a4f0a603cee10e1a4a6c1bd8617180d3b8634f951c95e7132c579855126f255c26d3c0b9101a15b26cdc0312a7936661ba8cda999702840d34c9fa8123fba624c4472ade555a620c1f315c11a7e34f94091881311e1ba8d9898831a7c7f74c2b86061b244194c29a7761bca60dcc1b06f654da60dcd9b17bd2f8e9de9331276d1dde45091970de91a7e235913f0e22) (ReplayFast.packedGroup 6 0x17f432786750496033444585550afa2d64624890506da2f825acc40b1aca36946dd8d8d180a371a024c71500912c860648686840b1adc371840b109e21342aa87ef22124ccc3788c7923ee35fc3148b6281571adc371840b109a1554884933313650126024828d187a014c05583f52886039c34e864f0dde16ec5ee85d92966088c265820522591ad65ae83751651081621c828d040a43b435a83d701221b8c427884d0fba44243788b21070a2d4e1b7934096432d4c31486131ab1215e01e807881570124146805307ae4ebc42b80e701560bdc1f880c91642088c1468c39040a43b435b92a70dc6213c3f791f706ee0dc46a3485780920a3461e869d00a64ebc5ee86ef01560fc442b820518120a34029822303fe080c9d7864f187230fc6188353133a2d62618c5390a5e30c46864c3f87ae1adc371884f109a1fbc88486f10702304c1a989b3254e26748fb8b629813107c0458c08987314bc27d933296b30dc45ac4b5b969a2d6c1c18b7096a711a45a94b419abe2d045a1425584aa3baca67905a984b31bc1b78d42983b0d245f8c1030d652c5606080bf07551c7e0ca886e840b0a34605404980a6012461e820501ce02ac17b83f507e2032416482c5058e1c5438f47ab962a18a45f8471f883e2c8411182030f5614bc60983530e3e13ec5e48c159ada43825e4c42b250513ee27d8c248f571eac5e44c138a5e224429c4b218116176448c86ad0d5e14e408a81a102e20412232c6dd26e108160248c3d0d3a193c38a820508724ebc23894a529661764265805307ae088c10181ff225a2c8435a846506a6267458b8bf18c222c72232cb2129421192590cb151825119604886e3109e21343ee91090e3e102c3788c8908ca2fc258acc390c2a2c8238fcc15187d0816024871f187a1c5434e805301162f7437780ab07ea0fc41028c1d1d420d4c4ce8b1306da2c52612c5032259307634e841f0e2a30262ec89190d5a1a9c5a493610a5d2f762dd864b240e1762102c64f00a60f5c60485d90446481c1028203169214bc99986dd0d6612fc64e8bdd0d6e4a9c371840b109e1fbc60e91f71849302635685bd0b76107c5a48ca097e730241b68bf299130e141b78bc690df0c344374c3d80a649ea60fc50b09fe1aca60ec55b09c230725eecc3d18722fcc5ee8c1f0b6a1afc18294828ddf0304343425584aa3222024c049053e175437793af2a9e16562ca86469363160c2658cfe91170ffc1e18ca090df0c3c01b46ef80920a7c96682a1043e0264052805301161bbc1f9888b2206032443788e18d0e1a72445c71511c214dc38a811d096e057c38a8cff0a96108c0c5869d1aae30c44ce81a103be05c49458fe10686222c6b089b11abe51dc7fc908b1e46430404492009ac342a484a8ffd2056484c86348e18a3e13bc25b88e10d39357e1c3838f169d23864708d169aaf0b4c12646ef80920a8438a821f013202949c786ef0a5d347e35b8fe699ff15442c146ef896e1bba170c2bf05c11bbe377869c969349a4470c0cb0d0d1bd61ba8c968ddf193c02983ff0786450c1eb888b0dde152c65083a71d420d4c18a925d0d6a142c37a88e10dc62f8463990af2116430c7918ff3218202240dd920091c3213c42687ef221226cc3788bd718f20dbc8fb8d468deb431c2058c7317c11bbe327855508161bbc4708e031cc618545d546ef8dde1bd435f8d73070a3752205c6b7081523864708b4896d701849844b499ac20dbc65148e190d22064716488b98820dd447044658ac2355c2328d5e80931c5475f869b1b2a14dc75f82f31c8e0fcc02980990116132402485d90d4e16fc4458037083e14640a780cc8093155472384f31d7e0bcc6ca936d014a2d2427785010a0a140c1ad85d90d5e16fc1268349074e3bc464e804919fe2dac68f865b071e353267fccff18e50126860906b218a422c7e48f230bc209640248fba99ff1adc371884d10aa442440c8f1d23020e145338d011a0e33fc0ea8e58931f263c68b4ef1a12e41d486d8f2f21c63f4412c85e5007a3eea75fc0a5169202646d84e679aa60e3c6914d9b9a6a366c7fc4e5989361662723cd951c7b1c5429c4e178ac2391a6cac0990116385c15282f31b2a047471b88bb80b622ea71bc0cd03be06826e0cdc10cb636fa716c59109363f9270bcd950a52026414e80a5169236c625b869c9b37399c716843b1cb1365602980a507fe16f42ec4d1f9a3e196c68e4d6da1c61bb48624c8186de320212ac26104aa3be25a4d36d1692341634b82a496930b3c44c828a968f1b7426a830f0d6526ce3788d050ddd26c65a3855b169122ee45d89b10c2626ca592cbcd06da0dd45924bcd979a2c9a5f0cbe11b8935ae3088b28993b32745e08e210c2a39fa64ecc9d1acb0dd464b8629167d355659e8d1386ea2dba682d4d7070a341c2ad8d049a1b1b748c24cf1814a11e2669c6b10689328629c939b0a5d2f866228be0993b37846eb86111b1929be1c18a6e9533155c54c4c89a10a533c78c4c7f80ae04a2633cc7f06ea0db46334c7fa9ee31fa63ccd43071e344a639c387070a3432625c153273131266b28d6b1ac235b48b88d5c988b36e42ad8dc4988335546404c0f8da2303a610c0fd01fe1aca1edc6b707b5303e187834496572cac603c0ff03492f7e0e1858896571acc07e81a483c7078ca63499d95e6)) (q (ReplayFast.packedGroup 6 0x555c4eb4bd189a60f525e5c30b1a192f1615482ab0bb60bcc2df85bb05152c8636e8bca9367045492f494785520aac179828a92830db45e247ab92823b6c4a38eaa81571c540558c0a829f0dbc6b140ab81561eac44494e50b720f5c1fa83fb18d2128c9038223004e00b45ea954f1366132c0a749b3a1da005c4d9837722f221348848d43070a0dbc8c08bd30ab62f424d9d179109e005c59089b297ab19b432347aba1da2fd43d54b219642459c886837b17a92fd687685bb01562fd45fbc3f50bad2fd65fa92f496431f745fb8b210fba0dbc63693c118d52fde6a08d49278234fa5fac0ab07f616ec2ec9207187e191c265864f08162f8e2aa854c9367215440c8bf717ea2ffc24d85910aaa156c49e8bfc93631b649b8497783822c540f948e9811a0da2055c0ab21d921de43b88af00ea23a2484c08f18b10ea62c3820583920d92055cc0b040a005c484888929ca16e41d483f107f231a42518223004e00b40ff897718a6193c29783d70db22f8c2fe850f015525dea7283a911120fe411181ff005a009c2518c6907e216e4a968c171ac1242610287ab8f56005c1bb89088f571eac4bb89b0911721bc6af4205911616ec5ee85d90bae525c25183f908da112c11192070d3a07fc327866d1a8a0e041b18c9d07020f5c8bc86b7081621348848205182626ca102d179109e1fbc10291f7254d351668f8c0a9a870dd45e24b5386de3512445cd43002e222c1ba836d06ee2f12445c88b00922d4c44494e50b720fc41fc822303fe314c34c847929ca22241fc822303fe16e434b8c40982f1aa460b4d6197c614ba620c5fb0fe649d25a9cd43002e24265a98908981b1a6c23c488b9a86005c024950311164e3c0d181cd181a152c2aa8c0b22f2215440c8593193d30361ba836d181a327a445cd430752540c00b8049188245e442a8819271e068c0e6888b0a96155420585931b81222e4458c409abf1344a4f4c538fe6314a6a7d2690a9d351e16182c90c8d350e6a185bb0d2e1a6c2ec8647239a481a6a1c5bb0d2e525c9c443a991120ea4a724c95817e12da5eec5bb0bb22f74644c0590bad31d658a92fc987f481c61f42059afe18a41024c73808e3e1a144c2010511128e3578203094531a6018935298b71ff42a24c59878a00da5f3ce4317ce39aa624c0f5027930fe2dd864b29f2113a5f3ce831c4238d45f38e5c981b316c62e8c57181a31625a4c3d1089d2aae1a48345038a055a024c715009217749048aab169216562dd859496932aac150821f013202940288b490092222404585d70d5a16f4278811911c12aae0288aaa9877362c1ba8c9494e329c41ba8a58987302fc2c54c31868a05cc1a64c09829634349cb8c0585a209325ebc2d50d0d2d265eb805116922aae0248aab04452e5e27a92ca972b35dc1c18d3c96931c545ca85bb0b7e2e5c04f80a501162d245d588f891c300dc25b80c911c12d260528b950b762e5c2df809f01320124444808b17ae0a84297841f08aa1a9c3568c0526c212dc5a4869c980b55b401b4bd7809217725e6c4d502092eae26c8ba788a215425d0c57d0a992e5e2de8b958092175a590c36f18e9222e5eb836f1a8634fc6a48d471a9e2f9c6a040498116014c024871511160fd41f98b21169a2e5400b8c3d288619b48aa4b95a9ca0a7c1b44b4d8d56532caab4b2191160fcc1fa80490e2a014c0458b21002e510c2dd80bd017e555c5a6844f17b92d36265854d189a52842c44b218092239c04c888b07e60fd438a805301162d3414f82a11b620da45909556969b0124473809911160fd438a85d90d5e12dc1b4829d04ea23824e9c119020a06840b895629117012438a93af111653944e9829f002e2c5e336938893a716e4a7293af0e2a014c9668017014a026410f82a107fe4e3c6d883c324fe19d41b4824b1b2d26c63d58b1692ef184c608488b80921c544458017275e014c5ee488b814a1c5404c84b70092014c05283ff0e2a16f42ec82a1053e25dc01a88e70d3a355c1b4805307fe0f1c9d785510d56014c1ff83c7078632744ce888a92ef0d4c185925d06620d8a0efc39b03be05240e5488b87ae14bc44581a1020e48c428c855512ee45e4205884f0fde139c5ca865b172d222e29c852f039a05c428c8555111625de5c28b9917562e848b88b90911745e420588551032164c5d2865b174d08165b2855b16c5012638a804881571adc8bc884d22121bc41c0834d01560812024c05311160fd427780491875053e5f189b126e9012644584e909de0fcc1fa80490b7253940298099053e0a842ca8db12a9e053a482c6db10de1aca0a7d4e5053e16e42ca82a1043e02642ef808b0cea12dc4828977006e38dc066835b0a6e06a40a7898f0db214642a88105034217cc18781c113a62d345accc731ccd2d3685790c3218a3c8c84582b1011211fc4ce80e3086e1d224e9cd3d1d0638d472e843b1ff12416a7282a1013219d4327829f0b72165410f808b120a14dc0ca8e36920b022c4e986d90a3e00dc06686b306b6053c18794bf0aa2092c0e68905015626745e64905874e366c7f28b4d120a31a25a6d1050c522d32482c85510320dbc72c8ca49117012429786d90b72274ca7280530116222c1118031040607fc99684fd0bf9222e02494e50a5e1b642dc89d300a6022c0528099043e0ffc9c783c30bee) (q (ReplayFast.packedGroup 6 0x3bfaa04c32d11053d2606280c3075527a6768808f13d13d16768808d1e1e008c017801b1e66557477fc35f12e5287e0468f0f011e3d147a585f70c62170450f49e39da20234787808f1e8a0314061870b0e261c4496f92e124d23d2c7a4854f13c53bbe7778eff27ef282430488d093d3153c7a489e89dff3b440468f0f011e3d1406280c30e161c4c38892e124d2153c7a586491e92278e31889e29ddf2324062801b005a093477f825904523bba9f0c03500660c52996c5b926594f0614e8368a77b04749e353bb84fa4ede1898368a767023404792cca4230fec90853b184fa131c9cdc2a901ce02a29c3c1c323b14e0616a8646a6ff47fc41d4cd599aa32ca95ec0f5037604f266ac3e3194528560c58a14847f07e412b823e97a72ccc66a821717a530b602c92bd0805271e4e395331859496692c8feea6f711bc07484b8a6f30dd453d53718e6601da9b0c4732001285606b8fef08ba28529acc0eb0555365606e8d94a6a708047465341883e146299dc5c10c8d4cde13e8283044d4cc604c82aaa65b459c30053158a0249d2984c3d10a92115a539c37514e545662049158a5fb19dc2fb52b3803e4aca5e2cbc5006d4286225854ea1131b4c33b85f89f1f21bca884009a13e428484480091f1d4b2e06d80df01c63b8a0edc58f03b54b2602e80db055e02e2963c4ff295546fe8cb8261237d4ab6265830b2a350c862ad8320a2b345142609158a54f1314a364bd58b822f5294dc0ff0a99375e336933c9a9b0af41204cd38d52334a68ecdd71a9a0e3c68e4ec7891e3b1a941c0d100f543d60d780e10ea5428e167828aa13b43d484e85e1214543d62f285e321e949ee34192c90d0926ee4dd925ba4b649ec5d8860b175949ee3028617176d496e309861f0c4a39b2739c6211ce548cea4280cca32f00fc8cb523184ce01fa914c03f00f1488e16a8682a433076c3bd879ea427096c6c5520b8076024a8f2c0f90279477e6108122a3b703e40c24f499e9214fc7a251bfa4460bb28d4c2b32351465e1308076a30b00ec03c5181817e12e28bac10302b945b600e916ca2e7071c0ad5171810e02147ba516d806610028b4cf611ea23d4c7ac92291eb52c2615782f08f871f0c3a34af1961228cc0ea8af0a2cf081c165824aa2c3345c8abc1bf034145561e58422a2a31f342099147801e00541165115892212142c8510d892219aa885c44b0aa143ee07d8158a1f30b4c128495581b6255403d50c388fe129a85ec5c3083617f2854c6ad2946154283bd44f0de541ce2e085f88ad715ac05c504d889a152a746c05912111f5e23793b08e570194aae428185623a32138c6c30e5645ca137c28104ea005a0bfc0e324b5002631882b5091611740048291000e0014220826f0f2a1f5a004c45d052218c415a80e30916002404b873f0f1a1ef4138817f088540ae02e9232915f023404582a3115d401601e80f7031a0364801c185134e01e27fec3cb226e4f9c2e084229ff3023416580cc9fdf121c1e084109fcf03dc0d581849fab06ec956484b923e4d0c4254fd18c8240327e4c5bb0c8d0d5e38583569f8f036c03d4fb18b82264279fcf3f06993e1e32084509e7f0e043824ef181b2075c8ef80789d7f1abc35383489ccf13d46bb4e6386164daa396c72d22f13966034806700ca1b6c05586af0699395e4c8827d2a71391e34b82aa9c7b17cc6ab4e3789023f52716c2b51f8d365e0da8fb082c305846cb4e21814a11ea562c3751589011606a80449c2f034c79f416981f605a24c3c061130d15a602f85689b830b0490c4dbb80be46fa6d8c1af2675366e07493149b2f06b46244d958866010403c4d8b8f0e1ce403b8005047935de0b28fd5085a44bc423801300064cda6b9c085259512b6256866d08a135b602b9143024935962e1912a9ac7015c1ff4d6184ea0d9a6a2c2c92831350e060868299c3032c3414bff8116023c23d4bfd811e15425fac15106912f164378464916f022c05d80c3116d2bb635486ab02092b7e04680c3018a4b9c88a4a678b7a0fcc2eb49d38d5e1a9c1a349a78ed61cd247fc5f10d65238626184e491770e14533417583920eaa055c6db0bf9016eaab89a6809302ac0248bff00b622ec1fa8bc5043e088423d808f08fa175c34d86ad0b7a16ec15384f102ea2bb245dc3f508fa175c35781a311fe476c1b2405b80b62ffc444804915bd016e38a81950156012402d88bb178a087c5ff89af0442440c2788119006e16f42eb48bb8e2a2ffc4d788bb11c126bea3c811d2ab52386055804907e634341fd80370232069202dc71517fe02ac5fa830b11d2343402d85dd0bae08842de8195134d016e0558d0d17ea0c2c47488e70e2a2ffc1f983fb00b6269c01280bd11c1269e88189d3006d016e5ff83fb07e602ac5fa88e70e2a012417a869b17fa3384063805b135e0d6c0f9954f134e41347c1845d209d34362df821f0bb12ff6185955d073650325fac0ab11ce012445d8d0d0bba2fd42eb8221054e16f45fe4d0d815622ec5ff804907e60fec68682a717fb09d45fe4d0d85e62ff65fe955c99c304740d24c9da0ba17e4336867505152ffe5ff8e3c98db338470b8e5697eb08842eb86af0b7a23a45fa4b95972a378262cc375196530fe0e0819e982704540d24c0ba82a0a2c06082cf1b612ffe02488fe97fb0eb40e081a297eb) (ReplayFast.packedGroup 6 0x67a452c08f01163e24466900f032e3dea0cfc8b5011622e40cf88a4917322d4015801b117122961ba88a4919b023c0458f891f5d225e1bd889691930fd45ff48b9a8ae048a45ac8b50012231445a88b906ea266a45cc0090c4a0dd445c48c59256189445848b5818602ec38a81f2915722ac4628625140d22ae466800890ef229c015801b0251002600488f2906b023c0458478904f10ec41385408527030c0478d4e801320d40048293005e44ac292955a852700bc004912b0a4a00bc004912b0a3a02ec06288d1052521c615c8dba852720d400d802b024a221443880bb018607c4016829328f6088a149c08b011a0a8c4648877052622d2438c0c3017607c40468f811f6621c445281d511552326046808b05463a9475388e923363a1a149c29305223ef241ac71311e51c9e35586af0bed05ae97086488047411c0b28ff28013002406280bb11e6008c468947a804720d401180bb018a0bdc132826700ba023c045808100360234016822302d6418c834901120ce3e2c82f824d06660cb424383c1085e03442ef8fe920ca104c0d982b90e4d008e011883591720dd445840238e16008a0b5c0c50176006c016816a8047030c06283ad2576008a0b5c2f7044605aa011c937011e153c01180c301760314919825f11920eb4047808d106a404c83f907b0a7e25944c28383128920d601180c301760314919825f119251541d68fe100ba023c0458081106a406c80c8f731fbe405c244842f01a213d415c87271fdd20d606280c3075a099c12f8023017648cc41a908711a31c4417e48c9818a030c1d6808d2102426441a901c82d7097c133826520b1002646880090e222024a2c400991ca24e40b588d30e2603149d9868122de00b4062824d017612ec00488c9141e264c4f889bd05d2127c7904009801225347834009811a254c047909d0116178c2f080092031254e4a985e30bc241f24a9d0ad0bca420a4a6c5e51e95239606280bb11ca0bf40b588d111ca1a5c4fa48e5a8f6006c016822311d22392468c8d11273031405d82fd0e2223ce49883751341234ea3f8a2091a3234c479947b018a00b412980c30036088c1d6870b11a20d4c12a48f391a605ac062802d04960314061808d2992232c369888291d3022c04689e911d23a3c1478e9491d30a441498ee891a7022c04692bb054e237a465c6ab1d3522d6045808d1eb63d5c1478f5c844f3d5c2e88f6282d702340b588b523de22d411389390e164fda45ac227018a030c46588b5142e25ac1d58993070a031400d802d049a23241148efb04b23bb245ac8cb044e23a42f2894d0c120314061802d0756093446988b511e63bea4a6c0c5018600b45058969075626341c2824d1df5232e0b58809811a4b920b5c22711d20314061816b101217944a68953141a232c1d692ba9197031406183af1195254e047808d0c91253606280c3011a1a1c47886af11060dac49cc99306da25aa404c0c5005a094c061808d1dea3b2c404868711e21abc4418efb06d620d61af895912720e1c4ba4809818a00b4129808f1e0202344b88f070bc21924506416b818a00b4129808f011a1bac0b588091dea3c044b88f07090e0f042f082bb0cd62804506883525e647445078619082505ae0b588098bca20220b5c16b10131c2c509416b818a00b41298ecb018600ac4048ebb02aa253407b8ea902d63be24a6c02b01860314016825310123aec0ae84f328aa0d74765808f1e02254c3838f050a7e06dc4a64953818a00b4129880912a63aea404c0c5005a094c0478f010782121c0458e911d96023477a86eb00c6030c04080f90366202478287071df60ae41af895b09e625cc2c2853b03121dcc3b787d90172111406a80d70c5e3bdc99a8f0292e7166c2cf8f031dae035c0c78fd692b7023477a8ecb1df60d7c017801b12b6181c2138a09139a3bf428e840292b702341b3895a929b023c78083c1090e3b2c017801b03121db43b991d10fb22532404cecb0366023c78083c1090e00bc00d84f50a7e15cc405880923a21f4c4a6c411087e109c22c84011df923c6047808d0c95232ea2a80c5005a094c046862f0d0e232c47889710bca253450b838f12d525c677a86311e0d23c678686311e71232e062802d04a6023c79a8ec31e024274191894c844f089c46580c50186023497348af831e0762113c8cb11e2089c4574953811a0d9ca2a49378e26023c0619268915f0314047808d005a1c44970942e844f031406180bb011e022c00d808d005a539c389871125be4b8493482fd054e089c4578f0d1e2a3c5c376893691e7006c0168229011a0e144c6890311e622e249bc01b005a08a40468a0b12ea234c49b88f3843223ca478c8cb144a24c4504801b011a00b447894e712e6234411482191dda23ce764835f1dcd23c6504801b005a254c95d897311a208a41c782191dd9232e386870b143e282242cc85924aa3e72457c08b011a0a8c47988af0c36280c478826b12d122be46588af04d622d2479c8f3143609ac4b84a1fa89a28824f4ce931dce0a5c78449e38da6170497e48e99dde278c79389e911d21b4c50f87071e8923a64f48eff17fa3b440468f0f0186162c36c88e912e63d241af8f3291d3031401688e90d5e0c2ca984eff818a030c04686a90d5a1ac450f85fd1dfe1c1ca044eff9da202347878f3306d6)))) (q (q (ReplayFast.packedGroup 6 0x27d602e89f510353a3e0758f5501de3da4067803f00ba021c2f98f6d057610dc8dd881b15aa3d440d88e8f0bbe084c399873b2366208c7538f590be63db413284370d1618ac81782269d4f07ec15b8257047928860778f6908fe12042418f671eca28847b54ea58a2644aa4f8ce8701d63d540778f69019e03044f88f591d4e3a941264ea7819e3a1c0778f6901d63d544f88f5901823aa47b28ea704993aa60758f551d0e05940d6808700ba03bc7b480cf017e10b46bb84f5245213cc7b587330e7a1cdc40d87eb1a5a0aec7b08f6d25861c1c34492450b113a9e0678e8701de3da40758f5513e23d64104820b006a25cc2114ea588fe12042418f671eca3dac288915493e3021c0b281ad056e095c75b91bb24820c7c24184851ec227c47b54e9b82be059474ac1551ea13a4e157828f24fa47d2748c7c514de44448808f650bbe10bc20b4e8f8a263daa716c4832239373e0e487070c824ae26d2c6db067217b43594d759ebe46e47ab4d718c5e0a2a6b3c011047934ee216859b1ed134de0d782b3103534b604382b90f9134760b78f5e9a3302c405a848108fe120c2428f651ece3dac7b6808f22aa35145098f5c9a170ac415b8f5d24a23d6a684c7070b361622683c0b1016a5014075848108fe120c2428f5d1eca3d9c7b58f6d1426455262acf5f06663d625ffd25d27bd2ff67af83331ea12fbe0e38156972b50147438ab704c200fc56a4b5984ca00fc8054b35a5c63b62580c35d075d2b7616381c10e492b5606e807a9573038c34884aa956f10b47434a9586663d7a53eceaf1ead29be1968f5e94d701843a9822d0fb200542224a69810e46f2532c25b1d0d291e7b189ed88da50ea412c1c31ed5125605685e304ba3f643c587b9104a18c424a8f66904b0e0434685e304ba0ac4967866309221bac7b581c9148e07f47ad82cd104a27b41204a478d1a178c12e82b11f4208f48f0879d06ee0bc2412c78b104a1c143164a39810a3d4a519c2b100c208b43a8919303ee07f4407828d1eb619948a7862f06c254f247ec5e3143e23f224ac25d035202d424a8493144e50144fa8f54944f01a434685e304ba0ac49f58f5b1fb21e2c8d987b90e661994317923508da3d8c99f8e86892b02d47b484951eca289c1e5868d2272115c22c862f094e4b3c40787e8944f3da424a8f65079601a42f180b5035200241588f53035606cc0db8f551ea23dac289854922aa05c40ab815b003a0c7c48282410b821e2c85487eb08b205fa512cf690bbe0ac450f800905ae1d24240848509063d947b68f6b00d2284c7aa80f125c63d844d48f511443144c93a4a1f800200348cf4a138bbe01a42f98f59056209740048a1326923da47438437141e286e044847f0e91285e3838f46942717cc7ac825d0562177c16786751eb6021c0fe822d22463da423f8a0fa62a3d9a2bcc5791ebd2836a248f5a8f4709847ab44958f4612545068e2c892b1254506c2671d0d12563d182b50d1e038c24a47a388560ad4240879d0f321e8c8e887d10fd64f547d3817f07760f04317845908a23d9a505c1c514134a7c503c1731ebd280e16a8707116a2f5a500c481091e3da47b692e30e0e529425892a88af306a44fa8f5524e205bc080815b1ea606dc0da8f6b1ec2501c060869f074a15e4ab181ee93eb06ac7a949f19e363db24f4c0090d161a347b48f5d058e21224e6d215076a06bc90c49bd8132069a4d0c4c92681266e4a6837106ee31524c9cd1d1aea0e0c69d498d9a6e373c1c18d70930b261468d838f1a9526161c383851a1125d668e8387070a342a4b9c50709fa1aca288c50d0a22462a45dc8bb14de29f245dc8bb14d525c65ac8b9492d7441469b49699a320e3c6a4496591722a524adc5170d652566437939692a71314413494d86ea0dec1b78bee928b3fd4792493986be09ca49bc0dd2526240a495c165027d248e71e85f3006a108a438c08710e124761ba8b34922b2d9c1bc8ab8921b0344a2f490780ae04aa481c45b218523f615f88f384be1d22474c1b3225e1dbc3bd813d26160612472c3751919050e0a1810491bf0d6c9cb48db892246ea469c3c50805233615d93ec919319b483948c58026104212cc8c504be096477548c5a0b6099477c48c194662c040868ad4917722ec53448b99472299456e48ab89460892453c8ab114d22d6357863f110522c61c283871a0d22ae45581d503a22ac2455cb65039e2ada453ca471482074c51348a58b0e0a4c066489d9a5a359c1c18da4912f2c9c6ed8b66910b36141ba8c8e90f314b4292858290ef525c1fe4575803e00d42014009801215d443b802f003625643868ade90ef514c06280c31012230495d457586da0dbc481419f899254d2004c00911561cbc9d9819f11be15d4a2e80168e5f031405d808b011a0bf415345758aea0df444b45758e5e22720cfc009033e231445a9457116a067c00488a5114e2274442857512051cbe1bf88da8aeb21dc453890d10f21b840e78fb506aa15d440488fc8aeb073c43b8f8106ba21dc45386e1018a030c045810b1f520d7c39783ab0aea3eb429948a5917222c40cf88b5001200ac00d808d02462474452860517aa248a45cc8b1033e22d4015801b2766048c452c915113a241c494843b114922c60cf80090dc23eac458891d119214e2458c19f0012187c458419f86fa) (q (ReplayFast.packedGroup 6 0x2abc1bc8b4e804f3a1c79080d902ca236c7b68f3303fe3d5c01f80770e661d7409781a9004e4f8c09e48db9d0e059406c8f210352283c46d8f170002000c01f8dbb1eae0ad415d812f1eba3b647ad4f1780e23c8406c88db1e2d3c867438f211ea2032c7af8f1506663aba790c0cb1e6a0c7c7438f2100e2059403a8f6d1eaa3c540e181ff286e4f8c7b58e3d0bbe3d947ea84f5091a1d9c3e784169e6b032c12581ff1e2a3a1a790ce87035202fc0658f2104ca099c7b58f571ebe3d74757943706660cb4194831f066a3d447b0812f1eaa45747a993e305fa0a6c8db8bd51eb61d7c1af876b1f3a06247b3853b28c13cce065824d1c7a3d94125831f0bbe06a4743842f1e423dac2468a951ea213d47799131027d3c860e381c903863d440978f549e2b09947ab4dc1879a13c247ecf650bbe1082038cf5f141e057c32780cb11fa3d640388f510666092c1288ef5041614249504a0f891e12442458f65141e3daa47ec5e304be0afc0d48dc11ea206fc7aa80d911fa10bc21a8f6526023d8a6e0c2bf035205947aa81c303823d4c7b58f61010a0c8c12091c10f16036c3dc89399b823d72038c1651eaa07047b081c31ed61bb402f80bf019624e406d80711eba0bf4386806f170d3bce27a8416927307047b082c103863dac37684911ea602140d480cb01721d4c3da87b9127219a42ef825128920c7c6cb8f5a927302fc065868922423d74347926d1ed1236e18f80cb0496459c0ff8f5b1eae021c15d812f11b63a1a288c5df289104be74380d90352032c06380c3025e3db4779893904ca3d5c7af81ff1d5e5114288833506520c7c2ef85eb1eca1acc2178f5327c6489ca238767225e3d8c3e7873917fe01e426c80071082104c7b4848727d124e6779812f1eda3a1c06c8f610352032c02e8f15063e46347ab803f21f2092c8b380770bbe17c42f981f71eb61ccc39b918b1eca0ae4696878d201612347b38f6b261218bc49c8f529e2b3a1c06c8f151eae00fc78bd2471ea53c560978f6d1d0e03642888f65085e01fc399875d1e1f489c7a94ef3825e3db474380d91ec206a40658f5d04ce3c2418f91cb0f6e1e841c8921506ba0a347798f5b06be3d4a784ce8704ce3d841da82b301b23abc7ab803f237e0a341478f5b040e444488082871eca177c320900b1ecd04be74380d9025e3d4a783d1bb1e0b459c0438f5a93e303641da8267232a0e52288c0cb0be650da097cf0703523a1c042812f1eca1784247842f0e421d3413281ff1ead04be0e6812f03960214783864f1d0e3c1401a820b03fe081c2888f57084609942fa91bb2316122c4f88f669e0b03e478380cb1d0e1d342458f671e123c12786c68d05e13c261e581a90196031c0048e871d5e0c7ca238f6300b2445c484886f0bda1194895474d81f202140d480cb0e993c1e05f80cb018e3a1c05782bb05820ad47ad8f611eba081ca4d81c51eaa3d447a981651db23c167ab803f04ca491c780c31f04953b668c6839b2829289e02e82bf0bc608b440d800526e112560348009019a4fac15682d1058e3d6c7ac8f5d010e07f476c823d01b653043c584950f7210dc9678f690c62289c7b34b3581ba40aa46dc1c103923d5446d8f6a93e3191c9844027840e3d6c0ff8f57005a009c4f885f313ea2cd47b249f1840e3d6c0ff8f5709e600d4016802708463d9427a8f6b25c61c1c0e489f11e8e34240784eff85763db41578f5d13ea27c25accb590bbe43e277ec1c502b92d660578efd1eba46345ac8f569dfb0abc78149e38566278a77dc2af13c73d74077924882730c7c031848101ba278c39987370f8a46cc09c81731ea224ec7ac832d28923d8477d8f5a927710bc12f85e51275278e21680dd02be48c403f92291eba097c7ab8f5903fe46341998efd1ea104e60af84811d0e03742ef897d1ec610b40318409108248e420b83bb001e001c0098f6709e601e4399873d0eba1da48d987eb1e0205cc7a884f51dfe3dac09c881b1e0a129c25584590b1a1144a5889e30a7616247a981c903120e347b04f058d163db478d8f6126560ae47ac8f03a2ce3d6a780c31f1dfe3d44199832f1eb23d8412f8d4c9dff057c09d81ad02f63d5277ec0dd058a10ac004806702be120418f832d066a0ca41268f610bbe06e44be8f631dfa3d5c91487330f8a1d74420801302753bf60dc8bff00b2088c079829b10e23d6a77dc1b91a593bde38a8dfe9deb092c01881589ddf03ac9304eed88fe0efc2204ee9886a3b9e20f83c31ec53b6600485e324e63db276bc35f03113b2e7b6868f090a038c2ef82ad09e63b2c7a8805f03723b447ac82cb1eb650e440786690dda3a3a768c1b900be0c8c49987c923ba478400882429267002c00689329d97106c97f4ec9810e07f453294c09d870ab416282c71eb23d840fe83231d77090c3b194709d531a3c8e34ea79eda123c2488f651d1f14047b542e189160b824face8703f6084c2f98f650bbe033c01f842f04ca01ec80587330e6a1cec7b3878d13ea1dfc3d08f5d055e0a3c9eb821d05de18bc1138691078a3da4236845093eb03bc7b489f5090212147b285f31ed927d60758f5501de3da406780bf0eba1f1401f85df010e3a3c7b28fbb108213cc00989f501660ae415d8f611eda17ac2f88ea71ea2059427a813b1ed60c7c78d4ea7867e05745f8c10117e1) (ReplayFast.packedGroup 6 0xa1c4eb924b1eae4f643418681007e095c7b587030b1e38f408184d91ea2115c0b28f67244a269c7ce4e3d8bbe02dc05786b326423d94216900b1fc63d9c22c94a49a173d6415b8f5b057a3d8450680330056009400e9557057e3db401880270c7e342c7b58e2d09aa4e4428a81049c5b1c1c6e784d90b15342e7ac82b71eb60afc7b686411ece18bc15e8f61141a3d4c1ae82b11eba00ac0128f711eaa2abc7b480b7016603cc2c7853f1f3a1dcc3ec8811088a110c2b683c128162c4e279902f1ec928367ac82b11eba009c01582ad1d0e0af47b080251ee23d545578f69056e3d6c15f8f6d016e02bc0198031051618fc1d2937d061e11943838a0d0cee3dac08184231ea2399c7b24aaf804e342a513cefb056e3d62506c7030c7e1aca1abc32f055a0d5c2a149f18c7a50a24dbc1b11c5924e615f84f50bce3aea491c485091e122c7b48f651ece023c42448f38dd63d540d6831f01763d74013816501e23d7c1968f6113c627c2005c1b90e6e017c1188d2d1eb61ccc3e2800b0026206c15e8f591d0e51242ef85f310823d92474c1b900be08c40b2869911d21ccc39b87c50eba24ac09d84f30016004c11c8f6d12463d9424088411a5a177c50648e984621d2621b80788d3306e402f82310002001c001803f02763d5c3b391c5288a1f3c2ef88411eca17cc7b68239890a0b043e441a984b63f1a0c8c2c90199031e0b891d880e30c8c4db8d4c804f3a1c0138071086e3da2013c0711ed2009c23f8f6709063dac06393151ec9009e0138e86829b13cc8954027947208e47aa80711ed208c40a680271eb206a412f8aaf0e923dac15e8f61038a289c7a88f5327c601fc39c819111d112b63f584a4854714247a8423980e23da4118814d004e3d640d481c11d0e3d4c7b08085057a23ca118c0dd1d0d053674385df018e3d940138f590352053420f938307863d9c7b180890082097c815414d804e3d6415e823904623d8451389390299031e0138f59018e3d440e28f61057a01c47b481bf1eaa0384743842d09020a8c12f871a8547009c2f28f588413109496e40c780e23da424080271eb206a40638f5501c2082427a8f6b03923d847a993e3057a0c8c0428dbb02ca3a1a104c0711ed2031c7aa848101c235dc74340c780e23da424080271eb2070c0e08e871ea63dac7b080dd09ea2172038ce87004e3d6412f80c701b23d540df81c11ea23d4c7b0832300e208247d18765225e00148cc87390546177c6a64071818e03647aa80db1eba02fc0388f6d0b5208ae34c84bc818f12b40138f5904be06a40638f650bca10bc8a882bd1ec2289c1158939a34201fa063c0271eb2097c5578f6b095a06a449c8f670112031c5138f611f8647845898f5106571424895803306563d7a589c2bd0646470411d85df0022490c2104a27838207147aa81651ea1031e49c8f670112009c7ac825f155e3dac25681a9018e030c5138f6d1626487c91280771ec63d5c01c8005205e0f0c88b86d909fa177c2f486b3045a5304aab82b71eba50547ad4b138112009c7ac8061035202fc39987390e6e1da4a13877b1f860ac47b08f5d0382071434c8f551ea23d4c25e93e30a7e16340c4836d03b924e61e580271eb2097c557938324ea10742ef89391ec6010421a807b0e6646cc7ec8f5b162650a25a7d44105152c4e2e086410bf124e693a938308da325491a851b0b8221da256c0271eb2097c05f80b1141e3db45578f6b091a12247b28f67079624e421a93831ec611b464a84ad097124e65078f6d01622abc7b5848d1eca24e439984891ece0f2c03d803900823d8c93a846d27923252557c0271eb206a40e381c903863d445578f60927346cc3b4875d016e009c7ac89390bbe3f6411e82411eb607dc0088b131ea20c8c7b081c103923d547b58847091213cc93a8f66962706a406581c71ea63dac2448f670796190451fc28b08ae0d7497649398eba02c40138f59035228fc7b089391ed6071c0e18f51155f3a647aa4a3f838207140e48f551ea24f8c7b58847091213cc8aa8f669273122446dd3831ecd209606d8e86845706a40e281c91ea24f8c1158f6a8e9b0ad478642a380fa10d42178f63222e3d92104c1bf1ea246dc7a9414d838207147aa8f0f1ea1009e7438027019605340af80711eda3d7c19982511dea17c4963414d829a009c0df8f5501b201740e38f6b1ea607147b08f21035202fc06580770e661cec39b878d0f420824125916703ee07fc7ad8f571d1234b41368f5d0922120c14682fb1eda1a647b44209952a009a0a6c0270196031c061803f00823d5c7b181ff049a092c36d833d029a2ffa097ca6f1ec1009e1048f6d1ea23a1c0388027025d08267a880cb0412092c7998e3d063e3d9474381651eaa070c0e08f5327c63dac7b0874d1fa9082674382a31eaa082441242a3804e3d42104c1ff1eae00fc1038f5b010e082479081a9017e3d540e08f5306d63d841af82b905464c8c7b4843701ba120c81542a39eb63d5c7ae82a3051e2c4a3a6c75f0ece474c3e7874d03ee07fc1038f571eb609b4146828f22ba3d723a6c24d1c7a177c7b2848d085e3bca097cf5503823d840e18f6b1ea6032c097824d04963ccc2ef831f1eda46dc24882c10eca1d3440780db127104be7aa81c11ec23d4c79080cb018e030c10482071eb60dac1af8a3f03c6))) (q (ReplayFast.packedGroup 6 0x1847a98085020204bc07982571eca0d040a8913d075e3dac1ae81b723623e721a0c2571eca09047b6848b087229ac0158025004e033406781731ec2269c7ac8f53020604bc07980330846177c71e92b91ed5095e1208f6d134e3d642f38e66848329ac0158025004e033406781731ec2269c7ac80611ea602140818101025e00cc28a82410c5e095c7b38e99068212cc359863f116a3d6c18f815103fa494c3c191e123a61f4c3e48273030235c21a0c515004e05cc7b0834107593a660138101020605cc7b0824104ae3d9c28a85df2642399c7b242578c7a190412b86b284831454535802b004a009c06680cf02e63d844d38f5902060404097803317ae1a0c2ef93210d123d947338f6713e2114422c84b11e363da418f84810856129c94482409ccf29ac0158025004e033406781731ec2269c7ac8f53025e03cc2438e3d1ed6282c0d58f55280a2adc38d8e86941702148e0831f141538f60308085036e470405c831f0ede0ebc1ae8f9c8a2b29ac0158025004e033406781731ec2269c7ac80611ea602140818101025e03cc01980310dd61c0c38386b31ed606dc28a8f67091214fc05c87510ea61dbc40691990fb23e742b9835d09e635c414592bf1eb535c631785c1088a108c1e08f6494d7269c4adc5171eb1145631e89f086ff0cbc7af42578e060d04441417384ae1dbc0b981e91ea606d41c089a71eb202140818101025e00c4013837f0bbe4c847b285170f1e3d6c4fa85150c5e19047b58f67091a14fc535478f836a04bc079803303fa0d7c5348fd90312121c3c1853b1ece474c22b862f04e5145e12f8e868a2b27d431f86410d66154428a437f8056009401380cd04ae1dbc0b981e91ea606d41c089a71eb2040c08080f3006600c4259837f1ece256c4fa84571eb614ec76b437f806605cc28b82f11eca07a47a98085025e06d44d38f5900c20404081802b004a009c06684b30ea61f643a88795070203cc01883c10f1e27d47ad81fd1fae0dfc136478f80c2009c31784450a761454359863f0f1d145638085150b15145e0b981e91ea6021409781b5134e3d6403080330202040c0158025004e033425987530fb2095c3b7838101e600c47b58d711ece14fc7ce835f1eb627d431f862f0d6611141e08f650a2e108a6b8cf5312b627c62a6845692b7018431786410f1f1e3c7ad44b389663dac24684891eca3d9c3cfc42313e2256a259c02705e23d942408f690966121c7b344b39c7a12c42598451294a19bc35985150b110bc6289842284af05cc0f48f53036a269c7ac8061010a040c080812f006602e46b88f6b04ae120423f8f651ece144c990915484af00cc080810302e63d4c0da8085025e269c7ac806103d202e40158025004e03346b88f6b0f3e1e1c1c080311ed250149168f551eba3a1c1da825b05e21a2412b8f65090e3d9c71e85df1fb23d6c32089f49c7b1a04342863d0e021aca6b8c48d1eca095e990841e83d30094015802703d105ce012802b004e05cc0f4c0cf019905ce7b68f53036a269c7ac8061010a04bc0f487930f9247440b984f30a123d947c8842f1d0d05ce7a98085025e06d44d38f5900c21e4c3a8880f006605cc7b582570bce0cde2118f6484af1bb4097910d0c5e095a0b9c7930066108c7b28f5f066e05cc8b94337934e3d642f380611ea6021409781b50ea246641c0810302020074018831f066e1e5c12191c10d663d6c0fc8a65297a3d5c7ae85bb266e50523c9c1010922123c2458f6b1eca3d9c89e915483d33db44d38f5900c200cc01385df1ae21b6436986db02b6095c0f4848f22563d920f4c62f0bbe3db47a981b5010a04bc3a880b9101e1dbc3bd866b0dda3dac0af81b501e600940158027019a162c2c4853b0b1a07a40c48f55070a077212bcf53036a0e044d38f5900c20404097803113ea3d6c0fe835f0f2609b41468e87141a29a412b8c691ead35c67b68f53036a0e044d38f5900c202140818101025e03cc01980310d6617044fa8f5b03fa0d7c3c982730c623d9c50680b90ede0624513c53b08ad283608080330922123c7b58f65227a44aa3c9c085025e03cc3c991d30ede1d2c0c4848f091614ec7b291371ecd27d61b2828a934f2a544fa45f58bda17d4359472186ba35c22bcc8ff1eda123c2ef8085085e15e4390412f855a00c44d3812f049521667b4940501de3d547ae8e8702ca10bc918412f941a3db40978f6510b2269c05b80f30056009c18f830f1c7a177c2f5867711fe119408184d91ea2162c7b58fd51f721d9c7b387cf0c823bcc7ad842b144e3da271ec9a7055a342e018824c941b269c156803104960b046858f60825f269c506812f061e21644d3803305820ae47b68f5b0be618fc23284229a1729bc4d34a0d934e0ab44fac031049521664d382ad0062216412549d79f3a3d9a42cc9a710b23db4160812e90b3269c1568025005600c401380cd10b20a2c7ad82b91ec209344fa8d7490b300ac1568025134e00cc00e80312aae216412688ff8bd623fa42cc0330056009400e955706ba269c15680f30062009c08184d909aa3d4422b8f531ece275c2ef85f31eca0d9442c92971ed5275e1298687073a52f4a7349a7815e0ab40798033003a00940158031004e3d6415f82bd05620adc7b68f611eba3d6c5578f691ee203347aa8e87141a0d74aab8f531a16) (q (ReplayFast.packedGroup 6 0xc7c0308f5100be00c42f991ed22ce092c7b68f5d1eb60b44346882504ce3d840dc814728720e0c3d08b088af33a1c28a816f063e01847a88033003a00940158031004e197c2bc8165141e3d547b68f1f0bde17a47ac83231ec20b5406683a52722341a32fc16f063e00ac01880270cbe0304133825f1eba1c869248f588cbf092c12f8f588af302c405a85150bbe01847a8812f01e600cc89584f3027a44bc6c58f5902e717cc0b94569864612ce78d8f6087233d849f58f5a86d705947aa416f9d0e05bc7ae836b1ed200cc89584f3083e01847a880f3004e14047b581bb028244bc1c8843d82be0594211d1d91ea90e4641285df00c23d4409792131eb217cc7b68f53092235ca0b7c36b1ed200cc89580250056009c0b780ef03223a9a1b5c03322563a3c1188033225613cc0308f51025e03cc0dd848314724772178c25b0352001411d42e184be287c8e0416f80c23d44079803302de0b1416382c31eb23d847ad912b083e13cc2ef82eb0ec61e5a0b7c0611ea204bc07980250056009c0668849019e03ac7b48e871eaa05940d6813b1b7644bc00087390e91051e04380611ea204bc079802b0062009c0dc81471eba05bc7ac82c5249203ac7438f5502ca0b846dd89231eda17cc12642e1858a09760188f0082df01847a8832303fa051c7ae81b9010e017c09780f300660094015802702de1e443d987c904e60e5c32f8f6d05920334743824181d63d540b285172345051e0a38f5282df47148f0814125321e5a0a3c0611ea206e41c0826901e605bc0c4853b028e3d641208f67226e18bc12e9168848303cc0308f51037205bc0c4812f010e14ec0a38f59064615a47b581fd00be00cc120842309e64774a38843d23d509062ef82e10f2e3db43c38a130f6a0e447aa4147810e04bc0308f510372017c1348241017244bca1c880f006600c40a38f6d05e2177c2f693e71ece1a34318866485e301847a881b9025e03cc0198031084613cc8ee8257863e093a0a3c2d30be6051a120c061006600c41208f1f0be60c3c5e6842284833db4248848b1ed63d9c7fe93e70d5e44f20b7c0611ea206e4043805f025e1db43b791c5017201bc7ac816f05a605ce5078f6c82df01847a880f3006600940158031004e03340a385f31eda1214a028f55225626b4743414784a6108c18f84f328e101be3b887b70f2a1db48f081fd064609b411d82df24ed018609780f3006604040818f53010a05cc120806f1eda0b2416a82cf05a63d747b08f5b1eb220941af8061028e05bc7b282f11ed61e7c7b38f9d091246c20b7c17300de3db41698f5902de0b3c7ad81fd025e0b247ae8a650bca08f20b7c17300de3db41698f5900c23d4c16a8f61059e3d6c1af81fd05923d744128241010a04bc07980330f0647848e9876b0f9209cc0c484870c5e095a0a3c17300de3db41698f59059e3d6c0fe82c91eba209416a8f611ea6040c080812f0bbe4c847b2825d0f1e1e2411e406f82e6051c7ae82c3058a3d6c7ac84b30f0601bc2ef85171fb101be259878302e6051c7ae82c51eb201847a982c71ec20b0c7ad835f03fa04041b58241010a04bc3c9874b0a2a3d942f381f51ebe3a1c06c806f1eaa05bc53645158066107a259cf5302e6051c7ae82c71ec20b0c7ad835f058a3d640fe8241025e03cc01991d30ed609cc0c4862f0c62095e29d84571ecd051e0818101006600c40a38f5904ae3d942fa842302a2093a12bc1471eb2209474382671ebe3d4c0808103025e00c41998579049d051e532882504ae3dac2488e87048201847a98085025e1f248e887512332009c0a38f650bce07d48e08015000a0c7c20c919109e6057c0ad4147804e051c24ac50925b10d060208ee6828f00cc0a3912a84af00cc12b848f1d4a3d9212bc82504823d4c042812f0066009c7528f650bce470418f8a08848305cc0608f53025e009401580ad016a06dc0d581b51ed63d547b092e31ee20b447b68e871eba3d6412d82411eca10bc7634241804e12520b9cf5300660d047b28173036e3a947b541738056009401380cd04ae3d54a0282411eda3bbc7ae868f090a29ac06781731ec2269c7ac8f53010a1454519425784823db45068f530356145412b8f6704823db4535802b004a009c06680cf134e3d640308085025e03cc019803101721d443b7880f096629a43358f5b0c5e28fa28ac3411eca095c7b385df0a124552259cf5303560d047b280330dd612cc2ef841e8967269c7ac80611ea60214097802b004a009c06680cf0ea2203c05c876f06823d9412b8f6704823db453581731ec203cc01991c1063e0ebc1ae81890a76115c31789e90cc90d0612b8f6704823db4535802b004a009c06680cf02e63d844d38f5900c23d4c0428103025e03cc01985e7091e12cc7aa81ab01721d4450591c10f9a08b43b7880f1ed627c418f80150c5e106433585670dd62c040c4425784823db4535802b004a009c06680cf02e63d844d38f5900c23d4c042812f01e600c424582570dd60d047b285e709663d540d580b90ea2282c534876f101e3dac7ad8f9d0e4219aa259c0cf280a2adc7638e86868300cc89582570dd609047b6848b0056009401380cd019e269c7ac80611ea60214080812f09e644f47b581b70a7e02e4406857284af09047b6848b0056009401380cd019e05cc7b089a71eb2) (ReplayFast.packedGroup 6 0xb0c7ad82c71ec203647aa80711a3a090e00a802702ae0554289831f1ed61bb43c28f5280e303647aa82311ed2009c7a8807102be4762038c8251eba0b147ac82c71ec20c8c12f82c91eda178c1618f5b1fb246cc3998787225e02b4038813b09e6000c03e8435205e3d8a11ac2c50a2907d621793d483d3009c0338ff91eb61cec3d087330fa2017400480cd24920b4c1688f5d1eda3d8441282670d1a122c9ab874d071623320a3c1b1284d02c67aa8e8702ca02c405a80b7028e019c7ac81e91ec2097c78d831f234507a605880b500ce06267ac81838a2e49020a3c009004e051c0b7c2c92459051e7aa8e871eba04bc01380cd02de3d640a38f61030623cc2cd831f1eaa0ed4743812f016a009c2c4858709e61b7429d84d127c63d4c495918b0ebe1d943b587b7031249dc1ae8f5b051618fc6af83291ebd060e743812f02ca3c220a3cf551d0e05bc7ac859b004e1c1c09793e31ea6051c1ae8a6f075d05be42189a9063e12ca0a3c707016a16245b984f30a761034423412f85a60b547ac89a91ec1005600a8f5280df190485140258bce299401240618bca00963e69147083100560a38f6500c23d4402f812f010a06cc0b78f5903d23d7411a88250bbe00947b584f5091a1d4c3e78419002a2994116402583063d8401581e9004a08d40b7806115da051c7b2806f090e3d9c50085fc80df07d47b681831ec21c1c01581e91eba01bc0128027104a03340308f510366021402f812f01e600cc00e874b0ed6090c18f83af06ba555c0c481050a76135461c4243810a05bc7ac80611ea206cc0f48f5d104a08d42ef812f14ca47020c1c1e91eba05bc7ac80611ea20c8c0c141e983ea3db40b78f5900c23d440d98085028e3d9409780f3004a00ac01382c903d2033407580ef1d0e3d547b4816509022e5c6dd8f6b063e15a211acf5d00c23d440b78f59046a0c8c7b0831f00de00cc00e80250056009c12b824303ea1bf47b64257828e3d940308f51004e2bb40fa8f6d1eba01bc11a831f02de3d641918f6104ba3dac27a802b004a033441281b3025e021402f82570ea620443a5876b01e600cc1ca86eb0ae614ec29f8f670c82115a1cac0270dde0ebc320835d13ad09760158025019a00cc00e80310e0e52d450183af2aae4e44716836884af01847a8816f1eb208d41918f61063e3d7403781f51eda051c7b28033003a00940158027091a121c0668f6b1ece1c1ca5a864104870ebcaab8882846b3d74037816f1eb2051c7b280611ea200940158027046a120406694051d0e210c7aa42359eba060c7b0882503ea3db40308f51036602140a38f65025e03cc01391dd09e613d411a8f6a830701bc41281f51eda05bc7ac80611ea206cc04281471eca017c0978025005600c401382430e961d4442e825d03061f4c3db84f309ea3d6c1ae8f6b0516033431786411ece0f04222853b18721614375859f072a0ed47aa4243828e3d940308f51004a00ac0138481019a501474389a91ea901be41281f51eda05bc7ac80611ea206cc0a38f65025e03cc019802705aa0b3c7b08f5b06460d7c037825d0312123424384810a763dac7b38f6908ae19ec2cd858683eb05bc7ac80611ea206cc0a38f65025e179c24781f504ae3d7441282431d0e0c8c32f8f6084af07d40a38f6502de3d642f380611ea206cc079802705860b1c7ad8f6103fa3b0c1af8323127213cc42d82431ed61e0c118876b1ed2268c0c441f583d2051c7b2848f02de3d642f380611ea206cc042805f025e1d443a991990f9e090c12b8f5d14ca07d47438015000a106409a919084af01847a8816f1eb2090c1918f61028e3d9424781b3025e021402f87530f9e1d44407874b0ed6095c2f380f30066009c1d683a50dd60d74334866b03121a24317853b1d0e50747b4845724723d9a121c1471eca123c0308f51036604bc042805f0ea61f3c3a8919902de3d642f380f31b7647041218015082601d47434257828e3d94247816f1eb2179c0308f510366021402f812f004a00ac013831f03d21d443a991c123321f3c53282431eba0054916841308563da20b7c03102de095c41284971eb9095e0b7857900621d2416582d1058a3d6c7b08f5d04ae09723a4c16f1a1515e60a38f6500c23d44012802b0062009c247848d09023db47b58f6905a64d1c9168253019a0c3c0828e8709b213544798c3882df00c40b782d10a2b29bc1254183828e3d940308f51010a06cc079812f23ba13d47b58dbb02be017c3a5876b1b62060c7aa818b24d509760a38f6500c23d4404281b301e604bc8ee84f51ed636ec0af805f0e961dac974835f031636c49358f5482df3d840a38f6500c23d44012802b004e05bc16981e904ba12040668f69280a21640778f550e663d74743875d244e059418f8f0884bb01840a3816f05a607a42f585df1ea206cc0428f6500be04bc0798033003a00940158031004e1d443a9881b01721edc3e78733225e09747ea94711ed613cc06688590856104c1e08f670a2a1bac2c584d9120a092a28acd97072e3d6c1ae864120b905be57687270bee1ab4082414780c23d44019814703764adc7b54147828e3d64019802b004a00740308f5102de0c8c7b0812f0a2a177c2bc8e870cbe0c7c01383a52aae041426a912a8cbf0b1c1668f5d1eb6209412d8a68828f3a1c2bc851502de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc7a9402583023da409780251eca01c40f48f5905623a1c12d882500d23d8c02084332056287c04485df11b501a60128f65078608b47ad808d03023da40128f6500d201c4013841f27d603348958f61059e3b2a116c1811ed204bc0128f6500e207a47ac82b11d0e096c412805d010e29a43e485df0e6e3b9c0fec04108662b520c0c12f004a3d94034807103d23d641588e8704b6209402e80270302002406682cf1eb6021c0fe87c914d21cdc2ef933f1dcd07f60c080251eca01a40138009019a0b541514181804a3d940348e8700e207a47ac825b104a009c11682a327d63d6c0c085df222e3d8c02081fd0faa1cdc8f080770262494a0fec0251eca06042ef841f077610841218f671eda009c034822d05464fac7ad8631025e110422c84b703fa3dac0d885ad1ea907f628985a329bd06061218f671eda00947b2802700d208b415193eb1eb618c40f48f5903fa04bc03882b11d0e096c7ec87830f16474c3e987b904e6199434484b908b2110c0c08f52845b090c7b38089004a3d94097806900e207a47ac82b11d0e096c4128027065629a41168390865701c40f48f59056220941218f6701123a1c02e812f004a3d9412d80270bbe445c2108f63008214248c8843d1ea108b6097807103d23d641588e8704b6209402e8015004e08b48e08005063e0c8c8c8865f1ea10a8e7b08027037206f40d78f511ed63d54289828fa246168c43f4243804a3d949c185df03d200947b2807104863d840978f590562209493a84f31da20a8a121c0251eca0f2c097806900e207a47ac8825004e4fac7ad912b2706177c7648509262a3d440dd8f6a825f0a047a880251eca01a40388e87004e283c7b6828f1ed6120c2448f691ece47249c1812f0cea090a147ca0f1eda0a047a880b5004a3d9403888251d6a14047b1828f1ed202c45098420851f3a1c05a80251eca01c40f48f5908fe10cc7b3838b22a90a06012832b1ec9009600a8027051e02d4012828109e60dae503815682630c7c00a802702be04c474a428f9d0e01c441281e91eb20ac412d85e50ae504ce0af8015004e13cc099828e85030094032836b090e12347b382811ed50dae03881e91eb20ac4743825b104a0182140c36b1ed23a1c01391c9050210a469d840c850301c40f48f5905623a1c12d88251d8e3db416785e51eb63f643c591b30f9e1ccc20a8007035100961b58f6900e207a47ac82b11d0e096c4128f511ebe0a042ef80251eda15cc2468f6b016205ec0d29118804b01c40f48f591ea20dac7b482b1104a009c247802509e613d47b5859b13b90a067a8807103d23d641588e8704b6209402e82811eda179c2478025124208b48e0881b000a04d49b842819ea20dac7b4807103d23d641588e8704b6179421789210502486c9008f671ed602c42d183c91eb63f648d98733267e10367b1846d096d0f2634a8e0e86d701c40f48f5905623a1c12d8825085a12042f2871a8597017440d87c920564ac439991e1000a01fc09a823a851f055c7a841e986d60b4c7b6807103d23da434782d71d0e1a741338437170507a61b582cb1eb60b4c7b68071104a3a1c133868d03d23d5c3cd828f0c5e18c43ce8f670e6e27b4135d33f1ec507a6038836b05a63db43468e8704ce0b447b082cb1eb60ab40338825002a07fc0f48e8d1ec610d499f8b83081a1cec1e487a110c20bbc7aa828d04d62d44014853d1e2510365c18bd527062dfc2f08f6487933a1c13389ed1ec610d45c041e983fe01c4743826706d60b2c7ad82d31eda0ab40628067002a3d9c31881e9267e3d8c02c803707860f247b2864d085e2e021b5c067004e0024066428f855e0a3a038c0711eb90d060208433126d0b8623684b8848749b47aa41f5a2ce4634154419186663d5209cc42d15a9032674d8f5480e33a1c00480710bbe10340388009004e178c2f28f6d1eca0b24a1040719d0e01c40338f5904be231c743807100ce3d6412f8191027201947a880c91d0e009c1b5887282731b6c0348067119601941a485fb1eca3a1c09c931f1ed1064603881910192009c1d6870d05f9064674380671eb2097c0348f6500ca07d47a88015004e3d8472c82bd037215cc920848102be3a6c2118f6880e30024743802700e2097c390407183223db40048e87004e0d043338f590bf60afc92680cd1eb601c416380871fb23d848f091b30e6619ac03f815f04863d440dc8323141e0b82335ce87086a3d8c75a8a0f1f863daa333c009004e492232fc15f02a90d060048e87068210362068f588af3462c126434183223db40048e87004e0afc92680cd1eb601c47ec91b30e660d047b2848f0ae50d067438ee91d0e0d0403d4573885e1c6a0c8c009004e06421b5c72506d515a620f83c307963d8c7b3843112050a3e14782ee8a2b0ad43e444b38a0a3daa24bc5091ec9111624084252521104e0d88f54881b009c1ca9248875f05945fe43959d5a03ac7aa80ef1ed20cce7af831f06660cb47a888e91ec10e2e249825b056220942ef8a1b144a3d9a12ec5bb0bb5095e1db8b5c846305c40ab41f581b23d540fa817b1ebd07d61188f69004e036421140719d0e03647aa88251eba08c47b480cf05920b141618f6d1eb23d6c2f1825f1fb21e2c3e780711eca07d41e083bd1ece3d8c236866680e33a1c4128f5d058a3d6412f82c91eda) (ReplayFast.packedGroup 6 0x4c47ad8e8900c23d82098c73b0f421ccc3e8812f1eba02c400080711eca009406791012222177c7b6868d05de21841468f610d3e21f4375862f0cc500160978f5d00023a1c00287a2825f02c400080b5001e3d4401280cf01823a1c01380ef01d6248c7b48f551eda120c09781651ed63d6478d81831ec102c600080b5001e3d4401280cf1d0e0c7c0588f590482000418f80b11eb204c42418f6b092601c47b28025017a03c42808d188263003c7a880251d0e3da4a0280ef1eaa210c7ae40b1863e02d40078f51004a033c74380b11eae04bc7b4940501de3d547ae816527c606a2097c0711eca120c2428f6b1eda17cc9e840b1804a03040388f6503fe05cc1264071801e3d440128481091e12347b49405002b3db40588f6a800b07fc01280c11d0e093400282671eb9001601280c1004e03bc4918f691eda12042f98f64800300040028f59002a01a65378e87231e3c5200ac0051eb2000400a815f1ebe0cb41a84015802a003c038406183f63a4a00ac0051eb228e40078f51004a033c743805d2322000c01f8dbb1eae0c7c0c040059d0e00147ab81f9004a033c28b80150e6646cc11d8061047a003c7a88a3900d2261a030c0051eae07e428b80150e6646cc11d8025019e3a1c02e81311472206a00ac0051eae07e4743803f0a2e003c7a88025019e01dc03d81651ebe3d54a0280eb03fa04e47ae8f631eca0624817911709e6177ca6094031265001628b800f1ea2009405e8e87002a04bc0b28f55280a07a439981fd1ec600143c591e123321f3c030808701123d6c9a98f6680c33a1c012800f1ea205947aa940503fa3d8c067805d0f924a940998f6b1d6a3d9421692af0271001628b8025001e3d44743812f02ca3d54a0281e90e6607f47b18059000a1f8c0758f5d019e08f411d85df026204d40308f650d2215a2002ce8703fa3d8c01280bd017600540fb8005006e04e41e18f6483d33a1c0078f51004a033c02e8a3900d2206a097c00f1ea228e4034812e831300940078f51035a3d54a0281bb1ed63a1c2198eb51ec504be0978f5d0a2e003c7a88025019e3a1c02e881b0f9246445b5873323c20014279807f047a103c47e412f8a2e28e40078f51004a03ac7aa81ad01de3da40678e8700ba206c8c887330006010403f91c31ec610b45894001801e3d4401280cf1d0e3d840dc80011eba03ac7aa81650312003c7a88e87004a00047ae80eb1eaa04bc8c68f571e0e0326743918d1e2900060978e870002098412d82391eae07fc7ac4001804a033c743805d001e3d447b081b900021f248f091c510361ccc097800d1ec603247ac832324824704178824303d2177c036801102720bac7b284f3253903260978e87019200fc7ab818183fe0094060824a819304bc0078f511ec206e4743805d004a033c000881b0e66030400a802723223a6c7aa94051d5e08b47ab400d9d0e01040644001825e3d840078f51004a030405e8015010e0224000800d1eb63d9c0c08f5704023a347b1823901921ccc8d982431d5e3d62121c323047508e601280c11d0e096c1258f58819300940678e87002a009c0fe8077280a03220c0c12f001e3d447b08e8704c206047ac832311650606782812f9ec204bc0c08f58845b3a1c1308025019e10dc03d41a9827646848cb418194720c7c0078f51037200940678e8700ba206c3e48733238a07a40c081a904d63d720f4c00f1ea2009474394051e1e3d520d4c00f1ea206e47438025019e02f405d801503023d747af8329066a06447ab803f04c210dc815419183fe2ffa0c0c0251d0e03ac0c8412f801e3d447b081b9004a033c743812f04be4902097c31f001e3d447b081b9004a033c74381651eaa50140758f5d04b604bc0c08f63205e3d9421682cb0002003498381a8830301040fe843320561ccc00691b3047504be012800f1ea23d8406784f310ba3d4a007c025019e3a1c02e8015004e04bc279800f01de03ac7b48f55045a1f140f481811d360ebc7af8f59065e14247b08f65035e0af42168e9e83d30094510800e830306047ac8e8704be06047ac812f0486052c18f822d23661ebc012800f01d63d540778f69019e3a1c02e81e910ea494c39b8f5b05020d741bf8f61035e353415e8239072e177c40d8f6d0dd61bbc23f86411ecd0a060c08f59045a46cc121831f24a63d6c4038025001e03ac7aa80ef1ed204bc27980cf1d0e50547ab8eb7136a288405982bf1ec23db458a87070dd63dac139c58f0ae1090e007812f004a3a1c1398f59072a1b641214273825e125c11687c5004a003c0778f69025e13cc743842d0902179420b4243845a1f14012800f01de3da409784f301823a1c1ca85df2956143c7b28a2127fd08b6012800f025e3a1c1168f59072a1b6427f918b23da3154116c7331d0e097c0f4c025001e03ac7aa80ef1ed204bc27980cf1d0e14242828f651ed610b424081b100fe01840af82bd1ebe0d5c7b0400f825e125c0f487331eba06047ac82b1025e13cc2f28505001e3daa0f4c015004e07a4503815483d33d740c08f59025e13cc18f84b305623a1c12d8025091a01840d88f55280a2adc09c82f1000e4c743c54061804a033c0304181802a009c5038a9502a9003e24687c5004a033c743805d082e1064216800f280a104c40d412f802a009c1b54025804a0a04038cf5100d3)) (q (ReplayFast.packedGroup 6 0x33d428b8cd919ee03241cb8cf70ae2145c66c85930a1a18ec67a4571992215c4671850d21dd15c628b8cd918f6074c56b836319e6143409745118d721b8a286c71106c633ca1cbc5610ab632fc0968ccc86c72ce43138c9082931b34a5494c929ca0b4c75740c98aaa33dc35b851706c613cc2c18c91029233cc563851719b213cc67b9107200e213442a910909ee32bc26580c8829332441b18149072e188c67a43978a2e13cc2c1853109961624648851719b2128434484f30b0633dc05f8ce1097a154498a916319d652a430c8ce2829332442868cf30a2e0d8c66c8cf70c4633d40a4886909ee14ac657414998f633cc2798cf70a2e33649cf91e7072e33ac7a186cd069e05242c4450d86c61c4467a850d15ae324467a80490c3a338a064cc7b072e03247a1450d8a2e33648838855103252b463d43638a1a1c4467a857114be14343448cbf18f6145c66c8cf7124a249c8bc840b0e0a215416083811e860e1440c8c630b26164488a830b21ea22443dc83630a2219922b8c50d0e2231ec28b8cd903aa47a467a450d997e534c671850d15a115a618586b28a1b33cc67b850d19d650cc43488190a2e33648bf8c908a1b1b3c49485b91c9e106c28694e511121acc63d8059169a47ca2a0c2490d05084612382108a7b49d423a45178e2a33cc59c87130c4a33d228ac6f1107a1a4a25cc4b91cf6196c74044b98ca6195473c44b39cfe3a143288e828047008c7914497a0a63ffc0b28f2e88cb085410b8ce48887192c322843d859e1a12211c4ef066d10662d4923a882b16e4a9a441381d607ca207c05709de450c094440d868e0d241688578879340f47f681651df1094e1688252808f011c1f387c301290ebe01285f8872f32fc63d8c63072b0e148f34391a41a08921c5d1d70c950cce218833286ff0484277955086d712046bb4357835a07621a8c16720090cae07581ea85e30bc41958b8c866f015ca7f8402866b0f3c895433388c217446f14331806200d4a5c891908050cbe6468c8307c63212195cb8905e20f745be432380ae4b4a178c9cb17110bbe46082ef0216043c52e42ef9522042465642eb8ca62282165c48d09ea106215fc48927f90ade0d1804f03410ac602a805103490a8e05d80c303e10a0607f94e884d71d3c5eb836284b70394121c04f015109065c3861f1c1908fe2c98a1d0a8108f632594b3055108ee6368e6a847308e4301860d16f908e65bf8619175908d602380d3031e1d140c2422d84fa0aa20a4c14906165092113c66d1f61087633880cc840f0fdc27841f78b86106c2fb41e98652091c2328bfe835300cc010812283230644085810d15b10646581810919610626047941683073fec7e681631e55060635486b1068d05ce2e38b20827f10eca8692a68267019c0c841318a0245ea097c70d009103261858060817b113432240b7988e32a2058c6cd0a5d01c6024871680c301842a640698b663b82030c2050b1100e613e864a804f112c32540258d5e1a9c1a2401585aa506a007c15f024e1eaa006c0df0a29002e0709302800b014c484400388e2510a000c00b063e00547ac800f1ea200040128003231a3d5c77f8f028007002c18f80151eb2003c7a88e87000a3d540b28001016e00940678f5d01e20ad415780031eda3d6c7b2910116b2177c2f88f6712fa190c523400b801e3d4474380051eaa059401280cf00163d740018f65085e48c439992811ea5002e00a8f590002003c7a8802500163d840068f5b1dfe3d5c0ff8234801b00547ac800d001e3d4474380051eaa059401280cf040e3d4c9238039007e3d5c14d8222801700940778f69002a3d64006800f1ea23a1c0028f5502ca000405b80b3019e0b0434c8f6d00ee1ccc005888c802b3d7c0078f511d0e00147aa8165004a033c00a8f57244a1cd43bf800105623d7415e8f6100c20be414681f9001a00fc10e82bf1eda009c113923f001e3d4474380051eaa059401280cf002a3d5c912873323661d7400082bd1ec202dc059831f06620c9c09f823f1276497427985df066d01860078f511d0e00147aa8165004a033c00a8f57244a1cf43f58001056e3d6c15e8f61057e3db405e8aaf1ed20ac47ae80b7004e1a2417a8f11086e3cc42558f6b0b1a3c6c3838b730b120c9c6af401580020af47b082b11eba0adc7ad82bf1eda009405e8aaf1ed200340078f511d0e00147aa8165019e0304013829b04020be41438f530cde0eb421b831f00fe4684913400d92b600147aa8001004a02ec743802700d23d8415989e31eba3da419980c8800b000401280eb1eba0acc7b082af1eb60ad47b682b11eb202dc0078f511d0e000c7b280050e663a4427984f5142e3daa002c02501d63d740018f6500020acc7b082b11eb22e546ba400380020acc7b082af1eb60ad47b682b11eb229bc8884001804a02f400080711eca001400194051a32120c7474005825e3d74743825b000a3d62001c001025e0094078800d1ece3d540388f65001e3d4474380611eb2000c399875d236649d49c184f30bbe359c423400d801e3d4424584890029000e7aa80611eb2003c7a88e8702ca04bc0128f5d016200040388f65019e01dc00680031ec6445c81785df09e6484c897884680c302c401280c114fa003c7a88e8702ca04bc7ae80b1004a033c0608027232e1ccc39d878d0f42) (q (ReplayFast.packedGroup 6 0x2ef632184f09773315c30e8c60972f36a430e8d7c972b159c9a644e3972a185c3708b9709c50ebe36d82c705920eba5cbc37527852e565ca879a8cfb19f40664b958c4a1b849e1837516cd2e261bc837d18ed2e1607d834896e719ac5554b6b86ea310a469ccf1298a01644694b5989a62bea5a8c09f080106564269109109e20a400d8f1d0aaa1534762854f0d6209a421c8365189a4d740e082b7032a1e1259cc65b0ab6159c6f74b21814a068a138c1350ace09c2589d167188124de8b6893695fb35741b98afc961f0dec6084b098c26381a384c105040e23e2369c6d30cee1c22582cb051612117422d8f92961343342308f96960b3e6486e845f219d2c0e7f88feb04c23af2580c1c50a312bfe15282a90507039c17e4195832a0a0a4d4c195135124de0ca893691d30654474492b832a24aa494c19512511ede0ca87b69267065449949ad832a26b2321c1950c85045e0ca81168f9b06543e64145832a0512441c19511050e5e0ca8396871706541c5437f832a0dfa0c4c19503110cc60ca833083d306540f44281832a0a02454c19511512bee0ca8bf8843b065410e4aed832a4722002c19500092b960ca8e8c82df06540b74015832a00524acc19512b124160ca890495bf06549bb48a5832a229256cc19527212b5e0ca8cc495a306549a34acd832a35120f1c19503c5016e0ca805a92130654484488b832a222a00cc19500312b2e0ca955695930654aae4919832a2462456c19511592b1e0ca949a956f0654a0c4ab3832a4faa557c19528192a560ca8f70952306549254a85832a4d5253ec19526e529be0ca934894db06549714a6b832a48b2066c195019929a60ca910294cb1c34385898c94bf171c77249919416264251fca3f148f2b941be8c6a947f0dd41bc8ac8947348d42a94a3583aa2a12519c0a50551289630f860516fd288624f90dc943f1c4c2984a1d84fa54e401c4a1b832a51a4226955c942f45342a84a138d621542183cdeb060e382a01bc1951252413401b4a0f94161aca506c3130245282e0ca91d6941319dc7d84a0784f2029450383c707a211ea503c195180e00da501c1951d8a153413c8928940303ac87444f9848e13e24f8c0fb02ad27a65f8815693c70ef41f349dd8a76113a4ebc1d50b2d275605282aa815b02b403c49cf89de31fa141c6b112520a0c1b449cb80ae4baa4e3c27d271a0d9c357830b039248fc4c84609938e182473786211c25182630a86091c15271e5c28bb30c0e2ee2373c6af0d561ac42fe86e70e4d26d61668790935b552c9c849a9984213b432149a78b7e07fc2ec49a388ba20ea4cdc9c717a5230665b88c1198d26364c6855d13aa38243148bb0931b263470e8e73177926364e789d50c362e124c3d4e508052616a838c6a92cb36241ba8c9292b7020c0448f7a8a9315245a448cd8b1e233249dc48f082d19a624282b50d1e19a23c4c6bb0f1124e623f845d094a47c404b4937a20613c2499cb2117891ec60da8d9706be1ec43b5818692571acc494c4d909ae00da3dbc6ad0f6d138e6e584e31bb921c6242868f095506e60dc88708cf316ec221c6790885249e0288228924b05e4491c4ef024d23f62e4827b0c8d23ce13e82a691d3023475c48db810a495a466c47f01c2051c94348c7817e12f2460ccdf0ace32e245cce491cbd22d62ad85571be922be014937491430b349c0410f832228d40878a6091231214754488d9cfe39dc7424883874e555c626487f8b8225ca03bc03d01b2059c03b487d85f242d243dc087055e1f2225cc0ef097912ce25c84b290eb1aac35785f890e70c3c92f486f8d7e156c379485b90b6323c3148b3690bb2bec3098ab290b7184c6b548598ce20aaa424c8b912ca2c140848cb4825700cc010812a90870544082483d907a187ca9d483daa862d9a33cc679267920960c082d10ae11f36062886f0f99203e8a189068f9b1b748da89588f8703449a747b995fe187458747b7820a22a23d9c381068d1ebe7428bc105d237823d1c6af08190af686290af0d1e432215cc2bd057241e23cfcaa114f2074c51a479d870a1c123cdcdcb06ea33923cbc50502591e4e4c2898c8f231aac3588b4e8f1f040477e478b8d5e1aac358944120ba428c2fc47898d7a1adc698478787b61b2469e478586ea03223c1cd7d06ea321a09fc557093604fa08fcc6d1cb9045e08b811f006d05160a28f8e8c7706ac31d435183560d423bfc1c91a111dc62468ef28ecb06b449547638d822b2a3a7c08725911d3606d923082ff12140bf46678d5a199a3a4c4872671164e21b8592845703bc1154209890208220fbc6d903ed1d16146899a818f06fc0634231837e08c2392c70724451c862e090888e3703448c246fd80764a0a377c6d921791a660c68fe680cf019c7fc401b805e006a12dc19d04b51a4e04191708ce303a49b0466f8402302a335c30f1839199e26b8c16895f1b04257401b80362b7a332c30d1d39198e30e8acc8cbf0f0c6e0465b9bda37f42b08df68c9b0394800464380aa45da31dc0d3115d18c60d991e482e70a44905406580ca023410080fb00aa00dc166914f038a4d9c1b0928d02e6055a2f8c053078a11c42004593807e099456a4573859e19049b345718d523a2a28bc1bd0dda51ca286c87b21ad0e5e090811911510d8e168825081930d8c679870d0a1a) (ReplayFast.packedGroup 6 0x155478e883c91cb239448e4b1781f62fba0fbc5d503ed2bae1f885d6915f51244574abb98420492512cc690f5a088c26d912c92330144396c055034d02ae05584e7aabe0dd427346b78b7253241e1941089cf139c311892681571c34055439987e60e62273c9270c522db20a5c52913f502ae0a589ef09ce246428d80ab0b721b6c0048a671449139e0a58aeb1576052c57586290c4a324c05585b902962bac39686290c4a37a45438e1f021a1adc273472d95d602ac2dc85d707ae18940a58b170c5237a46f9872d1c3d2c5e291891889cf1b8c42787ef0bae0f5c2734b1586ea557a575c14b15d6557a07fc0ff18fd2c265e18b3a95d70dd4493862316d91fee18587fa915f22bc1264abb8c4a184c54fc6c719d928d606084ba93df28d437089ef1706184c7084a358c52188c3088bb6944b504412383990bad249e5ae86251b110e662dc83fb073124660a5950a91ff350c25e414b8e2a052a398c01d07f61cc453380090bae1ab43538bbc919307242c348c1a412069245ccb6506ea2cca457c2c5054921561268d5729291fcea2282a68f732d4c63847b795e2073c0e98a9e83ef13a4359414b82961b840fb80aa8f670df455d479da9260a9a3c5c6710d391cc600485dd0bb20fec56f44a38d5e128a377c5dd07e22462251c4a30bb1143e2ab8e6483ef012451f86290c22143c55d41e9896203320a5c14b0dc202ac44494e500b216e436d80090e6214ba0a5c6e101562224a7280590b7200240a5853914ce1324482414b8a3e052c37080ab0f161b6c2dc888929ca01640248009297221dc1ff938f162e1bbc0fb841b24fe19bc12481e91942203c111817d03862a1456682a68f17002444494e500b20fc438f85b90db600245a3897302665322398ca672822091c1cc470986da19d61ba8c60815702ac205467396d20dd459b450f86f22da2271c4e30a1d198e0c085788b33132428c455f91723952287cbb50c2639c2271c6050c3e2eea270c4d11741102e3318a250cc62c245be43b382a6072a1d8c0bf0b110e665348904865f4e9c431424187320e6c066417b8d620cf428c414586ea2cba08dcb3f06ea2dc2055c0ab0616138c0a2867303be193c08d40ab89c6051433981df0c9e2f3412080ab0db613842058d1f07660e0426588ff186105165e68241015620f427181450d620c2c43a872706720ca493a870d1bae1e2c67f81df26ea0ecc863855f070a356c3148b56828b2f3412080ab09c61b840a285370db60ec41238009066a17dc2e085c3022e1c3435685830b12071c38490a8828b138c41e80ab179a1c340ef84e102f6091c28782410db6002419a85f70d5a17042e1811709e20cbc1fb81450f6d0cbe0ef845126ea0ecc3ce832e82f71b6c618838102f61c12270cbcd01561382287c4e30e1a077c5e6824101561b6c19a85f70b8222bc1d9873089c31b8429b44bf9ff6059479543b383be2ce4314861d1c8a2e8a1d8c5fb1aca17e2120c6e101562f34297417b8e1a17ec2fc92750d5a152c1ba88c082f30a9449382a6815702ac26486db09c605e4327867303be102c2aa817b0be6146419e88fe82f7138c05581790c9e19cc0ef86e10a3e0d6c68f83810db60d145f8834282f302ac271851f02f602ac0fb800902f21c7c264883d069a2b120bcc6e106b61b6c0bc85550e0a14143d9417989c602ac0fb871517a6091c26486db001205e4997851911f20cfc1a681ef0482392a1a6c12125d613c20bcc5ed12e502ae055855509c605e432786730816077a0bcc4e302f205ee38681de82f320f456283b102960d3412481f7001205e438f83290f7105e605585550e0a0e0441e879d0db60ec40a581f7179a0d1c280817b02f24a842e083b315920cba1d9c555107a1e741978855002d0ec65e686e10a710d3605586db0bf621d42878a6503bd090641e88a70c3e18a451a8dfe8157138c38681df0b3202ac327830b0235077e1a68240823720f468f8385065d02ae27185990cda19d4327870d179a20f437080090156091c2f985eb194212fc499853915d627440f1811b03bd0d363148bf883bf20f48bc8d1f109e0e143f781df065f0dd45dc41df89c600240ef8017278e2a441fe834d06ea0ec41d9832f20890d36314861d05e213845c940ab89c61664327870d179a20f436d86e101560d341c08d1f15d502ae0558bc48b332f3441e86db0dc200240fb8539029616641248bd70bee13f448285f506522b143dcc1e3023605f22cccbcd0dc214e40a584e30e1a20f436d800911921fcc43a8bd3069a05ec0bc85990d3a1ee4562c37906ea28fc3148aac8f731ee463a87b710ab027c0d347b987362a4400b4599907a2f3456286e10a722f4c0bc817b02961b6c43a834d0fe6138c464870d162a1ee45e9917910aa20642718bcd0e1a1b8429c814b0db623242fd87f310ea0d340bd8179107a2b1458a849309fa15341ba95130b3245240e98ace962b002458a87b7019a12dc0508c3e962b2c544de8016958b1b8429c814b0db621d41a68bd30fe6138c06082c707321a7456284b697f318745da4ac58dc214e40bc817b00121edc6658ac48f730de43dc4bf18a12232a575c37515d52f5e35685ed0a312f4e36d85fb10ea14241a448e58c3e18a44724bcd8e2a138a289cb290c3e3232287c5550a263cfa055c6ad0a1e02aa5e2d3211941)))) (q (q (ReplayFast.packedGroup 6 0x23e4358841b0a31050e56584ef02852e660149332847b09f411e4b91a6fe1f0a586d3b100a608b257bc6d915b10916a24824515fd0a2e5dc824301820a2a54dd36d00d1161605f8584951f2a6c21d8a8e95c7364c6ec843b1b712a2e33d80cc950f1bec05e45819722186c71942a1973238ec30d8e4080a3014415043b38896442c2a786ad0df60b9a1b9ca8b15ee0dcc6a943a3819a16041d183b2814f007c05348a18d4e1aa445088b0860f2a1c183423b847638ca551d2b324ba172a545c37906da2b8a324c6470c92171c2274a7f8afe15324b4d3b1009e08b209cca8b14fd00fe01f8138916305d42a640bd9706023450580bd11f10e0e1c188b112d129ee5518a7b03aa2c3253dca7b15462bda5e3ce191bca10ec6fd4b398c9e52724a6d05d129928de2778b3883a7074c51b437186e22fca59ccb3917010e3e5e3838f070e35025e3cd01070a34420bec15d02f92f16a4489290a9929de76d8a7720910dc61b883771aa52f0e26b844d0aa10e0e6b78dc7070634d25dec0c10d092eee72086531c852ee69cd82a4950f2a1c5dc8e3a913b227463c8385070e340a5dcc3dd07c238ba543c3df07c2388a51cc501147122367158a868c0b18144464aa383a2073c6e241d39546074c53d421d91e208745c14a778852412a1eac45307a9182e3db8a768c0b181430586171ce12ede8fc8e5a96031aac35881c916012eae224864a975316242a6423b87c6390208fcc6d0476047c2ab8e528b2f12842cb46e788361b9a5d3c4ef1ad92e3e4b985fc96b326c45ac88f8833f17040cf4b138066100a550c1c30b0d2a36546849b09422e3a546cba9093a2e2a543ce1d1bca127c701466d8cda375c5898bd494ff2a1c53f849f15052a2e5468aa1093a2a2a28ac6530a292e5e5cb8ef893ff058c7fb49f993fe27e2546c49b09422a3259acb35205603447cc4ba19742178c2f290da9743423c2f09096972f423c216909297131a143234b838c8e19240478a0a9703015c2014b3980660084092465b9672196c45a8e04800300f401d800093ff27fc5c04b7181b207725aecb5d086e10c4792450d8a1a2dc4a6a8f2a97034f4c70f4b79893638ca5b8cfa5084a3c925b6d0db0bca425a5b2cc0506912d767958435219d27e64fc8e1a96af2b7c38f94a09623132c58883c50aa124169ee88a912092d4e4ea8a3305862d3a5a6d165020e4e8a5a2d46715224cc40664b3f818227d2234c43b08d12c562628d7e9623132c5d34b0b86ee2932583cc7106f62fea57ac21f0bb52bbe0e78a0295d727545008a3295d30aa4a8282aa94530dd45144ae7a6362b9a56bc37915592b4ea62890919e12b1e06082f50f220a92549c37521751d661bc875894530de451441919bb6225c10b8bc6821f043c0c88a928b0316040664ac5a3fa31da558c15b21f6455a54ecc7106fa2ba2501caf503aa2c2a4c6c98d153a437c6de43af858a0eba438c39b29751e1e3538bd682f71aac0bd4609a912280a205c40b0c1113b6071887086631aec3c3417381a205ca016c02d066109ce241827283b703840ed436b81b20daa07fc4ed01fd13e62e284f8955f00cc5d54a318b7a2baa4adc08512b526d61b089b48f1f0cec3c74a19899a2f921bfc4eb06fd281602e919091230ad44484331803e0cc24e6c0df1a6d002e0d8800a84e706c413949a981be27320edc1b103b5264e95d8ad6931b2bbc51881d5160d25d601080a300ae55524a6d0a30bf5101602b84049283106c3004927873e2aba45dcbd916212176a718caa90b736646e1483d907a354463e483d86da529a384c7091a960dbc63b47b38ca61d8a302ce750c0a39f217fca1926c62812150c2a105fd1e765c48ad315dd1e2e1ba8b688f131ac435594ab10e9157e722855e8e8b07fc15247318aa2153c35882048cdf00a42a7451792ea264a289c94d0e8a25045e341df8922145a0a1cac9034a0da40d08099158d01a603489ef03be050a0cac79d0549050e0ca80690285065603489ef032a077e370812f00d2102a0cac06910b601a431486110f65050e42d837d10b901a60a180690e2a2c54493406980d206540ef866f0a260024686873114ce016a289c143107a0dd4289466f82863f920efc143147d06569a5814389ce1c543c480690dc200240ca85b91a1a299c908866f169a077c29b80ab0e1a002447c8a69022e050c626466f8f12065437080ab06a61c3468680690b7248440048a6711f229a40248629117619bc89580ab0dc20d4c34a891c8cdf02ac034870d0dc201242dc8a6717ee53943378889131a0a843c5498d854e07d462948bb874e299ca7288890b72002436c89a90d66040428f88a703de411c3d58b41117524765e48f2b085e435a0cac61d03291e2648e870d0dc21e2248ec61d227d01a627380690dc21c34024891d0c5228fa48ecac5164e23961be8ab083bf539444480590b721b640ef478980922afa0efd25d15b101a6370898d0e1a1b844c680ab11ca01a40ef8e0d1be234946c18387200e3bda0efc069032b18a448e40698c3e18745ba81df11ca02ac30e861f168a3f943c486e3109a442459480691e3a065438a8b3880d318745cb94631b0e13040344b298c3a28fa48ec91d10792396370898d0e1a077c59488e510792ca6055861d0c3e2ca45a28b75170245e42d9884d1dc244242618b79025a) (q (ReplayFast.packedGroup 6 0x3434377892927f229fc0d286ff082607cc07e8b3f2919204e8b7938727f2204a40cc035006600841f88ad3125a12f23f6c7630e2e1d8c2cb8a310fd9165e67880ed0b2d1fb63b1916f10261fb422b481393da2baa3f6c0a509b24fe40d28bdf270e070c07e86cf298a104c35985d513a91d8e388812e8b2f12f467841959a8e065227bc9c71d89028675186970d3602844c844c181324d644de439584ea0a9a11fc91517622e8c5cd823f102644241ca8b66847f2ec45d18b9b0ac208fc7598b8d09821ecc3b1939f175e193c5d6933d0872112c5cf84c50d162082260cbb3173621944289106847f2ec45d18b9b0ac208fc7598b8c847f2e8c5cd870b176a15845be823f17261c445d88b6709420e54434881913ae165c52481cd27790e563d9876323ce0e542608bae847f2df43858bb5047e13dc5d788690f661c445d8423f8e162ed42b08b67047e1fb4884876323ce0e54260c64f0702395c5aa423f814a13049df9145020e0f5c9e394991c4207345cf8439047d331e2b094d8998b11642274cb98076034465c4cbf877e117c65cc2bf207e025265bc4b70e2a4602082c6ad0d5e041265accb5085e10ac7714cb5a0ae10dc76f4cb19d7a0cfc77c4cafa8ae29b232ec65d088132b634584a68bcf14ec2c14417a5ba105c86985e721192dee0908a688dcf00bc3738b58865f0cbc5bd4cab83922aca652d1671f912c364bf844e847b16ec473827d04ba08f40138b0c98ef07bc7da4c018b721b34a088eaf05a644aca5443998db60e64185931695df10b40004997aab2322a151c9af05450d56193835490ef143461d44fb932e113c27d88770e221a74a5285d7025e265c7c385d900b2264c8734ad9871e32924f6c221043e23e2000c00100f121de4f685d910ee27b62dd90a890ef1a5c4cb85d700b22b24a0a8fc91622525a27dc9ed25ea52c427d85bb127a21da4f6c45113da536a27dd2f526da016404783c50b762bbc38687150b121c44024850309f62b648734af181b201fa577c1c30d2a032c97a936d00b20f142dd86471592504c14f81a321cd225e1b78d5885db05946ca41cf80c6022424387c881bf037c14b9267039e0bb23dbc99b03aa06460c8889718ee085460041d182be2bc43db81d11b7d280e50181d115de370a654c50902b1328602c805315d1324e0e289f0987f202461f4c919f6e2ff21cbc39709e132362868fe4990f3ca4529cecd1e59157e529855f1c990a2600b8288990b1c44097822496ff2dfc21384351dbd320e9c686af0071168605082288137112c88590a10e621ab42d0809a935b13241f983fb135931ee2dd827d243a2eac565938c888b118488f844481ab035443d4c79824e3ed25dbc47f08b6473a462c75d0f8a13d424688c507b12e1602080791b2a03648204a538abe2eda527cb8514a6293a5c3cbbd26521a125adc0cb16b5294e17482df14a52e1617182df14f12d6e05f82fc96832d045ad4b7fa0aa10bc76e4b778826032c8904b13803a2c4a5b9c1a902461c7c5c24333a0723e0c8248333209d292e0b3813890931aa45b94655a11e123484a42ef821e212432a82ee93f3160c33f89f90cb6439251dc4eb0f551e8e5258a3b05ca2902353c6a70f452dd613c8210865f2e1c5bf8b7516ee195419746ef9a1a23e411086ee97b31b7438f8bd911f11f360a88bf50f9a093263ac22107f6177257ac5bf15e931c6356921114d12fd636e8bf498db112c5ee4843861e210a631c5bb1711310602c88f883ef1c7c0fb42e78b760b9a2c8c5610b224ee4a194bf18bae176402c893297b707a423e4b3b87e20fe438f4aab8db62aaa58fc2e905be2f6a10dc21b17e22c7a10dc21704362cea331c6d10cc60d0a526cc411499318627f92d0949b28ec10c8a4c98b306a432f4c5593e245825fac30f17e906060a981c303024e625b9c6ad0d622dca224c4491c410cbe197876288f749d4817847a95832b0466e4c539baa0dd46774c4798b2368a5bccddd06ea33e2446c88d1cd22de470e4bb9a8822ee21cec30b073a4daa621c4cb1751310610d95229557547c07d8aaa987f0c2c48241918b9a064261cc015170530c613d8c0a908713544214c1d84f2524260bc6b11265304605289d501420e422aec55d00d21b842e6840b0cdb1704336485f87de112423a440388062e0466540a181424bda1bdd3c306f6217a474c27b1465026e23c86450c96026c4744bfb889223e21d9c3b317f5302e9fc8036980f04540d04bff977a12f2071c0e301b63caa5fec97f0c852fee22590a10e6249a24bfc03512fd2fe6959916d0009286e50d812113964e92493c27d045a028c04e8bab01162b2c4938992898f09f4263822d1756022c0518acb27812fce13e8366958b112c01c86ad22152a4e5948a9b15262a6c5948ac485170a2c57449538ace254a272c3e309c9052e28f814a84231714108433189e60cc25d5c5c717550dfe08c837e83bf0b040ef49b781c226da0a5c52b0295281e0468a06806f522401b4235835608d2413c5b3104d25a69d88b0d12d200849d28b1b0d5e4e3258dc44f0071217e42f8b1b0c4a30ca5f8c21917b52f969f088388ccb19941cc4bd982a21032122c245115d24e606b89388517013c1454bd78b7652c432547a38d5a1e8a5abc3fb07e62d5a5e9c12103492f36a1d855084230c341084bc996b2) (ReplayFast.packedGroup 6 0x2240d8806301be424c24189d7019e02fc06087330e721cf43e28147139a1dec3f592390822422c25585df09e613d434482dd177a1a047f681dd0e0618fc0af89e88167039481e81b101ce421403180df2126120c4eb80cf01661ccc39e87370f8a1fac43d81fd094a13b483c83bb08b23e1c84b40b381ce421406f90930906275c0598ab883fb275c06f909301ce421427690970906033c2528459294a12ac34480e5207a06c477c80bf0822210427984f50bbe3fb47078bbd20f21bac3a7880d0ade14ec5a4844f0d6600cc36b815c8167018c06f90930906033c3f387e323a226f407390851df2037c84982b3056a0abc845909720f219040598451006a0eec41c806f10821c0c2ef826a8167039c84282af20f20ad484b8ef901be07f4849406581be424c84a84830ea6019484883cb01663e340738ef9210a0ad41578811212e41e43f38f870e6e07f604e84710ae6423412a81fc8167425406f90930906275c05987430e8e1cdc3f58811210a03ac81e8ef90e3621440b38fc0816742543a98ef900ca424405980df2126120c4eb80cf14fe4214075903d0ada3f040b38197258a1c6a53fc3cb13ae0ad41578811212e41e43f38f870e6e116437e82d9107515b603290910166037c849848313ae033c42887330e7a201c3f584a508b2118489c856d211921464eb80bf14fe1c6a032c0df2126120c4eb80bf10a21f9c3f287370e82019484280e701d63e3481e8ef908ba247c38d8fc114ff057c1e4850913e101964eb82b3055e422c0328f8d1df2164e13386fc80cb41e416b89d701be424c0728ef9207a26743a6859300ee057c1e4905b1f820a7c032485193ae037c84980cf094a11747c680e7157242123a9c0df2126425424189d70ea63e34073908515723be402e80df2126120c0678a049023275c06f8ab921251d4e06f9093212a120c4eb80cf010621447f6805f0376206c3a987e31022129422c846108ba423484891390adb14ec2b689ab89e640ba428c0df2126425424189d7019e030405d89ab207a3bbc77c90850076214403d873d148b1fac55c485190a23be2508cef900ba037c849848313ae033c22e84a5140b1f8c4dec8db202926ae04180df2126425424189ab09e626f40058a0380ba3be24dec9d701be424c06787e3094a1184817908c935742540d8808301be424c24189d7019e26ac40d8da70fc614ec252845908ba26f24d5c9d70a1226aa4ebc0df212610dc77c49bda27242423e1c19723560582107c42b211d037e07780e9210a3e3477c820f01be099c3e148659df210bc8474821886a42323bfc57320f10ede2e68a6481bf03b481e80df212e1dfc06780e91f1a083c39c877b076e075c3c0c18f20290ede077908501da0edc81e477f836206bc0d6909521163fb4282877e8eeb3fb43b0c6312029117e0b689f0841f3be402e80e91f1a00ec04180ed207a03bc84280bf0176057c1e4816710323f044f880fb09e61424282908f0caa42540d8876108be1ccc39b87c5139a035496e8411211641e484683bb18c2083c02b88f88ec33be4076903d079202fc0af81671f8227c428480fb0917273ca45445f819e099c03d40df9df203a47c6803b01da40f4067882101be425422f948b091601e4283c15f0792059c2828b171f81122e22f908f091e03bc84282b51df201740748f8d010603b481e80cf0e6624b440d445f81be4254410908d01de421415a8ef900ba03a47c6803b01da40f428092752122122c22f87812029037e41080ef210a0ad43278ef900ba03a47c6803b010603b481e80cf017e12440d88fd30e96206c8e887370e821dd420b948b10ca281406f8fc1032e385c16f81d681bf03b481e81b101d23e340418ef90922033c0779085056a2084846805d1fa61cdc05f864f23a2105ca45886501be02ec02a89bd1fda275c27984fd0a0e284489680f311f20f2c3b049d7a25649d43b0d0910ec20a343d649bd817e14240b692d890cb03b405f815f092a0f2220bcef9207a1c6c0af83c902ce3f044f884f30a12105c84748219042423c24780ef210a0ad477c805d01d23e3401d808301da40f406780bf10ca26f47e9873704ce281403b815f07921e664f88fc081bf020c77c805d10361e643a587410076421412a905b01be28124dec0ed207a24b60d5901490cb03b481e8865036206b484a89158a0a3fb2432c821211e123c0779085056a3be402e80e91f1a00ec04180ed207a033c05f8fd30e6e2194502807702be0f2440c8fc102a2273a432cef901de21461339084906b247c7e0482181de421415a8ef901d23e3401d808301da40f406780bb078640bc20e84f31d6a142427e90951fda0f2424881b1140a284412a80f3225a310240cd03d1df20f240b3928d1f811fd64d387f489ef09f427b48138766005a3f6c9cb0bb51e7e80685f88ccf0aac152809f1861182e04f82aa8b2f1b4444485b907f22cec359892b134e199a084cab5165a0424522444994061e7a0e8c1d10c150d2e38f834a822b2c849d181150b761124610859702321b948934449889216ec90e93b313da23a447c444987e211222cbc11527661c3c2ca827714f9045605281a50b2e1fb4a6283f1106a045437747ed9462165c0f288130fda1bba409d47b0d3645ba3f6c597014a304a2cbc5ab0ec602948b785970fda206422b8813239a))) (q (ReplayFast.packedGroup 6 0x117484883c508a24054317841710a6064c7e080fd00ae23e4321820d20b64f5c83c44178016030405d828d052e0a4482d90790406016456582848513275c38d87350e8200ec00586ab0d62033c06080bb121a011404a828d0522416c0c59079202a080c02c9295050a064c56583f302563f02032c0bb01822adc84280bf150a3e3477c800b0d561ac44eb80df2126033c230901500ca3cdc4868193051a0a5c7e0905b01fa015432192950776173491e4065817e03045428f8d1df202ec55b908505b2002c35786ab0d62057c4f48fed02c6167c7e0858501fa019414682970522416c83c864322762f0c144406581be424c230806485b3037c84984f305b2423420b8ef91b2a1ccc3e282090a02423a20bc50509e60b6484680df21263be4280908f04121f1c3a0815f017e03041e48a851f1a118420b43b79df2275c38d8af11f1a039c4ce42d989e6037c84985010a0a423c7f682d91df20d0671b912f0ec10b660af800b1df2058c7e080fd139d095e28082d9211d035623f9090807f0edc1f4400b84ae3e3406f9093007e423c240800b018202ec77c8147207a2adc842834101a9105e2cf803b019e48bc04a43418176002c060803f211e095c0a3903d156e421477c8f8d13ae0a5422c800b04ae3e3406f909308ba4244230908d202a50ec2a480bb018200fc8478147207a2adc842848100c6275c3f38341093e105c7a3870d12c9105e28185050d663fb431e81b31fa6425a1a0c0df212600fc847848113ae2ae20a3cf8d1df2037c84981cd028e0b640cd876d0ef20d0431d90148683033c2c685850a7640540c781ab03ae0db40c342578016275c07380e51df242140cd874d01be424c005803f211e3be4072903d05b2039c842848113ae033c399873b0e7a1f443d087eb04ae12ac2c6899d10c2422c8bd86eb0e0e425c5d0866885b313cc282836b1fd9095e073908501be08d63489092833740f42838ef8826f039481e80e7210a275c4ce8256807f002c2aa89d701be424c75a8501211a00fc7c680e701ca3be44ce9085207a4cfc348873b06821e84411909110c245542ef862b0c5a174403487051652416c3908bbf0132321201fc00b1d6a423428089d701be424c0678461007e4214075903d1df20b640cd9097026e455464c90910e02240c344911a833712146564137a11a037c84984610122002c4eb80cf017e4c842f7819b212211dc23f84a50b1a0ec42c2870b0cee1c1c29d8069068a405471391751a5608d409b8fec85b340f43f387e50e6e1d044288834833711f42a4403f8016037c849850113ae0b5c3488421066a25942f7869c8017037c84980bf01824254241800b0b1e40f454280eb1df23e34842803f01ab275c06f9093019e164c34893f2807f002c01f908f017e030406f9093212a163c81e8a851f1a116422e84612122423491a902f10fe4e0a01fc0bf0182037c84990950b1e40f45428f8d1df200ec075908513ae00fc848819b08b2127c23080d5211a425c1e294b1056a114416c826712a90b668498461211a421414b829120b641e402c82011815066e01f9091017e030406f90930b1e40f45428f8d01063be402e80eb210a120c4eb819b051a0a5c148905b20f215cc9b390970c5e0ad434788911f3e158c95187e8833702fc06080df2126163c81e8a851f1a3be4075908500cb275c41d82950e8500fe06f90930b1e40f40759085017e03045428f8d1df2120c4eb83c108ba00fc4d187430e7e47443de8fef0aae10fa01fc0df212611744eb80cf01820a3414b829120b641e49b3862f08821f543de87370fc61bf417184a68017037c84990950906275c032908f007e3e340cd903d01d63be4842803b0016424422e8a1112720b647f1400b9df200ec07590850016037c849848313ae033c06a84a51fc61f9412a874110760a34148877e81ab03ac8428ef901be424c24189d704d641e4031829501aa06dc80a42958e6e164a0cdc19b1df109ce15f901484d711642308f87078a42320cdc00b01be424c24189d7019e00ec0a387430fce129422c845d08c2424484683c51f0e41e414a819b0125051e0e689d701be424c05f91d10e6e1c6c0af83c902ce3f0407d89f109e60824059c9cf2119002e03180df2126120c4eb80cf212e02cc84280eb207a3be400590910782117425288cd0fce1f940a387d30cb9002e84b80b3210a3be4075903d00c6275c06f9093017e002c1358f310fce1f8c39b8147100e1c6c330827302be0f240b384f30f3109ae059908501d640f40d88ef901be424c24189d7019e195c32c8445211a051c3f3880b094a15bc0fec4590a7652c20a3c9d7017e474439b893b0ee21c6c2798fed02be059c3cc400b9df240f40d8808301be424c24189d7019e02fc00587c90e661f8c8e8871b094a059c22c8fc1082e015c27793ac8167018c06f90930906275c06782b5140a13b201fc065211e018c84a89d701be424c07380e5210a40f40599091011200fc84b82b50d1e26da01fd09101ce421477c80df212642544eb8147007e42320a3c4830082116c5798fe2807f424404480e5207a06c407390851df2018c06f909313ae030401f9079055e22fc4db85df0d122ef434092cd14c900fe029909101ca40f407390851df2037c84980c1028e00fc14f936717ba250a01fcef904aa00fc82d41478782) (q (ReplayFast.packedGroup 6 0x2dda037c15f001640f456e908b00223be402e846101ae020c002806f031631cc39f87470fd6129c34482fb055a206c0da901480df057c00592fb20790196845808d011e4aec80a907908ee0d7c4af40459df242147c6806508c21d0c3ea87e7107601140bf828d0522416c84b9079040215cc1678287212218bc7764065a10a0a5477c404784623fb2008c4850906425c566909480173be40e6815f02ce0f247e080fb001600442848ca915561082008c00b039a066c84a81671f820f2407d80d902be423c80a806f0022049c26e84ef127a4234a458041077a048c0d4804f1f1a063c65f8047198a4242008c1c506ca062c06580c3212a06c407d80d9139e4234a45801102b20c7c66983450a9a1b4429a9015212a07340d184dd0316071484580cb211e06c406c805d0f06025c032804101b20804059873500f6095414e91a68167080482d83bd0f7e17441f54011a916423484590150caa423c07d805d09e613fc28580bb1f1a013c0088a0f288227d2037c1cd03361954847800b02ce3f041e480fb01b2057c40c81570dba13cc27f8c1f00de3e34045804f15be273c846948b00824b743e7873d00f62ff412c406fa02a19548479095036203640c7803b01f6055c279808500ba00144e78129211a4b7465f91d121221f241568aec801707340cd90950362059c7e083c901f6036402e815f0d561abc0058f8d010600ec06f831f06760c2c18689cf211a04a40c3908f0caa02cc80a803b212a06c406c818f197e01bc84840b381960ab44f487c909e6474496e406fa11600ec84a805d016601bc04bd0790572025a037c083050a01bc146909701260b0439441878a1240540c78cbf028f49d4848412981f6273c846803b2916142493a912b212206a480a818b197d037e0058f8d039a066c84a81b102ce3f041e480fb01b2057c40c928f21f632a4065901509e6423c32a818f091602ce05980bba11600ec041805d000a4b743e391d10e821f2404982b305820a3484290970d2e0bea005c6af0d5607340cd90950362059c7e083c901f6036402e815f009e002c0e29015017643ec65480df15762834277948b1fc9037e32a908f09e60214845804f011600140c58011041a23e41dd80df082247443e482b30582421484b829d25e1037e0028b97291611cc65b4011a11e021483c82b91fae34b43a88013002247443ca826d08220a345cb8c3d291502ee80a8085038a422c065804f011642540d880fb063e0c2c186871f02a6048c09483bb03162f14277806520f20ae41af80971ad214fc84883cb211e1954a45944a812f0d7c042856506be02140c387b10ede15aa032d08b050a0a3414e829f210a09541da89a916c6155c5b0400b809e022c35786ab03360f2407d815f103227a419d830b061a0d2c27985092116048c09483bb211e195480a84ef06fe0214a45841123a234b43e49079058201bc84b4005817602fc00586ab012e40f40a38f8d1df201940c5800502be059c40c8fc1009e2dca002c1471f1a3be402e80e7210a001484a8097207a06c406f90930b1e120c4eb80cf03b641e40d7829f04aa2bc439987390e7a1dec3f581dd1e62405416e88da83b701740d8858f0906021c157874f10f626dc3bd873703ba0ba457841af828e3e3477c805d01ce42140029095012e40f40d880df2126163c241800b019e0304106828506c240548458085076a46a2032c1471f1a039c8428005212a025c81e80df2126163c24189d700ca29143be4065828e3e3403280e7210a001484a8097207a06c406f90930b1e002c06780bf03b607641da815f21160cec40c4147800a425404b903d01be424c2c7848313ae033c0a384a50fca1d040d7809500763be20d7c097082d051e06f909308c242340a380df2126116422e94b12121025e0758005212a40540db899d0016025c10180bf01822a147c680831df200ec075908501be424c00290950906275c37e8b350e6a0acc15a82af0e82422c84b9079136a0d841428641051a268c8484097817e03045428f8d01063be401d80eb210a037c8498005212a120c4eb80cf04aa416c37e8b35052e1cd415a82af0e82425c83c89a3012e09ac8484147800a002c358854c826f13cc27a902f211d019606f9093000a4254072903d0b1e033c7f683c906ae1de439b83b6800b002c4eb80df2126033c16c8065207a06bc002908d1df20a245c280410e661cd439c87690e821dec80a813718e63bc40ec8f8d0b1a039c2c290850a760ed40c2908b01f2051a09bc13700ca105e3c0903c826f04dc7c64005800a3be20d7c1af035a422c0a3c78f1fd900160028085202900160058065207a3ad4847814701ce421402e80051fda06b406f90930902033c14483b70e6e21ec83c82d90d62105c845800d212e373c4da441780ca40f475a908f028e039c84280df21261204144805d139a1ccc1db400585120174032903d05b2002c4eb80df2126033c05f878f02020574845830d082e3f0401e8eb500f2423c3998481028e039c0029085212202244e6441780160b64080816d17dd0a2603282d900161abc35580bf02be27a41e4406585b2002c35786ab017e3be4032908d0512057c4f48fed02c63d1c2cf8fc109de1c2c299428980ca423405d80c1156e421405f8a851f1a3be400586ab0d62275c06f90930e361ccc3c6828908b2) (ReplayFast.packedGroup 6 0x1f422c93c881bf14245cb40bb8b5203e40d98ef901a20174041800b212602ec3ae80b1027a120423f84f3028e423a05dd0931df200ec068800b0e7e1ccca0080950e36424422c8b97078a4f2493a40b18366002c3ae8769103646dc9fa82ad071a0c7c1ae83a5211501fe03f80d11df101fe008807f1fda062c2c6800b1df23cdc84985a9207a0d5c058877880ff00440c5858d001603ec0b6920f212a3be479b90930b5240f40d881d90ef21cdc094871a80fb1c6c06892f880cb3be4005807d0e36267412c91d51f1900b69a18630800f102477c800b23a21cdc38d807900fe3e34003899d04b221049888ba08027001422c846104863e32008c0110016004c8468ef9005a40f40bb853109e602ec8498d950e661f143ae8209211e14243ba402d81be001477c80d900264234020802d0022002c09581270a4a05b47f681ad00ca44ac847948b077a01e43c187330e6a13d43b487bd0f7e425425b845907d2173453288790a7640548ed8749031e42442378f8c80cb037c009908d2126019451f40df805a004c84680bb212601940c590150e2202140d5896501c2002c0028ef900ba01046ca8ef10e661ce43bd81d90932206c15682dd05fa421205dc02d000a22f2058c737243d00b6009908d0022002c2978539224e13cc0b6903d1df23fb406c8041005a01e4399875d0ec100b677c8821002700b400880050a5e22f4008802d00262e5c849852f0e22259438586910d16421484b82c922361b3493d402d805a004c847801109e63be405883fd017605dc292816d207a3fb41b59093096a1c340248906817700440168c7e816704e484940b189e6004c8478ef90162424c022cef9001611cc7c6846d212210bc02240b189e6004c847800b085a02c481e825706d642547f6858f02da2a0a058c00b0026423c2798e37225e03742168481005a015c0088177016204943e7819d0e7a1c6c7c640b188b2004c84780570022002c7f784112122001c9d780791f1a1cd43a09015012a18c40c591251fd900b607d8fed202a002c01684f30c621d7c3a08011228611645898013211e02c4893903d1df203641b5909308e64c947c640b1801614943678c211df2175412c842f148500b60088b13005a004c84783d70a5e3be43728c210baa1c2c12c842f0e220cbc4b2402d81fa0044016401380ae004493c8013120e03f488b802d8b7226c40588c2080270024008805724f20f0c1ff8115002631a4008805724f200b42dc9116805b015c2ec92788027004402b9279078623e456f801100ae49e4016820312e64a7429786cd0d6d0046008909300261164059851f0175004e008909309de423403284dd0016004c28f8ef90082365439a87bf13c60f9c84783bf028d004e008909309de423403284dd00162a0c77c80411b2a1ccc39a875d0f7e278c1f383ed211e004c1df85cd2122299493a9315151213cc28490950ac604f47f640bb89de42340058ef9086629c2059c4ef211a004484984dd001602cc84792751df2424421980411b2a116c1df80ba816713bc8468011212613740028425077a02cc08e816d02ee090c7f6903d1df23e3402082ed08c202ee4a587348167002c29b8711027100460088005096d011692c871a8023116400881770089004622c8011008b40f426e84ef1df2423421a80d90082002c03c87330e6a1d743df89e307ce423c1dd8013225613cc28488471fd900462778ef90016423431b869b133a10d4521400b801640f40af8011212616a40f7800b207a004484985a90c6e002c81e8011212616a477c815f008a10d4217908d211e40bc2848fed02c63f0427787110a7101160c5800b207a004484980451f1a3be401d80d10832116404a87430e6e164c34d9084808b002c81e80b30022424c005903d02be001402285a903d9011677c80112126002c81e815f037e3fb40b193191f8100460af80050022002c81e80bb03d60114847800b207a06fc7f681c3212a13d4008849302be3be45cb81631f82049c28d87828177002c81e815f03de0046008800b207a02ce0af8005033a3f0477c81631fda06fc0f9800b0b5640f2022c0110926002c81e815f000a3be402280b31f820674027911901760f2c9c192750db250a42e091de817711d412d40b39df2002c81e815f02c63fb40df8494808b0044005903d078601147e0816325fe3fb2049c71112c901160af819d124500460af8045211a024c7f68ef902c63f04277801107862e0420e841f0b7201be61089ce80233e34005903d016640540e1909501263fb4022908d1df2058c7e084ef01f20704845806f0186004402f80d70106057c05d812703163f5c34b8a0120f102ee84b8ba10d16077a059c06f001640f40af85ab0825024e0378093034a002c81e81bf02be0caa04bcef90076015c2798493078a0f0c848908f172e285489a4093808a42340af807a80df3be421b806f03163e3477c803b210a024c82d825524ce47fc56a409380de062c7c68045211a3be401d908501ae01642c987350e8205cc0499079051a481a03dc0fb139d01be002815f1df242147c6800b207a10dc2c9873d0fd6446484a8483157216340f74045808a01962198ef8808b3e3423083d70926002c81e815f008a01bc56e806480df002c81e80111df2118406b815f00de0a3499387470fd6473c253858d0d12))))) (q (q (q (ReplayFast.packedGroup 6 0xe3493740bba12a00b47c68041211e002c0038fc11df200f406c80790e66071c496803b81160004848848700c60224002803b103500b60038fc1032e00b204ac095012f036477c409580024244020908f090e0f0404a908d0176025c39a80071f82012c00580791df102ee84680012122002c2c6859b212602d60098ef8812f1efc3e980071f82012c0009091000a029c84984b708b2025c21f40a78f7e1f4c22d8887012f0fa429d85cd14ca160a04ac041211e000484880071f8213cc2828fef02523fb2020c005000e01f428080410a0244ac1e68001012a1c2c67f40958a0244ac1e680071d6a13c4297407d8a02166c25e912b0cbe0116388852e8003000404b80448003029c7c68001207a001c7e08197005a0254846804b001603e422c8ef9291601f204bc001207a06c40538f8d000e3f040cb802d01a6002c002927509e614240598fed0ebe1f0c3a0858d012e12da053c0bb08de424c04a908d001602d406f8001207a02ec237909301c2001c7e08095211a012c00580630902405404280f703560634053881b01721d543b79220814f0494068808f000a0ab406681c921160b0415c82b3212e4214320829d014e0a1a068c0bb08de424c00080d1207902ee07c9093000240f404a908d000e3f0406a80bb09e61404282908f1fda120421292dd025344c40b040bb81be02ec77c4125800203ce00381a0817703e48498481012a42341de8063017603542aa8001207a03840038fc1009610e40058d9512fa1ccc3e2876904121b1480a808501ee06ac0c68757030a49bc38c90fd098a0c142db915a81ab000481e80f92126034607080071f82002c84a81b10b1e498c005809501aa423205dc095211a109406f400180023e3405d846f083102ee84980bb01be002c04a908d1df2365439b80dd00ba02ec00280d11fda05c40df815b202a021407981b7036a4254845818907423d1a079c481011e001401d87c881a3120405d8047001602548468ef91b2a1ccc3ae873701ba017400283d9212a062480a82ad010a06cc3e44047800e3f0407980f5008d02ee04a908d001602d605a8733017502d62798095211a1f143ae8209211e14040599094800304940488095211a002c77c80d10002140484a80b3225e1ce490f40019df213cc04a908d000e3f04005908f2916000439987c50eba4b7405a865518922452092c095024a49d4a454125800e02547e0901503263be4846804b001601f422c812881bf49d484740d787b213d43b387cf25b902560038fc1012a3e3406f802d0326405204ac00508e202542ff9092812b0014238944300a602a41e283ff0be213740038fc11df200f40c5809524ea423c047800b085a037403c8735233a044c0798d0d11f100b60038fc10256424c0038fc10086002c77c802d2122117421b807c805b3be409e909301ae001c7e080430122002c0169275211e2e5c577812510a504f6849800b211a3cdc77c412b81ee4052059c0071f82002c2798509257a3fb204ac00508e2014c80083c500164f249d78bf90a3e1474097937b016500b627980071f82002c04a802d262a142484a8fed0376312489787390e363be204ac0952126037e23680f8812b3be406b820f211e001c7e0804309e6002c71b80790ede1cd43a080df1fda141484a9015036e064ca5781fd0129037e0058340805b3be498a927509e6001c7e0803d00164054095845908da11c484980df1f1a035c7f68193005a0252095d275025a44e2094c0071f8240540c98ef90016423479b84192125049639a919d260903e600285fe812f001c7e0845908de01fe48f8f8c80a314fca574041a05e42342c6909300163be4009814680770ab406640139b2a48ac5db400780a2001c0208013211a015c27783c3120e49e46b180fd08f6107c2dc89b08027004477c80411f1a00ec0688013212616a42cd903d212a01fc8489015031e32fa009c0071df2004c241847f212a4c54848407f800e004402892750a46146c0934041802201042d390928083004400280510486001c24980410a3613bc29e4041892600140288243000e3be4020908d08ea004c2418045a62a4252020c041009e001c1e18987222d0106008800500a2414477c800b23aa0a7c2ce908520f2169c84a85ab2596424c81e843703b5001e0088ef90b1a423c0209093172e120406e8013211a13bc0228459094a001c3f340458026423406e80510022163400580052002358c7c683c50e36424439e845d09590106847801100a2166c84a8041211a13bc03f816d1fda13d4022880e80ff01443388f8d09de015c008859b212a16a481e800b174e04942369015253642440c7853f1459010600885a9207a166c84a81b11df2036432a908f00c616340058429008201e439987390e6e1f14462877b25ba3fb45b884f302da324c440870f21161f241c48a8880270144008858d0016004c6ca922b239d0146008858d0016062c03f8f8d033a40f480a81ab00a2423404b909301c2076406ac7790e6e02ee6ca8ef880a300442d38ef900fe3e340ce903d202a06ac008858d0016062c84980e103b21df43f587790e6e02ec578922920b60354028899c81ab116423880d5094902ee21b9092812f169c008407f80fe02440d1407f9df200ec03f908d00ae062c008800b03c2405405d8fed02d216a4849809701be) (ReplayFast.packedGroup 6 0x4163fa86b681f30bcc1ca40f780ae1772079c6d5134203c69f08a5e81c301fc11e40df8b5218da06eca4f0f45036e51886ee81af317c1ba8d4881ab0d6c5b240bb99a2330c05d8ca281a71fe48c340d1a6f20142063c00b08ad030e1ba8a4080a3030c0288a60818729643138a3c80a329643888a630c22014452e40bba54e032205ac5b929ca02bc51240b389964e3a058ca8f155102be64485d8815b3c2c853826120c1029e35f86c51ca5027685c907504c23cba04bc0c50d0d002e38a800b10262afa03dcc1b176a30d410a8ce8808b05b403d403f949a00fa005c00b0e1a1c5414980970146154435892c11251002e053844b011e1c44022869705e62a440e482050afa52ec1b3878906a6459c034915500160002022c09d088e029c04780ad228227b447c8ae50146523c0bc847d04ea12c40f4857d008902b615582a5014609e447c409d815a112c0539309088e023c00e8313159208141b48ab3152209d404e84b105562f6c0788313040a1c3400e8ac911061c540f788730626081400e8ac90e1a220c0f78bdf255a222c36e85d5064502b6053808f022a029459081c3152227541588390814f2b1433740978e6211e4606839503d1025632982eb0c6609a421c8a1306d101fe2dd8039043e08849dd844d11f101f6055855c80f301e466784cb0156313c63e9105109a44243878cfb17c63c7203cc70f19f645e463e852914c201e428d8cc080f321343fb9109172a12bc63287fb189d01de9038fc880cb08cc000405180d2295c1b68a55044e2c2a025c6ad0baa13c2023c09f054d01065978217179d00fe5288a5b042a292201ec37b21d9002e0058c5280770be44ce402d9f7e3f141308eaa802742942f290f68017178c5b6400796c60dd459840058186041447c40019df200148468435002642540008005211a001c7e08ef9007a00ec016903d001602cc89787391b2a215c38d803f2125004e000850100750006016903d0026424c0208001212a070c1474041800a423421a8ef88003004c84980071f823be401e802d207a002c00088570e3600fe06d8f8d210a366c03240018002424401f8005211a0efc39987bd04e500fe03b801380024244002908d077e001c7e08ef9007a002c06e84331b2a004c22d923d0e661cd42c685cd0f7a029c5328887116a4252002c03b0786053401d80012122001c7e08005007e424c81780411fda21b47c6807d212a06ec059875f202a1dac0284041a60200ea01fcef9007610dc3c1803f0a123fb201fc00b1df210dc0038fc1007a037403c87330eba00ec62481bb1d6a425201dc03f005a40f4063803a807f2e5c84980410002424401f908f1fde1f3c39e8094807f00fc279802d207a00ec0df80012122002c002823102e2040c88c81ed202a42542a985a90a7e2e5c540403f89e600b481e803b037e000484880071f82002c0c58ef9007a05c40239015007e167c2d4909521262e5c0db853f01ba400a01fc02d207a00140f9403b9fda423c0009091000e3f040058ef9007a00ec43280971fdd00ee01f8ef900763fb484784f309ea4254217802d207a167c0e180071f8200f40009091211e002c025909301ba01e439987bd119e1d22025d08f005a40f40009091001644a403f853b08e61d247c687d50e6e1c6a01fc0071f823be401e803b1fda03d40009091211e0f04243802d207a002c846948b01ae012c84a84f30386167c05690932252162429d87490faa1f0401f40ad805a40f40e180012122002c6ca87330f7a233c443407f805a40f4002807e8097012c96e80978f961f3c897873d015a312203fc5a3096d00ee7f6803b00ef424c22c80f8807711640009091005a40f422e845b1f1a4234326818b202a00ec020c0dd1df100ee0d980071f8203d4847802d207a0004848803b0ebe47143b581cf030a0ab429f909503862a1201dc493000e3f0407a80012122423c2438063005a40f4044800b07b242540e18ef9172e00f403c80b10e6500b6020802d1f1a01dc84680050076116480081cd01e500ee501803b0082424c2c780e10002424424481b10112001c7e0800b00fe0664955407f80ee423403f80bb1fd902560038fc10016215c77c407f855a001404a9085242e001c7e080f500ee4234020803b2126163c070800121221224005807e812b001c7e080f500ee423401d80412126163c070800121221224005809500ff12a43f391c500fd0256020823480ef010401d90930b1e0004848800b016901162d380450979010603b80012122010484683bf0076001c7e090150a7e1a643b987d9057e0f7404a4077800e3f04020908d009600ec00090910016405407b818d0a7e044c4478698808300ec0d880071f82002c02080bb1fda04dc0b091c5225e1de439c8097055a02bc0eb8ef900ee0b6c842869b2839025e01d80bb1fda04dc0038fc101ea00048488489036202240058097238502ee05d8ef9085e4c0484740bba02a00ec0009091000e3f0429f809586a23be203fc3d902c226ac8474041800e3f040c581970ce23e3201dd09500760104432403ba12a001c7e0800b000a025477c803d01b201e439a87410076166c25b845908e601fa01dc00b000e3f0484a8ef9007a036403c87330ed21d7400090910082423c2438063011200b47c680bb1fda03d40d6813b103600ec0e490152116)) (q (ReplayFast.packedGroup 6 0x279ca33804f0146012c36e84c9000a0aac02993dd115a10044ea802a800b519c033804f053a0844025805301ce028c00f851b0a3a1b7426494a127ba22b4200815108e6029402b80f7000a140492485fa81ef028ca5087870325015e2f485eb00ad019e264801f009e028c28d804b0a3a045c15494a10dba0b0c5a78123032617d41ad80f705fa1a6c48e8a71033e4e5c0a98066833f0cfc56e87aa81ef0bd407b41938bf614240d441239c8e4bbc38b412196a213c2027c01f0a36012c28e80a3022e1b74264804f13ce2864a5085cb2882082c1548a3308e6107c02bc35b04b2064a027c01f0096028c08b86dd0992528455184f0803f048c00f81170096013c57482ab055209d409080570a36519c28e887114d611f40e94123a8ce1b74264819f0246462c47c81190dba1324025918b005623e2091c0a32942048c28e835b1d7d067e05194a10246067c0d4c2371d7d067e05194a10b8600d44574123833e054408b86dd0992072c0d4879712ea048a0d4c1a90515072e0cf81510246013c155851b02a6519c28e92ef15221c5a0cfc15128ce012c28e80a309920484482840a81ef299438b404b8a3e067c36e80a3099210542068151294203dc278804b28ce2d5a07bc6dd0146132420a840d02a252842df8c090b7a147407b8c750e5e2f6207bc12f0246015407b40b19f0a02c486e41a9803e2ee2051c6af0396175c051412d9bb23784571903a814714740558203014607a426481cb09e2048418786dd1922147c0d4830d06161abc08b835b03b2251c56381eb18a622bc0968ba08407028c0f481a928ae0c3418784c9039613c409088f90836102a0f4c4c903d20c340f6d41f045107a6185811703960c34264828b09e1028e28f81cb03520c3c186830b022e028c4f38b21024504b604584c9015213c410783430a0a04b20e5c51d03960c3418781e9011623e45ab897f07860c2c35781170dba076420581eb993a34142fb41d994ca07644dd41e9835213bc0d3851d061602ac1b941cb861a0c2c08b8ca08353045c185830d035232840e540a38992028c103805515d1076646585410e4d072e0d4830b0a3a13240f584f08353146c0d482a30e3d04b6096845306fd06a6186802f0a3e06a4187830b0d5e045c0f781e9039606740ec80cb02a6070c0e08791068605343f941cb8a3e07bc26481ca83b307cc20980c103b107a6186851f03de0c2c08b86dd09922ba45a9825b0397197c10141a98a3e067e28e835a822f045c357830b061a0c3c0f481ed0352067c047890911f2146c1e5851d039648ec9018c8c8397072c0f68117061a0c3c0cf81e9011e23e41e5851f0246132435781a3053e0264323820d041f1b749688caf0a31083608b86af0396067c0f6830f011e07a428f812303460a7c32380990a3a146c10681531516087438b420d822e1abc0cf81ed061a0c3c04788f9079607a428f8123034606a4484851b013212dc28e86a5065214340558c3a839707b408b830f03d20c340cf8909011e23e41e5851f0246147428d86af0352072c323835b061608341558099096e3232106c29d034605dc20941cb811e190415282a91a8e1a5c12d809907461c5a0cfc1e909de147c0f68117061a0c3c357864b011a23e45e8841b0c8a067c21e955314c9067e08b86af061a0c3c0f481ed0352191428d864b011a23e4091820d17a2132428085090a3a09dc36e812f0d2e32441878123168a391c12d81cb06720c9c0cf420d8d2a12d20d4c1fd0c96023447c851f03520fbc71041fd811e2fea0f6c1e9022e0c2c09090e683d7015409081ec83a72a4c0f781d306b60cca0f4c1eb099207a40fe4209889e192a0fec1eb022e0c2c0fe8a930a3a0dca0fec09f17a507ae28d8117061e0c3426481eb28ce23e44f383c30a3e07f4101c98f1896345a0fec117061a0c3c0f5946711f2279c1e1851d0a3e1abc48486450a360c2c54981ef15fa074c65a822b10b107b6549837283d7045c35788f1022e0c3418789e716ae08a20f4c05909e1067e4ce8b5d0d69045ea50819f0a3a16ec20540d591f2556c091402b8a3a00ac28f851b03de3a8c06a835b022e2a4c0e9904914ee40e42e8939c805700ac42141dd843630ca06ac151061e00c436e80d511bd074e53d81d2805700ac491411789aa0c3c2fa8bf4805700cc0158031022e2c4c49284d5061e00c420a8c0883b72cec2ea893283b31e4415341d7983e4e5a0e7cc1d002d06de1ed83311ca506be06084bc808306bc0208cba835f08640d741b5847e2ed20d9cc59225506be10a8c2283570984837419383de064c35a419b922e3caa0ccc2331a4d065617482df185d064e4538cb4831f0dd4089418d8b76191c6318bbd032906266e68ce6830f28c44bf418586fa28aa085c37515cd0426084810b021a2ab2061c0c300a106063888b0882ff132ca34854d02fe0f1422889c726dd05fe9d1881281c34ecc07040c7818e11420bbc1c1030105ce18789b2814f1ae4053409b81360eca0b1cd1519f1053636c8bc8828f13f451c413d8b7234340578af716b20c2c373413b8b7600e49dd8ae4826f16d4a37412b8482398a089c113166504963f78b4c8227044c66d86271915044e64f811319ae049411394fc8253375c2e09496824b1c440348cdc8227044c66e8b330c1e1c4466d41138c262cca06bc36d01ad) (q (ReplayFast.packedGroup 6 0x4d6c0d481d3937213dc090407d8352021c562807d01e1026e08481d902120ddc47588d9011202143ff935b11de06a41b7837d11ba026c44a414783a6035404480850ffe072c9ad814703d306a40438a9b13be13dc078414782120dd43ff81a90212020448d814706da01fc47d41d986ee23b20e9c7dd01061ffc084836d12c2064c0d4810906ee13dc47641cb82120dd448541a980d2021a0cfc3750211035606a8108832704240c7c375028d05fe04380ab010e184c034866d1241020e0448083275105d63ff80850112051c0bf836f02e905fe3ff896106de051a0bad35b12c5051e0428089028d05ae37891e30c9e4cec490414f84fa31ec0c6414792164d6c48941238156021a08bca9b010d04260438069010e042403e898a8213240408b88a306de255c47388e2810f021c08488a3022f0df44804109810e0dd40334087810e24bc0438375133d021e3898086817f0c0c1384087810e02fc06ac37711c62362038cbc3099601c450d834d09c2220a05fc08711c62402043c0f70212035408b870b010e161c09140878e22256c0428083010e02fc7ba827d08ae0f1484d412381aa042408b870b0e22256c0428083010e3dd47be8b21034a09f413a8fd1226e25d47bf8f79140e048c1d68c4d234a3ddca158f6f0dda13d44ec4123a6be454a08bc1230212035408b8692824703544ad411784fa114a084c0d501ee13dc08b870b0211045e040895b010a021c0418f7504ea045c04081a512b6068c042808701063dd413a81e329fe114208bc1a3034a1c2c08a844703c6042408b81c314de22945c09182822f068c0d293f90a9a4fec35882ab152a0d92084c51d034624f40e18c4281ef3ac4480836d11f503c64b3836f12350356385871101a9035e1ba891a81ab029406a80d701ee03c408480890106053c3ed816a81ef021404489fd13d6271409193650a3a1f6c48789c881e3035406b8099013e0294078818f131103c60408085010e03c49c68c8304fa0c4c3eb8b83203e0d9c61c8a6d2012163c81040f18112051c4dc86a3137d035e042808913ee266451189e501ee15142ad8803100a20b44348f1d12a20c2ca5d8369271a0e0414f82ff10de539449040d5814a035c0bf80d5133227045118965093603c41c08387070a2544a5d896e81e302940bf8099013e0214043901f205a0a7c14e82cd01e21824079c1c9114903c607981750ccd035604f80a5010a022404380d5022e064c0789035203e40b414f829d059a05d4458866711a903c624f80f0832702940c9849f138a0e144ae4193810a02240439035203e0a747e890230d1a40da0bfc7d7286a353a08bc95706de240206ac08109ee182455790a90aaa007c26b9153022e25ec4ca80d51349045e08b8089010e05fc4df893f0d860e1c96a417fa6ca03543ed8fcf129d035e04f80a50112021c4c489f713fa035c08484f70c1242a44f985490ca64e2c8a9882d1292219ca6b40d7931202042a884d909ae007c06b416b88ce04820a7c14f13060db44b1414f8ffa021404485452155051e04280890106119c06a87db18b62782091c0850112020c51189eb13b2119c9b491fa824303c44bd411786ea24d2084c0d7131103ce07980f793320db44b740f381e625b41b6899481e7035485540f186da2572073c109018503560448083010e4e5423340c583aa4eaa051d0ff0872320a046c3751b8501c62658bc300c20d34565406d82fe4e92035c06d00d61ad2033c3791135013e046808f018a05aa017cdd10057132428f802b0a3613c40d280a5005e1b648b0898f0a32013c1e18120805f00bc264802b034a029428f851b0a3a01a48b08d17131e558402781210cbe50ac1b28c66805f00ac0d280a50a3e13241a684f128f2146c28e8005222e0d640278d1722da3254017891d1fc900be5058067003d00ae08c851d09920d3428f8005005601c4097947d003e00bc2e3803904fa4e344e383cb06ce4a3ca15402f8a3e13241a6811909de00ac038851d025e51f400f803501aa146c002806901ce068c04c802f096e028a017c069031230ec017860718a5039e0348c3b025e51f400f803501aa0d6491d8b5c81ab2c84a628e21270e07f401440718a361474038402f805e22a420d83d48147051c1ac8876805700ac00283a709de146c28f851d005600141ac8717025e3f9405189710c3a1e4a058cad9071e053a051d0bf086a3c8a038c02b0e2d013e28e851b00e200ae058851f0e1e013caad8005014603c436a84c9069a15ec073811901aa190c474802a81cf147c38791611a2e263cab086d301e502c687380a3809e09f450486d5000a132405889271756507c4c9841f0a3e1bfc05185988163013c058870d0e16282447389ba8163013c4b4851f271a1b54264912d009e1abc189913b00722b9427840a384fa4e341b38313073e0552033c3c50071013e385804e80af39841198d32809f01a42bd915f0e1a147c0c5870f000a13241ac804f0c6e015c4468453016243745e3806709e2433c12d83bf20523e645828f2b0a1a32e428090e080cf13bc8b0818280af029423c94c507de115a027d15f009e1c343878b210969013e8af870d0a3e1c3c00294d1111a114c1ac904f0162437457181d51581012e01a802b8b9209ec104401f91f22b2c96040058dba0014264912d009607b2002c51f003e) (ReplayFast.packedGroup 6 0x315ca5d83811851013e01e852b009d001601c804f000a4d2a041c0f7010600f438883750126013c01e80390da25394444897900b2299c0fb404f807a1c440278093a73a04ac4b2408386ea3612027c09301ee00f40418e01191e379c6fc804f14e22fa43f788150e1638540628d84809f03dc0418c8f161e00f401c834f012603dc0418c8f0e22025409d836f1ab2013c1228bcb13f1025601e870b043e00f401c834f01ee020c647809518120c2c44b4095810603dc01e87110126323c4fc836f009e3562041c03d0e22024c01c86d1111253942dc870b0d6a020c0af834f0a4a21e435b865b016a09241468f2d04ce42dc141829b205e3e6ca54890d25c211640cf40838072539404a808318d200f4a7286d111121c4435a82f928ca22ac099899c810700f4a7280390b7202542988b4727f629c4385888900b21c44049821f0e5e2fc40ed92b5010605ec19e8aa10342003a04ac03d29ca00e444480590e221b44298809509460ca4041872f1675025602c85b90352091c111872f17e1024e01e870b007a024c01c81eb1112539402c82930b2e52e41cc8fe481274e7435a81df0c36259201cc0930072291a038c5b90d9a0fcc4d68c008073024c4bc81eb007a1b346358095024600e49ce88890b7202bc1f9836f1a7e26b402d89a70d6d00e67f28093012a048c6878c6b060604ec6c686c31b0200f438889650072361c00b85b30ca600ac3c185610f6652744318439108a51a458a403983d6024c04a812318d6343c4bc8d81027600f42e080711afe1d6c01580390f0610e429580d314e102560498c6b1a1e360409d8d8d03d6074c0a7939d0eb60c0c36180950f52080a04ac1fd100220ac04a8d7f098603249c98723070210e440e8367143a54641348d870ba651ac1eb8e211af1025601e871109ee259404a8d8684071b0c3ad81fd103e0f94a8c84df29d907f62d785b31b0e13dc7d880391afe193c21c9032829f074c04984dd18d604ec6c681eb0b721d6c01e871112ca04544738beb029d074e04989848193156c0e94093812604ec37a40938d6a0dd45b586c3070e00f49a58fe5147e03249ce861b0125032601e8711022a239c4b280a301920ba428a41eb81ee22120f4c82b09860f920a7cd871afe3604aa38d7881ef077c07b8964809f013c473814e83bf1c4401e41d3898641da09dc70b007904ae30d86b481ef183c35a403d987602ac51f80f726963f94473803d1875042604c812a8147028c08940f780d230ea03ec27d00f90306686817f011308f409d92f480ab2c444fd403d8aba4e72001c06900061b846e8800321ce00f40018311271a2afa01ec0030b764db42eb813b157d000e386800300961b8401e80690b764db405784a3240e0da2025c06911ce282492d40038156157438480030156074c2898069276616ec07b8a9b043e302c49586fb062a3f2461088c08007015405580690a260454025800304961c8438689ee80ab02ac2ae8708800702ac03481d3018219ec02a81df021216ec7e4938904fe02248e681fd18420694001920704b90426034867b00aa077c386810883bf23f413b94950c9253148c48a3280ab01a433d870d0e1e28d4289811511fa09dc519822900aa4e8a0eccd9106ea326a0e9c70f0d9643aa0e5ca8d0d69004e629888d096a004a041c5b901064ad42eb41a98b722e3a0cfc52b292d065e45084fa83274ecc0fb40138026178c2f0909e831f150c395417f8ec601a4388915e82eb002c063802910720814a4083a8812f4ecc04b416b8b7609f4a4b92cc828f36ac1ba8cbc824735ec0918da10c4e2d7a094c5b9194a17e2091c7111b46048c6ce861316bd048e63781231b3e30941138ed2824718bc38880691b4504866388117843e2dd2084c6e1007903de1108a9a80cf019c0ef400d80ce0032078c0672265035e033871c8173019c05c40d580ce1d2a05ecbbd0cfe1a1417084428147205c55e40a1a9ea332204dd4f3199d02265f2844e810f0f2c1e986008087059c02140858a1249d2021c1b1032e21ac02183772409020e36c94c88103020485c869121c50206345868d216901fe2f290d880fb0454a4680a11465019e04380ab00fa22cc033884f220a021a03ec067109e021c882807d02fe254203ec625010d019e07b8067039601f40d480d5010e04241ba807f1652246c2dd80e114ce2c6a03fc0d50ffe051a03ec07d01ee03540d48109010e020463d8b2901ad01f607b812303520354473809a80cf035404281eb00ce01f40d480d500fe020c2dd8221043e227c60586fb0df23f2405e829f1655020e03f87dd010501fe033807d01aa06a4040839d00fe026a033c0d50352021427b80890fba019c041c0f101060482033c07d011206a406a8221043e019c051889f0b2a302c14f85a50345028ea85808680cf137403381a9010e04a42888920811307ac06a40858ffe13740c9407d89ba03540d48117010a01f42638174810b022404287ff26b603543ee81a903d2020c0e9409b8212021c2ae80d680cf035407b819f0136213488487ff035204240b5811300ce00ac27b89110146244a0b5c1a904fa042404386e10a361c54387891102c624d435d816b07020e1c73188f6828f06a40428089005613dc48885471225026e0e5814701361ffc08481d9031e07ae0d48ac501ed076604480850ffe)))) (q (q (ReplayFast.packedGroup 6 0x4b6002826d07fa433c21b8f24823b0764076c375040502ee03e817519e101a60e0871501da07c4034809b01760b341528047261902ee0e080ed28f60332034c1c10e2a03b40f8870d26fa523491d4055847e002e0bf802b28fa0154145800b0b0600a408e8e2080ab0a2c034805500c30dd410b405580d200ac03081b7007205fc0c485b300aa02ec1ba8226817700e4003811f098a10ec9898375060202ea034c02b02fe06241088223009600e400283df027e001c02ac4cb00a90186145817f007206242d9806928fa00ac1858061000e114c08f8583098a02ec1ba8203042209dc09686c112a64a9c989828f0c9e200418b83190db613e440f85d31fba0f5c5bd81328177001c01c80bb03b2085c40188050d8210ec41688690de64f3431c40698056089c1ba806880731e141044003800600e2149c0030b01062600181888523000c68940d1800603420dbc003036d04b6001812c8177000c05d428f8006314a145c00318cd0a260018370850f000c5bc42858006311a13fc003158109ee0018cd484ef000c571427380060a82138c003111908ee001823a84db000c183411f8006047a135c0030f5d097600184b284b7000c5f341118006044212bc003188909160018be08487000c876423f8006457a11bc003138508d600189308463000c728422b800634ba113c0031985088e0018dc4843b000c6ee421b8006388a10cc0031a55085e0018ca2842b000c71342118006364a107c0031c6508360018c508417000c659420980063762103c0031a4508160018bc08407000c6f0420180063a120fec0031c6907de0018e5283d7000c69e41df8006390a0ecc00319f9074e0018b9c8353000c56d419f80062cf20cbc00316dd064e0018e40831b3584066417ba7f2001a0abd167049e0d8ca48414f829e30dc1748c02829f0b7c1718dd2828b00c400e80330f99050e1ef800482774e940034133872e1aca030c4cb00c103be4ea811d298a169c077869b213504761f7811c825f152c0034129927a001a092c3dd000900e671f8e230072209a090c031126d04761fb814281c30c2c10f8279048a53aa06dc809061604849ed40b78e2212d2059d0d1219a14fc81240ab9702273c2dd8c2080f33b3c29f8f3c80ef051402540718f56030a025c0690e22012c6d48dad0c362d82025c7b9009636b4583806913020014038860d028d01c62dc94e511123434057839900e24ad40a4404b960e012c6d481151539012e0258b6080d336bc001c0ab0005012e30f8daf0c361c446d64049875e507201bc9f102ae133c27840278d5a305a009d43f08f5000e273806900961b8400180c10cda00da001c66d0096012400980770c9e000c46192f507ae1c5401386e3000e213c42687ef221201e203bc5bb015e01dc9b64079800647dc05b832108d5012602586e10026000c54d807900b20ffc3d6804902d6439a03cd2f50095004e009866d00d1004e02586e100f22a6c03485bb25ea2fdc057920717ae0d4c009407980961b84036c12f0182439a025c55d0166012c4e8806d1b5200ac89f406d8096346c35e800500f236f4371884d0fee213c3ff89d1016601a406d8a75023a0384003806d0e1103862ab84c521fe45f431184391b92375c6e540db89e61b840af853680f3012c00287150c46372a025c36d06ee01e400289d10e1a19d40258623186501e689f879d061202cc03480050c461c2427b807909c6089c73a4079870e00ac382855f06ea1c5403c40b3800a1b84001806910ba374489f870909ee02cc003884f024a1fbc91b81d8816745e44b54037800a00dc30886151aa900de0028c530c522c92009c0db11323f249b68d0d17ba009c059912d002600dc2dd92f5222e45040cb8005017a247206dc0270166004c2dd80af25ea24242a840378b7602bc06d8a87006d036e9b68899225a1bdc7e44013804e02cc2a6936d18d200c497a9117004e036c42a80e10e1a1c3c37d89ef0025038601392f5228600c442a80b30aa2038488b80db0b3a27bc0098fd10d0a0634065802b1751038607085bb09f6228433583a6804f16ec057936d2766009c10089292215008e0618b410045041612f8f2681b71c2c388871325ea001406d91170266247206dc70b0b7602bc97a936d0d9a04ec06d844d292e064c28e8105025104ee2dd870b01b602cc38880af25ea152c67f851d0255036e366871125ea4ecc2258c6d05ce165c33c80db0fea49ec26c8eb5270904ce2dd84b5017a0b9a095c005096a4ad448e40f78a1a001205ac6150009001e05a8005000e1c446db862716c5034e30c8004816b001c388800506ea333c3138b3081431834002404f821208b2003c04f11ae1c34003404f816a013c00386eb01420a340248c18814302d406980a129e9034e07b80d3016a2c8c034804f1992239c62e40f786da02d43758007009e01246d940d3816a1bac003804f0092309a050c6eb000e0124027409b91ce05fa003c00700d22c8a003c00701361894591409b813636dc5f6804f11ce20f204dc0a1013502d659180b50ab902865918617014103163138004816b02ac5914095861609041b24093893a0012041c3e10009013e027837d2859013e9f88ace807b02dc517811280732eec71f4005807a1c4c0028783132e020c01c8c6b007a1c2c64b86c10ac2013c53881d506da) (q (ReplayFast.packedGroup 6 0x196147825d01f216d41ba820312a602ec025851b0245016e56183668053015404d801b11ce00e401485550e2e04242d282b70346026406682752a564edc1b48367003e1ac43558725058e0b4408e8439010e0a3c12e8353207609ac85c40558e1e013c04d811511ce023c02d872f00ca022c36b830b23de2be4192826900aa0a3ca66867d01b649746b184c080ab193c01c85b50c6a0a1c1ba827f105e084402a87e108760b5c9e7846681170d4c03280e501160aaa072c08f00b6239c08a813d01361c3c04c84bb04e2031e10490dc8117026c04788e7022a04f4387804f007250c409f837508760874510822280cb023c38781150136239c01c804f00ca09bca95813d01150196110821f0136023c397870f009e239c01c8115027a01942dc808b0616036c499852e81170d4c1ba8211044610ec10e849f096a4372032c21f009e0a3c12692ef06a60a440328375040d016e38788e70072026c08a855501160f5c02d89af018e08da02dc09b01160f5c2aa870f009e239c01c811500b603e4063c43b050e0a14987880304fe1f7c41b405b8e1e239c1fd83f30dfe073c02d408b91ce00e409b843b15ea045409e870f0136031c045809f013212ec13890f1024a0a140158a6913f5031e09b88e7022a04f4387809b01ca031a09bc115009e03e61ba821081cb4bbc1a940c7896a2c12047c04f11ce00e408a92ef0052039437f86fb0df24aec1b3836504d209d435883010d5e033408e8099087248d4a1d81a5265a176c083828f04260c742da87a48053047c0bd8007011e1ab41e8802880ab015409b8829107e0a1c889827e80ab19441434029803e27b43f640218e2200445f981cf0e1a006c02a80a501f2078c0ba8029018e0c4c0108ad314de2c820f1c70d0036029407c81151c42069459081e3066d0156388801117e61c3402a41fd814a069459081e50b4a16b400380ff298902fe10b821903fa02fc10a420b841e194c0fe4209a1c214fc814414984120fcc0a4851d2255082600484e90cc908164c680d30891074e30d8293040a4f2c0e941ed8d3e12f20c0c71103e208240c081ed041201a438884b507ea39b2104c68903da031425a83f5047107b638981ec83e707c45a580c51a7107c605080b5161107b614780a1016a1c5458441c38386233a002c42b000907662148004838310b400241b388660012039c073000906a621b8004833f10bc002407580ea00120c8c431000905fe213800482d710d40024163894200120a6c53b0b15052e29d84da827b14ec229412d8a761152003c54d000d047e2a78006823b154400341178896001a084c577000d03962bf800681c3135c00340c989a2001a060c11701c10226045810880ff22a40a6406d88060ff2027c04f0e1a058c062819e809f013c0b1828b011201fc145404f809e034c0c4404f83b2013c145806d02c623d403f80390b72058c10b82351a1a04f405785d7044e03049e58006818308d44948bcc817716d435f81370876130c4159475249d02a6307813d051d002e38687150015013e08a804e811308fc00883670022022450b80070e1a4d1438a80550416073c089803902fe06242d981d904de02a410686c3070e032418089f481530044a5d408980221c540e7803902fe06242d9870d03b210e4063802907a60f2c2aa903b06ca0d9ca5d828f0d5609bc1068db50d862ce203fc27d00fe058c008836680ff08fc47393c480fb2dfc00240618eb20642027c1a906f24d12023d12d03d900be0d9853080231c3402380110e2a0152008c047002200bc686808880230184972871500c2011c386804f22f601f427b8c83089e2f548aa917b0dbe1a7c1478035004213341e2844d1072094c054814b09e2047c1aa807f002101f60238061009e08b41b486af0c9624f40608b0c809f320c047807d047d011e386811d047e13dc030811d17aa0a3c023823d031216c415282a928ce039438a8381276e013c04f838b06d2156489c8b01017504760308047054a0aa417982f528ce039438a817f0e1a04740968453047e027c0b5839b25cd05ae00383690ab20d4c4648b0115960f0c099c26d016504b6120855903922e6208ec70d00c21c5408e836922f61ac40148552823b1c543868061070205fc01c81890b660da405dc301061602ec08e40478e1a011a079c49b0009011e07280610e2a0e04023816b023a2f5414781890b62084c35f80f306ea084409183e30ba6207427b910904ae1bca079c5b104f6044c2e9881d09ee44244378006808f08fc030804706d203cc04f872c81e705fc18882288177001c08f8111036e41da030c061053a011c0e04061847e0184003804701e6068a030c27d01ca05fc38a812d0dd6001413c80470a7608fc0058245031200e413480bb05560244099806081cb011c072412d808e03940968047038208fc079c27d059a1c54386809901e619ba0e0c1a3047d04b6096823e826716cc21d946b07be101a096c27d0e2a1c34005825a81cb2c8411f40bb853e1cb411440478382011c05d870d0ab102ee0e0804705e60bd41458809019901a63108004808f011c1ad804700d24fbc11f40698e2a011c11f81c101324d42023c28b047e01a416682a5008e0304986406980d21c540e0813303e6039438688f3054e0d84a3d809b001602ec096413f80c20842099d47b03c5) (ReplayFast.packedGroup 6 0x16e4444806f1d55033e06281f1153e01a43cd80cd8022052444440c9818a216a05fc0110d9a1adc44440bb84a2093c065803102b902de757824b29ca15d204cc09915322a9204cc567013102ce791906b04c242ba054c8c70c6e05f2053c1a921ad027e0008105133a12e4013409b8e22004204cc55b152d024605b8010811f1c4c008408b80ea3c62044c5e721c1021e065858880ff045c3254011802208fa032c4eb018e04ba031c0b30366321a02dc74502f1015693a801308e9013e0638c8703824364813853f21a900a61a785250052009c0278f271e5606448178f24809f0d3c292816b0352433c81790d680574b6ca7283fc80531c44389834f0a4a057c01480131e4e12d40b590cb08e63e5422c84b92166099c14c8b908027004c25a40298e261c4425a8459069e1c2c29288c70b1200240bf819f1e4a3cb4239846d1d2e3ca40148039028e00ac27a87491d7a1f6422f81710e8e3aac48f8eda807317842f28f2f00020b4c342402b828e159c2874029896a11b47948f2d0e161b4401486ad14a604ba014c5df078212340318409096a116446385fd0bee08bc124816f0d062b4425e8f190c5e3b6c067844103621f543e980d523a20acc1658cb11e45009e0cf80051e55008606280d30369007e829868d2085006e85f81d92181000e28e823f0a3a00ac144851d000500667a6853f1e9d00568678f2b03b2435a008c0030515002e1f883f91591000e12180290312000c38680d3050d000e005871500520624008800306ce52ec1b2826904fa09e40278301062600e42d9801500fe20ac41687f110ce006c28d85ab0032068200dc1b7106613140fb82310096329c1154019820e0a141ba84c309ca084200ac0a5164216b40d281e508fa2b4caa28c7e8007002c00a80030b4a2c82001c00b002a007c0e480110036000c3588369189a09e4013814c8007002c00a801f005206244e380390b661c540e485550702004400d801900664edc02d8883009e09a40b9807f01a220ac41687f110ce000c35084c30de6077a001c003021a139407c401f8b3e0ada00cc00b0e2a00a400a89c703921c942aa83810022006c0c4801f003231341d686ab0d5e0534168804f1282019401c401980720c2c61f8369051e097413487770c06080200ac00b00361c5401481890032015400a834d0042016c0448039010e050c1494089803609f44c882d525cd021e0058019002a14a400d834d0052008402d8055002218bc043808906aa04f44e780b28113313461f840a810f002c2d581a080b704640904021814a2c8407785ad034a450408c8ad2802b0044005801b0e2a00a40c48015014a2c842d681a503ca53fc23e8479020e0f5c4e58c7f08722b2c9db938d04d200e49ae882b0fe22384139401580b6002c01081cd00520e040088715031200541858369271a09a401c85b300fe20ac418882f103e1fc43dd87e1281e023c470821b0246064c21d84630d220ee200ac00b004207940f380550022006c0148c4d06b21abc1b080150c8e04f41fe80b2804301541c0800b00360adc0d181a1020e016c0438c4d11060c4ca7f85230041021e048800b0052004438a8189061602241b4803904d216cc03f882b105e1fc43f088e108d2086a03fc63528d6082a02dc02904d901561c080110016006c01481e107360714ab08b21056e01544ee801f180e04641ac84050265015600582b700361c5401480350066015403f89ba80ab00cc08382b7164200440148189004245ac0688359017e103c0a18944804306dc0148011003606240888021271a2644180804f0c9e03b437888630f4e1fbc422831d0b9e23841424021802204440db800b0e2a00a40c480390b6600841808845009e218c1438375276a080a010c029031200e42d98011022206dc005871506d209a402780210c6a38e441581f7185607aa010c08b007100661c0800b0e2a006c01486a90d5a1ac41b4938d04d209d413c801919c207841cd9561056e443c140801f00b60f3c6da40198d624e341b482690d5a1aa41c0801100161c5400d8029189a0064010805509a60f1c266805b031200e404381d30475021e059832d0f3d016e01c8189051e09740538e390c09015600886b1271a002c00d8019004200a41b4827900aa027c00f85ab221d01560d181a503ca2dec07f826d06b602ca010c3d102590066358836904ea02945038019139611f2008c00b0042068c0f280110252001c06485348023002c00d8021034601540f3801080ab0d9c13a8a7c8043002c00d809f0132008402a81090319015600d809f00420264008402182f6001c070801e8023013c00889c71956016c076401183fa002e01080290312026c01c800b010e1c5c00881cf06ce52ec1b2826904ea1ac435586af023a001c21c92350aaa40ec9ae8055051e20b41038db510ce1b0c9d0405b870200e41b486b10d561abc185811d000e10e491a805b1e36493c1688601051d026e13e836700221c5a005c09b001609f41b38011050d002e01080870052062401c80a90022013c00580bb087603e205dc04f06ce09a4a5d85b300aa4d7410381e9024502a6143809b8d121c5a047c31b009d00860108716810f080c02ac375009d00a601480550136006c4738039022a021a045c28706ea194c1014087809e03e414383750406065c9e580a90095))) (q (ReplayFast.packedGroup 6 0xd6005804b00ae026c020808f006a14c403484b501c6001c03a80f302c6389469481351d7901a6020808f00ae012c00580350a62026c449806900fe029403c847b013d01e602b809b0096002c0478041006a14c4449806900fe459c03c8a3303fe168203fc2f9044a00fc06080751dd501e68b3808f0082015c025800b006a14c4449809b00ba12e40d78637291a52ac51d803e806b026c029807922ce01fc25a84b9035e5234011824b1d5e02dc01a912b01da030417480e51e3101fe03c80530136001c0b180ab017201fc05382f90182418c1ba8b1e8173539408a91cd235902ae04d80a280f3026c05f8079000e02ac051c375014502ae029807f014e0be412a40a7a74633c4a6283c5170101fe469822480f312e44ce4069818a002e02b809b00ba023c58480ab02c6001c0d7800b00a60054068801300d249ec2fd406980ba459c12594ab00f200c401a85c5029601fc3414023a9ca3abc05f400b811e026c5848163000e012c061863703aa3b6c061808f013618dc3d58b09015603440f6816b00463fd400584228097012c5a1809b018a3482025c0690246000c029804b014e02e409a80751d79029e02b809b011e2c24055889301a62d9a034c057011e029c03480c301362c240b18007118e12e400a804b01a2046c2c48561198e1a3485b40698172005402586c9018a0344025809b1bbe158403480bf11121fd41eb915900f501a60348dca8173026c0628a78814f137404d808f014e2c2405ac15f00dd029e0af80570136023c0b180070c6e1eaca7f80d103da01bc01180d315922d9c2dc80ae80af023c05a809b096a001c02b800101a20d8c75690f91d42055c06e8b090166029c1c140b5811e026c05c88b901a202d205cc08f01a202d45848163000e07b40d78251011e12e4584804103e208e40f98115017251da05ac08f016a055c12c809f030e107a05ac041011e0e9c0738ead1d4202cc05a851681cf00ec08a8259013e25fc20f40e5a166076485840dd800e058c1c182bc80af015c06e80ab02c6066471440dd961238c41198d2880af03cc0498057161100fe112803f01ba418a071c053096a04e4003404181364a14062804081c3058c8d740cf824e07bc07388a71f69003e0f7808b019e003c07f40cf824e03bc453861b1319031e865819f1e49006e00d8f22818311940ee40b9829e2c745b482e51611016e0fa805a816306ac85940ab819e12d400340a781e602c2050c09b0182005a020c04115ae2c9a041c89d01061e4a008c1810021026633180108113303c0084087a2a6004203dd4a9002101de296801080cf148400840658da2004202ec6cd0021014e295801080830dd447240278dd2004200ac5250021001e0088041002a149400380bf0842009a003c011000e0054292852b185a25fc89580f68083004400380151e560104014918d216a038c2ef805d03fe14b4292824b27ca032c15682d3218a1c2c2c490e321c2305424881bd00ce046c05c82e90f6a32041c9402980520042020c01100523a82003c04103360004008800729ca1c4402990b505f20b14a248afe80a7010413190708083004400a852500ee0044003871129ca2c2400a852d008202845d2404180221c44584867300220384385811a800f001c45d801120e2001c79580150a5a266c292819b0082098400090b5058a0be417b870d076202ac03d4007a0e2001c85a8f2b04c2026c5848011002a14b4292870b0041001e83880071f323cac1328011002a14b4292809b05061c2c04382c70592305408d4007851a41c4795826500220054295800701ca11645c84015802200540038f2b0186099c12f90b5000203ac16288d0802b0044389808900ca3f340038051002a28a4573401580ca069c0088f2b00ca0054044800700a6029c38892b5278e041200ac18b011214c4279904f00ca3f3400380511e56005406c85091ff606b40b091c50ef2276a044c08901f2009a044c0110a4e000c032813b0e16001c04c808880cb019427780c68157158487040658022009c03287130a6213f405580c7a19e05ac79540ab939e108c07e841480cb009c015c421083e000ca7f4027804e435a003cf2b000e00ac93a80a6805703ec827802b0b3e031c08f402b800e03ec82781090306057c29884eb00ca070c08e4007802204240c180fb209e1c4c0018107033a057ca7f86cf1e56029c0b5850109fa107c8678007005611e40558a26821304247958509014d042600880fb209e06fc0af81690212149c68b81ee821300440af8a1e81f73cac0af8167097e3f3402280fb01ee483c2849275018e04a4a7f912a820f3cac0af81ef024e413c0b38fcc820b037443e40ff8216014207cc003205d03be008871318ed022e087808a81db41bc83681d91dd503961fe82f1219d03860b1859081b707c467680c5166d03560628069154d0346385801080f3004412894ab0d5a508a002c1a90322001479d401981a201e406a816b00323b5206ad0f10a7e40c203cc1a9032201e2068c0d1035206447a040d19e9e05ac87940cf82c6024c5c540c9804e3c9c053c027014d022e0f7844918f101be062806f011607c4363408b83e233b2037c0cf018a032403a806900de31f467281d50b72222476d80af03de2ddc095808b022a2c7a037c01100d201d436680cf018a0dd40918dcb021a) (q (ReplayFast.packedGroup 6 0x11c81c802100c100060038001000a019400594c90a1202fa005c0010b72001c002833f067a002c018400980a200340c240078002001400580070686548400d400780020014123800d0002026c0048003019a001c00780d50185003e0f787ab146e081402a807c800f12d4071800700de072a004c0050136002400785310b72539444480af03b600ea005c00d0136231c00380c9001600ba006c015001a0014000809b0032004c00b801d0972231c06f802d067a00c435685c30b7217b4037955b1612315400f800302a22bec03689190c161edc076401d800a0194003801d02a6071c2988129004600943008085205e018a011c00500ca0cf419a80c8803b0014016833d006217b40644017813600ac00b84b905f2001c5908138802f00ac04d8005003a001c25a88c7005a091c19e80310d5a16e42e085ed0046523400b894c8063001403281d713d100b60028065004a180428489e8803b026c002806509260072015c09b000a019406f8b77000e007609c802b0b7202e42fc4013803200540068001013600141a1801301be2ddc003801d027202e4015cc1100450076000809b001a005400c801301be2ddc00e4013800a01941a3830f0136004c24b87ab139e25140378b0902d60644346800700923c62011c2f9007d004e061800500ca0d1c1a1824913a6026c393955b0026000c20d8959015e246401184b9006a029c17c40238c1600fa009c53124ea004c071847919e2452c141803e8033008c04d84bd01be0062011c015001a0014032802306860d146698089241e0c34015850901ee013c4e589088057001400a806500460d14186808919a600941a1800d2ab6001c000809b13d22d6c6708531017e011c1a6825511f2217c0e54023800217cc064401d810201bc584401b800a0eac945824910ea547a00ac01501360014006955b035e231c1d580df012a006607481a2802f001404385c11642005a00ac00d000a00040648131002a369400d951f2a420c3c4bb8ae10006006200dc509038a315200ac0050192019435884fd06690046002884909fe15c2006c0290009002e04d80e10045000604d801100160054001802b1d560074008800500563aac04d800b09e60c7c00d85090a024e0c75e8f2d1e52017c07a81bb028212248e280010972037c0d786851e323b6c0068f2e80030044002800b0002005401588b70036019427e912d005a3c9418f84f31d56142475e80f50a023cb40dd81410ebe1f4c9c18f29000e321c443402d80060f0c02c92db03b654ba00dc0c9002200140158eab0136002c18f801b096a3b6c22c802d1e4a11cc0188e9710963af2016c01102fe3c9a015c00b002a00140008003028a4fea000c09b0022002c00a80011e4e03240bf801b096a00e47928edb03a211cc0d1401d804600f417781631e5e2ffc00340018022002c2808509002a13cc7759117000a0c7c015841f07763c9475e8f2d1d56013402f81bb01ea05043af80d703f207ec00094491e150046019801d0016005400184f3000a026c06f81af118e12e434280410d4e026400883ab013a09541859449049a25cc5c49487006e00b405082ee80830014032850909fe15e404f403780e601d4002831f013a0954581802d289203d405682bb0162123c0dc80f1016601f42ba8c04803b026c00e800b0066107c001801529fe142406f8070806706a4003401d8016005400e806b018500760cf801c806301140d3401d801613cc002831f003a14147fb80c90036412c06c876502ca499200ec00b000a4cbc00e809b0062436c0198bff01ed00ce04d867f0b76002c00a8b872096025c4e78033017a3f2c52580068063007404d800b000a4cbc00a80030062273c7e582ef116e00cc04881cb000d00ce0028015139e3f2c59d83f915be030c60f89fe803b002c86c80c9003a00c60b590ca803b006c82580150006108c1fe84731f96010c7ca401b802a00140bb91d880170014014800a802300140328011013215a41d54011800a2094a1b85708017026c00584210191002e29880110a6200140d788c700ca00dc04c86a707560c2c043834928923b02002c09b0016001400a80670036231c0aa8031251a06bc28480030496027c68b80ce8037002c00285090191001602580050842006c03b809f03e21e2c06d40058036012c03b80530016017405f80d1003a17ec2fe85c119c223fc0ae80071626001200ec00b009601dc02092d71fb6006200dc00b00360b4406885428037002c025816d00ee006c7ed80a90192006693a902f0032047a00dc00b0096015c02e80d100a60074019810102061cac2fa86b30b722c4c06380830035015e05d800a809f013c097404b80160564019815b1562007406580d1031e439a020c00b02da00548958033015100ee4448003013604aa011c003002a022a005c00b00ae026c020808f0076005445c804b0b72008c05f85d705a640bc03d404b8226012c02d84b5000e02340498d8e80970be4112899b0096418c0ca8dc280b70054052847b013e459c02d404b85f208944cd8b1920c500ee047800b1172023c0058113013602d453940358136001c05a81388017015c020808f0096002c01a8003002a031404d8069007612e40d7863700f22c8403f4079a9ca3abc4ce403b813601a403c8115017200ea03cc0a700fd01a625a80a3000d) (ReplayFast.packedGroup 1 0x1380d1011e00140148007000a026c032800300021ab427f89e9118e008a001c01100030004004800d03de001404d806500de033c58488a70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39544 : (runProg 6 (evenMask 217) (s39544,get4 s39544 0) p39544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h68 h77 h84 h90 h96 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s39544 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7262,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4676,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),(R Z5241 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,(R Z5688 u100 100),Z2665,Z2665⟩⟩,⟨⟨Z194,(R Z4003 u100 100),Z7575,Z194⟩,⟨Z1064,(R Z4841 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R (R Z5351 u90 90) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u103 103),Z5869,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4263 u90 90) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5016,Z1235,Z1235⟩,⟨(R u108 Z2220 108),Z5420,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3254,(R Z6812 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z615,(R Z4436 u96 96),Z615,Z615⟩,⟨Z1553,(R (R Z5134 u84 84) u100 100),Z1553,Z1553⟩,⟨Z2446,(R (R Z5591 u96 96) u100 100),Z2446,Z2446⟩,⟨Z3498,Z6934,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7340 u77 77),(R u65 Z23 65)⟩,⟨Z909,Z4724,Z909,Z909⟩,⟨(R (R Z1816 u100 100) u103 103),Z5276,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 Z2682 52),(R Z5707 u100 100),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z291,(R Z4070 u96 96),Z7617,Z291⟩,⟨Z1114,Z4886,Z1114,Z1114⟩,⟨Z2047,(R Z5370 u90 90),Z2047,Z2047⟩,⟨(R u57 Z2940 57),(R Z6728 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R Z4295 u90 90),Z484,Z484⟩,⟨Z1355,(R Z5071 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2274 108),(R Z5440 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3322,(R Z6834 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z4464 u96 96),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1597,(R Z5170 u84 84),Z1597,Z1597⟩,⟨(R u128 Z2488 128),(R Z5614 u96 96),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3550,Z7017,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7418,(R u1 Z39 1)⟩,⟨Z942,(R (R Z4755 u84 84) u96 96),Z942,Z942⟩,⟨Z1894,(R (R Z5314 u90 90) u96 96),Z1894,Z1894⟩,⟨Z2761,Z5786,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R Z4162 u84 84),(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z4931,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5387 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R Z6757 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z4330,Z519,Z519⟩,⟨Z1386,(R Z5088 u84 84),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5510 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z6860 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),Z4543,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5192 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z5634 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7502 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z4796 u90 90),Z982,Z982⟩,⟨Z1937,(R Z5334 u90 90),Z1937,Z1937⟩,⟨Z2843,Z5844,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),(R Z4202 u96 96),(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨Z1194,(R Z4966 u96 96),Z1194,Z1194⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5403 u90 90),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3071,(R Z6787 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z547,Z4383,Z547,Z547⟩,⟨Z1484,(R (R Z5118 u84 84) u96 96),Z1484,Z1484⟩,⟨Z2407,Z5540,Z2407,Z2407⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨Z788,Z4635,Z788,Z788⟩,⟨Z1726,(R Z5209 u96 96),Z1726,Z1726⟩,⟨(R u52 Z2619 52),(R Z5652 u96 96),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3677,(R Z7179 u77 77),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R Z7295 u77 77),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5245 u96 96),Z1765,Z1765⟩,⟨(R u52 Z2670 52),(R Z5695 u100 100),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4018,Z7581,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R Z4848 u100 100),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R Z6714 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4274 u90 90),Z452,Z452⟩,⟨(R u57 Z1251 57),Z5037,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2224 108),Z5425,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3263 u125 125),(R Z6818 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z625,(R Z4443 u96 96),Z625,Z625⟩,⟨Z1562,(R Z5138 u84 84),Z1562,Z1562⟩,⟨(R Z2452 u103 103),(R (R Z5595 u96 96) u100 100),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R (R Z7357 u28 28) u77 77),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4735 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z5289,Z1822,Z1822⟩,⟨(R u52 Z2686 52),Z5733,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z295,Z4094,(R Z7649 u28 28),Z295⟩,⟨(R (R Z1127 u94 94) u118 118),Z4899,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2054,(R Z5375 u90 90),Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z6735 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4300 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1369,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1369,Z1369⟩,⟨(R u108 Z2281 108),Z5461,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3328,(R (R Z6842 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4474 u100 100),Z705,Z705⟩,⟨(R Z1602 u96 96),(R Z5175 u84 84),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u108 Z2498 108),(R Z5619 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3566,(R Z7053 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨Z961,(R Z4762 u84 84),Z961,Z961⟩,⟨Z1903,(R Z5320 u90 90),Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),Z5796,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4172 u84 84),(R Z7740 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z4940 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z5391 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R (R Z6765 u68 68) u77 77),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z525,Z4343,Z525,Z525⟩,⟨Z1391,(R Z5095 u84 84),Z1391,Z1391⟩,⟨Z2332,(R Z5514 u96 96),Z2332,Z2332⟩,⟨Z3382,(R Z6866 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4587,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5196 u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z5638 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z7128 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,Z7516,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4800 u96 96),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5339 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z5850,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R Z4208 u100 100),Z7797,(R u71 Z364 71)⟩,⟨Z1200,(R Z4982 u96 96),Z1200,Z1200⟩,⟨(R u108 Z2164 108),(R Z5407 u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z6795 u68 68),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨Z573,Z4400,Z573,Z573⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R Z5122 u84 84) u96 96),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨Z2415,Z5551,Z2415,Z2415⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩,⟨⟨Z802,Z4644,Z802,Z802⟩,⟨Z1735,Z5215,Z1735,Z1735⟩,⟨Z2651,(R Z5669 u100 100),Z2651,Z2651⟩,⟨Z3694,Z7204,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z7309 u77 77),(R u1 Z15 1)⟩,⟨Z859,Z4702,Z859,Z859⟩,⟨Z1787,(R Z5253 u100 100),Z1787,Z1787⟩,⟨(R u52 Z2674 52),(R Z5699 u100 100),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z247,Z4042,(R Z7591 u28 28),Z247⟩,⟨Z1079,Z4863,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5359 u90 90) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z2897 52),(R Z6718 u68 68),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z461,(R Z4279 u90 90),Z461,Z461⟩,⟨(R u121 Z1279 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z5432 u96 96),Z2232,Z2232⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z6823 u68 68),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4451 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1574,(R Z5146 u84 84),Z1574,Z1574⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5602 u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3521,Z6985,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R Z7372 u77 77),(R u65 Z31 65)⟩,⟨Z924,Z4745,Z924,Z924⟩,⟨(R u52 Z1830 52),Z5296,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2735,Z5744,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4128 u84 84) u90 90),(R Z7689 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z4908 u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R Z5379 u90 90),Z2072,Z2072⟩,⟨(R u121 Z2963 121),(R Z6742 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R Z4308 u90 90),Z499,Z499⟩,⟨Z1374,(R (R Z5080 u84 84) u90 90),Z1374,Z1374⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5480,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3341,(R Z6848 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4494 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1608 30),(R Z5180 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2509 57),(R Z5625 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z7069,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7450 u28 28),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z4778,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5325 u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2826,Z5814,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),(R Z7745 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z4945 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R Z5395 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),(R (R Z6772 u68 68) u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,Z4359,Z535,Z535⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5103 u84 84) u100 100),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z5518 u96 96),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨Z771,Z4606,Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5200 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2576 52),(R Z5643 u96 96),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3661,(R Z7136 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,Z3976,(R Z7526 u28 28),Z159⟩,⟨Z1047,(R (R Z4826 u96 96) u100 100),Z1047,Z1047⟩,⟨Z1957,(R (R Z5343 u90 90) u96 96),Z1957,Z1957⟩,⟨Z2855,Z5856,Z2855,Z2855⟩⟩,⟨⟨(R Z386 u68 68),Z4232,Z7803,(R Z386 u68 68)⟩,⟨Z1207,(R Z4986 u96 96),Z1207,Z1207⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5411 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6800 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4412,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5126 u84 84) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2426,Z5576,Z2426,Z2426⟩,⟨Z3447,Z6910,Z3447,Z3447⟩⟩,⟨⟨(R Z808 u96 96),Z4656,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1744,Z5228,Z1744,Z1744⟩,⟨Z2657,(R Z5674 u100 100),Z2657,Z2657⟩,⟨Z3710,(R Z7238 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7325 u77 77),(R u65 Z19 65)⟩,⟨Z879,Z4711,Z879,Z879⟩,⟨Z1791,Z5261,Z1791,Z1791⟩,⟨(R u52 Z2678 52),(R Z5703 u100 100),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z287,(R Z4058 u90 90),Z7602,Z287⟩,⟨(R u30 Z1090 30),Z4875,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2038,(R Z5366 u90 90),Z2038,Z2038⟩,⟨Z2914,(R Z6723 u68 68),Z2914,Z2914⟩⟩,⟨⟨Z473,(R Z4290 u90 90),Z473,Z473⟩,⟨(R u30 Z1294 30),(R Z5066 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2241,(R Z5436 u96 96),Z2241,Z2241⟩,⟨Z3317,(R (R Z6829 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u30 Z664 30),(R Z4459 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1590,(R Z5155 u84 84),Z1590,Z1590⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5610 u96 96),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3545,(R Z6996 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7401 u28 28),Z35⟩,⟨Z935,Z4750,Z935,Z935⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z5774,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4140 u84 84) u96 96),(R Z7696 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z4915 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5383 u90 90),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3020 57),(R Z6749 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1378,(R (R Z5084 u84 84) u90 90),Z1378,Z1378⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5500,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3355,(R Z6855 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4523,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5185 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5630 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7075,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7490,(R u65 Z71 65)⟩,⟨(R u52 Z974 52),(R (R Z4787 u90 90) u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1924,(R Z5329 u90 90),Z1924,Z1924⟩,⟨Z2834,Z5822,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z339 7),(R Z4191 u90 90),(R Z7751 u28 28),(R u7 Z339 7)⟩,⟨Z1183,(R Z4949 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2128 121),(R Z5399 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),(R Z6782 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z543,(R Z4372 u96 96),Z543,Z543⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5113 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2403,(R Z5527 u100 100),Z2403,Z2403⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩,⟨⟨Z780,Z4619,Z780,Z780⟩,⟨Z1713,(R Z5204 u90 90),Z1713,Z1713⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5648 u96 96),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3670,Z7155,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,(R Z3988 u90 90),(R Z7568 u28 28),Z163⟩,⟨Z1054,(R Z4835 u96 96),Z1054,Z1054⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5347 u90 90) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2864,Z5864,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R Z4258 u90 90),Z7834,(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z4990 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2212 u44 44),(R Z5415 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3243 128),(R (R Z6808 u28 28) u68 68),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4424 u96 96) u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5130 u84 84) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2433,(R (R Z5587 u96 96) u100 100),Z2433,Z2433⟩,⟨Z3471,(R Z6925 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5237 u96 96),Z1757,Z1757⟩,⟨(R Z2661 u116 116),(R Z5682 u100 100),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,(R Z7251 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7265,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4680,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z5242 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2667 52),(R Z5691 u100 100),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,Z7577,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R Z4842 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2875 u103 103),Z5871,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4264 u90 90) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5018,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2221 108),Z5421,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3255,(R Z6813 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z620,(R Z4439 u96 96),Z620,Z620⟩,⟨Z1554,(R (R Z5135 u84 84) u100 100),Z1554,Z1554⟩,⟨(R Z2448 u103 103),(R (R Z5592 u96 96) u100 100),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3500,(R Z6936 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7348 u77 77),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4727,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u103 103),Z5279,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2683 52),Z5715,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z292,(R Z4071 u96 96),Z7622,Z292⟩,⟨(R Z1123 u94 94),Z4887,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2048,(R Z5371 u90 90),Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z6731 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4296 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1358,(R Z5072 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2275 108),(R Z5441 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3323,(R (R Z6839 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z4466 u96 96),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1598,(R Z5172 u84 84),Z1598,Z1598⟩,⟨Z2489,(R Z5615 u96 96),Z2489,Z2489⟩,⟨Z3551,Z7021,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R Z7434 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R (R Z4756 u84 84) u100 100),Z943,Z943⟩,⟨Z1895,(R (R Z5315 u90 90) u100 100),Z1895,Z1895⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4166 u84 84),(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4937 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5388 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6758 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z520,Z4334,Z520,Z520⟩,⟨Z1388,(R (R Z5089 u84 84) u96 96),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5511 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z6862 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),Z4548,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5193 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z5635 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z7100,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7512 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z983 52),(R Z4797 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5336 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2847,Z5845,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z344 7),(R Z4203 u96 96),(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨Z1195,Z4977,Z1195,Z1195⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5404 u90 90),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6788 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4391,Z548,Z548⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5119 u84 84) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2411,Z5541,Z2411,Z2411⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨Z795,Z4636,Z795,Z795⟩,⟨Z1729,(R Z5210 u100 100),Z1729,Z1729⟩,⟨(R u52 Z2620 52),(R Z5657 u100 100),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3689,(R Z7185 u77 77),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7298 u77 77),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4692,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R Z5246 u96 96),Z1767,Z1767⟩,⟨(R u52 Z2671 52),(R Z5696 u100 100),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4022,(R Z7588 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4852,Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R (R Z5356 u90 90) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2884 52),(R (R Z6715 u68 68) u77 77),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z453,(R Z4275 u90 90),Z453,Z453⟩,⟨(R u121 Z1274 121),Z5039,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2225 108),Z5426,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R (R Z6819 u28 28) u68 68),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z652,(R Z4447 u96 96),Z652,Z652⟩,⟨Z1563,(R Z5141 u84 84),Z1563,Z1563⟩,⟨(R Z2453 u103 103),(R (R Z5596 u96 96) u100 100),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3506,Z6948,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R (R Z7359 u28 28) u77 77),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z4738 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1824 52),Z5290,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2689 52),Z5736,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z296,Z4096,Z7668,Z296⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4904 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2055,(R Z5376 u90 90),Z2055,Z2055⟩,⟨(R u121 Z2957 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4304 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,(R (R Z5077 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u108 Z2284 108),Z5462,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3333,(R (R Z6843 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R Z4477 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u96 96),(R Z5176 u84 84),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z5620 u96 96),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3575,(R Z7056 u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4765 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5321 u90 90),Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),Z5800,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4176 u84 84),(R Z7741 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z4942 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z5392 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R (R Z6766 u68 68) u77 77),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z529,Z4350,Z529,Z529⟩,⟨Z1392,(R Z5097 u84 84),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5515 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3384,(R Z6868 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z754 u77 77),Z4594,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1698 65),(R Z5197 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R Z5640 u96 96),Z2556,Z2556⟩,⟨Z3647,(R Z7130 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z155,Z3899,(R Z7522 u28 28),Z155⟩,⟨Z1032,Z4812,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5340 u90 90) u96 96) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,Z5852,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z368 71),Z4211,Z7798,(R u71 Z368 71)⟩,⟨Z1201,(R Z4983 u96 96),Z1201,Z1201⟩,⟨(R u108 Z2166 108),(R Z5408 u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,(R (R Z6796 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨Z575,Z4404,Z575,Z575⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5123 u84 84) u96 96),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2418,Z5564,Z2418,Z2418⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨(R Z805 u96 96),Z4647,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1736,Z5218,Z1736,Z1736⟩,⟨Z2652,(R Z5670 u100 100),Z2652,Z2652⟩,⟨Z3696,(R Z7205 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7320 u77 77),(R u1 Z16 1)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨Z1788,(R Z5256 u100 100),Z1788,Z1788⟩,⟨(R u52 Z2675 52),(R Z5700 u100 100),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z268,Z4046,(R Z7592 u28 28),Z268⟩,⟨Z1082,Z4865,Z1082,Z1082⟩,⟨Z2030,(R (R Z5360 u90 90) u100 100),Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6719 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z462,(R Z4283 u90 90),Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5059 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z5433 u96 96),Z2233,Z2233⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z6824 u68 68),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z657,(R Z4452 u96 96),Z657,Z657⟩,⟨Z1577,(R Z5151 u84 84),Z1577,Z1577⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5606 u96 96),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z6993 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R Z7378 u77 77),(R u65 Z32 65)⟩,⟨Z926,Z4746,Z926,Z926⟩,⟨Z1831,Z5300,Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z5750,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z4909 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5380 u90 90),Z2076,Z2076⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6743 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z500,(R Z4310 u90 90),Z500,Z500⟩,⟨Z1375,(R (R Z5081 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u108 Z2291 108),Z5491,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3351,(R Z6849 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4506 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1609 30),(R Z5181 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2512 57),(R Z5626 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7070,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7452 u28 28),(R u65 Z68 65)⟩,⟨Z969,Z4781,Z969,Z969⟩,⟨(R Z1921 u103 103),(R Z5326 u90 90),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2827,Z5816,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),(R Z4188 u84 84),(R Z7747 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4946 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z5396 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3055 121),(R (R Z6773 u68 68) u77 77),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z538,Z4364,Z538,Z538⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5104 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z5519 u96 96),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3390,(R Z6885 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z774,Z4610,Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5201 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5644 u96 96),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z160,(R Z3978 u84 84),(R Z7528 u28 28),Z160⟩,⟨Z1049,(R Z4831 u96 96),Z1049,Z1049⟩,⟨Z1963,(R (R Z5344 u90 90) u96 96),Z1963,Z1963⟩,⟨Z2856,Z5860,Z2856,Z2856⟩⟩,⟨⟨Z387,Z4244,Z7809,Z387⟩,⟨Z1212,(R Z4987 u96 96),Z1212,Z1212⟩,⟨Z2189,(R Z5412 u90 90),Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6801 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4416,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5127 u84 84) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2427,Z5579,Z2427,Z2427⟩,⟨Z3449,(R Z6919 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R Z809 u96 96),Z4659,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1746,Z5233,Z1746,Z1746⟩,⟨Z2658,(R Z5677 u100 100),Z2658,Z2658⟩,⟨Z3712,(R Z7248 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7326 u77 77),(R u65 Z20 65)⟩,⟨Z882,Z4712,Z882,Z882⟩,⟨Z1805,Z5266,Z1805,Z1805⟩,⟨(R u52 Z2679 52),(R Z5704 u100 100),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z288,(R Z4059 u90 90),Z7605,Z288⟩,⟨Z1103,Z4881,Z1103,Z1103⟩,⟨Z2041,(R Z5367 u90 90),Z2041,Z2041⟩,⟨(R u128 Z2924 128),(R Z6724 u68 68),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z477,(R Z4291 u90 90),Z477,Z477⟩,⟨(R u30 Z1305 30),(R Z5067 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 Z2269 108),(R Z5437 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3318,(R Z6831 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u30 Z666 30),(R Z4460 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1591,(R Z5159 u84 84),Z1591,Z1591⟩,⟨(R u108 Z2485 108),(R Z5611 u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3546,(R Z6998 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7404,(R u1 Z36 1)⟩,⟨Z938,(R Z4751 u84 84),Z938,Z938⟩,⟨Z1879,Z5306,Z1879,Z1879⟩,⟨(R Z2745 u61 61),Z5777,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4142 u84 84) u100 100),Z7713,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z4916 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u103 103),(R Z5384 u90 90),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z3021 57),(R Z6751 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4318 u96 96),Z514,Z514⟩,⟨Z1379,(R (R Z5085 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2295,Z5502,Z2295,Z2295⟩,⟨Z3357,(R Z6856 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4526,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5186 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z5631 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,Z7076,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7491 u28 28),Z88⟩,⟨Z976,(R Z4793 u90 90),Z976,Z976⟩,⟨Z1925,(R Z5330 u90 90),Z1925,Z1925⟩,⟨Z2836,Z5827,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R Z4192 u90 90),(R Z7753 u28 28),(R u7 Z340 7)⟩,⟨Z1187,(R Z4950 u90 90),Z1187,Z1187⟩,⟨Z2131,(R Z5400 u90 90),Z2131,Z2131⟩,⟨(R u121 Z3059 121),(R (R Z6783 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z544,(R Z4376 u100 100),Z544,Z544⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5114 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2404,(R Z5528 u100 100),Z2404,Z2404⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩,⟨⟨Z782,Z4622,Z782,Z782⟩,⟨Z1720,(R Z5205 u90 90),Z1720,Z1720⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5649 u96 96),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3671,Z7157,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,Z3990,Z7569,Z164⟩,⟨Z1056,(R Z4836 u96 96),Z1056,Z1056⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5348 u90 90) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2866,Z5866,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R Z4259 u90 90),Z7847,(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R Z4997 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2216 108),(R Z5416 u90 90),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u128 Z3245 128),(R Z6809 u68 68),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4427 u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5131 u84 84) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2439,(R (R Z5588 u96 96) u100 100),Z2439,Z2439⟩,⟨Z3472,(R Z6926 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4670,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5238 u96 96),Z1758,Z1758⟩,⟨(R Z2662 u116 116),(R Z5685 u100 100),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3722,(R Z7252 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7273,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4683,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5243 u96 96),Z1763,Z1763⟩,⟨(R u52 Z2668 52),(R Z5692 u100 100),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4012,(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z4843 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R (R Z5353 u90 90) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2876 u103 103),Z5872,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4266 u90 90) u100 100),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u57 Z1242 57),Z5020,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2222 108),Z5423,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3256,(R Z6815 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z621,(R Z4440 u96 96),Z621,Z621⟩,⟨Z1557,(R (R Z5136 u84 84) u100 100),Z1557,Z1557⟩,⟨(R Z2449 u103 103),(R (R Z5593 u96 96) u100 100),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R (R Z7354 u28 28) u77 77),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4732,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5285,Z1819,Z1819⟩,⟨(R u52 Z2684 52),Z5722,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z293,(R Z4072 u96 96),Z7626,Z293⟩,⟨(R (R Z1124 u94 94) u118 118),Z4888,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2052,(R Z5372 u90 90),Z2052,Z2052⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6732 u68 68) u77 77),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z488,(R Z4297 u90 90),Z488,Z488⟩,⟨(R Z1364 u28 28),(R (R Z5074 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2278 108),(R Z5448 u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3325,(R (R Z6840 u28 28) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z4467 u96 96),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R Z5173 u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u128 Z2490 128),(R Z5616 u96 96),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3563,(R Z7043 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z7436,(R u1 Z41 1)⟩,⟨Z954,(R Z4758 u84 84),Z954,Z954⟩,⟨Z1897,(R Z5316 u90 90),Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),Z5790,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4168 u84 84),(R Z7736 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4938 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5389 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6759 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,Z4340,Z522,Z522⟩,⟨Z1389,(R (R Z5090 u84 84) u100 100),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5512 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,(R Z6863 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),Z4551,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5194 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z5636 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7118 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,Z7513,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z986 52),(R Z4798 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1946 u46 46),(R Z5337 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2848,Z5846,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R Z4204 u96 96),(R Z7767 u28 28),(R u71 Z362 71)⟩,⟨Z1197,(R (R Z4979 u96 96) u100 100),Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5405 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z6792 u68 68),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨Z551,Z4392,Z551,Z551⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R Z5120 u84 84) u96 96),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨Z2412,Z5549,Z2412,Z2412⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨Z797,Z4639,Z797,Z797⟩,⟨Z1732,Z5212,Z1732,Z1732⟩,⟨(R u52 Z2623 52),(R Z5661 u100 100),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3690,(R Z7192 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7300 u77 77),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R Z5250 u100 100),Z1770,Z1770⟩,⟨(R u52 Z2672 52),(R Z5697 u100 100),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z4856,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R (R Z5357 u90 90) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2885 52),(R Z6716 u68 68),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z456,(R Z4276 u90 90),Z456,Z456⟩,⟨(R u121 Z1276 121),Z5040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z5429,Z2226,Z2226⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z6820 u68 68),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z653,(R Z4448 u96 96),Z653,Z653⟩,⟨Z1564,(R Z5142 u84 84),Z1564,Z1564⟩,⟨Z2454,(R (R Z5597 u96 96) u100 100),Z2454,Z2454⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R Z7365 u77 77),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4743,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨(R u52 Z2691 52),Z5737,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4102,Z7672,(R u7 Z304 7)⟩,⟨Z1129,(R (R Z4905 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2070,(R Z5377 u90 90),Z2070,Z2070⟩,⟨(R u121 Z2961 121),(R Z6740 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4306 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1372,(R (R Z5078 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u108 Z2287 108),Z5472,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3337,(R (R Z6845 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4478 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u96 96),(R Z5178 u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u128 Z2500 128),(R Z5622 u96 96),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3579,(R Z7059 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7447 u28 28),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4768 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,(R Z5323 u90 90),Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z5806,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4180 u84 84),(R Z7742 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1169 71),(R Z4943 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z5393 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R (R (R Z6769 u28 28) u68 68) u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,Z4352,Z531,Z531⟩,⟨Z1393,(R Z5101 u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z5516 u96 96),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3385,(R Z6869 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5198 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5641 u96 96),Z2560,Z2560⟩,⟨Z3649,(R Z7132 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z156,(R Z3903 u84 84),(R Z7523 u28 28),Z156⟩,⟨Z1044,Z4821,Z1044,Z1044⟩,⟨Z1951,(R (R Z5341 u90 90) u96 96),Z1951,Z1951⟩,⟨Z2852,Z5854,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),Z4215,Z7800,(R u71 Z369 71)⟩,⟨Z1203,(R Z4984 u96 96),Z1203,Z1203⟩,⟨Z2171,(R Z5409 u90 90),Z2171,Z2171⟩,⟨Z3231,(R Z6797 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z576 108),Z4407,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5124 u84 84) u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2423,Z5570,Z2423,Z2423⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨Z806,Z4650,Z806,Z806⟩,⟨Z1738,Z5219,Z1738,Z1738⟩,⟨Z2655,(R Z5672 u100 100),Z2655,Z2655⟩,⟨Z3707,(R Z7217 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R (R Z7322 u28 28) u77 77),(R u1 Z17 1)⟩,⟨Z875,Z4706,Z875,Z875⟩,⟨Z1789,(R Z5257 u100 100),Z1789,Z1789⟩,⟨(R u52 Z2676 52),(R Z5701 u100 100),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z269,Z4055,(R Z7594 u28 28),Z269⟩,⟨(R u30 Z1084 30),Z4867,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2035,(R (R Z5361 u90 90) u100 100),Z2035,Z2035⟩,⟨(R u128 Z2912 128),(R Z6720 u68 68),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z467,(R Z4284 u90 90),Z467,Z467⟩,⟨(R Z1282 u90 90),(R (R Z5060 u84 84) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2234,(R Z5434 u96 96),Z2234,Z2234⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z6826 u68 68),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4455 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1578,(R Z5152 u84 84),Z1578,Z1578⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5607 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,(R Z6994 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7383 u77 77),(R u65 Z33 65)⟩,⟨Z928,Z4748,Z928,Z928⟩,⟨(R u52 Z1834 52),Z5302,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5752,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4136 u84 84),(R Z7692 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4911 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5381 u90 90),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3018,(R Z6745 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4311 u90 90),Z503,Z503⟩,⟨Z1376,(R (R Z5082 u84 84) u90 90),Z1376,Z1376⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5493,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3352,(R Z6850 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4510 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5182 u84 84),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z5628 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7072 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7461,(R u65 Z69 65)⟩,⟨Z971,(R Z4785 u90 90),Z971,Z971⟩,⟨Z1922,(R (R Z5327 u90 90) u96 96),Z1922,Z1922⟩,⟨Z2830,Z5817,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),(R Z4189 u90 90),(R Z7748 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4947 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z5397 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3056 121),(R (R Z6774 u68 68) u77 77),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z540,Z4366,Z540,Z540⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5109 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2401,(R Z5520 u96 96),Z2401,Z2401⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨Z1706,(R Z5202 u90 90),Z1706,Z1706⟩,⟨Z2596,(R Z5645 u96 96),Z2596,Z2596⟩,⟨Z3665,Z7152,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z161,(R Z3979 u84 84),(R Z7530 u28 28),Z161⟩,⟨Z1051,(R Z4832 u96 96),Z1051,Z1051⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5345 u90 90) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2858,Z5861,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u90 90),Z7822,(R u1 Z389 1)⟩,⟨Z1224,(R Z4988 u96 96),Z1224,Z1224⟩,⟨Z2207,(R Z5413 u90 90),Z2207,Z2207⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6806 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4420,Z584,Z584⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5128 u84 84) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2430,Z5580,Z2430,Z2430⟩,⟨Z3469,(R Z6920 u77 77),Z3469,Z3469⟩⟩,⟨⟨(R Z810 u96 96),Z4662,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1755,(R (R Z5235 u96 96) u100 100),Z1755,Z1755⟩,⟨Z2659,(R Z5679 u100 100),Z2659,Z2659⟩,⟨Z3713,(R Z7249 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7329 u77 77),(R u65 Z21 65)⟩,⟨Z887,Z4714,Z887,Z887⟩,⟨(R (R Z1813 u100 100) u103 103),Z5269,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2680 52),(R Z5705 u100 100),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z289,(R Z4060 u90 90),Z7612,Z289⟩,⟨Z1105,Z4883,Z1105,Z1105⟩,⟨Z2042,(R Z5368 u90 90),Z2042,Z2042⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6725 u68 68),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z479,(R Z4292 u90 90),Z479,Z479⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5068 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2271 108),(R Z5438 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3319,(R Z6832 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z689,(R Z4462 u96 96),Z689,Z689⟩,⟨Z1592,(R Z5163 u84 84),Z1592,Z1592⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z5612 u96 96),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3547,Z7009,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R Z7413 u28 28),(R u1 Z37 1)⟩,⟨Z940,(R (R Z4752 u84 84) u90 90),Z940,Z940⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨Z2757,Z5778,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),(R Z4150 u84 84),Z7731,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z4921 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5385 u90 90),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z3022 57),(R (R Z6754 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4322 u100 100),Z515,Z515⟩,⟨Z1381,(R (R Z5086 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2306,Z5508,Z2306,Z2306⟩,⟨Z3359,(R Z6857 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4536,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5190 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z5632 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7084,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,Z7496,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z977 52),(R Z4794 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,(R Z5332 u90 90),Z1928,Z1928⟩,⟨Z2838,Z5837,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),Z4199,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨Z1191,(R Z4951 u90 90),Z1191,Z1191⟩,⟨Z2136,(R Z5401 u90 90),Z2136,Z2136⟩,⟨(R u121 Z3060 121),(R Z6785 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4379,Z545,Z545⟩,⟨Z1447,(R (R (R Z5115 u84 84) u96 96) u100 100),Z1447,Z1447⟩,⟨Z2405,(R Z5530 u100 100),Z2405,Z2405⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨Z783,Z4626,Z783,Z783⟩,⟨Z1723,(R Z5206 u90 90),Z1723,Z1723⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5650 u96 96),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3672,Z7160,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z165,(R Z3998 u96 96),Z7571,Z165⟩,⟨Z1058,(R Z4837 u96 96),Z1058,Z1058⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5349 u90 90) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2869,Z5867,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R Z4260 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5000 u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2217 108),(R Z5417 u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u128 Z3246 128),(R Z6810 u68 68),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4430 u96 96),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5132 u84 84) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2440,(R (R Z5589 u96 96) u100 100),Z2440,Z2440⟩,⟨Z3475,(R Z6929 u77 77),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z823 1),Z4671,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z5239 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2663 u116 116),(R Z5686 u100 100),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,(R Z7254 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7275,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4684,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5244 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2669 52),(R Z5693 u100 100),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4014,Z7579,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z4846 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R (R Z5354 u90 90) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u103 103),(R Z6713 u68 68),(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z440,(R Z4272 u90 90),Z440,Z440⟩,⟨(R u57 Z1250 57),Z5036,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2223 108),Z5424,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3257,(R Z6817 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z623,(R Z4442 u96 96),Z623,Z623⟩,⟨Z1560,(R (R Z5137 u84 84) u100 100),Z1560,Z1560⟩,⟨(R Z2451 u103 103),(R (R Z5594 u96 96) u100 100),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R (R Z7355 u28 28) u77 77),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z4733 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1821 52),Z5286,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2685 52),Z5723,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z294,Z4084,(R Z7633 u28 28),Z294⟩,⟨(R (R Z1126 u94 94) u118 118),Z4891,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2053,(R Z5373 u90 90),Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z6733 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4299 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1368,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1368,Z1368⟩,⟨(R u108 Z2280 108),Z5457,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,(R (R Z6841 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4470 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1601 u96 96),(R Z5174 u84 84),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z5617 u96 96),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3564,Z7046,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z7444 u28 28),(R u1 Z42 1)⟩,⟨Z958,(R Z4761 u84 84),Z958,Z958⟩,⟨Z1902,(R Z5318 u90 90),Z1902,Z1902⟩,⟨(R (R Z2767 u118 118) u125 125),Z5794,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R Z7738 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z4939 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z5390 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R (R Z6764 u68 68) u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z523,Z4342,Z523,Z523⟩,⟨Z1390,(R Z5094 u84 84),Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5513 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,(R Z6864 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),Z4570,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R Z5195 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z5637 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,Z7121,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,Z7515,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z989 52),Z4799,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5338 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,Z5849,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R Z4206 u100 100),Z7777,(R u71 Z363 71)⟩,⟨Z1198,(R Z4981 u96 96),Z1198,Z1198⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5406 u90 90),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3107 108),(R Z6794 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z557,Z4399,Z557,Z557⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R Z5121 u84 84) u96 96),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨Z2413,Z5550,Z2413,Z2413⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨Z799,Z4642,Z799,Z799⟩,⟨Z1734,Z5214,Z1734,Z1734⟩,⟨Z2632,(R Z5667 u100 100),Z2632,Z2632⟩,⟨Z3691,Z7195,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7301 u77 77),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4700,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5251 u100 100),Z1773,Z1773⟩,⟨(R u52 Z2673 52),(R Z5698 u100 100),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4038,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4857,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z6717 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4278 u90 90),Z459,Z459⟩,⟨(R u121 Z1277 121),Z5046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R (R Z5431 u96 96) u100 100),Z2230,Z2230⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z6822 u68 68),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z654,(R Z4450 u96 96),Z654,Z654⟩,⟨Z1566,(R Z5145 u84 84),Z1566,Z1566⟩,⟨Z2463,(R Z5601 u96 96),Z2463,Z2463⟩,⟨Z3519,Z6964,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R Z7367 u77 77),(R u65 Z30 65)⟩,⟨Z917,Z4744,Z917,Z917⟩,⟨(R u52 Z1828 52),Z5295,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2719,Z5741,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R Z4124 u84 84),(R Z7688 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z4907 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5378 u90 90),Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R Z6741 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4307 u90 90),Z493,Z493⟩,⟨Z1373,(R (R Z5079 u84 84) u90 90),Z1373,Z1373⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5479,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3339,(R (R Z6847 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4486 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R Z5179 u84 84),Z1605,Z1605⟩,⟨Z2507,(R Z5623 u96 96),Z2507,Z2507⟩,⟨Z3606,(R Z7062 u77 77),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R Z7448 u28 28),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4771 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u103 103),(R Z5324 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2825,Z5808,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4182 u84 84),(R Z7743 u28 28),Z334⟩,⟨(R u71 Z1171 71),(R Z4944 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5394 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),(R (R Z6771 u68 68) u77 77),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z532,Z4355,Z532,Z532⟩,⟨Z1430,(R (R Z5102 u84 84) u96 96),Z1430,Z1430⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z5517 u96 96),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3386,(R Z6875 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z770,Z4602,Z770,Z770⟩,⟨(R u65 Z1701 65),(R Z5199 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R Z5642 u96 96),Z2570,Z2570⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z158,Z3947,(R Z7524 u28 28),Z158⟩,⟨Z1046,Z4825,Z1046,Z1046⟩,⟨Z1954,(R (R Z5342 u90 90) u96 96),Z1954,Z1954⟩,⟨Z2853,Z5855,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z370 71),Z4223,Z7802,(R u71 Z370 71)⟩,⟨Z1205,(R Z4985 u96 96),Z1205,Z1205⟩,⟨(R u108 Z2177 108),(R Z5410 u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6799 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4411,Z578,Z578⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5125 u84 84) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2425,Z5571,Z2425,Z2425⟩,⟨Z3446,(R Z6901 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R Z807 u96 96),Z4654,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1743,(R Z5222 u96 96),Z1743,Z1743⟩,⟨Z2656,(R Z5673 u100 100),Z2656,Z2656⟩,⟨Z3708,Z7220,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7323 u77 77),(R u1 Z18 1)⟩,⟨Z877,Z4708,Z877,Z877⟩,⟨Z1790,Z5260,Z1790,Z1790⟩,⟨(R u52 Z2677 52),(R Z5702 u100 100),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z270,Z4056,(R Z7596 u28 28),Z270⟩,⟨Z1088,Z4869,Z1088,Z1088⟩,⟨Z2036,(R (R Z5362 u90 90) u100 100),Z2036,Z2036⟩,⟨(R u128 Z2913 128),(R (R Z6721 u28 28) u68 68),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z470,(R Z4286 u90 90),Z470,Z470⟩,⟨(R u30 Z1293 30),(R (R Z5061 u84 84) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2235,(R Z5435 u96 96),Z2235,Z2235⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z6828 u68 68),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z663,(R Z4458 u96 96),Z663,Z663⟩,⟨Z1579,(R Z5153 u84 84),Z1579,Z1579⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5609 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3525,(R Z6995 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7391 u77 77),(R u65 Z34 65)⟩,⟨Z932,Z4749,Z932,Z932⟩,⟨(R u52 Z1837 52),Z5304,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5759,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4138 u84 84) u96 96),(R Z7694 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z4914 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5382 u90 90),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3019 57),(R Z6747 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z509,(R Z4312 u90 90),Z509,Z509⟩,⟨Z1377,(R (R Z5083 u84 84) u90 90),Z1377,Z1377⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5498,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3353,(R Z6851 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4518,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1620 30),(R Z5184 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2522 57),(R Z5629 u96 96),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z7073,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7469,(R u65 Z70 65)⟩,⟨Z973,(R (R Z4786 u90 90) u96 96),Z973,Z973⟩,⟨(R Z1923 u103 103),(R (R Z5328 u90 90) u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2832,Z5821,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),(R Z4190 u90 90),(R Z7749 u28 28),(R u7 Z338 7)⟩,⟨Z1182,(R Z4948 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5398 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),(R Z6780 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z541,(R Z4371 u96 96),Z541,Z541⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5111 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2402,(R Z5523 u100 100),Z2402,Z2402⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩,⟨⟨Z779,Z4618,Z779,Z779⟩,⟨Z1712,(R Z5203 u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5646 u96 96),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3668,Z7153,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z162,Z3984,Z7547,Z162⟩,⟨Z1053,(R Z4833 u96 96),Z1053,Z1053⟩,⟨(R Z1973 u118 118),(R (R Z5346 u90 90) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2862,Z5862,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u90 90),Z7826,(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4989 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),(R Z5414 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3242 128),(R Z6807 u68 68),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4422 u96 96) u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5129 u84 84) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2431,Z5586,Z2431,Z2431⟩,⟨Z3470,(R Z6923 u77 77),Z3470,Z3470⟩⟩,⟨⟨Z811,Z4663,Z811,Z811⟩,⟨Z1756,(R Z5236 u96 96),Z1756,Z1756⟩,⟨(R Z2660 u116 116),(R Z5680 u100 100),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3716,(R Z7250 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7338 u77 77),(R u65 Z22 65)⟩,⟨Z897,Z4716,Z897,Z897⟩,⟨(R (R Z1814 u100 100) u103 103),Z5275,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2681 52),(R Z5706 u100 100),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z290,Z4067,Z7613,Z290⟩,⟨Z1108,Z4884,Z1108,Z1108⟩,⟨Z2044,(R Z5369 u90 90),Z2044,Z2044⟩,⟨(R u57 Z2939 57),(R Z6726 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4294 u90 90),Z481,Z481⟩,⟨Z1341,(R Z5070 u84 84),Z1341,Z1341⟩,⟨(R u108 Z2272 108),(R Z5439 u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3321,(R Z6833 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z4463 u96 96),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1595,(R Z5166 u84 84),Z1595,Z1595⟩,⟨(R u108 Z2487 108),(R Z5613 u96 96),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3548,Z7016,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7416,(R u1 Z38 1)⟩,⟨Z941,(R Z4754 u84 84),Z941,Z941⟩,⟨Z1893,Z5312,Z1893,Z1893⟩,⟨Z2758,Z5784,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),(R Z4154 u84 84),(R Z7733 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z4924 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5386 u90 90),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6756 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z518,Z4327,Z518,Z518⟩,⟨Z1384,(R (R Z5087 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2310,(R (R Z5509 u96 96) u100 100),Z2310,Z2310⟩,⟨Z3372,(R Z6858 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),Z4539,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5191 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z5633 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7085 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,Z7501,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z980 52),(R Z4795 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1931,(R Z5333 u90 90),Z1931,Z1931⟩,⟨Z2839,Z5842,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4200,(R Z7756 u28 28),(R u7 Z342 7)⟩,⟨Z1193,(R Z4953 u96 96),Z1193,Z1193⟩,⟨Z2145,(R Z5402 u90 90),Z2145,Z2145⟩,⟨Z3069,(R Z6786 u68 68),Z3069,Z3069⟩⟩,⟨⟨Z546,Z4380,Z546,Z546⟩,⟨Z1461,(R (R Z5117 u84 84) u96 96),Z1461,Z1461⟩,⟨Z2406,Z5533,Z2406,Z2406⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z785,Z4627,Z785,Z785⟩,⟨Z1724,(R Z5207 u90 90),Z1724,Z1724⟩,⟨Z2613,(R Z5651 u96 96),Z2613,Z2613⟩,⟨Z3675,(R Z7175 u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z166,(R Z4002 u100 100),Z7572,Z166⟩,⟨Z1062,(R Z4838 u100 100),Z1062,Z1062⟩,⟨(R u7 Z1981 7),(R (R Z5350 u90 90) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u103 103),Z5868,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4262 u90 90) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5001 u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2219 108),(R Z5419 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u128 Z3247 128),(R Z6811 u68 68),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z609,(R Z4434 u96 96),Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5133 u84 84) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2443,(R (R Z5590 u96 96) u100 100),Z2443,Z2443⟩,⟨Z3489,(R Z6931 u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R Z5240 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2664 u116 116),(R Z5687 u100 100),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,(R Z7256 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39544 ok39544)
