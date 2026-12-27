import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25004 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981890277923356696) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 981890277923455040) (lf 12416589991) (lf 12416589991)) (node (lf 5839167571) (lf 8191327221019652587528) (lf 5839167571) (lf 5839167571)) (lf 811091)) (node (node (lf 774698310208405636) (lf 8412490002516081475612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460909) (lf 1035947767908483148) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007636) (lf 7674728322658879438870) (lf 136354476007636) (lf 136354476007636)) (lf 3162383)) (node (node (lf 47832446984211) (lf 7822239236948668891180) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362477601) (lf 1080990361923141718) (lf 4362477601) (lf 4362477601)) (node (lf 1013430876934635680) (lf 7305793448880598712356) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3318163)) (node (node (lf 10671579287) (lf 9150620983040286703660) (lf 10671579287) (lf 10671579287)) (node (lf 5973352457) (lf 7305577260705321746440) (lf 5973352457) (lf 5973352457)) (node (lf 131407546245347) (lf 999903577860980798) (lf 131407546245347) (lf 131407546245347)) (lf 1053942375476805639))) (node (node (node (lf 7158066364012550996100) (lf 116554004594712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 9371900858127027437632) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530389) (lf 101164465848332) (lf 119311307530389) (lf 119311307530389)) (lf 7986798679)) (node (node (lf 1695903) (lf 8043645193033766928412) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 1008922871206690900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 1071939182069088278) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 48930482233353) (lf 8855301941074556616748) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235342531) (lf 8634103167064992415834) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339076) (lf 891803992664358950) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3441003)) (node (node (lf 123708011454621) (lf 9371810780636921724982) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053955576127045770) (lf 7305631303900850290696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 8191264204709729747014) (lf 15906676909) (lf 15906676909)) (lf 125353386082390))) (node (node (node (lf 11074183301) (lf 139646433148952) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 8486511185782886891584) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 7305793440084505690132) (lf 65426780905495) (lf 65426780905495)) (lf 16712122552)) (node (node (lf 11879456909) (lf 954848888681562140) (lf 11879456909) (lf 11879456909)) (node (lf 2039993) (lf 9150593983432754987092) (lf 2039993) (lf 2039993)) (node (lf 140202833862815) (lf 7305703374689027883040) (lf 140202833862815) (lf 140202833862815)) (lf 3277117)) (node (node (lf 1286173) (lf 8412670155297269645356) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 9371981940512506298464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 972874283515314224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506553)) (node (node (lf 1017906985415508131) (lf 9150539923744552026166) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5302214727) (lf 792708308187611144) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 1071971067906293840) (lf 132507192058031) (lf 132507192058031)) (lf 85767007469592))) (node (node (node (lf 106507) (lf 1144039658134208536) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9371999937318829768768) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 7453223278585886048278) (lf 6510288981) (lf 6510288981)) (lf 140204243271902)) (node (node (lf 14161207443) (lf 8486529180390187106332) (lf 14161207443) (lf 14161207443)) (node (lf 96114251527134608588390430) (lf 1035947767908483158) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738332016672) (lf 7305793446681575456800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375445)) (node (node (lf 990878240020267148) (lf 8486484153190006341676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270597) (lf 9150639029324633423974) (lf 5973270597) (lf 5973270597)) (node (lf 62129454243941) (lf 999917876880851032) (lf 62129454243941) (lf 62129454243941)) (lf 116557292929048)) (node (node (lf 15369281669) (lf 8486529194683838267446) (lf 15369281669) (lf 15369281669)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 1035922479140667416)))) (node (node (node (node (lf 1106053) (lf 1053947873035026456) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 1053947873035124800) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 7231799293808627335180) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 16174817457) (lf 1144037459110920268) (lf 16174817457) (lf 16174817457)) (node (lf 1558297154224275482) (lf 7453376400973216923670) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)) (node (node (lf 86871553228934) (lf 8412535047308448284716) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624272048) (lf 1117021358502264918) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 8191246171619522560036) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473105837752328) (lf 666607518621007880) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 131407411962027) (lf 8191246189211708604484) (lf 131407411962027) (lf 131407411962027)) (lf 105562176585792))) (node (node (node (lf 4630585349) (lf 1035944469373550616) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1035933474257289280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 891789699013197836) (lf 119311307415701) (lf 119311307415701)) (lf 16712130743)) (node (node (lf 1140957193) (lf 8633941003393546321948) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287311014) (lf 1080980466318360660) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832803997) (lf 7969876230037792391194) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 1269787) (lf 94563771973676) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 7305703380186586021930) (lf 130307497435301) (lf 130307497435301)) (lf 3375473)) (node (node (lf 1008911880453079196) (lf 1035927976699068470) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921925) (lf 720650714149552136) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 936857581124190278) (lf 69826572574827) (lf 69826572574827)) (lf 1008926172358901850))) (node (node (node (lf 73735) (lf 1117012562409111576) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 9371954901322555981888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215052822) (lf 8191246162823429537812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1941725)) (node (node (lf 14026940553) (lf 8855392004271011168284) (lf 14026940553) (lf 14026940553)) (node (lf 1556634) (lf 8855464092651374805076) (lf 1556634) (lf 1556634)) (node (lf 1008928926708908190) (lf 8781442900588476366880) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935)) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839052867) (lf 9372026976508780085344) (lf 5839052867) (lf 5839052867)) (node (lf 131407143526567) (lf 891820490707484740) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)) (node (node (lf 1315106069256880132) (lf 1026920777310191670) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7449731143) (lf 936849886690279432) (lf 7449731143) (lf 7449731143)) (lf 131407411994831) (lf 1035913683047514136))) (node (node (node (lf 1155211) (lf 1117021358502264856) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 116554004594764) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 7969786155846221561878) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 46731190542357) (lf 9371972895929856196636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 1144034160575987798) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 882793494874718240) (lf 123710025212065) (lf 123710025212065)) (lf 3490133)) (node (node (lf 4228128799) (lf 9371927868729675431980) (lf 4228128799) (lf 4228128799)) (node (lf 7047094343) (lf 9372063010803357253738) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 882809987549134910) (lf 7584161895) (lf 7584161895)) (lf 125353386082328)) (node (node (lf 10846928735012479320070) (lf 9371972910223507357750) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583965261) (lf 882780300735184904) (lf 7583965261) (lf 7583965261)) (lf 1657386792259289136) (lf 1144008871808172056)))) (node (node (node (node (lf 1204359) (lf 116553870311448) (lf 1204359) (lf 1204359)) (node (lf 101166882275464) (lf 954868679890862144) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698569875) (lf 675616916899020812) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 1695889) (lf 8264961085922410414108) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 1144039658134208588) (lf 12416491669) (lf 12416491669)) (node (lf 121510733373595) (lf 891795196571336726) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 18143619768341) (lf 9371765739143089799212) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 1144050653250650198) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1071946878650482724) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 53330676293661) (lf 7822284278442500816950) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 8191291225207982391364) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1116998268757737479))) (node (node (node (lf 4630814725) (lf 1144030862041055256) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 1144019866924793920) (lf 3020251173) (lf 3020251173)) (node (lf 972894631594852500) (lf 828744804740546580) (lf 972894631594852500) (lf 972894631594852500)) (lf 1144050661371723958)) (node (node (lf 2214731785) (lf 954848888547278876) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 8412697198885266473044) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701911) (lf 972862188887408666) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 10671595675) (lf 1035922479140929580) (lf 10671595675) (lf 10671595675)) (node (lf 6778626117) (lf 9371999951612480929882) (lf 6778626117) (lf 6778626117)) (node (lf 1062975421309026468) (lf 855780693203468336) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359091)) (node (node (lf 2617548835) (lf 1144014369366573110) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 7231871349203642138632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 1071965570348154950) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080983766396960858))) (node (node (node (lf 1122439) (lf 1053965465221333016) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 9150611986836148224064) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 972858890352525332) (lf 66526426882133) (lf 66526426882133)) (lf 69826438225983)) (node (node (lf 1543675923) (lf 1053928081825906716) (lf 1543675923) (lf 1543675923)) (node (lf 532509) (lf 8855473099850629562452) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 936849888300892192) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375433)) (node (node (lf 86322065875085) (lf 1026915279752052780) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 936857586492899398) (lf 131407143297191) (lf 131407143297191)) (lf 3473791)) (node (node (lf 15369281699) (lf 1116992771199778870) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 1071957875511640072) (lf 14966989007) (lf 14966989007)) (lf 9372026984762366017742) (lf 819749693805658136))) (node (node (node (lf 1155085) (lf 1144050653250650136) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1117009263874179148) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 891813891356016662) (lf 66526963769369) (lf 66526963769369)) (lf 3383707)) (node (node (lf 10537312389) (lf 8855491083462813499420) (lf 10537312389) (lf 10537312389)) (node (lf 12819292335) (lf 1080987063388209238) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 891800694129475616) (lf 123709890961617) (lf 123709890961617)) (lf 3424599)) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 7047012361) (lf 7453115184498247565320) (lf 7047012361) (lf 7047012361)) (node (lf 8121032805) (lf 891817186803892286) (lf 8121032805) (lf 8121032805)) (lf 139647037456408)) (node (node (lf 15503515811) (lf 8855491097756464660534) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353681) (lf 8191246156226359771144) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081) (lf 981884780365135896)))) (node (node (node (node (lf 1597579) (lf 128649974611992) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8486457142587358347328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522516036) (lf 720652913172807692) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147447)) (node (node (lf 1302663) (lf 9371765730346996776988) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 1144042956669141068) (lf 12349374612) (lf 12349374612)) (node (lf 999920078253867162) (lf 936831192845123606) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395)) (node (node (lf 48930482233367) (lf 8265006130714777223212) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161584323) (lf 8855446081551400173658) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7969876236634862157862) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 87046201075363972919820304) (lf 8412580088802280210486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410416439491) (lf 675614717875765256) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726117) (lf 999906876395864132) (lf 15906726117) (lf 15906726117)) (lf 116557292945492))) (node (node (node (lf 13221568645) (lf 126450683002904) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8855419045659984740416) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 7305631310497920057364) (lf 52232775720983) (lf 52232775720983)) (lf 206716307161176)) (node (node (lf 5436088337) (lf 1053928081825824796) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 9371927890719907987540) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 7305658338692754096160) (lf 123710025195727) (lf 123710025195727)) (lf 3260721)) (node (node (lf 14698127515) (lf 1144008871808434220) (lf 14698127515) (lf 14698127515)) (node (lf 125908377182341) (lf 8855464099248444571744) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7969885249331675054128) (lf 57731273252903) (lf 57731273252903)) (lf 3408249)) (node (node (lf 11208532131) (lf 8412670160794827784246) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 747672311913824264) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 8191327260602071187536) (lf 132507192090831) (lf 132507192090831)) (lf 1117015861950873696))) (node (node (node (lf 1122313) (lf 1035953265466703896) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 7305631311597431685142) (lf 53332287348761) (lf 53332287348761)) (lf 140204310388959)) (node (node (lf 10134659219) (lf 8412724189696705167388) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 9150666041026793046100) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1071957877122252832) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 121506572181645) (lf 1116987273641639980) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457193447558) (lf 9371999957110039068772) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071983720075411622) (lf 972888582535184458) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85770966892568)) (node (node (lf 1876133) (lf 9150566945342316298294) (lf 1876133) (lf 1876133)) (node (lf 16040714443) (lf 8191210127429340741640) (lf 16040714443) (lf 16040714443)) (lf 9372026984762097385646) (lf 94563771711512))) (node (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 128649974693964) (lf 11879702701) (lf 11879702701)) (node (lf 15034163412) (lf 1071957876451164182) (lf 15034163412) (lf 15034163412)) (lf 3293449)) (node (node (lf 30238247673875) (lf 9372026939125384740892) (lf 30238247673875) (lf 30238247673875)) (node (lf 17114325151) (lf 1080989262411497558) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 8191327234213792120864) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391835)) (node (node (lf 10805829787) (lf 8855464070661142249516) (lf 10805829787) (lf 10805829787)) (node (lf 7047159877) (lf 5534689829625983565832) (lf 7047159877) (lf 7047159877)) (node (lf 1630363545429098570) (lf 8191291221909447508030) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981879285827190828)) (node (node (lf 8486322024707295297670) (lf 9372026953419035902006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670224) (lf 909801898499457032) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507124760752) (lf 1144014369366392856))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232856) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 1008911876090331200) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 972852293282758664) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 774704907479523466) (lf 8486276978811053899804) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 1117012562409111628) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 7969876227838769135638) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 819749695953223724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389089) (lf 1117019159478976598) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 7674728330355460833316) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 12819095707) (lf 8855491092258906521644) (lf 12819095707) (lf 12819095707)) (node (lf 7047094281) (lf 7674512142180183867400) (lf 7047094281) (lf 7047094281)) (node (lf 131407546245323) (lf 1071961172301643838) (lf 131407546245323) (lf 131407546245323)) (lf 1053942377423388726))) (node (node (node (lf 872488965) (lf 981901273039798296) (lf 872488965) (lf 872488965)) (node (lf 11745452195) (lf 981890277923536960) (lf 11745452195) (lf 11745452195)) (node (lf 117112149942421) (lf 855760901994168332) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 1695919) (lf 8265006121918684200988) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1026937269984608340) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 7305631313796454940698) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 10330573015638421454868) (lf 9150449846254446313516) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161633475) (lf 8855464095949909688410) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 8191327237512327004198) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457387)) (node (node (lf 123708011454609) (lf 954863182198439990) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173398212746) (lf 7674566185375712411656) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080994218402152620) (lf 909835983359918150) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 126452897726550))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 8634085138372831739968) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 7969876226739257507860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708208312)) (node (node (lf 14026940557) (lf 8265096193911231774748) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 9371954912317672259668) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 7674638256163890004000) (lf 140202699612367) (lf 140202699612367)) (lf 3244351)) (node (node (lf 18143888236565) (lf 8486457131592242069548) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 9150639026026098540640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 8781623053369664536624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 1351717) (lf 9371900852629469298742) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 855785093397463048) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 999917871512141912) (lf 140203907735759) (lf 140203907735759)) (lf 954848888546885656))) (node (node (node (lf 221195) (lf 1053968763756265496) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 9150666030031676768320) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 7969732112650693017622) (lf 66526963769429) (lf 66526963769429)) (lf 140204243271870)) (node (node (lf 14161240211) (lf 8634103132980131954716) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719070564040734) (lf 1053962166686400598) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 7674728328156437577760) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829)) (node (node (lf 990879889489035404) (lf 8634058105779951190060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047012421) (lf 9150666050922397696102) (lf 7047012421) (lf 7047012421)) (node (lf 66527500755045) (lf 118759604682840) (lf 66527500755045) (lf 66527500755045)) (lf 9060401176)) (node (node (lf 30239724199971) (lf 8634103147273783115830) (lf 30239724199971) (lf 30239724199971)) (node (lf 6510223439) (lf 7674728314962298044424) (lf 6510223439) (lf 6510223439)) (lf 62129454063665) (lf 1053936877918584856)))) (node (node (node (node (lf 1204357) (lf 1080969471201902616) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 1080969471202000960) (lf 12416589961) (lf 12416589961)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 1187975) (lf 9371720694350722990108) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 1035953265466703948) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224209946) (lf 7674737329858134196246) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)) (node (node (lf 100065692762246) (lf 8633895976193365557292) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624272032) (lf 1144042956669141078) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504023779) (lf 891802893152731172) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 12101532535097922191368) (lf 6493929528659879837704) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 131407411765419) (lf 891820485338775620) (lf 131407411765419) (lf 131407411765419)) (lf 954868683179196480))) (node (node (node (lf 1409392645) (lf 1053958868151468056) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1053947873035206720) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 909804097522712588) (lf 121510330671253) (lf 121510330671253)) (lf 17114783975)) (node (node (lf 2214731789) (lf 8855301932278463594524) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287310998) (lf 1117009263874195540) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1826911) (lf 7674737332057157451802) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 10404098780955983101962) (lf 981879282807177260) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5167947843) (lf 9371981937213971415130) (lf 5167947843) (lf 5167947843)) (node (lf 129757741859012) (lf 7674737340853250474026) (lf 129757741859012) (lf 129757741859012)) (lf 3408241)) (node (node (lf 8265006124671624773776) (lf 1053942375476985910) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921869) (lf 7969732104954111623176) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 8191327255104513048646) (lf 69826572574823) (lf 69826572574823)) (lf 1026940570868416602))) (node (node (node (lf 188423) (lf 1144034160575987736) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 8486529200181396406336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 891794097059708948) (lf 1777753) (lf 1777753)) (lf 1933532)) (node (node (lf 11879587985) (lf 9150539909450900865052) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 9150611997831264501844) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479582) (lf 855785095008075808) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3547567)) (node (node (lf 2214830093) (lf 9371900847131911159852) (lf 2214830093) (lf 2214830093)) (node (lf 5839118407) (lf 9372063005305799114848) (lf 5839118407) (lf 5839118407)) (node (lf 127008828350631) (lf 936856486981271620) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 1351843) (lf 1035927976699150390) (lf 1351843) (lf 1351843)) (node (lf 7449862223) (lf 972878683709308936) (lf 7449862223) (lf 7449862223)) (lf 131407411994799) (lf 1053928081825431576))) (node (node (node (lf 1269899) (lf 1144042956669141016) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1026937269984591948) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 792716004769005590) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 8634112140179386712092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114341567) (lf 1026943867054456918) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179345) (lf 7674737335355692335136) (lf 123710025179345) (lf 123710025179345)) (lf 3539285)) (node (node (lf 6375612447) (lf 8412724198492798189612) (lf 6375612447) (lf 6375612447)) (node (lf 5436399625) (lf 9372063014101892137072) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 7674737351848366751806) (lf 8121032807) (lf 8121032807)) (lf 126452897726488)) (node (node (lf 10847144907794593103878) (lf 8634112154473037873206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 7453376393276635529224) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107217) (lf 864791188308672536)))) (node (node (node (node (lf 1335431) (lf 123151745384472) (lf 1335431) (lf 1335431)) (node (lf 101166882259080) (lf 8043735284817523802176) (lf 101166882259080) (lf 101166882259080)) (node (lf 981901281160872082) (lf 7305604284502109274124) (lf 981901281160872082) (lf 981901281160872082)) (lf 8523817079)) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 1507492) (lf 1053968763756265548) (lf 1507492) (lf 1507492)) (node (lf 122610245066907) (lf 7674755344256643710998) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 13745439023113) (lf 864785691555921964) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 8412724223781565628506) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 792724800862027814) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 53330676293657) (lf 864791189785149494) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 7674521149379438624776) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 936856481612562500) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116998269764829248))) (node (node (node (lf 9463472261) (lf 119852807929880) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8265123235300205346880) (lf 24741897609229) (lf 24741897609229)) (node (lf 990909030104334484) (lf 7969669061156398088212) (lf 990909030104334484) (lf 990909030104334484)) (lf 2039929)) (node (node (lf 3288473609) (lf 85767678951452) (lf 3288473609) (lf 3288473609)) (node (lf 1515703) (lf 8634058127770183745620) (lf 1515703) (lf 1515703)) (node (lf 52232909938767) (lf 7305649331493499338784) (lf 52232909938767) (lf 52232909938767)) (lf 3244331)) (node (node (lf 120407194837147) (lf 1053936877918847020) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778691653) (lf 9150666044325327929434) (lf 6778691653) (lf 6778691653)) (node (lf 129757741613220) (lf 7969876242132420296752) (lf 129757741613220) (lf 129757741613220)) (lf 3391859)) (node (node (lf 2885984291) (lf 954863182332723254) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104460) (lf 7305658325498614562824) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361574202983892762670) (lf 8191291228506517274698) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1035951068658057312))) (node (node (node (lf 1237127) (lf 1080987063388209176) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 9371972915721065496640) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 999880488116797460) (lf 48934106603545) (lf 48934106603545)) (lf 1720444884563640414)) (node (node (lf 1812127763) (lf 1080949679992782876) (lf 1812127763) (lf 1812127763)) (node (lf 368669) (lf 9150621005030519259220) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 972878685319921696) (lf 1843297) (lf 1843297)) (lf 3408201)) (node (node (lf 121506572230805) (lf 1035922479141011500) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173379) (lf 9371981942711529554020) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 972886383511928902) (lf 135805189808295) (lf 135805189808295)) (lf 3506559)) (node (node (lf 1417381) (lf 1144014369366655030) (lf 1417381) (lf 1417381)) (node (lf 16040730831) (lf 7231979435594699227144) (lf 16040730831) (lf 16040730831)) (lf 9372026984762366017710) (lf 864785690750451736))) (node (node (node (lf 42334217805837) (lf 6715389547731715719196) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1144030862041055308) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 936849887629803542) (lf 8120901657) (lf 8120901657)) (lf 3178761)) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 12819292319) (lf 1117015860944044118) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961569) (lf 7969930276531855818784) (lf 123709890961569) (lf 123709890961569)) (lf 3473751)) (node (node (lf 4228112407) (lf 9371954890327439704108) (lf 4228112407) (lf 4228112407)) (node (lf 5973352517) (lf 7674476113383164837896) (lf 5973352517) (lf 5973352517)) (node (lf 8121098345) (lf 8781541996272953114686) (lf 8121098345) (lf 8121098345)) (lf 1035913685531148316)) (node (node (lf 12282355879) (lf 9150639002936354357302) (lf 12282355879) (lf 12282355879)) (node (lf 131956429430990) (lf 891787499989942280) (lf 131956429430990) (lf 131956429430990)) (lf 132507124990160) (lf 1026920777309929496)))) (node (node (node (node (lf 1335443) (lf 131948912148504) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 8634031095177303195712) (lf 11745468587) (lf 11745468587)) (node (lf 1531272257522515988) (lf 792710507210866700) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8523800679)) (node (node (lf 1433735) (lf 864776895462899740) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1117024657037197388) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 8191327228716233981974) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 48929945346057) (lf 8412580083304722071596) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 882796793409601574) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 123705863954589) (lf 8633941017687197483062) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206509461699) (lf 7305604282303086018568) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 1071964470836527172) (lf 15906726061) (lf 15906726061)) (lf 1053958868151468039))) (node (node (node (lf 10000375941) (lf 128649974693912) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 9150566950839874437184) (lf 3020201997) (lf 3020201997)) (node (lf 48934106488855) (lf 7969714097152671875092) (lf 48934106488855) (lf 48934106488855)) (lf 206716307046488)) (node (node (lf 5436219409) (lf 1080949679992700956) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 8412724220483030745172) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 747685506053357600) (lf 140202833862875) (lf 140202833862875)) (lf 3309873)) (node (node (lf 14698143899) (lf 954857684774584364) (lf 14698143899) (lf 14698143899)) (node (lf 125358554259650) (lf 9150612004428334268512) (lf 125358554259650) (lf 125358554259650)) (node (lf 56631493189671) (lf 891809490222497840) (lf 56631493189671) (lf 56631493189671)) (lf 3424633)) (node (node (lf 11476967587) (lf 8486457137089800208438) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 7305676339897124077576) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 972891875701358672) (lf 132507192090799) (lf 132507192090799)) (lf 774704900767711256))) (node (node (node (lf 9739988966106397196292) (lf 1053967664244621336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 9371981922920320254016) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 7969714098252183502870) (lf 8120901719) (lf 8120901719)) (lf 140204310388927)) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 9372026969911710318676) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 7305766425083811184672) (lf 53332287299617) (lf 53332287299617)) (lf 3391821)) (node (node (lf 720662262378037388) (lf 1144008871808516140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126457663250566) (lf 9150666049822886068324) (lf 126457663250566) (lf 126457663250566)) (node (lf 1108012517094375590) (lf 972891881070067792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 100064618266648)) (node (node (lf 15369281669) (lf 9371927874227233570870) (lf 15369281669) (lf 15369281669)) (node (lf 14966972615) (lf 855758702970912776) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710) (lf 981879282806915096))) (node (node (node (lf 95118293082253) (lf 774704903586414620) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 131948912230476) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 855766399552307222) (lf 136354476007636) (lf 136354476007636)) (lf 3178765)) (node (node (lf 30238650343447) (lf 9372062967922403770396) (lf 30238650343447) (lf 30238650343447)) (node (lf 9371810785588483047582) (lf 1117018059967332438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1013431976714764448) (lf 972865487422292000) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440987)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 5973254153) (lf 5903624711100845686792) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 936853183077679166) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116987274648551468)) (node (node (lf 11879637157) (lf 9372062982216054931510) (lf 11879637157) (lf 11879637157)) (node (lf 1080987069898670224) (lf 7969930263337716285448) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132506990543024) (lf 105558217064472))))) (node (node (node (node (node (lf 286739) (lf 1026926274868150296) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1026926274868248640) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 999873891047030792) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 774704907278172292) (lf 8633850931400998748188) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16174686381) (lf 1144034160575987788) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 8191237156723686408214) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 8043600165833586163756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691323553) (lf 1144040757645852758) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 7969876235535350530084) (lf 6913040483) (lf 6913040483)) (lf 3375457)) (node (node (lf 14966579355) (lf 9150638997438796218412) (lf 14966579355) (lf 14966579355)) (node (lf 7047159817) (lf 7969660047360073564168) (lf 7047159817) (lf 7047159817)) (node (lf 131407546245291) (lf 7674737355146901635140) (lf 131407546245291) (lf 131407546245291)) (lf 1053942375476805643))) (node (node (node (lf 1409359877) (lf 1008922871206674456) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 1008911876090413120) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237829) (lf 7305793435686459179020) (lf 121510599237829) (lf 121510599237829)) (lf 17114800375)) (node (node (lf 7600842271574581133446) (lf 8412580074508629049372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 1035944469373567060) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 792718203792261146) (lf 15101305045) (lf 15101305045)) (lf 3260709)) (node (node (lf 10330573011789929414664) (lf 9371810775139363586092) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 972868785957175334) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 864779649745649808) (lf 100061330112566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1053962173196812426) (lf 7969714090555602108424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 7969930297422576746566) (lf 1957999) (lf 1957999)) (lf 131950455947350))) (node (node (node (lf 13221798021) (lf 1026940568519524376) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8855446067257749012544) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 7674737328758622568468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708208312)) (node (node (lf 10805715081) (lf 8412670146501176623132) (lf 10805715081) (lf 10805715081)) (node (lf 12819194011) (lf 8486529211176512684116) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612319) (lf 7969786161343779700768) (lf 140202699612319) (lf 140202699612319)) (lf 3277119)) (node (node (lf 18143888236557) (lf 8634031084182186917932) (lf 18143888236557) (lf 18143888236557)) (node (lf 125358554259588) (lf 9371999954911015813216) (lf 125358554259588) (lf 125358554259588)) (node (lf 108203214755541699262988326) (lf 1071953475720249392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 1315075282931302404) (lf 981884780365398070) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 8781650096957661364312) (lf 140203907735727) (lf 140203907735727)) (lf 85767678558232))) (node (node (node (lf 352267) (lf 1080990361923141656) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 9372026958916594040896) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 828753600967917590) (lf 53332287332377) (lf 53332287332377)) (lf 140204243140798)) (node (node (lf 945840594210685075) (lf 8855464061865049227292) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575607) (lf 1080983764853276758) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212121) (lf 7969876233336327274528) (lf 123710025212121) (lf 123710025212121)) (lf 3424597)) (node (node (lf 2214846491) (lf 8855419034664868462636) (lf 2214846491) (lf 2214846491)) (node (lf 4765294601) (lf 9372063008604333998182) (lf 4765294601) (lf 4765294601)) (node (lf 7047274597) (lf 7305793463174249873470) (lf 7047274597) (lf 7047274597)) (lf 119855827861528)) (node (node (lf 56628540137507) (lf 8855464076158700388406) (lf 56628540137507) (lf 56628540137507)) (node (lf 7583965263) (lf 7969876220142187741192) (lf 7583965263) (lf 7583965263)) (lf 1657386792662138960) (lf 1080958476085461016)))) (node (node (node (node (lf 1335429) (lf 1116998268757737496) (lf 1335429) (lf 1335429)) (node (lf 101166882275492) (lf 1116998268757835840) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916691) (lf 7674521151578461880332) (lf 14295916691) (lf 14295916691)) (lf 1859795)) (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 1080989262411497548) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 7969885235038023893014) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195157)) (node (node (lf 100066162565254) (lf 8855256905078282829868) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115624206496) (lf 1117024657037197398) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772459235) (lf 8191327236412815376420) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 35736342732825) (lf 9372062976718496792620) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101532535098593296392) (lf 828744803935240200) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1071986469458690250) (lf 7969903274725300846660) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 105562176667712))) (node (node (node (lf 2483134469) (lf 1080980466318344216) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1080969471202082880) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217476) (lf 972854492306014220) (lf 990910679573217476) (lf 990910679573217476)) (lf 17114783927)) (node (node (lf 3288473613) (lf 9150449837458353291292) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685179542) (lf 1144030862041071700) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690034775) (lf 891797395594592282) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 1008900880974053420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778560579) (lf 8855491117547673960538) (lf 6778560579) (lf 6778560579)) (node (lf 129757741858980) (lf 972878686393663536) (lf 129757741858980) (lf 129757741858980)) (lf 3457393)) (node (node (lf 1008911880453079184) (lf 1080963973643862070) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 738665112659066888) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 972886378143219782) (lf 69826438324327) (lf 69826438324327)) (lf 1035947770123173978))) (node (node (node (lf 319495) (lf 1026943867054456856) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 8634103152771341254720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 7969930269934786052116) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 14027071633) (lf 1008892084881113116) (lf 14027071633) (lf 14027071633)) (node (lf 1392794) (lf 9371972926716181774420) (lf 1392794) (lf 1392794)) (node (lf 9371954918371161129118) (lf 882806692772347936) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 88521223397525) (lf 981879282807259180) (lf 88521223397525) (lf 88521223397525)) (node (lf 6912860231) (lf 8634112179761805312100) (lf 6912860231) (lf 6912860231)) (node (lf 135805726941383) (lf 972885284000301124) (lf 135805726941383) (lf 135805726941383)) (lf 3408255)) (node (node (lf 15369281699) (lf 1053942375477067830) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 999900281473581064) (lf 14027448523) (lf 14027448523)) (lf 140203773485263) (lf 1080949679992307736))) (node (node (node (lf 1400971) (lf 1117024657037197336) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1035944469373550668) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 855785094336987158) (lf 8120967257) (lf 8120967257)) (lf 3482023)) (node (node (lf 10537312403) (lf 8855473069064303984668) (lf 10537312403) (lf 10537312403)) (node (lf 140200686117039) (lf 1035951066443415638) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179297) (lf 7969885240535582031904) (lf 123710025179297) (lf 123710025179297)) (lf 3359063)) (node (node (lf 2080595991) (lf 8486511174787770613804) (lf 2080595991) (lf 2080595991)) (node (lf 7047159879) (lf 7231754255613330292744) (lf 7047159879) (lf 7047159879)) (node (lf 66528037642341) (lf 7969885257028256448574) (lf 66528037642341) (lf 66528037642341)) (lf 131950455947288)) (node (node (lf 10847144912193109417990) (lf 8855473083357955145782) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7584096337) (lf 7674737322161552801800) (lf 7584096337) (lf 7584096337)) (lf 132507192107185) (lf 954863182198259736)))) (node (node (node (node (lf 1597575) (lf 125351037075480) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8265096213702441074752) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (lf 8121147495)) (node (node (lf 1433739) (lf 8633895967397272535068) (lf 1433739) (lf 1433739)) (node (lf 1507476) (lf 1117019159478976588) (lf 1507476) (lf 1507476)) (node (lf 122610245001371) (lf 909809595080851478) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 48929945346069) (lf 7822284272944942678060) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 87045020344130017658339344) (lf 8043645207327418089526) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 7969669054559328321544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 8191327254005001420868) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116998268757737483))) (node (node (node (lf 10000343173) (lf 123151745466392) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 8412697187890150195264) (lf 3020251149) (lf 3020251149)) (node (lf 990910679573102740) (lf 675621314945531924) (lf 990910679573102740) (lf 990910679573102740)) (lf 1693419988264484952)) (node (node (lf 5435957257) (lf 1026906483658948636) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 8855419056655101018196) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 7969732118148251156512) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 10537361555) (lf 1080958476085723180) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 9372026973210245202010) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 882802290967740464) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 3422855203) (lf 8043735279319965663286) (lf 3422855203) (lf 3422855203)) (node (lf 1495237412451287052) (lf 7674593206973476683784) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 936859780147445834) (lf 132507192090855) (lf 132507192090855)) (lf 1053965467167572064))) (node (node (node (lf 1368199) (lf 1117015860944044056) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8634112159970596012096) (lf 7449485359) (lf 7449485359)) (node (lf 6510288983) (lf 1071938082557460500) (lf 6510288983) (lf 6510288983)) (lf 1720444884563640382)) (node (node (lf 3422740499) (lf 1116978477548617756) (lf 3422740499) (lf 3422740499)) (node (lf 173727132516380) (lf 9150639019429028773972) (lf 173727132516380) (lf 173727132516380)) (node (lf 53332690018385) (lf 999900283084193824) (lf 53332690018385) (lf 53332690018385)) (lf 3457353)) (node (node (lf 88521223348365) (lf 1053936877918928940) (lf 88521223348365) (lf 88521223348365)) (node (lf 113263053914246) (lf 8855491123045232099428) (lf 113263053914246) (lf 113263053914246)) (node (lf 1108016365720846534) (lf 999907981276201030) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9059893259)) (node (node (lf 15369347237) (lf 8412697182392592056374) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 7305766411889671651336) (lf 13893198023) (lf 13893198023)) (lf 8855513644349823500462) (lf 94563100622872))) (node (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 125351037157452) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930389) (lf 972878684648833046) (lf 136904298930389) (lf 136904298930389)) (lf 3211529)) (node (node (lf 14295408773) (lf 9371999917527620468764) (lf 14295408773) (lf 14295408773)) (node (lf 17114325175) (lf 1144037459110920278) (lf 17114325175) (lf 17114325175)) (node (lf 123709890896033) (lf 936836690403262496) (lf 123709890896033) (lf 123709890896033)) (lf 3490135)) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 7047094341) (lf 7969624018563054534664) (lf 7047094341) (lf 7047094341)) (node (lf 1925227) (lf 909831585313407038) (lf 1925227) (lf 1925227)) (lf 94567060308012)) (node (node (lf 15503581351) (lf 9371999931821271629878) (lf 15503581351) (lf 15503581351)) (node (lf 123159329751184) (lf 8781541966586139164680) (lf 123159329751184) (lf 123159329751184)) (lf 132507124990128) (lf 1053942375476805656)))) (node (node (node (node (lf 1597587) (lf 136347495530520) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 8855392024062220468288) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544182333624451366932) (lf 855785093665898508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8523800663)) (node (node (lf 1695879) (lf 7822284264148849655836) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 1144050653250650188) (lf 30239992635415) (lf 30239992635415)) (node (lf 990912328639266970) (lf 972859989864153110) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277083)) (node (node (lf 18143619751945) (lf 8486367059599694495788) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 9371954915616207143002) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 123708011454623) (lf 8855301946572114755638) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314768067) (lf 828750301493461000) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177957) (lf 7674755370644922777670) (lf 16175177957) (lf 16175177957)) (lf 1053958868151468043))) (node (node (node (lf 11074117765) (lf 131948912230424) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9371927879724791709760) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 720657311219318804) (lf 52232641372183) (lf 52232641372183)) (lf 136905775325369)) (node (node (lf 9731940489) (lf 1116978477548535836) (lf 9731940489) (lf 9731940489)) (node (lf 1581241) (lf 8634085149367948017748) (lf 1581241) (lf 1581241)) (node (lf 123710025195679) (lf 7305676353091263610912) (lf 123710025195679) (lf 123710025195679)) (lf 3359031)) (node (node (lf 14698111123) (lf 8043735273822407524396) (lf 14698111123) (lf 14698111123)) (node (lf 116561454579844) (lf 9371972933313251541088) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808136231) (lf 7969930285327948841008) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 11476983971) (lf 8634031089679745056822) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 7305703361494888349704) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 8781623070961850581072) (lf 140203907735783) (lf 140203907735783)) (lf 819740897712504856))) (node (node (node (lf 9731907717) (lf 1080989262411497496) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 8855491103254022799424) (lf 7449600047) (lf 7449600047)) (node (lf 5973401625) (lf 8191075027137100775446) (lf 5973401625) (lf 5973401625)) (lf 140204310257855)) (node (node (lf 14161191059) (lf 8634085118581622439964) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672799) (lf 9372062998708729348180) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 7674701306558673305632) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357)) (node (node (lf 990879889489084564) (lf 8265123224305089069100) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177349128326) (lf 9372026978707803340900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 999913478834339920) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 105562176487448)) (node (node (lf 11611185285) (lf 8412724203990356328502) (lf 11611185285) (lf 11611185285)) (node (lf 16040714439) (lf 8781505937789120135176) (lf 16040714439) (lf 16040714439)) (lf 62129856913489) (lf 1008900880973791256))) (node (node (node (lf 6346382602072256233604) (lf 8043555121041219354652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 136347495612492) (lf 16174686383) (lf 16174686383)) (node (lf 16644776148) (lf 7305793441184017317910) (lf 16644776148) (lf 16644776148)) (lf 3195149)) (node (node (lf 47830836387863) (lf 7084369473998944649260) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581121) (lf 1144039658134208598) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 999887085186564128) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473755)) (node (node (lf 12819112095) (lf 9371972904725949218860) (lf 12819112095) (lf 12819112095)) (node (lf 7046995977) (lf 828743704423596040) (lf 7046995977) (lf 7046995977)) (node (lf 1630363545428901930) (lf 8191327250706466537534) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 100064618528822)) (node (node (lf 12416508069) (lf 954868679756578880) (lf 12416508069) (lf 12416508069)) (node (lf 131956429430928) (lf 8191291192222633558024) (lf 131956429430928) (lf 131956429430928)) (lf 974947) (lf 954868679756480536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257109016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 1035933474257207360) (lf 11879620745) (lf 11879620745)) (node (lf 6107586627) (lf 1071931485487693832) (lf 6107586627) (lf 6107586627)) (lf 1666396739890462770)) (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 1117015860944044108) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224275530) (lf 882787997316579350) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 8264961094718503436332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288670369) (lf 1080992560946430038) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 7674737337554715590692) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 12819095703) (lf 9371999926323713490988) (lf 12819095703) (lf 12819095703)) (node (lf 12101532535098593296452) (lf 8191020976244990836744) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 130307900137643) (lf 7969885260326791331908) (lf 130307900137643) (lf 130307900137643)) (lf 1053942377691824182))) (node (node (node (lf 2483101701) (lf 1026937269984591896) (lf 2483101701) (lf 2483101701)) (node (lf 15771984035) (lf 1026926274868330560) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237781) (lf 7674737324360576057356) (lf 121510599237781) (lf 121510599237781)) (lf 16712130791)) (node (node (lf 1187857) (lf 8486367050803601473564) (lf 1187857) (lf 1187857)) (node (lf 855785096552431766) (lf 1053958868151484500) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101304989) (lf 882806692369694746) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 10330573015638421438472) (lf 954857684640301100) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8338874188302428700867) (lf 9371972930014716657754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 1071947978162110502) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342703)) (node (node (lf 1008894837821505680) (lf 1026920777310109750) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634058124478159274122) (lf 8191075019440519381000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 8191291226307494019142) (lf 62129856929895) (lf 62129856929895)) (lf 136348502523990))) (node (node (node (lf 1105927) (lf 1053962166686400536) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 9150593972437638709312) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 7969885233938512265236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16711876792)) (node (node (lf 11879456905) (lf 8634031075386093895708) (lf 11879456905) (lf 11879456905)) (node (lf 1556650) (lf 8634103163766457532500) (lf 1556650) (lf 1556650)) (node (lf 1144037465621479630) (lf 792721502327144480) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309887)) (node (node (lf 15944730714125) (lf 8855392013067104190508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 972881985465417790) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 1315106069726666786) (lf 1008906378532274230) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 1071975465952804952) (lf 140203773485287) (lf 140203773485287)) (lf 1026906483658555416))) (node (node (node (lf 614411) (lf 1117019159478976536) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 9372062987713613070400) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 8191102048734865047574) (lf 8120901717) (lf 8120901717)) (lf 140203706269886)) (node (node (lf 1220629) (lf 9150611967044938924060) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 1117012562409111638) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 8191237162221244547104) (lf 123710025212113) (lf 123710025212113)) (lf 3473749)) (node (node (lf 2214846487) (lf 9150566939844758159404) (lf 2214846487) (lf 2214846487)) (node (lf 5973352519) (lf 9150666053121420951658) (lf 5973352519) (lf 5973352519)) (node (lf 66528037642343) (lf 7969876249829001691198) (lf 66528037642343) (lf 66528037642343)) (lf 123154362794008)) (node (node (lf 56628540203047) (lf 9150611981338590085174) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223437) (lf 8191237149027105013768) (lf 6510223437) (lf 6510223437)) (lf 1657386792662138928) (lf 1116987273641295896)))) (node (node (node (node (lf 1597573) (lf 1144019866924613656) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 1144019866924712000) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 7969669056758351577100) (lf 14698569923) (lf 14698569923)) (lf 16510632146)) (node (node (lf 1433745) (lf 7822239228152575868956) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 1117018059967332428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610379350219) (lf 8191246163922941165590) (lf 122610379350219) (lf 122610379350219)) (lf 3162391)) (node (node (lf 819742003734659206) (lf 9150404810258172526636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115221553312) (lf 1144046255204073558) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 972867686445547556) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 53328528777241) (lf 864791189114060854) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532535098593280008) (lf 7231799291609604079624) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1071986469458690218) (lf 7969930296323065118788) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 105562445103168))) (node (node (node (lf 4630618117) (lf 1117009263874179096) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1116998268757917760) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217428) (lf 1071933684510949388) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577781943)) (node (node (lf 5435957261) (lf 9371810766343270563868) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220062870) (lf 8265123246295321624660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 8191327230915257237530) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 10404368998033136959498) (lf 1026915279751970860) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5704884293) (lf 9150639022727563657306) (lf 5704884293) (lf 5704884293)) (node (lf 125909249589412) (lf 7305766433879904206896) (lf 125909249589412) (lf 125909249589412)) (lf 3482023)) (node (node (lf 1008911880453062800) (lf 1116992771199696950) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 999907975907491910) (lf 61030076833839) (lf 61030076833839)) (lf 1053962168632688730))) (node (node (node (lf 581639) (lf 1035951066443415576) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 8855464081656258527296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401685) (lf 936830093333495828) (lf 5973401685) (lf 5973401685)) (lf 69826975096895)) (node (node (lf 14027202705) (lf 1026906483659030556) (lf 14027202705) (lf 14027202705)) (node (lf 532525) (lf 8634112170965712289876) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 891813892027105312) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342663)) (node (node (lf 88521223397517) (lf 1008900880974135340) (lf 88521223397517) (lf 88521223397517)) (node (lf 6912925767) (lf 8855473108646722584676) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 107764488405060) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 125905692565667) (lf 1080963973643943990) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448519) (lf 101164197412872) (lf 14027448519) (lf 14027448519)) (lf 140203773452495) (lf 1116978477548142616))) (node (node (node (lf 1663115) (lf 1144046255204073496) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1080980466318344268) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 882806692101259286) (lf 6510288921) (lf 6510288921)) (lf 3514795)) (node (node (lf 14295408787) (lf 9150620974244193681436) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117023) (lf 1053965465221333078) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025113761) (lf 8191246169420499304480) (lf 123710025113761) (lf 123710025113761)) (lf 3408215)) (node (node (lf 4228112411) (lf 8634085127377715462188) (lf 4228112411) (lf 4228112411)) (node (lf 5973270537) (lf 7305541231908302716936) (lf 5973270537) (lf 5973270537)) (node (lf 7584161893) (lf 8191246185913173721150) (lf 7584161893) (lf 7584161893)) (lf 136348502523928)) (node (node (lf 11745419427) (lf 9371981917422762115126) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353743) (lf 7969885227341442498568) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809) (lf 100061329932312)))) (node (node (node (node (lf 1335435) (lf 126450682920984) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 8412670166292385923136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 46734814781461) (lf 7969714092754625363980) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479)) (node (node (lf 1695883) (lf 9150404801462079504412) (lf 1695883) (lf 1695883)) (node (lf 1343636) (lf 1117021358502264908) (lf 1343636) (lf 1343636)) (node (lf 999920078253867210) (lf 7969930271034297679894) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522841)) (node (node (lf 18143619768329) (lf 864785692227010604) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 8634085152666482901082) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 87046200935750735069642768) (lf 8265006136212335362102) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 8191029983444245594120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 972885278631592004) (lf 16175177963) (lf 16175177963)) (lf 9060401228))) (node (node (node (lf 11074084997) (lf 125351037157400) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 8634058116775067467840) (lf 3288703013) (lf 3288703013)) (node (lf 52232775721031) (lf 828750302298767380) (lf 52232775721031) (lf 52232775721031)) (lf 206716307161192)) (node (node (lf 3288604689) (lf 1035913683047907356) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 9150566961834990714964) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424395685918) (lf 828753601639006240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)) (node (node (lf 120407060603027) (lf 1116987273641558060) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 9372063002007264231514) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7674737344151785357360) (lf 61029942616103) (lf 61029942616103)) (lf 3375481)) (node (node (lf 2886000675) (lf 8265096208204882935862) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920055308) (lf 8191102041038283653128) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735787) (lf 8191327257303536304202) (lf 140203907735787) (lf 140203907735787)) (lf 1080987064931844192))) (node (node (node (lf 1630343) (lf 1144037459110920216) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 8855473088855513284672) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 828750302432985110) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884563509310)) (node (node (lf 5570224147) (lf 9150566931048665137180) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 9371999948313946046548) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 101165808025632) (lf 53332690018337) (lf 53332690018337)) (lf 3490121)) (node (node (lf 121506840682645) (lf 1080958476085805100) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 9150639028225121796196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 108864000032838) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060401163)) (node (node (lf 1351813) (lf 8634058111277509328950) (lf 1351813) (lf 1351813)) (node (lf 14966972619) (lf 7969849198544423469064) (lf 14966972619) (lf 14966972619)) (lf 9372026984762365821102) (lf 954857684640038936))) (node (node (node (lf 81000833945388945089052676) (lf 774704902915325980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 126450683002956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 999900282413105174) (lf 136354476007636) (lf 136354476007636)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 9150666010240467468316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114325167) (lf 1053967664244621398) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 8781587015776552484896) (lf 123709622460577) (lf 123709622460577)) (lf 3359067)) (node (node (lf 6375858207) (lf 8634103141776224976940) (lf 6375858207) (lf 6375858207)) (node (lf 5436383241) (lf 630578721601978376) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 7969930293024530235454) (lf 61030076604459) (lf 61030076604459)) (lf 94567060389932)) (node (node (lf 15503646887) (lf 9150666024534118629430) (lf 15503646887) (lf 15503646887)) (node (lf 131955422773392) (lf 7674755336560062316552) (lf 131955422773392) (lf 131955422773392)) (lf 1085498367919390896) (lf 1116992771199516696)))) (node (node (node (node (lf 1597603) (lf 139646433067032) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9150539929242110165056) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522401300) (lf 882806691430170636) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800631)) (node (node (lf 1433759) (lf 864776896133988380) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 981901273039814740) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 999881587628425238) (lf 15101305051) (lf 15101305051)) (lf 3244321)) (node (node (lf 48929945329673) (lf 8633941012189639344172) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 7969885243834116915238) (lf 57731139018789) (lf 57731139018789)) (lf 3391851)) (node (node (lf 123705863938193) (lf 9150449851752004452406) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982089117834) (lf 7231844327605877866504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 7969903275824812474438) (lf 16175177901) (lf 16175177901)) (lf 123154362794070))) (node (node (node (lf 13221601413) (lf 136347495612440) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 8412724209487914467392) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907479) (lf 972878684514615316) (lf 65427317907479) (lf 65427317907479)) (lf 16712122584)) (node (node (lf 10805715085) (lf 1144000075715411996) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 8855446078252865290324) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 7010555469509138186272) (lf 140202833862863) (lf 140202833862863)) (lf 3178813)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125357547602052) (lf 9150621011627589025888) (lf 125357547602052) (lf 125357547602052)) (node (lf 65427854647335) (lf 8191327243009885143088) (lf 65427854647335) (lf 65427854647335)) (lf 3473785)) (node (node (lf 15235113123) (lf 8855392018564662329398) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 7969786148149640167432) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 999913473465630800) (lf 132507192058063) (lf 132507192058063)) (lf 864776894657298456))) (node (node (node (lf 79174032212100) (lf 1117018059967332376) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 9150639008433912496192) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 720658410730946582) (lf 66526426882073) (lf 66526426882073)) (lf 140203773386943)) (node (node (lf 10403111059) (lf 9150593952646429409308) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893667069982) (lf 1026940568519524438) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 8781505950983259668512) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490125)) (node (node (lf 990879889489084556) (lf 8412697176895033917484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436399685) (lf 9372063007504822370404) (lf 5436399685) (lf 5436399685)) (node (lf 9076870067985174806694) (lf 114361558171728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060319256)) (node (node (lf 15369347237) (lf 9150593966940080570422) (lf 15369347237) (lf 15369347237)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (lf 62129856913457) (lf 1026915279751708696))) (node (node (node (lf 702640716170477700) (lf 8264916049926136627228) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132504104607919) (lf 139646433149004) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644833497) (lf 7453367393773962166294) (lf 16644833497) (lf 16644833497)) (lf 3244301)) (node (node (lf 47832447000599) (lf 819749695282135084) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 1053968763756265558) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 1071944679627227168) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490139)) (node (node (lf 14966595743) (lf 8855473077860397006892) (lf 14966595743) (lf 14966595743)) (node (lf 7047159889) (lf 7231790284410349322248) (lf 7047159889) (lf 7047159889)) (node (lf 1630361895557480490) (lf 972881980096708670) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981884783385329718)) (node (node (lf 11208532105) (lf 105558888251456) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 936823496263729160) (lf 1728595) (lf 1728595)) (lf 974931) (lf 105558888153112))))))
set_option maxRecDepth 524288 in
private def p25004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c040474b8d66016a3a3c0cd034d1d1672c805a86330c6c18c860e815b1c2c26e4075815a00b411c80748e8703341fa473d9ce207a203ac06100e91a1e03086868cf7018433d404d809a394a398c0351c051cbe0b38e5e82df09640b7472787863992392c1671d251c8e02b8e8a8d57059c355421984ae086238ec3811c19016e024805a8257018c09541e9809a07a203cc06100f104b6031812c825f018c097439580ce0e521a8c04f06a107b602681ec820f012c083410580960412081c04b020501de03080768e330fac1d8439780ce0e5a389c921110d1c3639e87188de31cf437846db8e7a1c4a365c7470db51a063a186808d2f1b2c34b470b8e1a1c2a37fc70d0dfd1bd638686f48dd31c3437446df8e1a1b7a36bc70d0dad1c6e39787228e2b1cbc38d46dd8e5e1b7236ac72f0da91c0e39787148c0f1d2c30346c98e961c72360c6c90e4d1afe36487028cd31c9433446a18e4a1a82003c745000d1a8e3a286a28c0f1cc430342d58d7e0b52334c6c105a9001e3348006832b02c402481949ca30134728426580da09926f8c0571be137de0648df69c030334700439f80de0e7a042c069010902060348080874301bc1d043a580de0e920fcc05503f108a60368228821f014c087407d80d201f2041c06901050426029810881c701ac071413f80d604fa1acc05706b10d6e02b835a9d3f189c31f4e09863a38226e7c0551b9d06560ca805a9d3b14640104e9b81b2042e029810a9cd702cc735410d80a6043203fc06900fd02de12980b705fe09da02fc03300a2017a74cc4f30c953a5e0bf84ed034d0d7602b835c8e6b03341fd464f8c9e18e2380c5b70ccd1b1e06683f68d871c0436346a98d521cd43614e958c16199234cc7430d313a4e068811102053a4603581851d113a3e06d80209beb00e46fa4e8d84d2176a343c239015a1ad20f5c04d03d5021e34380869d17033c1e780a49d13033c743c3d1014919ee33d80788d9b09f4052469b8d361b32728c2571ca13a1636686d98e8a1b6272dc06d04be02921d1c06f07451aee04386bb02090e9e03783a682df05bc0318e5a9d070f442684003853e000a72dc0d3053e39b2359c6770d651a2e345808685c7194417146818d02021a729ce5303d51cce3a387330c0d1cb6024802700b51aae08b80b104a2000a33ec0490e59000e024867d0e021aac0f480050006396a33ec0490cf21a4c33e46c58e4a1b1272ec007010e397433446cf8d921b3a33dc67b010d1a0e3418086832b39bc0ca4e81880a39fe2568488842f019410b46b180d2030412286b09c87100c2358e428cdf19bc3744e7d87fa137a73dc6130c6d39e63a686f98e8e1be239dc73d0e751a2634480868dc71d1c3714e778c3a12c432b4e758ac637a23a4c74b0e9238ea739c3d301491abe3a186ae9ce31cd43544e6f8d3e19de39a86769cd701347354e6d8096021c35d81069cd7009402d4e679bba1c3a358c03d00f90866032804d036e399c10c86a70e8a1ac2734c1a1061d19ee34087430cf51a1634280869ccf06dc0f54e65862610f41a84e05806a381233ec05b0002040a03ac07504ee19f43a286b69cc701bc730c3cd01491a4639a86908d771a4439a86848cd719ac35d468f8e861a3a72fc04b004e02c408b872d80b6021c39686728d3b1c9434e469b8e8a1a6a72ec7450d05396e081805b1cb31a3c3a186728d1b1d143464e578cd61aaa72ac74d0e3f1d1c38f4e538d56021c33586889ca306dc0f446b584ee021c35a872d8e861a02336c66d0e59017e05e805e9c9f184c32a8ddf0c69393622d87d89c9707647094e4983120f6c2684e4787b613e2722c5bd0cc5390e20d8e418dd218e4337c66f0e8119c633887489c7f063c26f4e3d8c2a15ac31a4e3b8c26195a338c6710e6e18e271cc621069e110a71bc19308b2137a71ac6e5083538ce30f86568d7b1d2c35e4e3189ba1b8c3a38706854303fc15046e58e7a1b92717c6250cc51a5633786949c5b1b8437bc74b0ded38ae0d085009c53110c713c6e10ddb1d2c376428d851a09fc0524e258c461164711c0ff0889099613282289c43194c2f287490e961ca270fc63509ba0ff639d873d0e110fce1f9809107f938762278e1b8802106270cc00b003a0cf270bc2c9059a01b40dd82670451385617582c89bfb0c746fe4e13857a0a4a679ce1319da0da46794e1386fe0db46754e119c222fec1b48bee9c2338345ff836d17d9383e04880a1034d38361bf836717e50d5602b83549c17025c04e80209c13015c1ea83549c0f037420946458c4e1912702c0c51c07014402f41af81b203da0d4c1af011a06a2700c4ef07a20fea6ffc0cb051d37f603783d5073d37ee27a864a9bf3139c3254df383b214ca265c06f062e37ca1abc3cf00ae0c541ab44c7899602842634df7879e0fea6fac0510192017a6f9c3cd073d37c61e783549bdf07840e880209bdb186423886389bd70e4c2be4de98c6e148c6f3c7390e231d1c3884de583ee0ab26f1c3930919378632a8ddf8e6e37763a587489bb7185c22f863881c7038c09f4dd99bb22afc2288af09bb3115c2318aa89baf186431c4dd5943a0b3c4a3492185a20b4c490488791560b3c4434dd3881610340104dd184e617a26e7c1bd04ca07e26e6c4ad080a121a6e5c45507ce0e1a6e4c3e907da2a1a1c3c34f070d) (q (ReplayFast.packedGroup 6 0x2edc633811b0ec5190e27080510c862f34270864300ae35841b78d548c87027404c86431abb18942674cfd979604645c644e1a00233f42704c37986e35745be805300a204445c64d5d80a630dc0288b9c986f30dc08b811d186130de61b811318ad33f604e8099099d33be2cc83a0993f044c63944e18132022c6ae900509c2014464f900717f9327e64f8057022e33f41b88cee9abb027404583f51ab9335608b8cd4a00f022c04e83f4993f015c0298c9f06e2323a802c2c303592f660298051172e0a7c5ec475d80ae3552056c0ad0cad1386800844b0ece1dc416090030eb61d743b184e105ae4012270c7670132022c164830b0252062c0d384e102721c1c3b286f91d011d763ad876720021dc4225875d05b2401671980ad815a1d4a801c6290c8140061608fec9fff128c09c815c99eb338c1be8cf49ffb015c02a85bd0ab93fee7f983409ff33fcc3b44ff78946192a713ce2708313fd63b5834f0ec53fce02b80550a16156a7f8cd511fdf0d946a54fed8c4a1902026c25100993fae30681c0830306040844b0787ba0d72356c5130b290b8e048808f0cbe176a097c485025d09760bb825d05c515de192860e84eb010c19f421980ce15dc0db804d03d6086435682750d8216c253dc6170c3218444e78a7b15ca12ec17a866494f7185c30c89cf05ea29ea580c19f1fad29ee30b85ff0c22185458086630b4a171c58382c7059208540948a7b1bc637ac7f4c71b0df93f9e08482ae9fcb1ce438885209fc7189431f4fe18b7a3f7e31586609fbb185431a4fdb86663f6628385209faf129c27e4fd5866215c42904fd382fa3d127e8c6130c693f3e1998f0c882f180420b85249f9b0b0c3204fcb8c92057c0ae803b01011b7e36f87169f9303bc14b4fc7895e121a7e2c5a70a1215e27e1c03f01093ab6037806d1d593f06034806d0b42077c1264fbf83a60922722c62b1c893ef6073841a981b0fa42f24c0980de01ac251849a832b065460683a9181106561d583ad190105960b281949f77189c3204fb99bba195275ac5971d693ede37484189f6b0e4c6e64fb38dda38927d8c3290a5d3eb624f8fac9f5701a40358faa9f5f141c2914fad80de01ac25d849a9f57129c0d0815e9f5318647214fa78726121a7d2c4651f47100c20d42a18c460a827d0c40108a6106a7cfc64902bd3ad6037806d1d693e762578488837f06fc3074f9b8c1e06fc1664e858df21c1c26f439787820c4c1a88e85072d136e03383c30d01135e26b84db17f93e6630d86549f2f032c7cac17d01493e4e6a683771ab53e461ee835a9f1f0f3c1fb4f8d860e0c0c6974f3d803a3cf46e980f69f17292c7c4c2cf12e93e1e4be82cf14a53e164bc8f83859e293a7c0ca59059e26027bfca631efb0b3c4c447498e921cda7bdc9851ef30b3c52f4f77880612227bac56d1ee7149c7b8cde70c6d3dbe1678a669edb3d6451d4f6b947a3da616789689ecf25247b2c2cf143d3d8e28385249ec33d140528f5f80d60b327aeca1b1eb70b3c4a24f59859e259a7abced90af53d562f38f538cda1cfa7a8c7390dc6106a7a7c6e50e413d36282850913c53d2e73c8488873f0e7c2ca4f498aa207e2095c16d02553d1e27783f49e8b01b413380a49e87128c0b046bb80961aea359c6b3042d08be1178f41836e085a79fc04500413cf628a862f0c1d3cee0c080df021d3c461ea8f109e7315ec79bc2d7042a0b1a79ac0c101013cce17282c69e630c3c74485009e5f14142914f2d8802113420d4f2b8802113473b841b0dca1d3a794c2c105293c9e0e982929e4b12943254f23894a10b2790c6131c853c7e2d486549e3b0b5c73b4f1b85ae0c2a78cc26705f53c5e25c83a09e2b10242164f138b2e192a788c31d06b90d162d0864a86770cec00783449e1f1284204842e9e1b1b8c38885210c021062785c40908653c260ef82969e0f076414c4f058e3615fa781c221059915f62d4857c9e0314342c64eff83420c2a77ec4a31ded3bee37184b11df31c1c26e4ef78272126277ac4af091538d671a86fa9de7166c3254ef185120c3a777c7070e121b8c39d841b0bfe18e2776c5110a1e0082775c409092d3ba62e285c3014a067c1f884fc9dcf1714052419f833e066c0524ee581e60a5a771c1d905253b86110858e9dbf1b7437e4edd84d23b6e0dd82289db31cec3904ed78cba0b2276ace810df63b4e39d863887a30f441f880a49da3141c2bf4ecf88061232766c03f00fd06ae06681aa9d0f05fc0668e869d97144c2c64ec9894e058a019c03300fd124e24980e2820705cc14f81029d8f028c1fb4e9d830e04226d9c4f10c95368628d8e9c9b3b0f4426743bb87760ef41e38d9c877736cc1dd8da08a8f151c2a6860e9d8b17b41474ec3807601fa760c4a90c953afe130828e86430c8418f860e9d7b0c6419e4ebb8b86198275cc673077a1a0275bc3151be13ad62db85909d6717c43254eb181960fd41fb85f11bf506ae27781aa8257034c0954eaf85d20292744c26103123a22756c5130b253aae18c8340832b008c0a281949d530f6c1ad4e6f9cde065a753c3db06a93a9618a83549d470c5419e4ea1803e0cfa749c26f0bb13a2e07681cb00410a8e1518e65830e043201bc0371c05397e1e7835c9cb303640874e538a0a37a2706c65f04de0bea33bc67700b5248618a833e910f) (ReplayFast.packedGroup 6 0x395e6808df91b111ade35186b69bf3022c04e83f71b2340646fc4d8980ae0144684cbf306c22fa2680c08b013a0fdc273805100ae2fbc3258c0320320d8c5f2467b8012221c1a6c59f0c9507ae12881b1047219ec03c834d0cfe39c40f54ce7802a0024642c42b06792dce028805717e230041b68c0481ab2e1c5bc805700a2005400480d516e613ac5f88c0506c6395c5f34b7396f203546428ce716e60d7c0288be917ef10a48114b73990a03540288b7919ce2ffa1d6cbf7075a2dca673c051002a00241b483631cae2f8a642c0d516f2015c028801500122fb464283751cae2f7a642c0d500a2015c5f940d588962e1c5bc80d500ae01540298c8506ee0df41b28ce708ea34046d38d1d191613b467580b1022e059c3b787630c2e18d439b8ddd0dda110c202876509761dc481886569a03015c6804ce786ca0df41bb832900ae339c680c4eb1b5d339e02b8053002200247f88da7191613b407b8ceb05220504058811702ce404c6834c85970e03545bc8ce709d6015c00a8009190a395c3ae8d4a990b2de45c380d519ce13ac2768d09190a340421480571b1236141b88d929b13015c1b58d038706362a680c0b100ae014c008800901ee0a440a090231a060dac63e8d891a01340e05880531902340c6c4c1672025342602b80150012395c670836b19c5339e00a80091a1236241b58e571b2213dc6734d8980ae00540048e571b113426642805700a6004400480b1205a36246aa8c8f0852059c07b82910282404c684502d86e240b42148d98a05b3664811c01500120cf2809ce6f0e59321600a8009190a395e214833c990b015c0298c8506d6362463e84ed204532166428d91190213b408b8ce2990b13ac27b8c85022e339a5c3d013170d2e5e5e7836317892e1e72b80d5170e0dac1b8902d205e1eca5c3c0d509c21ee40288b970f6615ac5c38c02972f13843dc809d0132022c02b80510f3e2e5c22d84cf18063ff41fd8e10a05b0d3c3cf501f86ca365a72bd01300ae014472b8b8717dd395e72b809d0116015c5c38d8706ee40da72bce5716f12e1e06a84e1170e1ee272bc09d0116015c028801500120fd419e8429203e395c5bd8beca03f027404583f5002a002419e842900ae01445bd8bee9caf015c028871c96f72dec1c083831b592dee6d283851b512de602b805116f22e045bd8c4518a70e0c6254c498dc6107a5bdcb7901aa2dea5c3c45b0f3d2dee02880571702312404e80990116312c1c28c4709d613843dc83fb0ad640b43d94b79813a022c5bc836b06e20dbc6288c4f18a613ac1fa4b7980a22e1c5bc84e1176e11fc5c24b7980a2014c5bc8e5716f63fe45c284eb1cba2e0a80bc6070e6d3fe608c843b88761d8a72bc4ed09de1a265c2836717051576337863481ab0274045805109a640542ae80d507ea2e0a06ac4d30aba405402b805101aa401c5f6453f86c62f8a29dc76f0c7238f431d86110ed615c47fc40f98a1614b206ac09d011615741fa80d481af1b5c3a040d5a02a138402880d5203e2fea06ac051202a138480b8be306c62ffa026c251008e1a0c344804d000e395c29f853b01aa035c0f4860701f21cdc31a876ea0630964001502f813a022c1b78dbb1b8640bc1fd455d8aba405404e808b00ae40c4819838506fa40d481bc3f51b4940d62708057202e401c6c2503380ae401c6d45031a02a0274045836506e240c41fa8d92a0630dbc270855d202e0dc404e808b202a0fd46dd455da02a0274045855d06e20fd4627502f813a0264816cffd099d157680a809d0116015c81645598aba18242ac502d87ea3112815c099011606b2813d027070a40a61b78d56a04f354c1b88d62a04b31bc08b8ccc9947328c80ec37d06ca355a651cd4906e2353a609c08b001201fa0a3cc131946051c60a4c138292050c6095015a03a0e0c1c0901509c2015c23f8daca047045c6704c3980ae014c62c8113187140863098652a03b138480e901f88da11543d3501d80ae4054028901317dd406e0d8804ca02b138480a5019802a00242ce833ea02f10a4240501580a20da41b5836708fe300a7fec62b1ff9404e270847ea023192c805c09d002a402a807c4a10c95403608884dea017165c1d050098eba2f1a7f1c05700a22f1c1b48bce9cbb015c0288b8906d22e0215dc2bb200535f602b805300a22e641b48b909abb045c6784c6780ae01445d483691741138616084e098c71d9c1f3875e98bb015c62e836b06ee310262ec05700a22e041af8b7e986f014c0288c36974f03cc14a40f981f603e472e475d86d60ddc6a442b98c520ae432044e189c201443208ba70eba2f661b583691809190e230844f0f3d13863218ba709c218fa5d5cc631756045c65a4bb7976e1174237879e976f1d9c22a8762974f027404c8d5c8c87190c16184e100aa2edc691805319362e9c5cb86430136026404581ad19f2045c15d875b053e35f47f182fa976f13845d38bb7172e014c02b836f191d2ede5d384e1172e046c22a8766972f015c029805118022e5c21d8bf0974f138432180510f3e2edc62e8c0117b21e343b18099011601440c981ad174d2f660298051172e0ae43b1877d02322f641818ba698bb190c161879f0f1a319c3b180990116014c0c981ad18b9319e270878d0f3e026404581ad0ec6064c08d8cf8976f014c02a80511a46))) (q (ReplayFast.packedGroup 6 0x2fb4325875f07d21db480c900b17be0ea45f543cb8282052403f8b6e87170054004833d02010e26002805100ae014c5c8800101ce0e2c5d08111079613ac5f8843f00a2015c2758bf108960f841c4876f08ea0fee3b0805700a20054004875f067a0cbc5ef438980ae01445f980550ed215ac2b983290ed61db41c485591ffa1b4436a85a50ee2377439f864f0ca90f2e028805700a62e445f7843908b6113c5f8876f0ec2139c31f860b085d0e2e028805700a62e4427784f717e210e45f7400580a2015c0008005178d0d467fe87b2843318d406b838a800b014402b8053172202640458bb717de11fc270900717da00148028ba0800b044426c876680030274045800507ea0d44000810180ae014406a810117bd03561888be906be2ffa002c00106a20fec02b8051000a03545ef8ba109ee04065f6837517e5035602880d5173e13dc1888be881ab014406a84f706c62ea206ac36306be01445ff400580020d4402b8051000a00a65cb8bc6800b00a4000835107f6035402b8051020200145ef821917e50f1e29f8b6e8433014402b837517da05ac325809b00ae0144009902f0be2165c2cf85eb20162ef41148bf517d609445dd83cb0a6e0862002c3fb06a2000408080d5031600a4255805700aa192c27e83c708ea00141968539087a1e8c3d385590ae617ac3d2400587f600041a8810101aa12ac0c584fd000a14fe04e808b0cf60fda002c00100a200145bb43c787f60b0423e41018022002427884a5094e03dc080431186d214fa080c05118ba2e0a026cf530bc900be3cc832f0f2d00161608351000201445f480ab00c203541fd8351000200a40b5832d087a0f1c2258051008e0c440178101040a2f04128868b009a1b3c002410186be0274045805500a22e245ff820f02023acc1fb432d80a601445c78363173100a6000835100ae01540288bb317620d8c5dc400180ae01540008c4106fa00a469041c9822e39bc02d41018022002421380f7094e1202014cc4106fa000408081c9005206c402b82911a15072602b8c4a82030d4402b8ca280533104014837d06ee00041fd805700a6011c6488da9188e33c405881170eaa016c33a86a305220acc3b18d0b0eb604040e4832d000d01e611c8078988f13dc8034c4180020d4402b8c41188b340c6c24c41813a022c1fa805706a200046a483fb00a631f427b8ce1022e31043b482c10edd1da62b585730ae21dac3b6876918871674285852a98830d4400080571b152fde39f863a8c8710f43b1400186e20dac1b280d5078e0d441fd809d0116015402980471b26321c68d83f507ee05d421e84f709e233a408b875500023acc69a435187f6035404e808b00a600540048643067a10a41a8836b06e230d4627843d07ea13dc3b1811718790d46028801500120cf421484251cba40d45c141e5884a192a002c351000a07947364b818f4a2dfe80c864a8c87015c028864316fe31146298b8096ff2fdc1fd479f8b561502321c3fb09af401c278903489ab13545e3837b1a9113561b7836117890fee1fd80150022002426a84a7094a0cf432180f709ad1aee30b86388d1319bc20c46438022002407b805700a2190c5c0837b1881190e1b7836116fd135680384d489af015c0288b85188e0d9462144d587f6035402b801500121a2426a86bb1cae135c3218da506ee32146c3464380ae014c321837b07023614645842b08721e6235dc0990116055c0d344d58022002425384a501ed0fee06a83fb0d76395c02b80510956014c5f68bef1722135421c84f90f3d1aee81d901287f7014c6268d9106e20dbc64e80d507f631348038d9106ca0dc41b7903f1b2e350481986bb1bf6045c67d503f80aa40d468c4d91989a015c0298d91207332341c28c909b23313480380571b22046c08b8ced1b1237ea6c8cc4d01aa340402b90389b1340cc75846bb878e011c0ba843d0eae000605982510d021aec339800100b5340621c8762989b015c0288c4d17de300c1b1903517c9313681a805700a236245b9c36d06f22f7a344c0570d122dcc623838118892dce1b7836b18991a2602b80510d122e021fdc09d0116015c029805116e6364481f8bc7171a2f2c1b08eb3178a0fec8198dfb1a0140fe02b90269b23015c6c89037a06e0dbc81ec36b1ab540de6a983811aa1395e02b80512076395a5b9cb7301a940b621e87a50ae61e9a758ceb11b0e0e146c54eb186f60df46d64ce786ca0dc41b78d9696e712ac5b984fb170f401c5bc44d78956015c029805117422fbc26b8b9108721e7a5bcc05700a22de438e8b8720262fb25c3c36d06de2ffa5bccb79206e404a5bcc05700a238446014b73813a02640458307035a3ac427c40d596f22e1c06a8b73205a0dac1b2836f207a339c6ca84e71b1d40f65b9902d01aa40ec1b7837106ca192c8198d96a0770dbc81bc37106d636ea816c0d516e6015c5bd8b8701aa2dcc816805709ce40dc81ccdad06fa40d46c3503796e60e141bd8b8701aa40b427380571b1640d63259033813a022c80c83f6a05f022c04e83f6a05b015c6d583851b5d404e02b8b7a9fe305cc0014b7381aa015c0288b731c222fcc02b80511caf3844601805700a238441b38bfe9b23015c0288bc717960d9c5e44d019ff22e725b9cb8701aa2dcc04e808b00ae01441fb8d011cae0db41bc8d9117bd) (q (ReplayFast.packedGroup 6 0x30dc6238064800b0144002805b00cb3f8c5e4405b800a000c04e808b00a20fd402d84f709de2f2c5e684370ec5016e0288053000a2e340018b9d1ff21d8c5e5843d09d62f32003d033013a022c1fa80870c950016001809d0116015c1b58371000a02c48138d5f0152335a002c001004a016c001837106d6027404580571946409c6af80a90ce61a3c33a8001004a000c1b780e700aa014c0238755000e135c6698c751a2e050c392816701a235641e083130009001e00080530eaa19cc347867500060dac0128055008e33446398d150e4a059c068810506920d2c002c005000d01860ba843d020900160f1868080070194002805700c2000c04e808b1aae0e0c0548d5080cb0014000805300ae01846388113000640dc6a9900709de34046aa406180060014000805700c201940808d39070a34ea080c0650202000c00080050206044c05980e7013a022c02b8055008e2dec0a18147070a34846d182511cd619cc7a3812d1b5d051e08980b3013a022c02b8055008e347c6cf82511cd619cc7a3812d1b55050e00a800909963c3c19e412d82ea136a081c05700a640e2032c001000a000c62380610132022c02b8055008e019408980d10eaa040c181902b034a13b40a081430706347469b8da704a202cc73581750ce61a3c34c8681020a12cc0968765027232aa0a1c11300ae01540238d211b5234ec6d78251016a39ac0ba8eb88207019402b8055020634846d48d3b1ae2094405a8ff08207015c02a83831a3a34dc6b5825101663fc2032c05700a60192080c003000a015c7588c4701d502a627b83f480ef02740458dfb07e90186030830700ae01dc62380a901d731141bb837d1b5102a604d808b002a002480c828f0b420cfa03bc0571b122dea030c05701ce02740458015001201845bd8eb107ea0cf419f84f5085e1834102852c80c30c1c74c902a8007001400080570006333c0818cc100c233c402b809d01160e141c18ced19d6053c1fa406180ae014c62c80d100aa32e40738c39004a011c00a8009182a01840548143020219fc03b820519661cb40d88675000e1a3419580eb19c2105419e410180ae305405480e7187204020a1c057182a02a40298c5900aa32e40738c39004a051c0a18cdb02e640c20a1c057058a32f40a18233040a32ca0a1c05500ae32e40db825701521d2c10b41038002015c029800318b2034402a8cb901ce001461c8e6b04a219cc357868f0206336c0a1816b182a051c162822f197905ae00080050006015c0a1814101ce30e402a8cb91cd619e433582510166022c004807d04560b4413b414380ae014c62c80d101ce30e402a8cb91cd619d4346802501d610548118ce106fa33c2032cc8b07063242001c065020e00141c18003000202c4012816b0285041e26981068287015c0298c9080cb000c03280050002014c02b8c8b02ce034408e80b1004a2de402d81c90cea134c34680eb082a11e2001c065000a000408e80b10116015c02a8053001205040a48143032e34746458c271956059c03e822b00061ac411e8d071a561cb40d882570d65000e02980571916015468e8d3702de39ac00186731ad61abc1628f411a55065e0008141000a0e0c0a48057182630a20b7c05704a2096412b8d2f058a34a20b5c167039102ae0b380b103910196055816700a6015c0b58c8f000a000408e80e7200e139c032853f02c61d62055c09d011602ac1fa4101804a19da055c005000204740588025020202aa0a7c4f10a7d040633b869e8157134c0028001023a02c40cb8065813205040088057000200140328147027e127c0a4864b206630941be8c2880cb0504609400580ae01440008053178e2e44068806504ba2fbc0808ba10222059c08286910d3e00140a78bed09e205bc05583c682df13c4269805100ae014c5c881670222065c0a483c6829f134c028805700a62e440b380d102220414348869f0116002405c83cb032d041e26c90148203015c028825d17de014c5c880d1013a022c080810707ea2fb2083d02b05fa014402b805317220c0c5ea817300aa2ecc1838bbd04a20a7c08386930d860b84326838901760e2c736816f00c22e6c0a78b6e8717014402b809d01320ef41f183b907ca2fc45f587b7099a123c808410180a2015c0298b9101a209745f7838909a6068427b84ed17da2fc41c587570f4e04041fd8bbd17e615c42b585730f421e8c3d282050a16406429643fb80a2015c0298b9102ea0ef402a8bb3013602640238251017639b4345829b053e1afc5ea84b70c9a0bea080c05700a209745f784f702010e2602a805700a22ecc0298b910132022c74b81a5034e2fc4183830309ee05d45de8bd517da094405d829f077a1d5c736425d80a2015c0298b91022a1d8a032c05100ae0e245f680650e3a2fba043c0150012129419e406580a2015c1c48bed000a00040298b9101a22f1c00a800907f603fc08880fd174213cc2768bf10c9601942d0833f020101961de805500ae01445d9809b011610e4032825104b2096c5de8f8d1d8a2fd2032c06500aa015c0288bb30136011c00980870d0a1a743628e711ca22eec11485870b0a2fac5fa812f04ba2e6c1628bd480cb026c02b8051002601940338bbb17d6161c11444398116015c0288009015e02045b7438b88ea0e2a1fdc00507f6129402880570712) (ReplayFast.packedGroup 6 0x1b3614586cc8e9315c47ed47458c4a198239ec03d010915de2258e9e86470c8c2bb472d8ab207ec2fc47278a1216b42bc4725818601fa38ec3350ae21b462908de71fa11b3e374841e87f73c341fd40338066093a364c49f0c951b16208813d09311b0e31c87390e221b8c20b84188d7f0f341d046b3866a0012357c3351c350f5618e83d507411a7e51e8dcd14611a761e684f88d2706440c6884c87970f2c452469188e62132347c0a105f51a360c887ca87fb137c1fe86348d0b01bc216842f062e3a3a340c4b115bd19fe3098ed28cf70fb427146798df23be20b3c50702ce15fa33bc6c90e5119d630f82d90ca919ce098815e8007142430a80028ce31ba438b466f9fd21232335c5671fb9193e2b986348c8737347168f2c8c7b0b9416445f187b2175a2eac7390c75174e16b85d182520b222ccc71f0e56179229fc61b0b56194a29dc6270aa914e625784b1153d14a620c844306be137206ace070c1d034606a80d08a1b100c7678e2d083113d625a8aec89e70bd416444e79f262f2a270c6f70e09136e0748e4289b33bd42838f050df9135e720841e896f15b46f444b387fa18ea249c7490c71123e1a7854088833904796443f837614c221dc6e90e823f4221cc57d0b5210de38d87510ca910966ef8dd6882b16ac7cc43fb8e723f421f2c3331ee90f8e39c86348797063c40243c784d217e21a4c3490ab10ee6312866487170644531438988ae20821a5c71b1f890d2613485d6865b0004052432b83ae3a2a189c0d9052900162b180048623186c3cf430781921cc2096c617025903ee1f080fa8057166c01542e186e20c420b8cce71d6104be0b8812e84db09847cb41bd809e1c9a0c0c4a3037905d6250817480c3061403040df81be0602132c5611e5d09761368f4884af0b6471941ab831238320bfc17f0355094615e8f06845f16647804217830a124a0f1c1b703c602020f5c3a307420c8c77b41e5841617e20f1c00d001e08a405183a08393192433086670c160b1424c41bd8272126a0dcc139059906de04780910452007c1d041978cde376a0bac139013105be3138fcc82d717f42bf41679db218e20a7c50d0b3214b20a3c3d904d2162c2ea4143866a3d8a096c4510802111a083c4a5085d041631086170c3a2d92081c85d10360cd441640cb819e032c27f41018ade15a42b98b5081f70dac07540d5817a3842068c0bd17fe1c7460140bda0762dea057c331152500ce05e8032815321dc440833510f1027624f809988121262045c60f0632021e28b802080f306f4132406187ae12542664057894e0d3202ac055142a11445234055889a115c50f4053837207e2017c5d10146174a015c2210495001e229845908be2b02002c6150a0a3f9431b4003a02e18da000c0050002000c029802b06de0d94641836b000e325a015c05300a22e541b68b98800b0014000800300560dc41b58053013a022c1fa8c98805701440008053000a401c01540058002000c002802f06ca0dc427880530c9640cc643402f800a00040018db320660cb2002c05300a20004002802b9afa2e4a002c0030002014c1b5837119310006001802b06ca0dac1b880051b2600bc62380010056044c001802f00aa0004015811300060dc41b28025000a00bc06884eb00c233a2015c001000600bc002802b0222014406a83e1188e015c1b18b9e805700bc001802b00ab026423f402b800a00bc001805101aa1d8c275843d17ce0d8c602400988061062002c02b005e0014001800100f20024089902300aa015c02880a9203240cc5d1847f09da40b45fe40558c7a109423a84e1087a01543d080570ade2e0202bc05117fe311c5d44055813a022c02a80511fe60fd43d18bff0a722ed2004c02f0006015c004847501310026002802f00ae18f400180150012021a02bc079005600bc22580570ece14ec02dc05b0e8101e6017807909a611fc03c84d30002044400180998c861382043cffb1fe901e600081110ece015e017844b0006015c02a801500120cf419f84750ec63fd43b7843d088215647f985a50c561dc4023c6710ca500ae000802b0222041c3b380870ebe0fa45bf876c8057000c1b4836b005e00ac0458051002a002419e833f084a192c2d0808116ed00ae001836b005e0004002802b204602640238c6709da0da41b5805117f22f641d5843d0f2d011e2128015001203ec81583070c96318c19f80af06d20dac02a8051008e14a45dc8bf917822eb41d5807881f70dac6334099813200bc054c1e52045026604e8015001233bc19f40798362094403c81eb0cfe03ec39e40618162001c3a280611b3101de201868880cb104c307402f8006395c017800306e20d941b78d9700062e1c000802f0226190c6fc800306de0d940038d9480b71c2c271402f800200bc0018115087500be017805100b6000c0328051174a000c5fd835f020e2f943b380870a0101960038be506c6300a02dc0031cae00bc001809d01160fd402884ef0c863002017c051000a000c00080e70132022c0888ba500b62f941af8bfb057a06b427a84ef086a300421e802e80b7000c028800102222e9472b903300ed00160008051000a016c0328113022a2f2a032c05b0006014c0288b8d06de31d202dc00101ce001461b80510006014c02d8b8d06d6311c64f405b80a20014000811301ce)))) (q (q (ReplayFast.packedGroup 6 0x311e6238e4b1d623dea623ce4b188d3bde31586629a570afc7f64c479982311c6958eb112913b6605083f89a57311c6608eb11ec9311e6238ed91a561f5276ccc471d620b3c4064c479db211947588ef7126e0e4c1f58c4712b13bde69587709db33ac47bf4ecf9f4240342224ec581ce3ae615982948cf319e42434eb185823b8a74fc1d90a5d138672584e092870b3c4a14e8b8ba63452651c4af0c26118c76986fb0e9e2ddc68a44e19982138473584e11cba328c70e4e5792e629261678a489c2325c41678a469947330465184e11a1604a47458393065e001c2864d9f859e28ea694ce170525310e49b8771859e2832270ccc11946342c0948771153238c42708f5c9533252c1678a2089c339c4257839307ce001c27047719982328c68581291a5216743b884611d2e100c62186e10dee345454c4c439c5a005c20c83290a56000464747718ee23dac3b88e6f1c221dc66608ca31a1634a40948e57080612bc68a86fb0dfe1be439d86e50ea61c1c3b884611b3e106426e832906ea310c7e88a949d2f28dc74ac2cf12c52a666cf8a989a53342c0948d291ed6342c0948d291cde342c0948d291c230cbc1f38e111c193a3e51c82cf12c934a66948e579b3e395a6fcc2cf127134a620184af1a2a1bec37c873b0dca1c1c2308d9f083213741f683751fa22a6a651cca31bf234a4745c92d059e280a73ac4b50dee1222694ccc1194637e46948e71924e0b3c4fe4d29994637e46948e6f940239b6167892a9a5337e46518cc11a16131c23c81291a52395e49c82cf141d34a623084af1a2a370c37d86f90dca1c1c6948008994737e46608d0b0252328c72b8e6b927e0b3c50a4e579cae39764ae82cf1465395e1978ccf0a1a0e4c70eca43059e25ba667c44f08d220d2651ccc11a1604a470e8ca307ce395472b8ccf07262a9a72bce5509c2333c29c8aac9cab11542378820994737e46608d0b0252367c70e409b802e0084651809b0f65367e1978d9f08c212bc28683931ca3298416789869c3b33046fc8e1d1c63284c167893c9c5b03c40f0c1e1052d38766fc832f07ce38347b58e1188c23bec70e4e0d94460b3c4a64df999820afc6f7c4790c8d367e19783e708c238c40044d998df61b9400442c385863bc201fc0bf007e05826cac405095a3892685cd0b173e385c006801f067a14ba6c8c3210ab536266be808d02fa3f2a6bec2cd1e320b226b5c2730bcd3566685852e9a93097c1634d3b8122133a69cc5a90c3e194a21fc3d70741099e16682c904ce10fa69bc32f1c3934d610a857a9a5f142c29743b58b3a03e2119c3b5046615fa695c4030726118419783e708320ec436e86e69a530dd426e4d219c82002268fc32f0011338615b8ce09a072a1c6818b1b1bc62d0a05fc15d02c202fc0404ce19e6601e431e813519c134762018de2887f10fc1148d1b801a007c19e4d1588063e720edc1db0a65323e288850f191d1aa67ab863685bf1aa416f4d0b8a222e7a683c46d1429340e58d84031581340628485a70ebd33ae55a8e811551001e675846108da20bc0038aaa99d734042338cea9947328c6474d019542116c5604cef86aa156200bc06b002e2e7a675c44f15e527be30986190c2a27ba673c63d19c30b940988cdb82120a9a66bc62505d6313471783df18ba1322668c3e7188d333e74084ad0cf133060798cbd83b20a5a65cc5090b4e15ea270c4dd09c2122a659c3d7099d32ae2ad855503ea175a026c3e90099328e04d822898cf319c1648c9f82fa057264bc0011bdd323e0108c8b826a2e7a629c4f3026a314a642c47308b620d2629c4f318a604c40844c7d80d601a40b04c738c32185c4c941ad835a057a638c2eb0615319e0ae8161017e06b2631c25f045131760c28c1498b309a433149c78c2e18644e34c5385ea18b45d082ae989b0bac3324c47895a19e46e64c45978218e2620c5090b5a3ce47cc4c398962288a61bc55b0aae309e1ee8354984b16743254c1583120b22609c1ff0ab1301631482c7059201e409881351fcd2fd6315808a86230d3c1884beb8df61bc471243a5862e0e925f3c443178f1bc437d4b558ae615c45aa4bc18c2618644fa4bbd829a04fa5ddc8f305a2297a5dbcddd1e391a062578680976b0b6473b4bb393b228ec16c8b36976300ec060807c975b294416888e6974712d42578af2970712bc0c98b82974301e41634b9f859a0b24133822897371ce45cbc7111fa92e4e2b8846d1702148a5c7c37f06f20db46c24b87896a2baa5c1ce7d0c712e066f386348da315c43684275894210242168f0f062e09d20e6c511039a14b25bfcddd1c652dee2508409008a01042194b79895e1bec3a78ef516ef174c71d443f887e08a25b7c57104612a4e202893a8f670bec16347a79ee23f62368c3310da11c9e3938e550ee11e967ed87a39f6e1c5a3cfc40308022b9a3ccc3d9074510fe288843e8f2f04a410a82cc8ee316b430d86528edf18e43b6c7390e221d223b5c3351e1908c62838fd10e721c4438f852304623b423b4c91112b603fc3f4476784520b1a0e4c649037207ac1ec81c88ecb085476846cf8d9e1c5a3afc34f0ad6116c3af476182760be474a84988ebf18e439f87150a811d6e28286151ce91d6614483088a531c2c37a86e90c3a100425885288eaf027c0d24755851602923a5c269058d) (q (ReplayFast.packedGroup 6 0x3e945734c8b8e221be4675856d1bd23ebc3008ab31cfe2a9a61cc4711bda1d0438582cf1df224f25dbca11059e24ea261c13909e6385c1498b9f00260034166807905920bdc17c84a3002e2edc3258d59098634040d58f4503ca0a2c1074c05866200125dbc4a300b62e862d1864a95df0b3c4854a89932228ce16789008fc70b3c3f14a038ffa257616787d692b704e41648f770cba3bf24a7c0ff0761174e1978c8287633d1c244429b9dbe0ec20d6c5d3053606b402d8b13129e0afc6858aeb19ae0a540948b3d029a3c6c32b494f835a016c14d892d92d60b3c51f47299f721ca214dc29b035a24b415f8d0b15de0a540948139029a2c5c66b830b168a0b5c32b492d853606b470e472797420aa214dc29b0e4d200e58e8a890a1a2b0a32bc61d080a12d47a586568fd3006c64547279e52174c0d68727059e1f464ae892d0fa224fa393c72714291f464a787dd08a61432393ca250c52114c40146af87b61562314ca330a1a280a2e9c1391cb915de79d810b00362e7a22cc44d0d5d06b60d6829b80b60afc685829502a6053432582c30b4506b602d81ad05363d048008459059e25f449789770aee1f7a22cca4d144e2814402839308b2334214dd001053618a43f484af176e174c16787d90fc610141c98fc70e4e1bfc3f087530c4e095c32082b50fa1174e2578193059e15dc4aa84050ba6116471284df12b6242a2bbc193095e0e4c393857704ae2fac15d890297d711647428dcc8aef1d343a986f90e16373426f857712a52ede5db82cf0fa92ede2578193059e24a420285d308b2389426f88ff12b72edc38247e99bf2256c16787e892b7064c4ad84ad08b2137c1678707130e1be47da495b859e256a518c19308ca137a37ac41f028619e607381c3052d18a614d9001035a3da4314867905761a7e16789048cf3095c3a982cf1c1a1c2c71b87da8c5312c4706429b987206b4800869f095e0a6c5158809080a174c71282bb1335174e30e84af0dde1bd437c87531d02174c32b429b987240040d6869f095e141c51883930e4e378414d86790c52301415a82f3052a03b407981091bca286233cc9930fd6101422c83e70cf10a6e2578727035a0a6c30f8beb095203cc63381291dea1bf437f871b0ea615fc79b86569bc337842864beb97d628640948627037d28c63fd8a310576263a518c9ff080a12bc14d8e251d0e1bd409487531e3a0b2234fca0f146229844078f9d0726101425680f30d3e0a5437d82b50de238944d04c39835a400450082bb132a28f461c8801144611647948a1308020cd47138e249f3b283c51e8a61101e28847cdc4650a193e66167897c9f2f1c447b14bb7976e30127c9c4af09622b927c6c4af096220ca61cc4af187110de21b8f7f8a0e15ea0d6d00103593dde7cd8b9e9967128c09c8efd093a305465941ad82720b3470b81ad0526305415a8d7c9ee30ccc0044f2981e63ca27abc2cf12812fae5f58a129b3311946cc4f49895a3a047a3cbc7088913261eb84c89e8328d4167895e9e73289c795c2cf12a13c667f485789c5f0bdc3a58e2e9b3336647bb4f0788021e9238bc2cf12ed1b5e38b86d7071d3c1609c8c668ecb039c20f450d87260cd4004850d0dce04a438d876505993c0625480f3086a0a5c0228efb86320cfa77cc7d71276064c77bc4ad09bd2fae4c887fd142210145f54e8f859e1f7a0dfcb9f059a006c0df4e87931e27fc5f5c4ad17d63a02738c6f70e1d06fe00f8413037d39be19a81430e2e1ba420c84011c19397670b8d2985820a4a685c2bf1a5134064438e8702bd078e30b8d00835b128c24d81eb03c606dc05081ac80b7016c09c8cc11a153786232844d0ffd323e6478a669ab3128c09c81c9093534ae1678cbd931a3cac4ac4c8f9e5628ba623cde10c710c0e251813905d20c0c3258fcb012206dc2678180920f28ac16789548f17185c76a44e181420fd202dc05b04cf3094660826702a632f20b5c2eb058e05ac11442678b3a099a02dce4b00b63304735805b1cba138402d81d905260a5c15980e70e320b3c4838fa90fb91c664cb8fa910050ece721885280b7392c02d416b814609a477c405b89c2330402d83b31eba05ac38c81d905260a5c15980e712163ea43f14719859e076414982970566039c4cd8fa910110ece4c182cf14b9016e2708cc1188e016c718816b9cde118c1f581d905260a5c15980e71dde138c0b582cf03261f6a0b5c995100237b439c86e31e5a288a02dcc4709c233040b58e711c5a005c660839307d6076414982b307660b3c48087d708e2064c02d8dec87671e2c4c887fd191e37b439c86cb1f621c620b5cc4709c205ac1d981d905260a5c15980e711fe3ea43ea43b388c6100c1c981d9052e039c20d86e70dc21b7437b87191a3a0ca40948d5882d71384231840302d6076414982970566039c20d82cf0dd2263c3fd82358e8237b20b5c4e108c6100c623839307d6076414b80e708361b9c37486dd0e361d041d98639046a05aa623ce8f198237542708c470fca076414982970566039c7d4890c988f138462381d905260a5c15980e71c860b3c30c899c988f0b3c40544e189c233046238efb1c2a0bac6958129058e2d1c5a18b1b150e340c10a83930dfa1c6c6f58fc50b4a3bdc59f4efb988e3ac47084c479c96311a77cc4c90ccd311e6238eb11ed9) (ReplayFast.packedGroup 6 0x62c0dd8235071211c4181438999c2208c3f684af1c260af40e18e17052a3ebc0a6870f1de2377469c882c8607184c36d423599c2184c2b68e13057a070c70b82950252053477889bf105a37b464587388463385c0a68294837f3d740b3818b037606fc1188613046a1134179c1c3134908d63098563046a0b3c49e8b830fad08d63f48a190c5e0acc0fb8727055a0bcc08441bf837e08c62388a02837f38c425781bf0ae208c4167839313f906fe48a8901084a095a0b3c18b037605ac1818f5d0272385c14982cd042a184c0b38c15056635f20b3c4a30272126c1c4839102cd06ee0b581bf0376062c3828ce1046a2cc45e0886b0c532dfc721423599c2118c28382350c52276c30c84c31bd108d667084630ada203c2018e13057a385c14a80e7029a106c77886e913f208d4437480f9096276c6f68e130e722a140e1871102851c160dd816b060506fe0dd818b02d62b5c6708831138611c430c81bf0db71134261c1c31c2506fe2b68adb1c260af470b8295029a3bc20ddc18b02d606ec54c84c31ca22a6423189a5038615c40df44c39ca2118c7b584c3059e1bc448844c38a0e268430c84c303862e4a26cc2fb04de09ac2ac44c3852e039c721880e8377062c0b58a9908c606ec232c139144906ee09c82cd042a0b24251818b02d635f460a817d1dfa126c0ae83ff0722039c20d86e70dd21c6c3a08ed11889062e02d81ad09862b2c59d816b16be136452886db164a12bc5ab8ce110be279c23289d90dc21c147d284df01ce062c14b8e17025234544ee86ff05ae1d4c1638d3903762d6c114827f06191b6e26181ad00b613644008a5089b30b3c4bd430382720b241668e1706060a4a261c4c3035a13645a186db1002384c0e18e1702522a1c6818e7102851b6e0d68e1109b3136467084c309b220040b581ad12ce1b6c59789f310d227643708bf693b312bc6ee86f71d1638ca36dc1ad02d6130c26c880112ce276470981c31c2e04a468a86fb0db61b940a1881d17ef3e945bfc0e7121d27660d6816b09861364400896713b2243c42480e719a22b9c37084b108023eca519c3350d9e050a4b3cb69166e21c47cd8a9c921f0af414a44d9898606b40b584d9121e26143f38a3312ce3e6c49b4a33835a04e425182c918ce0b5c0738cbc921f06b44878f6f059e06b451d84af144a04a41998d00944b385c4d2c2b30525243e0d6813909460b2463382d701ce0b3c64744d9898605ac0d684d9134a26344b38923121e12bc16c825713ba1d3409486e31c2e0a5c0738fa50fcd26960d6816b09862694167899e934b3de426c89a5059204a47b782cf1476345437d86db0dca289414b81c306663d8a512c0e71f4a20324d2c4d905ae269470b81291ede367c4eec4af1a2a39e471949a5852e039c7b782cf101a28ec7d284af16fe1b8226cc1390592385c16b829701ce34ac64744c3898606b4560816b15ba1fa44d28ab709b2270479982b100f2339a26ccad5144a04a44ee82d7058e0854538839309b1277609484af1c661d3437c89dd1de928962578ad505920b3416b82151c661d3438f8ed113bb0e4c53849a58986200609c87199c2e384a261c1ad1ecd110625583ff1df905ae02d80551002110455d805b09863854175813902620b1c4268b1302d606ec14982970562039c7d489dc8987016c49644419002015402d84411c2a04e409884c308c60bac163816b03760a4c14b82b101ce1c643b6c6e90e8218e430b861913911c6620d8f2d08062b7a261c05b00aa110470a8139156204c409482eb10020b1c0b581bb104e0a4c23882b11372186476a8aa28883200402a805b12ba110402d84c308c624246eb87390dc61be438c895f0eda254238cc1391c2e1c644a844419002016c02a895d059e016c2618463133218642208a351da61bec4d28e1702523a0451349a5852e039c72188048883118c09c8e17144e0a5c073844092bb3d5c50b44c385ea18b4261480180aa06b402d8acb00b606b459d88011c2a0bac094813902620b1c42f8b2502d6119420181bb05260ac44f38d5915f5200602d81ad0fa325ec1678a508edb3cb474080e70252385c14b4719852e039c7964709852e039c38c46f18eda375a361c5bd1fc217d474485f28c53100c31481c3037d1a7e3818bf68d13265430c863514021dac39c462988c60a5c0738f510c7506fe0df863a89870acc393405580aa3854098813905d60b1c0b581bb1c25113631a81bf9bce3eba02ac4c3037e06b42268055059e1f444b740559486289402a86288cf31c443718faf0cf2106a226ce6b037f130c0d6895d18a61a242268463037e04a4361869f0f1627343f78f9b134911367ac8403089a11940c98801095a137c38482cf0de23894487480194fa3e6c584444d903a21a441f844d0a191a266cc8463037e04a468586890f1627fc2868a2a8d13118c5118801140210046f683350d11257626181ad18a628cc4ae8c38871311c41c44c39859e2522519ca1f1422284c3fe8991080a12b46f68e250dda1cda361c4630c32335c073829703861b0c19a8e6d0f1624a61678928837f06fc70b8611052e039c66b495d92ba30e45194d999476297c6f08a0c9ab3188c07f8f489a1726543c58992929f188c4a74d01947636644064ceb859e243a66bc4630c721ce43718f2d0836100c7064cd19e5a))) (q (ReplayFast.packedGroup 6 0x2c2c26e89548763101424484b510d627d407f85b0851b148c56b4257856a04e409482bb0d2217b412b8bb70a1a24a44ff4257896a10141468405096a122437f87530762095c1df8900876310141d889908bdb38c436c85ed12551b661678a0105820a5414980e7038628ca2f6c5ed1cdd1a463f482b50262042415d81390d221b64556850d14fd1b6654c850d103e26c407f833b066616c2348ca8515d22ae419a840108321b9c38185ed02850ad602a84a70c96385c1648d89056a0a4a341c131182919fe200862301fe253c22281290dde05743718fbc8c53187430f89d08bdb070c69445b1858231ba291caa7137a20ac25a8405129d1376201833308320b3c3708e75145512de199856f0f49124e04884d086a30be409882c8851b122437d86e51ee1004e02a8017094e0d440d08e1505d60c3409882c704be08a4009864b0b4617b414684bf0ccd122e02a8017094e0a5414b8e17040a04c42fc86591dd10d461a89001091625244c2850d126d122e8008f7906a240047b2850d0ee10efe167899114220ec631183b101fe1ff21a8c05b20023db20e4c2f703770b1c1348666835b100c549418b88061014555416b85ee3164163405b80aa129c25d81810392192a02ac16b00aa016c0c581ad0d222cea0b5c05b00aa062c0b5896b059e1a0c51f416b80aa062c02d8abb03762c4c0d68b3b02d62cf4309896b059e28fc314884c8377016c02a81ad03162cec0b58b3d02ce2aea0c5c1bb0d0606ec670816b06a2131c02d8055031616c40d6852308f615dc24586811936124c719874f0e760efc6f68ca3104d124e16b829f058e01e4691448b8c322bf45668b2710c212b420284931bb50d4609c8719037706ec1a8818b00aa016c25b84dd1e820b3c4a08ca312f906ee0dd818b00aa016c07982971c2e04a424545b188ce115c55145239372275465189e889bb285c5298ca3146912de1a8818b00aa016c79c84b708ae25040b3897c896f015402d8f39059e115c50b816714a50efe4ea8ded10890d4600b835102d612a40c58055035a016c07982971c2e04a425b85b10f420efa25bc0f3052e12a43d583be89173d042d88f3886a305ac204895a831701540d6805b031603cc14a897b059e0af452840b98af23fa424540878a2a021a02ac0b906a201544b780f3052a0b3c15e8a4280ab0d440798295057a137402a835101e60a5430982971c2e04c4254864d0fd2148c39c8639089612dc217452380aa0d440798295052e070c70b8131095219343f487111ec60ca421984b78816026a1a8c4dd00aa184c05c8351157a12dc42888010c522c5a25bc0b906a238721d9c13905910d461a884dd0172119c550845f10490d4626e80550c2602e41a884b7057a0a4c14a81c31c2e039c226814d0ada3bc41d98abe896f137402a82350c2602e415e8e13052a070c70b844d029a15b47788b1886a3137402a861306a2148c1494351896e137402a861301720d4414b8523838615c4226435181ce0a441a844b789ba015411a861301721dbc5574407896a12da1a8c35105660b3c3848a1486a31f74790893e846b184c09c84a305920b3416b82150469015602a84dd080e12a422580b901e610d4194835108b62bd21a8c00501e60a5c0e184a90172005c0d68c53138e0efc7ba8350880f015426e80b902d62b0c235885680ab02e400b81ad080e1ed45a28055095219fa203c5230d06101a34fc4ab0ccd1a0e079890e880f148c26e8507017203cc14b81c3080e158c2b68e5701e60a5c2548017035a0efc1a8c3510f6d148e2918483017205ac40145238172005c0d68523095206ec3d4867f81e60efc14b4523817205ac58e89730272385c7098a4889bb02e40d6818b01e60a5c25487b9002e0efa25bc7390e6e1be46ee8b770911124e39c87370e821b8c376870b1d9d10963098492880f1a7c29142b7856e1d62181ce770cfe1d3a11ac6390e721cdc38f8ddd1da238ec1c884ab093506ee09c82c9081205d4659865d1eed02e6203818b037602e43098463046a328c0b38ce10606211c4eb8ded0e721b8c70982bd0386385c14a814d01ce3bc420d8b2d0c0212da203c0f3052a0af4203409b8396075c159809a880f03cc14a82971c2e04a420384250952005c0d682b309b916c622b878a89bb13740eb81cb0b621e2c3bb83be89bb075c0e585b109ba1e2c3be83be8b63112c22b8471085e1d8c6e944dd8c3218e416787390df23a043c683be8883185c30c89c4884b101c07982971c2e04e414a8425056603cc14b8e17027212a400b81ad0396075c220861909ba1ebc1df44dd81e618e439c8711052e385c09c8131038612a43f48017089a3d8c2b1856d065210cc2058dd301361ec47fe87ac88831dfc1df442588ae11c4419440781e60a5415e80f3052e12a400b81ad080e1dec1df440781e60a5c0d684a9002e0efc1678792877f075c0e58dd3072b11fc21743898396075c010430388c6184c2b886da846b118c0b38ca31d2e118c0dfc6130edd059e30981390592385c16b829701ce18e439c87370dc6377420d84411c7502e60dd818b02ce06fc670823515661e6c3ce882b137a12bc2388ded0e721cdc3a0873b0df237743858b791c76408426f84dd05ae0b6c16e83bf01720b24341868b02521b643608489080e0e541f583a9000a16c211ac1bf02ce) (q (ReplayFast.packedGroup 6 0xd3457742418b3a14b20ddc62513e609044cd862b13d618440dd864b04fe27c42cf8aee84ff159c31b87390e220b3c48585a113c63d347ea89aa84830bac4e6862513e61fd422f819d034618ac4f587870f06090425584bb097e13bc32c89d7014a10142e189f104fe17e22e1c66b0e721be42aec5d1091109060d08895033a068c315860b03761e1c3c186670772192c1638147092e0b4c4858e15048204fc274c0db052d0ee62e18ee68377129425384e9137a22543dc81bb0fea03a43ea86650cce0ee44e686110c56170c4f984511f4227ac4f885670ab91f5617587b9894e1ede44a82ef85a2266a0ddc4e90f0e1e0c0d1819d05da06ec05242ed85de0bb405247b5897613f23d8cc3f1796044c63a47af811e02442eb47ad813e02842eb478b82e22f943c58c02855f370c6d5837118010aae15581fd055d14ae28783370a551eae299852d0a1e0cf20edc59d0672076a3d4c54f0c1d1e960d08ec88f4318bc2ad41cf8a22073c296471997461c6458d415b82fa056a378c021026a0b22082c1050de11e7619b840b08651e6e3cd850f0a591e36037878c80c313340308c148f3714cc716833c8deb38242ac4137826e1bd23c9c25f04c6163a270c08d09c108d6573823516111e3618b802087870f0c61d8b85022e30ca1e1c3c3172a047462d43c38222044c5d243bb87860eea3b1c2ad1d3a0aa2249c08d0925176e13785da8d5733ec6018d41193a1aac69240778ec601da3c5c36317dd1e2672f8b070bf11dd62fd87750be91dfe2368c8481c30ab4070860e8efb002451d477b9b5e2f646df47798a5a143c28882970eef03b4010446192e211844a4477587a60fd221ecb99087a2fca3b8c613188d011e30980468edf064c1f384e28e3312c457345398a721c62344c5230d111d8e507832f14411d562338d0680ef299c52d8a21147a01dc71e475387d20e1a38ecd471a5a0bfc6694719954212d4557470f9f1a210c25a88348e13118472a4705909612b442047038c62183a37fca3b095e291a06ec0dd0c1d18a630986288dfb128c24b46db87ce1b6a37ac41109311bc630a8b048db70cbc2308d8e85cf0b9c75746d9894e192a118c23105251a263448a1e8a47148c228852308d61ffa368cefd03021a4620783a089bb117c41644c389ba11a42614689945e114c40645ed88ce17b233cc46708e620822f6caa708be20aa2d8c46708b624ea291c45b14211436234887089bb2aac22e882e8987113c41f44bd9db60b1a247c94912b2114c3f3448b8c4610141c984b502ce2f1c24344659336202407f8a2a877f141c7ea412586ca04921d8c6130c2e2c3a179c6130c3227e215dc13909390a3602a840902722e7c00f828c8337066c0a68d7c851b129c0ba8f1709390836047808d05f5072618a835881370fbc1f88f60802b084401b820c8027004c0798295057a005200bc56516c5005600980f3052a0ec400a805501e6095c07982970396075c02a8e1702621fa400b84a70002072200ac2b300aa129c32580f3052e385c09c8131052a1fa400b82c103fa026c00a840b08660c6418a86310ab216fc2f585c109a2067c27e4257820e182c78041c98712374c219831909160fbc1f884eb0392029211ac39314f906fe0d0814282cf12d412b401380aa004c0d083b102870af4778405b81fe31d2009c01300b6050c7ae81bf130e24cc309833502ce34844b141bf859e29845048613066a059c6908a368287016c009823500aa129c32581bf051a0efc16781430a1a24e415d87d4828725a449586130c721ce438882f302850efe16783bf0a1a1bc447f43bf9256119448241bf80aa129c32587e9002e0a340df848f0a1a283c3c486131da61c843a782b318820a4c50383bf0711123e2838a3d0e3a28020dfc48f0a1a06fc507448f932a2804232c619066a18e439c87110dc61bd211ac05b0026141c11a82cf12961b4449343bf8a2a18bc0fb8d90851b04e470b82c9051a0a4a11aca21122a27f411a8a1307262dba02dc3b10026016c02a801718a60efc23284bd1d2a0b3c499848f121512f61a884bd0806143416788ff0eea375c39c86790ac60f4449844bd86a20b3c4958779066a00141e8896088cb314c7ad82cf09790f467f08e4508ca0bdc1e844bd8a0e249c4808b9b1bad11967f085bd08ca39121dfcc5300b60efc25e8a371412266c247c3350c3200243748741091d12f6629805b097a314c28686f1131d12f62b88688877f286c4fe89910c320efc39c848f8ae218d2232c4bf0bf20bdc3aa43bf8a0e2e5a1d8c1eb00a90b0e1c4829285773b1479042b5880610045114257880a388a0f5c4a71741062e2d3848e80270154253801304ae07ac0d0818b056a0aec5848a9716d22cbc2008335096a106437086f7091204a431e89f30cfe21a215dc2bb00aa06842538ce10586143419a8ae70802106437387030986050a161ca8314fa20744d784b50cfd0aee59b850d15390ad60098257100207aa0c5c01304ae07ac5558add15aa29c438c812902722adc0c584b50726378c37e871b1da2085479989c1129e20ba0f5cf6703d63db4621850d1ef507ae09c81eb08ca35f20f5c055094e028425e81eb03010a361598d8884af0154253864b0b46095c0d082c284af095c15a8139026204a43f4810906760aec74b828d0666002437086f70762) (ReplayFast.packedGroup 6 0x83c02f824e906b2e047ec47b98ae21ee203fc22100560934060807e8497074c1254833818a00da40fc56310c91b7e1db86df0a4d1d660d084fa8e1f119c556470588ce11b455d46a99592158c568466f88d620da277c5c109dd0b7e387870510ad07b612c829f05be07b205cc0b9072637ac300866e81730e4c05c42a98a12169c2b386a882130af43ac40e185520ab40c380e10211203e175830890073c341f148018b8e15523f4c00d1d410fee1f48d92831707542d0852c816b0cbc2b883fa809f18ac2e38556809715a40c540498092012c0278b90816302d40588cc280eb0bfc12980748fbb12bc81047d58c2e12b470f47c9807a221a3dcc74908ce2e023dac04308591e1e70d84011c511e162028fa68d4f16a42bd46a38d4e1a8c0e24783895210ca3c0c5b51d9515762ae88708e8b2c0c433845315a51ae61e7835a8c0b181422345e989f2033427d4387870e17a2350c26f0bad06660cc86a10d71048667e8121022e31d239dc73b0242045c634473b971604645df4731989e0dac62546f3822e30d2011c02301551bbe18d833e8da73acc360c0cf07ed1ad604680a107ed1a2e005868a8d3b29f407f89ae8d17007419f466b91b61f240c988a68cbb0434085808d0016380a32cc659032606443e246598ffe063c44f464d893e12ec24c443f89721a7424b42e785ce0b1c72d83088607115c181443b8802114421d841a864b183424c849d064a10fa31fc0f31e1d189631287dd08c61f5a312c47108d624fa247c5b1091d17de19885208b87144c2ab45b3873a125a2ccc2bd1e4d157620a8e6704c9150e15882948a6f0ac414943bd81760ef435a44e58b3215e2022c0450f19136e29e85371aad1216112821b00a911160bc806b019a3982221c5b70be902662508098887b345c14f8d4687e3182c09c8ed71df9079e0f3854287bb31dc66a8bcc8777128c782438f86ca364a1c3cf530c6d0d1608b8c068223044c0888ba8861b3d4431a42ef8c1e108414b42ed8b363b8215dc4ab0775073e25182ba826f128c09b41bb8b42073a0cbc4a11e29057600f8f3c814b1b6402a409d8376027416589d7014a27cc3fa82ef112a129c7eb85010956112c4e68617080a05744de8ed30df61224094819682bb06ec04e82cb13ae0bbc44a8fd7139a10142538501089612ac05289f305da1bec244812901e60572177c1bb013a0b2c4eb80a513e61fd416882d31336242c17582c7139a0c3430b823f0c96136c25289bc832f0574073819708350bb630b873b0c9e27c42fb86348597127c3da427f80863af2052c27f13360274052844b08ea26f44e6840107ba1bbc0dd82cb09fa12ac71c816f13d50b2e13f899b014a18942728c4c84ff0274052844b08ea26f44e6840107ba1b4c3fa81bb0b8613f4260810d059e192c485834d0b4227c44d589e306760fa4197856f1902338c08b838e81fb010c70c80f6814b02743fa81bb0a0213fc24f84a5094e12ac4eb89bd112a2734202845301d2106c37086f7091204a470a82ee813b26ac16587870f06273407e83f1014a0ee42de84c113d60d6c1a790010fea273422e81bb13e617dc6d68daf19e211f404e8f3b1922045c088843d0e62312a04ecdaf195a02744eb83a3090a368a07ec0a50b4a27c44e683e10fea03f480089f284ab0b0432040fd8ae617947a9861708be18d2052c0a513e203f412a857313e5029616587870f060fc405284eb09e2199c176827f133502964e681bb0fea09544f98617014a130427d849f094a129c4eb89bd09b62252052c7830f0e06ec3fa82cb139a117412a89f30bee185c1f883e1021a029417b86671c8a12ac25d89eb06b6275c1a7840519da323422181170de61b541c640fd81fa0956312874509d618fa07ec9f1139a0b2c1f087f50c9a1e143c089f30c2e117c31a87390e7e1cdc37c866d0dda17942f48255068a198425584bb13ae10142218445090e0f0407e83870b661b0434580a707ed0e1e3768e38868b27cc4e686170fea117c31a87390df20d1425584bb0cba275c202855c868b199c31589eb13e20f844f989cd0c2e1fd422f86350e7e19b42f486d50e721b8c32c83870662278c175899b04e60d1448542cb87c21fd40dd84bf07a60fbc1e683cf0cc21d147ef89f1139a182c30889f313d611742b9834f05961ce439f87370dc61b543768659071a125c4eb84051aba111a32cc49f094a275c68f89bc8bef1e1c3c185710ad6278c4f5859d0d8639122e1c4a70b85171669b89aa87bb1b8c20c832f13550b2e31a8e3d0ae627ac7f089f083771e1c3c181bb05961984332817d04de0f74277c0cd1ce50f7616585c5133606ec330866504de1e1c3c183dd033e170a1eec2cb139a13bc4f881bb0cc20f742e789eb0ad20d3c6d483e9135517160dd8c4d059717144f989cd0976275c20284bf09561e1c3c185f71336196439c82d10df20b3c44a890b033e122409482f704360b2a32cc9cd0c2e116c31c45f7897e13040dd87870f0617da2e2c4bf098206ec3c387830b8a266c2fbc1a302d602922e8c1c30a4d171625f87870f060b4444a8e2f033d13be0dd87870f0613bc33086651d7609bc2e2819f0f6d170e168889489df13bc25f81bb0f0e1e0c2e1866304da17dc2cf890b0b8a0b3c4cd45c583460bb22e1c4bf09821e1c3c185c50772067c0d187b684ff))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc8efd043e1042327c00101e21dda026c64f0ae601321d5c3ab16d92e1e07b8294809714240254b0788be2c1a5c2c3a9075e30aa5c1c0ff03292e06789805496ff03cc3c14b7d89423c2a5bdc5a71ad52bd62b38af496f3074c14b4b7783a63b925bac45f031a2c1a5a1c0f316852bd630a85a715e92dbe194819696ab13b47ff443d887a31d25a7c0e710ad17962d385e4871f104411382cc81c7102407140fb81f62ffc1c78da8968b12c41fe46798b56360a07dc0fb0cf22fca5a1c4a9086915e62d385790bc903a60748856802300740088eb9065626922f1cbf91b6a0dac6d145dd8bba178c6a14b3796aa2d5c2b78b66807300e418a8e0301220d52488c363122128866cb8dad06be36ea29cc53914412cd66638c1b028a3292309c6170c252cc66e984329517317c63d82ff18d529262028a12909b183c208c411081e00820cac1951492302c1d78c928a7b33fc678853d197515ee28485a7109914a633284fb0a5213e2116c6370e721c7c57a822d0af50aa630a82a889bb11cc22d883c827b114426e40e5827a10440724a6d94da0ccc5454b2f811a3b62596cb87167915e61d48578963b375c6ef867493a3005c6b14453963a114c3fb84510fdd114e229846b13a12c763f689b308be27022efcdbd0bbe34f2557c2cf0d1116ae2d58aae9637102c20683891dc9271e19a86cf138d17de2b285050bed2c6651e855e962f100c1864b158ae228d2587c5e9034a13ea47bc8e70ade23da56dcc3d0222317a455c8ab1986177c67b48ab8bc617746644851831e22aa346c68d148623740c688509407214c40581910f990e2e5a3838b11ed274e2b888e492b3256416988d48c27186430989d293f3141c54746238c52188c4fd4785880a2f9c3c249298e322cda294c0cd15b5113e227852883d309640f4467986d224a221fc49f087d004e28e80128bdf19e4722405180a2280a059c0cf0bdd013e289804e816302cc05841058c6604124adc4a11dd51e060a689f88ec3165c3c046c381863b320aec01902b919fe229867e87af129c774406187ae018230ec6170ebd059e30e81668cf33ff436141058c260412261c67909851316262876092970c5418f8432892b252c108411b892a046a312c62512b60dbc1b3836117c518963128b0f06f60dcc5f64b0f9b0a0e045ef46258c4a361a4eed0091aa1200e30489dc8d1b1a340c7819311511a3634688088ce30cd42318802896711c42598e3e88b3141422c85610ce2271a585c59f1d812c1e07f89c28d7739f435d46d78bee0cc436b4b03894e3cc477f4af59eaa18da577c4a71c552b9e1ef85d695c30d7c561476586521d923acc4a70eb12b6e1e9896280b7117c02d4ac38a0a15942a040b588ce02d2312c6251b492afe2f483f709f12ae60fc8dcf058d16ae2d58b630b5a2d9a2d5c5a90b562d82557cb6516d6169c5b446a399b231e408b8bd0805b06c411c802d0d45164e2518139017d09a62c9858d04d21762394c7290bc919e622d86788e131c24667882508ba2a82556c22703812a4e09c8b9e950b32dc6328117175d07e613581f894ff060c17d4a7d88ea191a537c333066229ba52dc287061d173e20086170619046608b811916e912fe31584bf0b9e198248cc2d305a224621d5cbe307562f82524c19518fd28f61908354801b003400d80f68eaf023c3ab4a3781e203b40434a3380863aaa512cd391cce3f62511c5a91efd280e0628fd28bb718ac3324161808200f40b045319d1a176c16341df9dda077c2984a0181b604fa392c03b0e4927e606d8179027d2776190835893b7165c2cd828e82031c645a540178202005c2b8856b169d005e0808b5b0a3a040400b49d992e215c45c0451f996a147c67249d78b36088412641dd81e207724eac0f1052d198e2db8662938f0cd429049c58a6e01042a149c38c76048c34a87409363039c784499b83a626920eec1dd052d265625285008f6312b45f546ef895a2c3a264cae109622c5208fcb191f262cd208dc185099104563d881151862047c5c64115823604545be462592b60ddc5f7429b87260a6c3c2422f8b2e08bc377858c82430484312498781da3c224bec5a70ad21792298c5a10a61101e202840692e7349414f8c9c8ba3182c0798783052e0ca42e849718ae2149a4b7c0f516f60a5a4b4c1dd01ea0a5a4b3c179052a036c5de41d58b42075407c496384de3e520adc18302b517be13185ef051d1ea62cd824e8cbf197c24941e9853e07a22a5c54b0aa6183a2c5c5490f51124633086090b190e8618c8f3e833309a41ec858b028e0e841d1801f09220d3411440b7816e0bfc0b481988e4f18b417a86630b6e1c9a4adc95b17ca0dac6c7495b86be0d945fd446d88ce11cc2368824929f167c142824a9297014c109462599a62e7408d8c5688c31894230493d942627f43c28a10927312fc75d493382760b222e1c5b50b8524ae1668183058d121e2018e35090d1e4e2cb87930b7617d2494c36b06be2fa2488c3751b4923fe5fe83711b4d236e07984a918f901a6034806b1e8521ae1f584e290af1004228841a876b07641da45b19bf617ea291c5b1059e148a426c3931e32121a423c2850be91ab62cd8eac8d3701bc03686ac81d70dc4075412f9b6617ea069c0d3025d06f60368f5e825f06f434d812e900318ac2898800908b) (q (ReplayFast.packedGroup 6 0x7643f9821709f215cc2338d2f06520a5c073841f01b239023f9c7f309f227a62b980550e25274e15e847d0e01269e02180f68fe7392c10b45bd85b23c7a27cc3b5042d113e1638e1703061362212c09f05d212f210bc0110ae215cc3f9821715f22b244f28dd70e721b8c69b8a8c842f10943f9862b0c6606f42de8fe118ea2fd419d8079018211dc02a82cd042e152c3c5820303fe0a4a212c011037a13e42b885730fe62d7457c89e5089e166452782d9084a12d459182d1175e2392227c4f90ae215cc4bc8f83002218cc27c85710ae62d744f28ac915f21fcc23e8dd70e82113c15e8bc10e022ce2423c2d313a513e627c87f38ae219ba27cc57109f2167c00885990fe626e45f3884718351fce2b880110fe62bf44f48dd70e721b8c69b8a908fe715c427c85990b3e1fcc4d388471bae1ce43718d371409269e2cf8847144d1fce00889c90fe6376c39c86e3123734dc4d34847963a169442344f98ae231dc63c8f8718ce18cc23e876300aa129c19d891b05b2375c21284ab09f20fbc36882cf1e82101c4a8491b80222fcc48d8c0b149a281451a80ff065e39946414c6798ce250263cc01118bd31de0a182bd04622f0263ac1bd0f451c9612787250bf531c616889d298df15c42b98b5c98d70cbc5464c699a3a257a633c2cf183531961c48296946b0b240948dd70e721be416988a5076628d468e8a04802b023c0fa801498bf266462dc2cf121131661978a9098af021c2ab443188622cc4252847e8557037c1554c5381220a3a019c033041d313e06e80f6807b00f40208162938b07644e24c4d972610b20aec15d12fd312e0ec814e802314cc0084b97861613ec5cb85008d4f1c7c35349c5837a14bc14b850f0a222faa4d2c1a509f920565f58f088cd7193c75c453383b226921e3c22904be0f1a0c8c66b031a0644427452d837a14cc296833917451d8e62189c48cdf1d8c3378aa280e71f1c40a80730fbd11462288aa508be20a2228c46b08a220e2623c56b14953116366820e98870b44167888091d3294c16888e8965b0b4446740118ad615c45e8801113363e2a48ec2d31239004600882b785ca0ada589cb2d162530fe5c9860e899b023404884cc987b023469d4c3b9c2e015407144098812183a61cc58b0bf130ce1948e1a97d703d45f54c318c9213c42f947b58f6a10ba615c833061d306e2b88a16982b19242fa4c0b8ae220125fec5f91bea083a5fcc571106d2fde2688fd68e1f1c3c228845f10612fd62ab85590a2a3a9a5f9c571144d2f9e2b88acc938b22941d8c2d312350ac6167897e82bb0b4c47640d994f60ec2008c571002218cc00b401197ce00440de862f056227142a1815d03ee03625f7c8e505a2293a5f5c0ef00412f9e2b98a4f00222f8616888e48a53127c294476388be114441340118c66005c31781bd00220acc0fb876297a30acc15647a185a625e229bc2d312e90ab614981d7037a18bc0fb82ad06260b0c04383210f4103662a1853701b20ab229bc3890a6d2f3616888e085cf06f470982bd1c2e04ec1738bc78346296a511c7371bba1ce438f8a231e6e3c7a5e0ce13057a2efe0eb8e17052a2ef606d80f6976f10240ba863f19652ebe09c83b30eee06246be4ba985121d0c2fc4b81873a1632581c8db1635041e07988db1636041a3accb1b085d1c060d08fab16061d62055c5c90b960cb2013c0270155198e06f82c8823716dc2cb86630e02182408d82c884af1dac225825696172c2c2548b8096e3115c3384b3587261ec2175c34d00a906660cc82ea96332e4c217427384e62cd24b3c27905060cb21d6c6b509f9069604880a103490eae1d583ad07520ebc5b8425781e6095a39dc73b198924ce13a895a901f07c47f545fd8c1a2c62260cb01033e0cb40618ec88127024c04f85fc87a3060c64f438f801a0a5a175c2eb057a0e3c4078c7112660a1c0d34199871e12ec0cc438f85d60b2415e896718e103067f084c107a1020e0608082800300041c74b3180022cc2426c0011099104600084109637000458d4b0380022c0a366c0010d99077e00081de9603000458040878002021a51bc001146d2e960008e62874300041d04045800201124b1c00112c52e8e0008eec89df0004277444580021112173c00105cd0ee600083b88de30004378477980021de23c6c0010f190f4600083d08137000404d438980020e225cec00117e91a16000868481170004045415d800205725cdc0011ec109b6000826c833f00040cf43d780020f5a195c00106552e5e0008e88972b00047484021800200825c9c0011ba51e8e2cf85ee8ed7129c02b8f1300251aee25d86d08d2306f425d81608ce312b435d45ff8c2e1144769449b89761934348849a8bfb000405086b5160110fe24f84bb087d17562b685d4887f14a455f860b087d148619a86710bfa17fc3d1852087c71dac1f144918002165c2db85f308863ad4248858d1d12182433145d58ed617525aac5850c95058625181608c7f18fc0798b549723039c14b4161800204e40b08efd01e20e3a2d9c001082216cc0104161852e04e40b08f03017d2e362c28666971700046d04529800212ec7d685290cc312ec330477783ba1dda161c00105852db600081cb07121464426411b82361632221c59708850666626860b05d6176c33382c71c2a127c0cc84968eef) (ReplayFast.packedGroup 6 0x52c31584bf02d6176c1968283076e28dc253819f00f6183c35d815f1f7e0ffc09482c50cca12ac261863b0e721cdc37186f90dda106c2448a9f0882208c71189b4876f074c14b82f302960a84073899b03aa18cc26180c30c761ce438886e3109e0edc1df8fcf11620b444fe43b78186027430c83b705a228241f18a1a85e7167c14280570e49052e0e9899b05420a5c07381d5029606f45d780c30c2618dc39b8ddd0b7a1ce437184dd05e6101c3f9843b1239101e5358827159a2a8c4dc848b15610bce0de8baf0c2618dc39c86e30f4e180c51182f302063e842038ab48c07184c31b87390dc61c443f983bf14e5137639c86e3018629fc26e87f308760f8c53c44dd95ae2a9c2038ab2876f030c45c83e3118d052e4cd80c303a6184c31b87371bba16f439c829701ce052c49a8fcf10790a860e98297037a07547e480f5101e021c432860f13d2184417081d3052e03cc073899b054220ec26e42a1818618dc39c871102960a841db83bf17dd0ede50582d111750a8647882d114b9052e06186370e6e1af439f866d0e721b2c388814b054222d460685a911d10a8631b8a230f4e0cc445f82d1141d052e150814b0f6d0a8647182d11499052e06182a11012282423288a907d20cc41db814b13850a8616888b90f9623d44688fd505b2180c1504a7f96b22bdc2038b20816f359c69980b719c92996193860b0ab51ece49587b28bdb35c45ed83651ad116f63098633027a1c3c22985ed0b7a1a221a1c043068527a631589e89493130c23e8d62819b069c06280cd1872084251ac33111711ffe22d87fe93db11fc6b149e9810e30fa4c5c1cb03ae0a4458c4983918a2f0241dc6130186116c2398841106e20ec5118e7a92bf075c02182988a5318ac29484bb08fa06f4252894f92de102436280868caf236c32b49439d5628cc0eb8296927b112c28080068aef15dc64e460581fe181415048c9977e0a4a2efcaa701fe20aa2edc2f918ba176a206ca4914210b0e15e840d08160b0a140c281042517762ee85de907b23241688a1c8c9b250c50c42f385e604f431c87390dc620f45548e4308362b941ff81390c9a2eba49ac85d149e2b2457c8ddb059e1ce44bc86e303a62e447d0484f909e0b44492486583e2219226fc19309bd24965138857142d137e26f8123095603fc3bb8aa3123b3e8c56f48e59722215a45ac8b505a22812470c2d111a51aee25f86ba83a307441c7449b897e126a462c2bd0e01222e25382bd1cd20a045d0403d807a09161228f349103021c204481f903e2172432c21f0381203e4078b92827b04f4554846b107914a631585288f431e84472484f918a215c46748479ada0dc45eb48458c161834655480f843e203a2ebc3d30bad1fce7d1885715d1121616482c7026212141964033850a167c4a78dcf03a600ca09dc13b09391eae62e8d7c8f3b2bb407f884e89eb24f450d43b18c2a0ec2264c4c9095e13d225ec42f097913a60ec84e9173d1de63ba8883059e229a3bac2d11239014e14482130422014c13583088eb30624185465781e61d6227cc2930396193c14a442f85a210ba25ec8af05a62492181c2d1059e21cc43f887b05b20c0a217c2cf11150ba6149828d14fe385a146c4bd0525057617482c68187030c1468633002e00440de85730ad627b40ae85a10376062c6f9850f0652219478484731bae039c5f5873918922b420aec0c3051a15cc2b58633002e07644bf815d085e3b9431982cf13a6295a217c05502bb15cc146856b01860572146c0c309f206f4146842f0a6f16740ec852d9c5a1de2217c571018615ac27c8975051a14b40df842e8a5b030c27c8055051913e600884ef8b3e253c0e982851b9e21121d8c6170c32272a146c28d076216740ec8fc90a5910be1678c46851b030c14681e183b216746f987ab00860782146c56b0ae20a321d8c56b0ae2030c146c53711c1059e25480f30f3a3b94217840d192d03660a182bd1c26036414a87811c2d0366144814302120af41738015033a026c2df85f88187059c0ea816701b2030c2b985710b32293c1688b7711c9059e061857309ba0ec40b380c30ae6036400884f90cae142c146862b108d0a363ba828d0fe60b3c4c187e5131613bc49a484783b20bbc08347f394ba282c532880b145a122c51c4775921a0b3c4ce46578ae6030c1d8871289f30ec42b980c30ae23e12277c95709162592249c49309f90ec606180d902ce12943258e4b0b450bce53d82f282cf059c0ea80c313d2392c0b3c0c30ae615c406c81670b32293c5bb8c7082cf030c2b9857112f2015442340c381b2059c06182e1894a0d32061c16703a6059c142859f049e17ec061877481d703ac1708bdf06ea2fb20d1cb27095a2bf20b3c3b5037a13bc10b80c1002203642b881a30762317c0de80f316361e0c0b38f9901e612a416c803f02520b3c79c8657176e257a0b3c6190c721cdc3768a53100a289c0b38bb7162913be02a83b1834615c41d88881059e22921d8c57118860ec20d1c1a3037e01540d1c1bd09de0a240a182bd033a068c00a832d0b7e0fbc2fc44ef81b206f4144814302120af40be8e0f1752258c27780c50426084461d8c38842f116c2398bf881b3085c0ea821701b213e42b98e4b1ba9119e68d829713aa2e7c09c81311d7a0534315847d0a023a0c27d40d9842e))) (q (ReplayFast.packedGroup 6 0x1cfc33687150e721c440c883cb013a06a423f8cfb06221a321e5c9e513c2278c02589c8813b0ec406186350e7e19b438a87390e220274188cfd9077e26b421289a8813b27ac4f8809d139a141418889f48323074c7e4810b009a18cc1d880c30c6a1cfc33687150e721c441fe81a908fe33ec64e868d032207160e28693079628fa0c8cfd903220ffc2128a4510a2202a1ffc807114e063c3ce419183221094501819301fe2bc21fec1d31f92042c02683b1018618d439c8711094a10bc2038d63193a0ff42838fd9065210b41ff840b0e660d6414e878b040634921fec0c31f92042c64e84a5076218d41fe80ff10c60d3c0028dad06520d6418f842c885f0ec406186350e7e1c54217843b1496293c0258a2688770ec431a873f0e2a2cb45f0804b179910be06188e310b6293457b818d17222c1a203c1d3009a0ec406186350e7e1c5439c8711080e0efc14b80e7085e27fc505804b140d10be31a87390e220efc21788e111762dd440d442f8c6a1ce43888fd9077e1cfc3368715084a29dc40b8b07031a22da212c5a715c225f2203cfc902160ec406186350e721c442038a550bee2822203c2d10f9623445c880ff018630d45838429031a28d464343fd8e721c4457f85f714f10586604816082eb18fc0ba42e788c61482128c6170c45059e46d816680ff166c03f41ed88a21d120b9c17303d9077e7e081de8097188402541c5914a1f1c0c988d881530fa46e8404d806206f4054844b009a0af41498e17038a260c23641c5857a0a4c14a842503ae072c22580f305862804250868512b61dfc25c82e6820f24ec480805b0fad036623f80f304a206fc44540a9809a00c415e8633052a02a402a80f313a502a60618031009a2f0415e82950526385c2128a01094218cc4f68e4b0c9603642d1404d8b3200c6018804d00aa0744054804d006201545e880c3020e052c18183a9038a03fc3b1850b03b215dc74f8429052d0ea63df82d30fa50c0e44682d311f90716018804d00aa0a840618bd1020e31cc31a87390e223ebc0e1829701ce3f6419481b502961cdc37686331b2a2c1c0c788a108fe065a0dac9191145052e48b82d3113d041e0de82cf05a221cc43f87bb10f618640c9830307fa2dc421784ab10fa18ac250894e806301343bf81d3052e039c0de899b03aa08ac02680c30c761ce439b87110dc61be438f810702822ddc51b814b18e6249421d86691fb23ebc28386a5006207140d981b51da2181c1c883ff039e183c15a84f50c5614e20a5c99b020e2ddc06181d30c761d0438586950e721b8c14b80e703aa01340a583a910ae209c55d840713710ea60de883715d6137c4e4414b83a60a5c0de8107146e2194026863313362ddc23d81dd018618ec3a0870b0e721b8c3888e9b01ce052c30b885708823f641d489b70fda064c1fe8ef709561ddc4da43a98c761ce437188570e6e377437c845f104a2ed4418862b109a208c3ea8dcd0752204222fc0ff193911060618abd137a101c415414b820e2ddc061863b0e7201340a581d30c761ce43888fd9052e2ddc0738fcf0c761d043858695154220840c984e306ee049a0a5cfcf154d041e06181d30c761ce4371829701ce266c0ea804d020e213c0a5844110ae227450a89910ffa063c58344419f9e284221dca4314363cb4515414b8dc60b440a588571186223c3e1840783262c1a0a5c2d11f9e2302083c1d3037a075402680c312d23f2440780870c1e18ac0838407087628fc4528a27100a052c474443b837a074c14b89691f92021c407860f0c56184431d899b1d3618cc41a843b0882265c44689a102961faa220c47f193a03fc19887fa88771ce438883bf13fd101e0618a43115229844048a2b029712c42594107837a074c4b4880f1f92021c307862b018618ec39b8ddd1336075402682d1020e052c46c8893119e2ed4474414b85a206f40e989691f92021c407860f0c5618444cd814b080e22443de889903262d12203c1bd03a625a44078fc9010e183c308883505a20a5c4cd8e9b0c66052c168847f193a0cc407f87c0829718ec39c8711077e22ca083c89511a223d45da88dc809b052c026844b0a46041c0e8c1d1076f11cc3ff41d1859e0b443dd845f10f501365e8814b018618cc02680a9094e004c0e8840718e618d439c86e30df20edc5028a17124a039c14b81d71c2e164c0948d1d1e81101e0a58bd1009a02a400981d1094e18cc1678339076f142c0ec84671d3d0ce60098941125e24244a88dd70bfe1ce437d86e310ae039c14b81d71c2e164c0948c6883a3030c19c8c73149a286c51581d10c690ce6167890b12aa25dc4a28dd703a3142c39c8e9f0dc630ca054cbd101860a8405487630a1607640e88e9f052e13a44d340a985e602a463983e304772454169889c8153147416782d110f602a47838878809b12940de814b009a2c6c77280f303b2075c70b82950f0604d40fe833f173a252c2278edd0ab101360de814b01860a8417983b70ec6142c0ec8e9f04820a5c7e483390852108c0458fc30e263a6c6168c9d1a1e2e74308804d047616a43b443b782960a84061840718e60eda203c14b0542030c16782d110e618641dbc33110690bce179889b05a6244a179c2cf05a221da150c2a1123e0b4c45442a1859e0b44442414b9336074c0618633037a0a5c07382a105e6) (q (ReplayFast.packedGroup 6 0x108430741e3857e191a0efc599178107762b08505138d076e3138254837711cc22d883683671a0c26885bf0d5d030e37880c3004105ee2d48c0c828b0ad42064127843e0436166892b1401000e093810d028a000c168814988b61f120a2c6330006112c261812d8952195a093c3b700050436239800281d3064c49f40c3826a0f446be40bb82920c0a042c9011f462412035c98703ba0a5c3b281de800701ac00180850fea27346ed87390dc617144de4085800602144838085018600c41d880030c6a1cdc376806b1eba02ec3f1840101860ec431a87410d2a1cdc37687390dc603a407f812d069e0434073814511d502ee018846514aa0d3c0964085810a076406180310762000c31a87390dc601ac2d0817b017628ac14b80e71f462b8c7fb8126817701ac001803101860ec431a808503b216840bd87390dc618cc23e80bb1a6e206205dc0c3017505ee061882b14362a9c14b80e708822c1c0c686d9118d049e16888d0810b01ac001803101860ec431a87390e220214093817b0542004c38b417b818618d439c86e3101228ac52680e9002622a2093c0c3158e20ac50d8aa7159e3cbc0e18013052e231c0738b74810b00c4001806b024e021457f8af706660012042c06b000600c409380c3076218d40428738824f030c1d886350e6e1bb435e873f0e2a2b1c4158aa7159e177c1a78ac30c0a11242d2865105ae12ac3338ad6810b074c37188e4800701ac0618003010a00c41d886350e721b8c0bd81d90366076c0dd812683b707640ed8148836705ec0618031076218d439f87150e721c7c371808500d61684277812703c6273c0d989ca83c734dc4d48d37009626b20d9caf5197209c410a824a82f7030c01883b10c6a1ce4042806b0dc61c440bd8749123627220bdc9b9077e268a093c9b31376078c4df40858006030c0bd8085006206cc0ec81e71bae1d0434a873f0cda1c5439c86e30c320b3c472895712a61f6414b850915ea169c2f280e7060215041b5812683cf06cc2d0817b0c3237cc19489b109ad071e7e085a10a5906ce018808502f6375c39f87150c3201ac319847d01861ee419d81b318d6365a0d9c33b1b2e0cbc536804b14e902160bd80031bae1ce4371806b038e06cc0ec80850652076c16882cf1c3621ea0edc59d0f3506ce0e3817b000618640ed87b9188505ee0018dd70e7e19b439c871f0e2201ac319847d018600c40f381b3017605ea0f3c00300d6071c09281c704ce076e0e3800300d60b3c19c41c7806213ba0ddc2cf052e2d3c48141b395522a942848b7b05522bd449d821504e2092c53485a10af23f64551417b905220b42848b7b05522bd43eb821504e2092c40885a10af23f64413412585a20b3c43c40858b3a37ca001cc7300d6030c31a87390dc6000c4c889931a6e263a001c03100d618cc63980c30c6a1ce423e873f0cda1c543888003142228a43a48a2703b2049451680851a1d04960ec878f0b3a13bc296814a800701ac63980c30c6a1cdc376873f0e2a04943fe880708021424001834f0a8a0a74096412580d6030c319847d017703fc05d410d824a107205dcc9d021a3a6c32e817b18a2300c08e8cfa810b142404282a90b4e2bd42f281b3045a02ec13b86b7038d052616882cf10e502a65818b7e813b0b4416787ba810b14242d781e680d70214035804d0762030c31a873f0e2a1ce43888633160603cc6608783065202a40a48fd913320f2c04e8c5a82931ce4388840713c502a64f08fd913d50216035804d0762030c04280a90c6a1cdc37686bd0e721c4458180f319821e0c1948fd9100a292c51380ff0a120d3c3af84490c0a16942d684ab05ae199c5294085829206ec042806b009a0ec406186350e721c4458180f319821e0c19481c91fb23cac1a7868b02163a3c06180ff192106ee0a4808500d601341d880c30c6a1ce438880c3160603cc660878306523f647c44149810a01ac0268b0301e61e0c19481451982001438b414580260a5c0ec8b4c81530ec406186350e6e1bb435e880908ca28ac52a834f0c0a111c22482d70c0212ac3af85a50ca2199c530409d89522c0c07982e1072902165bb806b813a01ac217806b013a21cc167888c80d70ffc04e804d0762030c31981bb062206a423f80a905a210ec2ce81db010a14ac0e68cfb185a05240a28c51196201ac5f540a9809a0ec4188863308fe030c31a87370dda1cfc36a80a91146229c44f87bf113636542128dca815318cc188847f035206ec1ff81d9013a01341d880c30c6a1cfc05483fd0e26090467d88031b5a0d3c32c88cc862306ec1ff809d06220b44252804d0762309421dc0c30c6a1cfc38a87750296012c3894311813a0a8402683b1018618d439b86ed0d7a0c44453889f0f7e14241a7875f01fe181422485a50b5a0b5c2558667115d0c4604e83ff0542129402683b1018618d40548c25018618d4188873e8153076439f866d11061dcc14b8fc901ea2e8c12088ed015222da217c2d1060510965b788a0880f17dc4d543ff813a01340dd87630762030c31a87390e220efc179431187fa0c443e643fd8cda1c542d3804b1ad621ea188c509018618d439b86ed0d7a377439c871f11a60d3c07f861d1882181422485a511f20b5c34f41bb8542027602684ef013a06467e085a10a5606ec40a409d809a18cc1d880c30c6a) (ReplayFast.packedGroup 6 0x5f45e3832b17360e6c193419d857e0a4a0ccc01902ba0afc0888167974e11e20aec11100320af45d3847c8223078c0ae80190222059c06c82bd0e02257c19e41118222195c19d4119981e046460b41798a5e0a5c288850f0c9d057600c82bd02ba2d0c577843a82bb006446280d907e5050e231814306ea0ddc601414397f60df46dd411189520cea06cc1430222006406c82bf174e06fc23c40d99e26006406c847c828704447898019057a1c04175411180320af40a181570529006615e801881f704445cc40df9afe25cc35540c59b2e1e2c2068c02817b32641bb8c86812f2e6414f8bb880df102c5f58296807329942c1855880532e4c2184019805200641ca8287018a0c3a00cc029007200642cb814305123c9470787430bf5006614981bd005200640e5806f012e08440ec81c9017a00e416182e10a320c5406f80fb10020a542c5842b08521654184830f058a12740688e0102ba05e42b985710f4105e61db82af06da35520aec2711ac5037e00e8213074101be037831705c1025e14381fb0396006405e80390052037c0de82e1003a0c5404b81990c620e8204bc559052a02ac2158b5502b9006614980390052075c0e5819d02f203ec10882410032022404b835903bd09062a180ef05862e2c3078213854a0c220bcc19d0422072c01c8029037a0b0c17081f91c120e6c0bc80ea83f3144c2a58326833b072c01c8029050e06740378e0905c20e6c0efc3f701d5037e0fd80de833b0a1c13d81fb039602f401c802901be06f416182e10a3206740cc8702833b146419384b106a60cb40ef8649085a11fc0ce875909f9077e2248eca81bf18f417280df054d07260e98280817b00a453e80bd07e608b20d3c4c7034e0b7c6dc41a783be214c1f4881282fb382424541098426191a05ec64708520a5201cc293005200e405e817d037a0a241618211028606741448109039609ac04d8c3903f105f615b80bc819b21b42b7885e817b00a401c859903b2014e2528ba0809b20fc42484b510e100e614980290072050c0848053009a11fc0208e0f0e8605f40d3808903960b8418a846c80a700a401c8143021205f40d380890586013423f8e0f0e860a2406683d0809b00e47dd8052807300e415c8241008207641f980170496300c0e480bc8073013401c42b9848211fa125c0410849084e213829483bf0f9c1f6881a80831dfc1884029857a0a4c01482bd040e30aa014c1df005201042cb8143021205f422885fa808300a415e8213057a07640eb8115008105e61f98bc707ed05be26189d080830af402081d7049605bc0bc86248497040c1ac4179839600a415e82b908f905be0b78029057a0c3c27b80410d721354133416f80821ae423c87090f15010615e82931c960af40eb8041022b0d04081c01d170d01060bc81d702de130c23e8e4b03be144c01482bd0082189410885530206313c08a41038c4a15442318303020505e6725816f098611f415e8179178e0cec1fb83cf04cd05e601482bd04960c3a014c2bd05260a2415e81d9005211f426189d1005211f40de81fb04f60a1c14481df06160c140bc819d09620cb405585590dea3b2c1a9864908a905e60d3817905910c2e0fd81df009e00a423e81bd04f60a1c14482bd09b62e5c258830b093e034472484fe89b70fcc23e84c303b20cec273402983ae0af414a80f701b600a418282c88673357c6a783af18410bf664c8c87075e3042014c2bd052a075c07b80db02de00741ac81d906761ac402082fd0051059635184db150900a60b28029203a40920b2c02906720df40b244b38fde1fe425a87f085730ae40b780fa82cb0d946788cad02ca30a2258c3f70d6a1c8c1e9855889173e442ca446f9b922a6c56c86db168d11b66a9903d179511262248f9085470a8c33144678b1e16440378b8a88cb381414c44639b2e363c1c18be488bf196c31840538572014a22ac3551c8e383a228cdfb0e8d112661384478a9a0c82220c01f06a910ee00384e6885f300c80f8dac884b365c601878b06ee1ae46dd433d867a10761f9831501a1003e00e800f01ed10361bb8df11b750ff61fe855a880f16ac0178dc687ff0d5431243fd8642382c51e43d186b6189207dc21103f20c22075c0eb01f50f2e0b88d0884e340a45e7403983be09c415e8038877f0a44219894b0c1618341ac81fd186d05ee2be867702f508b611683bf07060dd45e243bf979e0ddc6a743b7876e15bc57d8b25096a2d7a1dbcb0d166612d45b54395806e380c07a829886bf20fc43882510b521ca219ccc1f204a33340b28ca6807300e4252864b0b323b8c2d141af93ba06bc7f78bc8807300e4188c31108de115441f431190aa11745794039857a11fc6b183111aa60ce45e58df71ab60dd401c8d4c86730e0c1be8d5b1d6e3532188c37106d20d8c5e58d5b1bea3532181c5dd1b8e35042f08dba84e30afc188864683cf06f414a830303cd047e138811e8623166475882bf052a109c5d043038a2a145c170cbeb05290ad607f89e685532aac07f89c084cf099c6a6429d87d21b5a13bc3330d9e3f6a08fcaf1169212d408f42719f261bbc08f41af8eba0d7c5e2404185260a5402081ae84cf2f2c1b28d5284ab02441ad4241857e0904323424b9c1e1cd2120c599057e077c14a84270c963ac42d1422d9abe2f241be8d4a83cf)))) (q (q (ReplayFast.packedGroup 6 0xc7c2a5832107e60624308820704ea0c0c53781c883f71914003855903fe07ec090871d101a1ff440587fb0baa20120b3c16700410c4e051868e857f3a6c164814d02420afa137c95d1f463d0203bc021174e37bc03b40b59d2609bc347407780423c9c02a8019174e0a4c0de84f903b21204003832b0b720c4c19d8077041a077c1fa814280ef0a4c0e58ab900422e9c003848100320a5474d81d9037a0ecc164843d090a0534145871d00ee26444cf898f016a2662195c33b07e60cac18f854713a10d866c18d7306e22f72144cc231af60ebc6b44095805e2e2c2c48581012a0a221afc51514c9098e131828e82c7221c3a18162868335c41cb8d74867b31bc1db4245876e15cc2b889e5163a293a109c24504250ce647f838317b22fc2197c4d702490c4632a865317661bfc257867513bd08462b58571188e2d4c58e89e081af0e3406b863482bb0574360821085cb1c4c3b182f3047615bc17283fa861f0c445c7830f1b260d9c6c5432b800e0c461888a20862716d42e082e8862324446c783691b0d0c3e1b983611b510c2e5ed8d7b06d635c2184c2d111f50c1600b867885d70b941758aca85f71aa456c42eb865e0ccc54742e586620ccc53842e1893e1b1211dc7130ec60bcc2ea8125824a08ea161c86d10ce157442f42b9955e123a0d1cd7f1aee0da46b641158d12114c16c870e81ef358c0d18d6081930b4453140c7831e0634523405d971616d43814021803203dc0ef808d00ba045401080f7007a077c06480c71329098622e847312b1031e07b81df011a006402e80c7022b0a54087cbbd1af90426189810e818f03dc0ef80c90032083402f805d011a023c04480c7007a008425284750cba0a4c14a8d7d058e3c9c0e581d917d603bc2108429027e08a428c8f1316da0e7431883270a8e045404e40cd8212033208ac11503cf06bc1798195036e15bc4558a51031a239a0dbc9f701fe2c320d7c5710ae62a344f28b8315f1045619c82f281ef04543238021022a076c14a829303ae0764793847501ee003c1a180db06b2385c0d78f1309e203aa0d7c019052a0a4c0eb8021022a11d407b80db1afa3c9c04f81db0572125208ac2950526075c0ec8019022a06bc07b800f0686036c6be80a106aa130c13341af8526072c7938021003212940d7829501de06f414981cb0042129408a81d7172610b41d08beb062a07640e18f270032079c0db86110652129428086b5056e24cc25c86d307ee083414c814913b21c7440241499c9a0b4c0a4422d90d221b442f87f7144a21c20f3c29303ae06f40e58b93022a0a545f580190042129421683151d3604840dbc1a50d8e034208ac47d0042129414981cb1e4e006408a81af9e260ba413e80158422005455c411583ce0a542148021003204542758c5d035e0bec75482610029045600c820d052a10a408a81b7035e0b340c18ec705f5079e1638295085200840db84eb045906de14a842901de06f414981cb17d612940eb8f27003204540d786b5056e256c1cc85b3036e0fda08ac29501de06f414981cb17d63c9c00c831d0642256c3188553056e0ae410841098ae615c442e410387d21ca2010c1bd1e4e00844648019004206a4084829505d23a6c04783950206048404e410380320ba4149808f072a09f40e5810315720842084c02100320a4c14a82e903b203bc04f82b70b46403a081c1e70c4e11fa010cf27021237bc14981d703b2072c08481150032040c010829501b612046be808d0142138401b83fe857b0c1c133409d813a0ea213ac43d0e3a26644ec899e82130af42cb81090526075c0e582e10a3200745c981d90032183c23f86310ec216d413a831d0e5a138415b41098212192a15ec2930396075c1708519003a2e4c00c82950c1e0af40ef808d187a0adc25085b2857b00745c982bd09420e7409d85b3099e36741ed81a0857f1c7421e87ea857b00740d482b7013e2cbc15c82bd0c4e125215ec01d0216010423f8121034d0ae604f808d051d0ade09f8d7c854f32fc66f85e119b90a9641f8855105e217c433881d08b221b214fcb5f0b522d5a0d1c1a3023d0a663e782d30fcd09ee003847b098e09ea144c51908ce382c2ec428185022d1a143c5190b2909963888264835b06b454b428195822a1c59d81dd167d09ee0808d6084e3047c6b0424b84962632135c35f10d9092e16988fa848f15b42b38859158a390c58f42418ace375c4f041a3848209142b08681034509162648b2b095a2c12120c2130ac22c4a109c4c91681040638c8101125212b458841ad95aa2d840ee8b56820f0ec4083830d080206b44a641e3961a2d1c3d88b3283bf00dc70180350531055e14a805502ae3c4a0e4cc6b159106fe1988333124d0686075819901a1067602a82c902a63c4a0ccc42901f9047656d811d0de505760688ea3028705740a1838506f20dfc5f141718f1605c45b983ca817b02f45cc418987e60cec0a1415f924203420aec143022304441bd837317fd04465f483811b2503666748be9022e321a01ec83308c9006648782bd007a00640788e0514b6380a049c189012500f600c815d057e066401e8eb101b100f673484a703420a6401e87a481b3006407880ed02ba04440cc847506760afc77f8e6904c2129c7d581a101b20674122815f0306192c12385a3171619047dd860b058a) (q (ReplayFast.packedGroup 6 0x2c60b282c6815700540bb82a300320b0401c802b00fa1b0c14880ef085202ac16482c7044a1ad414c82b704c224cc0bf8b95031102ae00c816480fb04740bb84a51de6005408e8177037a0a8c01584a500720b0400c8083052e075c10281fd124215642e4807d0161008e01180df0049008e18583b7004501f610684d90356258c03e8183013202ac07d80df876e0ce2055c0cd01bd020e07a842902bd00ae289811d02ee129400a8019037a00ac04180ab086a262c04a811783e22ab2055c4a51b6613ac0b286b505920b1c07185870866125c500402b837a144c0e9802b05da0884141892b0155020e0bb8039023a00541518513094a0b0400c814301d60efc70482ef0a9a154c2ca820f010608946ff809d05e606541d581b7022e0fa467a4245819a0a2440e41f98692113a0bbc275067602ca08cc47d04e1037e3e7886d101a09cc3f340d18ade298c4fb82d916d500e608e803901a2005416081bd052e072c0eb80291242005414b81fd0ab212940de898b0896074c00c800301be02c65aa82c6812f0ce41228b5c804b03ec3bd84b30bc605dc15d809700ce1cc401280b10cfa09641298d128217008c3b8833d0615037e2d282d70ee212f2068c33b007202ce00a82c100320a5c135820503fa11f426182a302e20f3c0b286c70786033406f40398072005400c82750852000c07a892101a21b0c14889d7021608040598558821700541488019000600e41608275085203d4211892101a21b0c4eb80ef02160124289860f023a12942ba8535041e07c42a7878d02ca1ad415b8b0f090605fc08c81af029205a66168cfb1a8236b46878dc702d20bfc12983c90d0d06be6bf845b068100e600c800304ea03bc07a81bd007207c40b38b9303f2152c1ce80eb01b31ad415b4039837a005400c800304ea03bc085811d094a0a4428982c1041e2ab40b3809501b2033c6d98f8f0071036600180eb089238241768287176208946ff80d9035e033206cc763013a0bcc19880d884eb0054160847d01ee09ac00782719be205c208cc0cd0ae615c4239811912f109ae23e814284bb183430585fd0abe0f6c0d283cf09f908e614f8b5a82f7000c0ef81b70472076c5dd865102f627e427241b7836e21b211cc86902f62072109c2d1112d081e0ef81ff036e10e44f980ff161107fe43481a7086e217a0f5c18d14c5077e58881df10e1076e0db81db1622077e07f89fa83b738842d48bba83930b44479411982322eac11c873a834f21a443685a910e105262398148833b0b4450f41899756046439d823902df2224168892282cb083418983f682af03ec04e411f8006101a08ec019002a0b040ab820b0412017c14b8035060e3a6c701808d041a35f4163811d01e60ecc0a9833b000e1204266864b029a0c3c0018dfd0b0a0c0c0d381af023e370a08ec0db011a04fc5de847f187a24ca07dc11d01f62e220abc015058211fc0ab81650fd21a2c20e8167837a2fac632416587e6050a0abc0150582055a0aec3c30139055e00384810311053623782eb1b1d048623f812c822b17b408a8bd306e2359208ac37d06c62f5207bc00f0685008628d8020812b03d4626406d9d521ae44d2835a80c321a4066826a804735e46b783691b0100865c5809500da119a00ac0190042018425380231e260d34174829304fa023c0e581df0029032e23e8500812730242088498807b0b0c3fb887105b22032011c293004201840ec8f2703d60a540108e9b003201840cd81bd09f2129c26981fb004600f407b820d0626024c1fb8bf68047008414a80ed0526075c0de8b8b09f207ec011801900c207647938ba7094e0b5c163822501961b6401e85870676190424a860b051e095419340cb80420a4c0ec8ba7004611f40b7403d83be00f41838492806f0b3c247402380c2008400c81db174e0a4c14a8f271dc63a6c0cd802300060ba404784c308fa00dc009812110bd01de05186a10e95008e0108ba703b63b8c01184c308fa0cec1758d4c804700840de84f90032018414a819b0526075c7938ba703b6129c065807700460c7c1a9854b08fa057418385008047066c2ac81ff1d36129c2698141015a008a03bc29303963b8c01081bd09f20a545d3806103b6006422381fb098601da07bc14100470b240a88022815b083426c80810ce501de2e485a50c263a6c0e1847d015a08340d58037055e01dc122833c819700840de84f903f60a4c0e58ee3052a2e9c03081db094e006416b811505920b1c098822508fa02b419d80cb06a60cb426885e88197304c0b840ad88fa0b240a681311d36172405584d1019613fc18382bf02420cec12e80cd085d01de16b85a512c6393c090886f10620f9443040239786332c63680231839018601081bd174e0a4c14a84f91e4e072c07380551d36146403b81fb01ee165c2c68391063a0c8c030861102ce2ae43188647033a17d40ab85f308960b5c10383e102ca0b7c0e480ad108220c4321884a83932094243884282cb059410983dc82cf0c5c18e853b0ab211ec0ff817081ef00840de84f91e4e01540fd829303b22e9c0b381c903f6131c38480f683f704e4251840f073a12720e4c021174e059c32280071e4e01dc00c84c7039208341898ebf07f20c0c13841c980422e9c0b38645000e00640de84f900ee0a4c0ec82951d36070c164814d03f6) (ReplayFast.packedGroup 6 0x6f400a8019052203c4076864f1716022a05cc1390f56058205ac335140e0b3c49840b392ba3d04651892c81030a5c0eb81cb037a00641c486f1026a08346be808102b502c6123881f05f6390c5948563164502b619a8a80812f1c14137408b955a089c0f787b2811318dc043c7390e261d8c132877881073cec6be8187059101e604e812508d608ea03bc51710c901d676d87b280c3000c3e84023841e318c01182c6809b01dc3d685f115ce011e4ad82b6807b07d403c87b2807306f4327802f8a26045a015c66f0ada04f2013c8ad05a6248a012c19d1195008e1068ebe8043005416080190046005c0108003005e16ac012829718aa070c10481d31c2e00f40418c06804b006401180150582008401280030b5600bc0a08017023a134c14880f103363a6c6888cff1942009c603805f0416380c6178d45041a01d41824021804a005416080230042082414b80f1060e380c04880f306760d6c23e830e8043047401284a7002a0b040118019004231f401582970396075c061802d8c620c62015c02501520054160802304d61ae423e817080430094079833b004a03b407880f3002a0b04011811d0056166c010826b1b6600e40b8402b804a008c07680f101e6005414882c1003206f45c5826b009a083c6e78ab9058e0b3400f80b5062604e41cf4025802a0b04011801700320094001802f0b5600ac603805f041608241018c2f1a8a0a5c6888d271d3600d40d8802d1942380c0f4820d060900ae00c8023002a0b0401280030b5600bc00b802b1b36011c08f8061052e31540e181d31c2e00f4041cf3b02263282030c42901ed011e1c0836f1b820d5c6d8402b800616ac017836506ee36c435c8dc0804b0054012802b04120a5a015c0150582008c012802b052e075c3188efa80733c441e782688057009400a82c10046047400c8b79002e00ac35a8d7d1e761ae40b884f702ad00ae0758297005612941df402b802e04441724025802a0b0401180190522009401a83071c0602240468091005603dc2118fc917161c0a015c35b061e043c7e48b8b0c620bba012c023003200946e7802b01620682015cdcf100605f2012c015052200641078025176208f413c87b2804b00540118291041e047400c89d7004a010c19f8315009a0682012c025005606846d980cf1d8e276a015c2551e22098c14780a304be0a1c1ae402582e2050c1e786c08047047400a82c1004608240128297094e381418380f30195009600a802304120a5c00c801505820474011820b0412080c012800300be00d470283071c06023c0468091041a1ebc72c85590056093c32483d50a02066401c80ff00c20654023856f036d01864d78a0d05b22a72023c331007d00e6122803911ee03245ad8a51031a0a9a01cc2891af634c46c185e1153500ae2ac82c7088208a2012c05f0f520a5c02f8059006a38141838e03011202341068e590a2615d429a8aad1afa2ef450080db07fa12945f580e3090616cc308839d0956009449084290ab21694015804701fe018401c82610531018606688f719e615bc0f54047834609840668060805700ac0a4804718de00e66928c9d19f6350417f8172805706bc10b81a2804b2fac2898095064e0d1c2a38025007203fc1798331005600fe17e83fb036d00e612282f303ce0a22012c44b004a00ae0f380cc804b086406b8b8505e5008e01181d3010e0a5a011c023010e037c01c40238a26006400a82c10056020c096844b023a2c0c253808718fa00e41948175052e0a8c30781cb03ae08140fe8611018624842ac83170b4a172c2e4803f033e04c476480ad09a21f2401181c313b2042c0128573012d021e01580f301070cec01c4061907e21b4438881d04a2040a029c4b50cfd01262618048809b033c75f8d49051d012600987d0807300ac05480b3002a0b0401580a9052200e423e811902e20c7c1a9854b0d82083a01cc015058200ac054826a8057014c0e9829702ee020c211842901ea005402981d31f920134361802b06520f8400c82c1007206f474d808b1d6e184402481650d6a0b2416382b7043624cc2eb84ab02fe2e5403080ff01a205a4116845d03b62a2c517406180c20d8411c8087108e15bc22e8b0c810f076c63d4083809a006400a82c1007200ac08e8177094a020c791843309d602e474d80ef01ea0f840de80d9010e05944ad8409058e04541c88611042a02f406880ff94a2279c16c8b5e817b05ec6438b9906ca324205cc0ef003238244ad80d88107182c306840b1be221141e98554809b05dc02981d3009a020c14b404d82ee04740758e09068e014c0e984a5052e050c210844b01ea005474d8fc9005600e41608019037a151c2a5808718ae083c432861104f22fac3d98353042a08fc4b38e990276057c05e80ff03be06dc16b8bb3059204a402680b90b520d1467f40b994be0b644f9404d90d2069c02680b91039057e59b88f7076e057c064c56f0191057e5928afb0f0a2a3a07fc0bd03be081c0ff823501fe084c4cf40df802a006414b81cb03fa02ac75281f88157028c189876680fb0c5400c81bd02ce152c04383550382088c629820e80a705dc0158053023900ae00a802b00fa1b0c05581d30b361ab4126824f043a080406784b0815701f4015811d02ee129400a8019037a3adc055829703fa262c2ac8db30b0a))) (q (q (ReplayFast.packedGroup 6 0x2d2c3b78a9c808f1c4429285051f0100f631c87390e2225c431c87410e161cdc6ee8047007a3d02023ca91167a21843b78a52807b1f744964009803600842cb86d9002a0b04003800880533e8c20f83351505002600480150582006c00c80210b2e1b64005848106763d9c3e883331b2e15947c0401d8c721ce4371864d09ae3e8c05640098032006c01085970db2002c4f786390e7202e400e85a5005227bc31c87390dc625747a080b318b20022014c71104223f3c3268a99151217dc58e89fc803b006c01085970db2005400e829103ae08140408c150bf214640b183cd0b1900760108597001600540de82c1052e2754076808b1716163431883228037002c00c801d0036312c014401b8a62028c05080ab07b20f7c03a801b008e0e3a014c019007a0744014403d803200541608026805300a400c800b13de008e31c87390e22008a014c019002a00842cb80291e4a06a400e85a50016020c0e28211007a0a44104873d01f601cc60c403d803200842dd87b3044e06f400a82c1052e3f2403780f500b900a600a82c1003200842cb8083005200f414b8209040a04bc2d880270a46057201ec0150582006401380150582006400584c301ce27bc01e87628053005416080190016009c00389ef0ec61de409282f30ac60f8a00ec00b037a008400a8019009200740ec859d029e0734026401d802a0b0400c801d0051013655c80ab0096311200ec015004201240058597003a3c4c79285f50be60cec6188205052e003c72f8170809308240f28307052d007601085970016006400a8083037a0b0402482910396075c1028c150bf2013400e8b31099608ba026c1d7037a03941c48b8b1701007624085f909c20cec15b801d0f1205c2024c0210b2e002c0de829700923f2407a84671716373c113858d041e2fac18e839b05160fd40d04049852e0054160800b01ee003c240835902e1010e5cf804b140100f61978333024900d640680c71159008e3bc85f705e5002e00c8015010606f401082c10046000c0058141006a08ac0e982850b3e015c5d78b77052e093c0aa815108f6001c263810119f234fc64d8caf02561a6418082d4806b002c0108019004606f401e8055014a00d42e085bf0bd62c040d583b3036500d60108019004600f42ac800b00aa129c00a82c1076a000c01a82910102252c024403580aa15641ea84a7037a0a5c7728a370336155c23e860b09f6073c0d9400b804206f4005803503a60a142cf824f052e017c01d820f0a9e162c2a4880f189d00d600c8023002a0b04014c003004d002e010800b050a30541a6400b804600840de80150582006401e85590dea010c01a8f25094a167412e804d00a635f403382b71402006c005868b0051019e4ad84b909d61b342fc405381421104025404d894a3c8c3da8920806b00840218019004600f42ac83470006005404182c103c200d423e84c304960a4410481cb040a01d4314804b182a1d5c58783c305d612ac4178787107d012e04f82291255010e00c8023007a00840de80150582010c23f804b040a30544c5404b802a0b0423f86f50042156400c8023000606f414b8fc901ea012c4ad819718ba0f6c3668bfc809711fc02081a901060adc2638101011a348c6db8dc519f2343464d8e0304b6019c1e2872f1801010e00c801503520b04011803d0ab2020c0038481006a0a44104815c806b0a5c1c7800f01560d52013c16f059e009a011c015004216d43b086f50402305478940218046005416080190196000c0108a6316d627dc5b385ab16c619d4284874d0e3e3df469a808e804700d402640218042008c660804b0032032c00181d9002a0b0401a804316ca2da456e850d059e2634047821519723d3c0354043802a0b040118035004207640de829702f2010c066802d0c9d010e00c80150582032c0258023006a000c2d580530086006400182c100f9010e16c8cea806b00840ec8cc101960054160801901f234bc0ea86491a3601545cf80ab152604c423e84d1157d008e02580190196000c00a82c10612012c01081d9052e00640658003002a0b0402685ab0046010c06483371f92059c06680bd006a01f62b4807c819b087c04740c980062ef416482cd05ae085405e84150e9a1c7c65c81c8817b000c16888ee804700844e28022806b0b6405d4023809a00840ec838f157200840ec838f052e032c00c8e9f1be6183430485a11eee2ef401a802280fb186c20a87290ea219b46b583e9126d014e0018f80809b00840ec82970196006469781d5008603f401e83371f9201342118cef0ab20244701807c8097006400a80210196000c1608a5f14ce014c52c80bd00320b046608a1f037a267c30f880d08d20324194804b1e3e310416b872107661b943be404b8e9e1c340258a2e819307640bc40bd8032032c0018015058222b400c80cb00060054160805314b215a416980190196000c00a82c114be014c52c850914ce16a43ca8791133e248c05e808f0e9a085435340538032005416080cb0006299c4cf880d0042076414b80f91a5e075432480c900aa33040cd8a1f1a362a4c51780531475032600c80cb00060054160802103aa248c00180c88197312c01040c985a622b2047c1d3052e00643d982cd011e09e412481511d8502f662084150a7e1c7c16e82db0e5617941de85e68117) (ReplayFast.packedGroup 6 0x112c0dd8f2306523dca027c7630c6a1ce43888527089a3cbc0574047800a004c01780230e4e0a4c14a81bd03ae072c0108ba7008612845c981050386004431980190efe11fc31a842d0e720ca43b18f97054100be002859700260044011863300423c943bf89ec8043004c00880230c662922009c005004618cc00c8009000616dc2cb85f3052a00846d98f2507de130c1ad804e800b008c0098ba702920012015c1bd03f613e2009c0190a46001600280230032004c31781f70062144c07040138046004c14981c3000a2e9c00880190055007614981cb00960a340f98cda8027001401182ad000a008c02382930396070c75c80e7003206f43358049002200740098a93005e1ce4371826e803b00440fd81050039012631684f305ea0aaa017cfd11fba2d4a015c02b0c2a1de2015c0870c69001601186330032002400181bd0526070c0028ba709f2015c01580090032000c0de8023000a13e4149805707622e9c0e5802f03ae017c14a80e7038618cc058801d803a257458b8f40803b18e439c87111e5e0072002c0230526075c0e58295037a00bc00480610896012425280ef012a27a4002404980c20024011829303960064001802f037a075c02f8295038618cc0078049005719bc0f6802b0762394a030c00900460a4c0e58019000600bc0de81d700be0a540868633008e12940778beb1726192c4f48b8b0b0e2744026c4a5085201b41934047803208ea017c019005d008e00c82b30006011c011804d00a71294789404d80320acc017c0030c660082011c0470032008c225812d03a1001619481bb08b611cc00288388047011c1598019000618cc0de802f004602a4772801706521fa4345863b07421ce439f87110daa174402682cf149e28145258753144d01364bc892f12a21d4c4ba40238566011c00c8003005e008c3b1402f837a0acc004862b0a26006c017806f0c1d008e15983b10032008a023c0190566000c3198009004206f400c804d0b2e1b640608046809b0024010801900c21a4429180090032014c02682970386006c1d8875b0c72007439c87110dc6193420b80b50831013602980610012008400c80e700720134167806714f625944a38e430fc9019e167856d0c761ce437180850c3200740df8004809b039c00c8067009a2872033c01901ce002401c856d0c761ce438883b1028a007418685f713f9014e010800900c21b641a884a7037a00647a0895d0806014c14b81d7003602fc094813517160ec476986fb09121234255839100ba0bdc16284c10b9a1652029c00901ce00e420d86e90e8218e431d824114f500e60de80f101da2e2c148862b0b8e014c01c4061803201e202fc4bb093e0b842d9405d971a0b1a024c62b0a260352010c1bd001200842db85971e2617bc02482950be6016c213842b060e1ae4020826680b700240de8597052a17bc2db85970be611dc35c8007009f0cec15e4049801200840de85970bde0064016804916161de41798c050ec5012614b811b05f206f42cb85ef0b6e006402389d501da2e2c233858d044e193c1cd86cd0885011e3bc82f30ec61acc092402d840a110a010c1bd00120064016835100922e9c149829509f2070c08480e703f6001c23d80570042011c027875b056100861d88021048e0b3c08340578a3218ac2e3805386421552010c02118e605142b6830d15121ff402d8a10809300640048049052e070c00d8053009e0b3c4bc875b12fd014e0168049052e0484004801b038600641dd8053059e118402b875b0fc225b44b081930ce2254a02bc2cf00320eec7a0896b0fbe064c338895080a70a5c0e1801900a61d6c2b68a1914820b9c503405380320eec7a08a3f133220146f687370dda3654513404f949e1d6c52b4049805a00640de800901ce03cc07680f1171600040248dd5009a0b3c3f2890d1f522592026c99d10163ea451c4049803200b400481bd01e203b45c5800101e6039c024856d009a0b3c230863b0e721b8c042804f00a62c1c2e780e880a738347d1893a809f1f6c7d187d6809b00240de80f101da2e2c00080f301ce00643aa863b0e721cdc37186ed028a106c54487fd142a284c6ca8a108093006404b87050ed900061f881390002183a023c0f31bb2039c527885d13ca2ce456486191dde28c472184ab02c22c8a016c019037a00243898763017615b430c802d05260a540e181cb03ae039c02482cf05a221fc6f480890a0618ac06e804710f5012614a829303ae072c0e18619003206f40da80e70ec61c4c2b68de90112140c31580dd0296011e4f484570b9e0492016c019017618643b187130ada18dc04e87410e1600b416782d110fe064c238867a805b006400487630e2615b405d8619005a0a5c31b87410e1602740de81b5008e03bc07a8049031e21d40268237011200bc4f4404d870e0fac179404988e219ec389404788e208ea016c1c300360222010cc73149e289c50b84010ae60c3200dc1fd009d002e0c9818d11bd00260048021001613ba004c1bd0042006c29b801b00160054160800901e602a401680808013008400d800900aa006400a82c100c200f6261876a8013006c0058019002a06f401082c10b2e02e436c800909523b9407980a9025a070c0e581d701860ca418d8319062e112c308858d0b4a00f43e880470e0e1d34188887114ce)) (q (ReplayFast.packedGroup 6 0x340058054801b015c002400b800a06f406086d90016076402b85a28017001436c81bd01820a4c69780390b45001e00481bd000a00c43d18009002a001c002862b0016003401881d50006005a006c5290009002e0de800512de03bc4404007802a039c00280090c5606f400180190026003c0068e070c1e142c289804303a6002c00d87a3000e11ec0d485130a162eb45dd80250f3e09dc25b838b0a3d006e002862b1285002e00a810d0026003400280090c56003c703860f0a26010c10d8f2703a6142c74d81bd0a6a000c06084bf0bb628cc4b38a01065a029c1d3847d098628f4175805f1b0e34146418ca91b1a34cc1e0816d00c6034c80d800b1a3215bc10180c48027000c00281bd0012005407a80ef13d2072c03b8012802b0014004862b037a0a5414b81cb03a6006c0fe8e17002a04d41c483a106420c8c1af401580320a5c0e9802680172a3c5ad8afb16ae2c941f4829a800b002c0028023000a002c7f640058016008400a80031e4e0a4c0ec801f052a03b407381cb174e006401482311c2e0154549804b003a054c017800505e2026c49e876a8053002c010801f174e0a4c0ec80031e4e0a540738019005600142cb86d904f50086001800b1e4e0a4c0ec829501ce072c00f8ba70042015454986d9005e00f42d14021803e002c793829300920a5400181d901ce2e9c00c8021000b001401b803480430a4c0ec8ba70b2e1b6402d401f8042002c00f8023a0060052010c00b1fda007e0058f270061005e19d800708ee0fcc0a6400b8566002416080030032002c00b80e705223a6c07980f1037a007c019803b004600b40108007054a00141408193005100b625183f102720b34192821f109900a60038281054a00bc0148a9b16662d9c1c981e2805306b401680290dd61b8c34b8707024621ac34e403b803e0acc004800b002e0d440de80ed01e201545c5803b0b2e110c24885b70f260a2c5d285f28077002c00f801700060b04148803301e6001c0738019000a00d601d8f7c8067053c0e38054803f002c00b80f305220b0400184a7003e071c1a68066805b2adc1548a7115a60e4c2b085a7192a1e64650401f8566002400586d9003e00b425d869107e21b4449c85a2805b007c00584a7002e03cc07382c1000600b4789803d005f2b2c5478afb10be2d5c5a88b2507263e8428486e70dc21c6c37b857f0f2e3472016c0030582002c00b80f300ce007e005801701e60acc00481e1003e12ec1f881b90302051c330401f8016005c14881bd02f20ca4079814f03c20acc74d80e70582000c00c83a5057200cc017880d14b2283451d8a5f005a007a019ca9b16c606dc4c48b3315b22d9c20f83930a121b9c63086dd0e3608ca017cf671f023db4167841f126e2614016c6e707260d2a010c2850069007e5178fa1143d005e5bc800b0032005c1dd82970016005c1598009097604dc36c806909460b040e581d903ae082410285b3012610442d181330dfa0f5c02285f916fa008200bc00b056600241608003002e0a5c0ec8055005a0484033401780160acc00482c1094e31f414b8351039607641048205002e007c7898021078e17e416383d705c60ee2010c47d06761ae40b8401f85820a5c0ec80170006019a00bc00b094e31f414b81d7017e04d41c4820903b2072c0e182a30566002436c82c1000602a4096894b06520c5c1d0831b002e014c12b8a8f15f6217c5ab8b51164a01841a783931911005e2d18017003e01742768ec901f601c4436881d10be0fa436f401f858a117c2ca400b80060acc160802f006601ac74d800b008216840c880fd1be5002e005806b005e00cc0e982b300120b0400c86c90b36013c24f84c51f5a12ec4ad809907aa019416583070d7e0f3400f89671572083a005c02f00660b040018019004200fc005886d103a219c41f884910aa21a420284ad0af5010600b847f008201b40db8c9c807f00bc01982c1000601bc033806f056600840358e9b005e00cc0e982c1000600644b480ef1e4a12940de8127021a2ae40b38b93047e01441078017008e016470183070592024427e85010cbe0e8c1ad844b009a140c01f886d103a0a7442f403f894a08fc10783070a0210a400b8243007e01cc50688bd152a063429e4073866201840ca403f847e00fc34e8c86807f12946e78243041e0c1c2808429007d01be017806b0b42062c0c88df30c1209fa010c06b005e074c010406d87e611fc0208dc91b75019e23e806680d72de40174033856600ca033c0170676130c1758d9680cb1d5c2228e050341014608681a50f020b241368051041d00160028a6280c30ad457d4035869a167c0ac824e8017002c52f8a0d145e00d45238b351475002e0058bbb05a2235c45e88d5166a237a02fc4c308fa2a6c56c81b70ba5011e023813e804f000c013404f88fa10fa023c185075900ee1678937130225240ee897a8063000c009402f80060b04009c019004d0016528868914b228340ee8a1e80070064002899b0006074c009829700473c0c0a889d68027001400c899b0006074c009802180fe00ec4eb401396f200160028533000a076400c814f0005004618c8064800b00640118005002200c42da85970d3617bc00a862f03ee170a008c023002600143938105005e0a4c0e581bd03ae070c008801900422e9c5c98047009e) (ReplayFast.packedGroup 2 0x145e8800920020014004862b037a00540038a3701e2000c09c84a3000221340e5807709360152001c005001218ac00a81bd000e28dc30780ed01e6000c00884130016074c0ea800d0f46005a006c1d504560d440a0862b09a612fc36c896702d60cb40cf80a700f63e7c12482c508fa130c17580b68017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25004 : (runProg 6 (evenMask 217) (s25004,get4 s25004 0) p25004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25004 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4830 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),(R Z5600 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2086 57),Z6878,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z296 u102 102),Z4931,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1219 84),(R Z5727 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7267,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3382⟩,⟨⟨Z509,Z5212,Z509,Z509⟩,⟨(R u30 Z1620 30),(R Z5808 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2506 u128 128),Z7539,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3756⟩,⟨⟨(R u71 Z742 71),Z5305,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1836 36),Z6741,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2746,(R Z7794 u116 116),Z2746,Z2746⟩,Z4353⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4859 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1058 93),Z5616,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2166,(R (R Z6999 u28 28) u116 116),Z2166,Z2166⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z331 71),Z4983,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z5754 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z7292 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨Z564,Z5244,Z564,Z564⟩,⟨(R u65 Z1701 65),Z5824,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7616 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z800,Z5442,Z800,Z800⟩,⟨(R Z1920 u102 102),Z6786,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2816 126),Z7820,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4875 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,Z5633,Z1109,Z1109⟩,⟨Z2209,Z7145,Z2209,Z2209⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z5012 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5772,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2437,Z7437,Z2437,Z2437⟩,Z3602⟩,⟨⟨Z652,Z5271,Z652,Z652⟩,⟨(R Z1762 u100 100),Z5846,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2634,(R Z7728 u116 116),Z2634,Z2634⟩,Z3863⟩,⟨⟨(R Z859 u89 89),Z5471,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1990 7),(R Z6837 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z7848 u116 116),Z2858,Z2858⟩,(R (R Z4740 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4893 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5649,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2253 36),Z7209,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1578,(R Z5791 u107 107),Z1578,Z1578⟩,⟨(R Z2479 u64 64),Z7461,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3707⟩,⟨⟨(R Z703 u94 94),Z5287,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1820 36),Z5864,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2667,(R Z7763 u28 28),Z2667,Z2667⟩,(R Z4010 u76 76)⟩,⟨⟨(R u90 Z910 90),Z5494,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,Z2888,(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4834 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),(R Z5604 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),Z6909,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1226 84),(R Z5737 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5216,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5812 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z7549,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1840 36),(R Z6746 u116 116),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2758,Z7800,Z2758,Z2758⟩,(R Z4426 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4863 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z5620 u107 107),Z1072,Z1072⟩,⟨Z2177,(R Z7020 u116 116),Z2177,Z2177⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),Z4987,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u89 89),(R Z5758 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u126 Z2393 126),Z7373,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨Z599,(R (R Z5259 u102 102) u107 107),Z599,Z599⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,⟨Z2605,Z7636,Z2605,Z2605⟩,Z3826⟩,⟨⟨(R Z807 u76 76),(R Z5459 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1925,(R Z6791 u116 116),Z1925,Z1925⟩,⟨Z2827,(R Z7825 u116 116),Z2827,Z2827⟩,Z4622⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5637,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2214,Z7155,Z2214,Z2214⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z367 71),Z5018,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5776,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z7443,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3613⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨(R u36 Z1767 36),Z5851,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2652,(R Z7741 u28 28),Z2652,Z2652⟩,Z3880⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5475 u107 107),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1996 7),(R Z6843 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2863,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4899 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5708 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2257 36),Z7244,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3319⟩,⟨⟨Z453,Z5046,Z453,Z453⟩,⟨(R u93 Z1582 93),(R Z5795 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2484,(R Z7466 u116 116),Z2484,Z2484⟩,Z3713⟩,⟨⟨(R u7 Z713 7),Z5291,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1824 36),Z5871,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2672 36),(R Z7774 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z938 u20 20),Z5498,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2042 36),(R Z6861 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z2904 u54 54) u64 64),(R Z4783 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4849 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5608 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2128 121),(R Z6915 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018⟩,⟨⟨(R u71 Z322 71),Z4959,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R Z5742 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2330,(R Z7276 u116 116),Z2330,Z2330⟩,Z3425⟩,⟨⟨Z547,Z5221,Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5816 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7566 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z774,Z5433,Z774,Z774⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R Z2769 u125 125),Z7809,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4461⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4867 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1081 30),(R Z5624 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2186 u122 122),(R Z7043 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u7 Z339 7),(R Z5002 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),Z5762,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2407,(R Z7393 u116 116),Z2407,Z2407⟩,Z3519⟩,⟨⟨(R u93 Z628 93),(R Z5263 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1724 36),Z5834,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2611 u122 122),(R Z7703 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5463 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6810,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,(R Z7832 u116 116),Z2848,Z2848⟩,Z4638⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4885 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5641,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R Z7168 u116 116),Z2245,Z2245⟩,Z3231⟩,⟨⟨(R u1 Z389 1),(R Z5025 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5780,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),(R Z7448 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3652⟩,⟨⟨Z683,(R Z5279 u107 107),Z683,Z683⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2658,(R Z7749 u28 28),Z2658,Z2658⟩,Z3884⟩,⟨⟨(R u90 Z899 90),(R Z5479 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),(R Z6847 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2872,(R Z4769 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4903 u76 76),Z247,Z247⟩,⟨Z1182,(R Z5715 u102 102),Z1182,Z1182⟩,⟨Z2261,(R Z7250 u28 28),Z2261,Z2261⟩,Z3341⟩,⟨⟨(R u90 Z483 90),Z5051,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u93 Z1590 93),(R Z5799 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2491,(R Z7472 u116 116),Z2491,Z2491⟩,Z3719⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1828 36),Z6725,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2680 36),(R Z7780 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u84 Z947 84),Z5503,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2076,Z6866,Z2076,Z2076⟩,Z2920,(R Z4805 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4855 u76 76) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5612,Z1046,Z1046⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6944 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z327 71),Z4965,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5749 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),(R Z7285 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩,⟨⟨Z553,Z5240,Z553,Z553⟩,⟨(R u65 Z1694 65),Z5820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7608,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨Z782,Z5437,Z782,Z782⟩,⟨Z1908,(R Z6762 u116 116),Z1908,Z1908⟩,⟨(R u126 Z2803 126),(R Z7815 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4871 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5629,Z1088,Z1088⟩,⟨Z2196,Z7075,Z2196,Z2196⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z5008 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5767,Z1427,Z1427⟩,⟨Z2429,Z7416,Z2429,Z2429⟩,Z3548⟩,⟨⟨(R u93 Z635 93),(R Z5267 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1758,Z5840,Z1758,Z1758⟩,⟨Z2623,Z7714,Z2623,Z2623⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5467,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R Z6816 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,Z7843,Z2854,Z2854⟩,Z4666⟩⟩,⟨⟨⟨Z141,(R Z4889 u76 76),Z141,Z141⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z7195,Z2249,Z2249⟩,Z3254⟩,⟨⟨(R u65 Z415 65),Z5036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z5786,Z1560,Z1560⟩,⟨Z2463,(R Z7452 u28 28),Z2463,Z2463⟩,Z3663⟩,⟨⟨Z696,(R Z5283 u107 107),Z696,Z696⟩,⟨(R (R Z1815 u100 100) u107 107),Z5859,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2662 u116 116),(R Z7755 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5486,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u71 Z2019 71),Z6853,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2876,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨Z270,Z4927,Z270,Z270⟩,⟨(R u84 Z1209 84),(R (R Z5721 u102 102) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7256 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3357⟩,⟨⟨Z496,Z5055,Z496,Z496⟩,⟨(R u93 Z1595 93),(R Z5804 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2501 u128 128),Z7483,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3735⟩,⟨⟨(R u71 Z733 71),Z5300,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1832 36),Z6731,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7788,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4222⟩,⟨⟨Z969,Z5507,Z969,Z969⟩,⟨(R Z2080 u102 102),(R Z6872 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R Z2929 u116 116) u128 128),(R Z4812 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4831 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z5601 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),(R Z6879 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z297 u102 102),Z4932,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1220 84),(R Z5730 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,Z7268,Z2295,Z2295⟩,Z3384⟩,⟨⟨Z514,(R Z5213 u107 107),Z514,Z514⟩,⟨Z1638,(R Z5809 u107 107),Z1638,Z1638⟩,⟨Z2507,Z7541,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R u71 Z745 71),Z5307,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1837 36),Z6743,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2748,(R Z7796 u116 116),Z2748,Z2748⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4860 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1060 93),(R Z5617 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2171,(R Z7007 u116 116),Z2171,Z2171⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),Z4984,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5755 u107 107),Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z7300,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R Z569 u28 28),Z5245,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7627,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z804,(R Z5454 u102 102),Z804,Z804⟩,⟨(R Z1921 u102 102),Z6788,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2821 u102 102),(R Z7821 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z5634,Z1112,Z1112⟩,⟨Z2210,Z7148,Z2210,Z2210⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z5014,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1438 84),Z5773,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2441,Z7439,Z2441,Z2441⟩,Z3609⟩,⟨⟨Z653,Z5272,Z653,Z653⟩,⟨(R Z1763 u102 102),Z5848,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2635,Z7729,Z2635,Z2635⟩,Z3866⟩,⟨⟨Z864,Z5472,Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z6839 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,(R Z7849 u116 116),Z2859,Z2859⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4894 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5650,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z7211,Z2254,Z2254⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5043,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1579 u29 29),(R Z5792 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7463,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R Z704 u94 94),Z5288,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1821 36),Z5866,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2668,(R (R Z7764 u28 28) u116 116),Z2668,Z2668⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z928,Z5495,Z928,Z928⟩,⟨(R u36 Z2035 36),Z6858,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2897,(R Z4780 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4835 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),(R Z5605 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),Z4936,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1227 84),(R Z5738 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7273,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5218,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5813 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R Z7550 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z758,Z5311,Z758,Z758⟩,⟨(R u36 Z1842 36),Z6753,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2761,(R Z7801 u116 116),Z2761,Z2761⟩,Z4430⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4864 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5621 u107 107),Z1076,Z1076⟩,⟨Z2180,(R Z7025 u116 116),Z2180,Z2180⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),Z4988,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1390 u89 89),(R Z5759 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2401,Z7378,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R Z620 u29 29),(R Z5260 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u36 Z1713 36),Z5831,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7668,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3827⟩,⟨⟨Z808,(R Z5460 u102 102),Z808,Z808⟩,⟨Z1928,Z6802,Z1928,Z1928⟩,⟨Z2830,Z7827,Z2830,Z2830⟩,Z4626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),Z5638,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,(R Z7156 u116 116),Z2242,Z2242⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z368 71),Z5019,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5777,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R Z7444 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3620⟩,⟨⟨(R u30 Z666 30),Z5276,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1770 36),Z5852,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2655,(R Z7743 u28 28),Z2655,Z2655⟩,Z3881⟩,⟨⟨(R u90 (R u84 Z892 84) 90),(R Z5476 u107 107),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u7 Z1997 7),(R Z6844 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2864,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4900 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5711 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z7246 u116 116),Z2258,Z2258⟩,Z3326⟩,⟨⟨Z462,Z5047,Z462,Z462⟩,⟨(R u93 Z1583 93),(R Z5796 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2485,Z7469,Z2485,Z2485⟩,Z3715⟩,⟨⟨(R u7 Z714 7),Z5292,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1825 36),Z5872,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2674 36),Z7777,(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5499,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2044,Z6863,Z2044,Z2044⟩,Z2907,(R Z4800 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4852 u76 76) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5609,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2131 u107 107),Z6925,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5743 u102 102),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2334,Z7278,Z2334,Z2334⟩,Z3428⟩,⟨⟨Z548,(R Z5236 u102 102),Z548,Z548⟩,⟨(R u1 Z1672 1),Z5817,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7586 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨Z777,(R Z5434 u107 107),Z777,Z777⟩,⟨Z1879,Z6759,Z1879,Z1879⟩,⟨(R Z2770 u125 125),(R Z7810 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4868 u76 76) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5625,Z1082,Z1082⟩,⟨(R Z2187 u122 122),Z7049,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R (R Z5003 u102 102) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5764,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2412,Z7404,Z2412,Z2412⟩,Z3521⟩,⟨⟨Z629,(R Z5264 u102 102),Z629,Z629⟩,⟨(R u36 Z1726 36),Z5835,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7708,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3835⟩,⟨⟨(R u1 Z817 1),(R Z5464 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6811,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2851,Z7834,Z2851,Z2851⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4886 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5642,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,(R Z7170 u116 116),Z2246,Z2246⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5026 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5781,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,(R Z7449 u28 28),Z2454,Z2454⟩,Z3653⟩,⟨⟨Z685,(R Z5280 u107 107),Z685,Z685⟩,⟨Z1803,Z5856,Z1803,Z1803⟩,⟨Z2659,(R Z7750 u28 28),Z2659,Z2659⟩,Z3885⟩,⟨⟨(R u90 (R u84 Z901 84) 90),(R Z5480 u107 107),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u71 Z2013 71),Z6848,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2873,(R Z4771 u76 76)⟩⟩,⟨⟨⟨Z267,Z4922,Z267,Z267⟩,⟨Z1197,(R Z5716 u102 102),Z1197,Z1197⟩,⟨(R u36 Z2262 36),(R Z7252 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3351⟩,⟨⟨(R u90 Z485 90),Z5052,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u93 Z1591 93),(R Z5800 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2493,Z7479,Z2493,Z2493⟩,Z3721⟩,⟨⟨(R u7 Z722 7),Z5297,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1829 36),Z6726,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2683 36),Z7781,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4104⟩,⟨⟨(R u84 Z948 84),Z5504,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6867 u116 116),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R (R Z2925 u116 116) u128 128),(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4856 u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1051 93),Z5613,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6990 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z328 71),(R Z4980 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5750 u102 102),Z1341,Z1341⟩,⟨(R Z2345 u125 125),Z7287,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨Z555,Z5241,Z555,Z555⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z7610 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨Z788,Z5439,Z788,Z788⟩,⟨Z1909,Z6772,Z1909,Z1909⟩,⟨(R u126 Z2807 126),(R Z7817 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4573⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4872 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1093 30),Z5630,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2198,Z7078,Z2198,Z2198⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z5009 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1429 84),Z5768,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2430,(R Z7421 u116 116),Z2430,Z2430⟩,Z3550⟩,⟨⟨(R u93 Z641 93),(R Z5268 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5841,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2629,(R Z7716 u116 116),Z2629,Z2629⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5468,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z6822,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,(R Z7844 u116 116),Z2855,Z2855⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4890 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),Z5646,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2250 36),Z7198,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3255⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,Z5787,Z1571,Z1571⟩,⟨Z2472,Z7454,Z2472,Z2472⟩,Z3672⟩,⟨⟨(R Z699 u94 94),(R Z5284 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5860,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2663 u116 116),(R Z7759 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u84 Z906 84),Z5487,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2021 71),(R Z6854 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2877,(R Z4776 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4928 u107 107),Z287,Z287⟩,⟨(R u84 Z1213 84),(R (R Z5722 u102 102) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7263 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3372⟩,⟨⟨Z499,Z5056,Z499,Z499⟩,⟨Z1604,(R Z5805 u107 107),Z1604,Z1604⟩,⟨(R Z2503 u128 128),(R Z7484 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3737⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1833 36),Z6733,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7789 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4246⟩,⟨⟨(R u84 Z997 84),Z5508,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2081 u100 100),Z6874,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4827 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4832 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5602 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),(R Z6881 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z298 u102 102),Z4933,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1221 84),(R Z5731 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z7269,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z515,Z5214,Z515,Z515⟩,⟨Z1640,(R Z5810 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z7542,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩,⟨⟨(R u71 Z746 71),Z5308,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1838 36),Z6744,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2749,Z7798,Z2749,Z2749⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4861 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1064 93),(R Z5618 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2173,Z7009,Z2173,Z2173⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z333 71),Z4985,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,(R Z5756 u107 107),Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R Z7351 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3493⟩,⟨⟨(R Z570 u28 28),Z5246,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7628 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R Z805 u76 76),(R (R Z5455 u102 102) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1922 u102 102),Z6789,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2825,Z7823,Z2825,Z2825⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4877 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5635,Z1114,Z1114⟩,⟨Z2212,Z7153,Z2212,Z2212⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z365 71),Z5015,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1487 93),Z5774,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2443,Z7440,Z2443,Z2443⟩,Z3610⟩,⟨⟨Z654,Z5273,Z654,Z654⟩,⟨(R (R Z1764 u100 100) u102 102),Z5849,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2637,(R Z7732 u116 116),Z2637,Z2637⟩,Z3868⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5473 u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z7850,Z2860,Z2860⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5651,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,(R Z7217 u28 28),Z2255,Z2255⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z436 u89 89),Z5044,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 Z1580 93),(R Z5793 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2481,Z7464,Z2481,Z2481⟩,Z3710⟩,⟨⟨(R u7 Z707 7),Z5289,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1822 36),Z5868,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2669 36),Z7769,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4018 u76 76)⟩,⟨⟨Z932,Z5496,Z932,Z932⟩,⟨(R u36 Z2036 36),Z6859,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R Z2899 u54 54) u64 64),(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4836 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5606 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6912,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R Z5740 u102 102),Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),Z7274,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5219,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5814 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2538 121),Z7561,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨Z770,Z5312,Z770,Z770⟩,⟨(R u36 Z1843 36),(R Z6754 u28 28),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2766 u125 125),Z7804,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4865 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5622 u107 107),Z1077,Z1077⟩,⟨(R Z2183 u122 122),(R Z7032 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z337 7),Z4989,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u89 89),(R Z5760 u107 107),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2402,(R Z7381 u116 116),Z2402,Z2402⟩,Z3506⟩,⟨⟨Z621,(R Z5261 u102 102),Z621,Z621⟩,⟨(R u36 Z1715 36),Z5832,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7693 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3829⟩,⟨⟨(R Z809 u76 76),(R Z5461 u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,(R Z6804 u116 116),Z1931,Z1931⟩,⟨Z2836,(R Z7828 u116 116),Z2836,Z2836⟩,Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),Z5639,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z7163,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R u71 Z369 71),(R Z5022 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5778,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2451,(R Z7445 u28 28),Z2451,Z2451⟩,Z3644⟩,⟨⟨Z679,(R Z5277 u107 107),Z679,Z679⟩,⟨(R u36 Z1771 36),Z5853,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2656,(R Z7744 u28 28),Z2656,Z2656⟩,Z3882⟩,⟨⟨(R u84 Z894 84),(R Z5477 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2007 71),(R Z6845 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2865,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4901 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5712 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),(R Z7248 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3335⟩,⟨⟨(R u90 Z472 90),Z5048,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1588,(R Z5797 u107 107),Z1588,Z1588⟩,⟨Z2487,Z7470,Z2487,Z2487⟩,Z3716⟩,⟨⟨(R u7 Z716 7),Z5293,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1826 36),Z6723,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2677,Z7778,Z2677,Z2677⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z942 u20 20),Z5500,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z2047 36),Z6864,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2908,(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4853 u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5610,Z1023,Z1023⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),Z4962,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5745 u102 102),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2336,(R Z7281 u116 116),Z2336,Z2336⟩,Z3437⟩,⟨⟨Z550,Z5237,Z550,Z550⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨Z779,Z5435,Z779,Z779⟩,⟨Z1894,Z6760,Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z7812,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4869 u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1084 30),Z5626,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2188 u122 122),(R Z7051 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z5006 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),Z5765,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2413,Z7407,Z2413,Z2413⟩,Z3545⟩,⟨⟨(R u93 Z631 93),(R Z5265 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,Z5836,Z1729,Z1729⟩,⟨Z2613,(R Z7710 u116 116),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R u1 Z819 1),Z5465,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6813,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,(R Z7835 u116 116),Z2852,Z2852⟩,Z4658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5643,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2247 36),(R Z7172 u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z5027 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),Z5784,(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2459,(R Z7450 u28 28),Z2459,Z2459⟩,Z3656⟩,⟨⟨Z689,(R Z5281 u107 107),Z689,Z689⟩,⟨(R (R Z1813 u100 100) u107 107),Z5857,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2660 u116 116),(R Z7751 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u84 Z903 84),Z5482,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),Z6849,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2874,(R (R Z4773 u76 76) u102 102)⟩⟩,⟨⟨⟨Z268,Z4924,Z268,Z268⟩,⟨Z1198,(R (R Z5719 u102 102) u107 107),Z1198,Z1198⟩,⟨Z2280,(R Z7253 u28 28),Z2280,Z2280⟩,Z3352⟩,⟨⟨(R u90 Z486 90),Z5053,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1592 93),(R Z5801 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2495,(R Z7481 u116 116),Z2495,Z2495⟩,Z3722⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1830 36),Z6727,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2719,(R Z7785 u116 116),Z2719,Z2719⟩,(R Z4210 u102 102)⟩,⟨⟨(R u84 Z950 84),Z5505,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6868,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R (R Z2926 u116 116) u128 128),(R Z4809 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4857 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z5614,Z1053,Z1053⟩,⟨(R Z2160 u58 58),(R Z6992 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z329 71),Z4981,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R Z5752 u102 102),Z1355,Z1355⟩,⟨(R Z2346 u125 125),(R Z7288 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3446⟩,⟨⟨Z557,Z5242,Z557,Z557⟩,⟨(R u65 Z1698 65),Z5822,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7613,Z2560,Z2560⟩,Z3801⟩,⟨⟨Z794,Z5440,Z794,Z794⟩,⟨Z1914,(R Z6783 u28 28),Z1914,Z1914⟩,⟨(R u126 Z2809 126),Z7818,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4575⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4873 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5631,Z1105,Z1105⟩,⟨Z2207,(R Z7080 u116 116),Z2207,Z2207⟩,Z3107⟩,⟨⟨(R u71 Z361 71),(R Z5010 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5770,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2431,Z7427,Z2431,Z2431⟩,Z3572⟩,⟨⟨(R u93 Z644 93),Z5269,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5842,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2632,Z7723,Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u65 Z849 65),Z5469,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z6832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,Z7845,Z2856,Z2856⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4891 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1149 7),Z5647,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2251 36),Z7199,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3256⟩,⟨⟨(R u65 Z422 65),Z5038,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1572,Z5788,Z1572,Z1572⟩,⟨(R (R Z2475 u46 46) u64 64),Z7456,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R Z701 u94 94),Z5285,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1817 u107 107),Z5861,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u116 116),(R Z7760 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u90 Z907 90),Z5488,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2022 71),Z6855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2884,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z294,Z4929,Z294,Z294⟩,⟨(R u84 Z1215 84),(R (R Z5723 u102 102) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7265,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3373⟩,⟨⟨Z500,Z5209,Z500,Z500⟩,⟨Z1606,(R Z5806 u107 107),Z1606,Z1606⟩,⟨(R Z2504 u128 128),(R Z7486 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3738⟩,⟨⟨(R u71 Z739 71),Z5302,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1834 36),(R Z6738 u28 28),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7791,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u84 Z998 84),(R Z5598 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6875,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u57 Z2939 57),(R Z4828 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4833 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5603 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2100 57),(R Z6883 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1225 84),(R Z5736 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7270 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z519,Z5215,Z519,Z519⟩,⟨Z1649,(R Z5811 u107 107),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z7547,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨(R u71 Z748 71),Z5309,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1839 36),Z6745,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2755,Z7799,Z2755,Z2755⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4862 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1067 93),(R Z5619 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2175,Z7017,Z2175,Z2175⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,Z4986,Z334,Z334⟩,⟨(R Z1388 u89 89),(R Z5757 u107 107),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u126 Z2390 126),(R Z7354 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩,⟨⟨(R Z572 u28 28),(R Z5258 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1706,Z5827,Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7632 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R Z806 u76 76),(R Z5458 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1923,Z6790,Z1923,Z1923⟩,⟨Z2826,Z7824,Z2826,Z2826⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4879 u76 76),Z88,Z88⟩,⟨Z1115,Z5636,Z1115,Z1115⟩,⟨Z2213,Z7154,Z2213,Z2213⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5017,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5775,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R Z7442 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3611⟩,⟨⟨Z657,Z5274,Z657,Z657⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨Z2651,(R Z7737 u28 28),Z2651,Z2651⟩,Z3875⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5474 u107 107),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,(R Z7851 u116 116),Z2862,Z2862⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4896 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5652,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),Z7224,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z440,Z5045,Z440,Z440⟩,⟨(R u93 Z1581 93),(R Z5794 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,Z7465,Z2482,Z2482⟩,Z3712⟩,⟨⟨(R u7 Z710 7),Z5290,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1823 36),Z5869,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2671,Z7772,Z2671,Z2671⟩,(R Z4022 u76 76)⟩,⟨⟨Z935,Z5497,Z935,Z935⟩,⟨(R u36 Z2041 36),Z6860,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z2900 u54 54) u64 64),(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4837 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5607 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2126 121),Z6913,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4956,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R Z5741 u102 102),Z1232,Z1232⟩,⟨Z2323,Z7275,Z2323,Z2323⟩,Z3422⟩,⟨⟨(R Z545 u107 107),Z5220,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5815 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z7562 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z771,(R Z5432 u102 102),Z771,Z771⟩,⟨(R u36 Z1844 36),Z6756,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2767 u125 125),Z7808,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4866 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5623 u107 107),Z1079,Z1079⟩,⟨(R Z2185 u122 122),(R Z7036 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),Z4990,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u89 89),Z5761,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2404,Z7392,Z2404,Z2404⟩,Z3517⟩,⟨⟨(R Z625 u29 29),(R Z5262 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u36 Z1723 36),Z5833,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7698,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3830⟩,⟨⟨(R Z810 u76 76),(R Z5462 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,⟨Z2838,(R Z7830 u116 116),Z2838,Z2838⟩,Z4634⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),Z5640,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2244 36),(R Z7165 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3230⟩,⟨⟨(R u71 Z370 71),(R Z5023 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5779,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),(R Z7446 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3651⟩,⟨⟨Z680,(R Z5278 u107 107),Z680,Z680⟩,⟨(R u36 Z1773 36),Z5854,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,(R (R Z7746 u28 28) u116 116),Z2657,Z2657⟩,Z3883⟩,⟨⟨Z897,(R Z5478 u107 107),Z897,Z897⟩,⟨(R u71 Z2010 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2868,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4902 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5714 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),(R Z7249 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3337⟩,⟨⟨(R u90 Z476 90),Z5049,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1589,(R Z5798 u107 107),Z1589,Z1589⟩,⟨Z2489,Z7471,Z2489,Z2489⟩,Z3718⟩,⟨⟨(R u7 Z719 7),Z5294,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1827 36),Z6724,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2678 36),Z7779,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u84 Z944 84),Z5502,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2064,Z6865,Z2064,Z2064⟩,Z2914,(R (R Z4804 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4854 u76 76) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z5611,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2145,Z6942,Z2145,Z2145⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z326 71),Z4964,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5748 u102 102),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),Z7283,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3439⟩,⟨⟨Z551,(R Z5238 u107 107),Z551,Z551⟩,⟨(R u65 Z1692 65),Z5819,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨Z780,Z5436,Z780,Z780⟩,⟨Z1897,Z6761,Z1897,Z1897⟩,⟨(R u126 Z2800 126),(R Z7813 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4870 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1087 30),Z5628,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2194,(R Z7072 u28 28),Z2194,Z2194⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z5007 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1425 84),Z5766,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2426,(R Z7413 u28 28),Z2426,Z2426⟩,Z3546⟩,⟨⟨Z632,(R Z5266 u102 102),Z632,Z632⟩,⟨Z1746,Z5837,Z1746,Z1746⟩,⟨Z2620,Z7713,Z2620,Z2620⟩,Z3858⟩,⟨⟨(R u1 Z823 1),Z5466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6815,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2853,Z7837,Z2853,Z2853⟩,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4888 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5644,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z7192 u28 28),Z2248,Z2248⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),Z5034,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨Z2461,(R (R Z7451 u28 28) u116 116),Z2461,Z2461⟩,Z3658⟩,⟨⟨Z691,(R Z5282 u107 107),Z691,Z691⟩,⟨(R Z1814 u100 100),Z5858,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2661 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5484,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u71 Z2018 71),Z6852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2875,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4926 u102 102),Z269,Z269⟩,⟨(R Z1203 u20 20),(R (R Z5720 u102 102) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7254 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3353⟩,⟨⟨(R Z488 u76 76),Z5054,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1594 93),(R Z5803 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2498,Z7482,Z2498,Z2498⟩,Z3733⟩,⟨⟨(R u7 Z725 7),Z5299,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1831 36),(R Z6729 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z7787,Z2735,Z2735⟩,(R Z4218 u107 107)⟩,⟨⟨(R u84 Z952 84),Z5506,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6869,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z2928 u128 128),(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4858 u76 76) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),Z5615,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6993 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z330 71),(R Z4982 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5753 u107 107),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z7290 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩,⟨⟨Z561,Z5243,Z561,Z561⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7614,Z2576,Z2576⟩,Z3803⟩,⟨⟨Z799,Z5441,Z799,Z799⟩,⟨(R Z1919 u102 102),Z6785,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2813 126),Z7819,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4874 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z5632,Z1106,Z1106⟩,⟨Z2208,(R Z7133 u28 28),Z2208,Z2208⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z5011 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1433 90),Z5771,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2435,Z7435,Z2435,Z2435⟩,Z3598⟩,⟨⟨Z647,Z5270,Z647,Z647⟩,⟨(R (R Z1761 u100 100) u102 102),Z5845,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2633,Z7727,Z2633,Z2633⟩,Z3862⟩,⟨⟨(R u65 Z856 65),Z5470,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z6835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,(R Z7846 u116 116),Z2857,Z2857⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4892 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1158 71),Z5648,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,(R Z7200 u116 116),Z2252,Z2252⟩,Z3257⟩,⟨⟨(R u65 Z424 65),Z5040,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u29 29),(R Z5790 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7460,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R Z702 u94 94),Z5286,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1819 36),Z5862,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2665,(R (R Z7761 u28 28) u116 116),Z2665,Z2665⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u90 Z908 90),Z5492,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2023 71),Z6856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2885,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4930,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1217,(R (R Z5724 u102 102) u107 107),Z1217,Z1217⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7266,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3375⟩,⟨⟨Z503,(R Z5211 u102 102),Z503,Z503⟩,⟨Z1614,(R Z5807 u107 107),Z1614,Z1614⟩,⟨(R Z2505 u128 128),(R Z7488 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3739⟩,⟨⟨(R u71 Z740 71),Z5304,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1835 36),Z6740,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7792 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4338⟩,⟨⟨(R u84 Z999 84),(R (R Z5599 u102 102) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,(R Z6876 u116 116),Z2083,Z2083⟩,(R u57 Z2940 57),(R (R Z4829 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25004 ok25004)
