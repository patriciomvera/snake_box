import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s12386 : Store4 := (node (node (node (node (node (lf 155653) (lf 1744981) (lf 3391845) (lf 1117009263874179136)) (node (lf 10134659219) (lf 123710025179297) (lf 117659287601196) (lf 137998104920076)) (node (lf 1384584) (lf 137454793089250) (lf 136353804124246) (lf 1130525566756962392)) (node (lf 98531217821735768226848774) (lf 136905708437720) (lf 92367432974376) (lf 98531217821735768226848774))) (node (node (lf 2483200005) (lf 122609976533143) (lf 3482023) (lf 1026932871938129996)) (node (lf 1237015) (lf 1603338648727339044) (lf 128654940913716) (lf 1130512368456482842)) (node (lf 62125695672337) (lf 61030076833871) (lf 131956831289446) (lf 8191020978444014092300)) (node (lf 99135754527527676485877828) (lf 3482023) (lf 1035922479140896812) (lf 99135754527527676485877828))) (node (node (lf 1122436) (lf 123159866687700) (lf 3506559) (lf 1080980467258097748)) (node (lf 2214846491) (lf 128108608643271) (lf 15435874368) (lf 16844668966)) (node (lf 8120606761) (lf 1666396739890462770) (lf 954848888547246108) (lf 8120606761)) (node (lf 44535388921925) (lf 3162407) (lf 9150666019036560490540) (lf 44535388921925))) (node (node (lf 253963) (lf 630813) (lf 11274879016) (lf 1130480481410842632)) (node (lf 15168061603) (lf 132506789404901) (lf 116561923440716) (lf 138002265882672)) (node (lf 55530505183301) (lf 2007221) (lf 8855211866882985787432) (lf 55530505183301)) (node (lf 53331750395977) (lf 3162439) (lf 1008905279020679220) (lf 53331750395977)))) (node (node (node (lf 548875) (lf 1098997070630109332) (lf 3424615) (lf 117656200593472)) (node (lf 14161207443) (lf 7181475939) (lf 136350985551916) (lf 1130525561656688652)) (node (lf 58827831861283) (lf 15906726093) (lf 15435874394) (lf 5534689831825006821388)) (node (lf 15436669122) (lf 16779215084) (lf 1053934678895706152) (lf 15436669122))) (node (node (lf 13221601413) (lf 1777753) (lf 3375481) (lf 9150666036628746534988)) (node (lf 10256777031044682629126) (lf 1099008067021611234) (lf 524346) (lf 137999447015456)) (node (lf 1466419) (lf 62129856913457) (lf 136355146301546) (lf 8191327227616722354196)) (node (lf 58829979623499) (lf 3260681) (lf 1035922479141044268) (lf 58829979623499))) (node (node (lf 106507) (lf 6376087579) (lf 1053968763756265479) (lf 1080987063388209242)) (node (lf 6375596059) (lf 1908841) (lf 1032256) (lf 138002265882662)) (node (lf 4362477601) (lf 2023651) (lf 1008892084881145884) (lf 4362477601)) (node (lf 1062963875027697860) (lf 3309863) (lf 918833285130879028) (lf 1062963875027697860))) (node (node (lf 1140957193) (lf 69825498701911) (lf 123156577386536) (lf 137997836435464)) (node (lf 10847144904496058220550) (lf 136904835915945) (lf 14227816532) (lf 16845226032)) (node (lf 125907840311491) (lf 8523800679) (lf 7822230227550390878248) (lf 125907840311491)) (node (lf 101553310987325458780586000) (lf 3408201) (lf 112156226453562) (lf 101553310987325458780586000)))) (node (node (node (lf 1335429) (lf 48934106488855) (lf 3441003) (lf 1053968763756265536)) (node (lf 117110136283283) (lf 15369789635) (lf 12080185396) (lf 137998775959574)) (node (lf 26941055131685) (lf 16175177901) (lf 125359358771296) (lf 666609713215078412)) (node (lf 48933166964805) (lf 210015244632158) (lf 8855491090059883266088) (lf 48933166964805))) (node (node (lf 319495) (lf 53332287332425) (lf 3187075) (lf 1053958868151517268)) (node (lf 32437673631771) (lf 61029942616135) (lf 1032250) (lf 137999447605280)) (node (lf 1466515) (lf 1657386792259289136) (lf 16644030584) (lf 1466515)) (node (lf 99740291233317385788735498) (lf 3211535) (lf 8486511174787770613804) (lf 99740291233317385788735498))) (node (node (lf 42334217805837) (lf 745557) (lf 116558702215196) (lf 1080990361923141722)) (node (lf 10625756967207516225552) (lf 62129454243913) (lf 737352) (lf 16845226022)) (node (lf 13356277955) (lf 2056371) (lf 8855473069064303984668) (lf 13356277955)) (node (lf 5436465223) (lf 3178801) (lf 1035926877187342388) (lf 5436465223))) (node (node (lf 2214731785) (lf 15034212566) (lf 131952670539816) (lf 1130531058946473992)) (node (lf 2751782949) (lf 136905372803241) (lf 131955623329876) (lf 1130525565549002822)) (node (lf 125907840311429) (lf 16712130775) (lf 810740300359565352) (lf 125907840311429)) (node (lf 131956429430988) (lf 3178833) (lf 1053968763756265530) (lf 131956429430988)))) (node (node (node (lf 1597603) (lf 122610110881991) (lf 3375473) (lf 128649974726728)) (node (lf 117110136283269) (lf 15772442819) (lf 12080332852) (lf 137999044345882)) (node (lf 15839109260) (lf 62129856929895) (lf 15033417824) (lf 7305577262904345001996)) (node (lf 48933703852101) (lf 3285391) (lf 1035922479140782124) (lf 48933703852101))) (node (node (lf 9740061023700435124228) (lf 123709622509781) (lf 3383707) (lf 8855473099850629562452)) (node (lf 1269906) (lf 61029808365607) (lf 14362001472) (lf 138001997414436)) (node (lf 134152566751380) (lf 16175169744) (lf 8264952078723155656732) (lf 134152566751380)) (node (lf 15705145547) (lf 3277079) (lf 1035922480751755308) (lf 15705145547))) (node (node (lf 112160656171140) (lf 794701) (lf 136349911810076) (lf 131949851967578)) (node (lf 1835169) (lf 66527500738601) (lf 15704342600) (lf 138002668585002)) (node (lf 13624729795) (lf 9224480056518695862450) (lf 7822194198753371848744) (lf 13624729795)) (node (lf 6375989319) (lf 3391797) (lf 1080962874132201524) (lf 6375989319))) (node (node (lf 5436088337) (lf 1843297) (lf 11543248940) (lf 1130488178260787212)) (node (lf 57727649128487) (lf 61030076604459) (lf 123159664394326) (lf 1130525565817438282)) (node (lf 1630279) (lf 2023639) (lf 918826688061112360) (lf 1630279)) (node (lf 14430150867) (lf 3211615) (lf 131949851967546) (lf 14430150867))))) (node (node (node (node (lf 286725) (lf 5973385299) (lf 3424613) (lf 1035945568885194816)) (node (lf 10403094675) (lf 123710025113761) (lf 11543461932) (lf 1130512367516958732)) (node (lf 1900713) (lf 137454725906634) (lf 14362329174) (lf 138003205701720)) (node (lf 98531217821735768159698950) (lf 1121531563521933528) (lf 9150503887250951602216) (lf 98531217821735768159698950))) (node (node (lf 9463472261) (lf 9076798002144061571270) (lf 3359091) (lf 1053954470105006156)) (node (lf 1252017190627065862) (lf 1603336999258325028) (lf 131953475846196) (lf 1130514567479771162)) (node (lf 11215908654132547092496) (lf 69826438324303) (lf 136354877866086) (lf 8559955859918876213260)) (node (lf 99135754491495030974873608) (lf 3383707) (lf 1116987273641525292) (lf 99135754491495030974873608))) (node (node (lf 11275411588) (lf 136354476007638) (lf 774711497837576199) (lf 9150621006130030886998)) (node (lf 2214846487) (lf 135805324288199) (lf 15704342592) (lf 16844718118)) (node (lf 8120705065) (lf 2056437) (lf 918820091930968092) (lf 8120705065)) (node (lf 114912724082885) (lf 3211559) (lf 1080958477025542188) (lf 114912724082885))) (node (node (lf 253959) (lf 1826911) (lf 116559507521576) (lf 1130488177992351752)) (node (lf 55528894341157) (lf 136904835916005) (lf 117661435084876) (lf 138002668585008)) (node (lf 55531042054213) (lf 8523817079) (lf 9150359772062875484200) (lf 55531042054213)) (node (lf 62127843418185) (lf 3227975) (lf 9150593965840568942644) (lf 62127843418185)))) (node (node (node (lf 286739) (lf 1098995421161226388) (lf 3457383) (lf 123151745499200)) (node (lf 1220629) (lf 7181492323) (lf 11543756844) (lf 137998105427980)) (node (lf 10994520700901422022666) (lf 15906726061) (lf 16107044954) (lf 5682263784414951669772)) (node (lf 126458200121538) (lf 1720444884563640414) (lf 92367433187368) (lf 126458200121538))) (node (node (lf 13221666949) (lf 53332287348809) (lf 3408249) (lf 1008922871206723668)) (node (lf 14429642899) (lf 1099008066820260036) (lf 15435874362) (lf 137999447097376)) (node (lf 3959857203) (lf 62129856716849) (lf 15704506474) (lf 7969930297422576746566)) (node (lf 58829979639883) (lf 3293449) (lf 1053936877918961708) (lf 58829979639883))) (node (node (lf 221195) (lf 6107521051) (lf 1080992560946429959) (lf 123153758814298)) (node (lf 6375596055) (lf 62129454243941) (lf 13690830920) (lf 138002668584998)) (node (lf 1597507) (lf 2023635) (lf 1026906483659063324) (lf 1597507)) (node (lf 1062963875027697804) (lf 3326247) (lf 954862082686713908) (lf 1062963875027697804))) (node (node (lf 2214731789) (lf 69825364451415) (lf 125355600674856) (lf 137997836484616)) (node (lf 1324114368224616454) (lf 136905372803301) (lf 123159530176596) (lf 138001863524420)) (node (lf 125908377182403) (lf 8523800663) (lf 8264952085320225423400) (lf 125908377182403)) (node (lf 101553901283135817486237712) (lf 3457353) (lf 1008918473160097850) (lf 101553901283135817486237712)))) (node (node (node (lf 1597573) (lf 52232641372183) (lf 3244399) (lf 136347898544192)) (node (lf 99516339626117) (lf 15369789603) (lf 112162266251316) (lf 1130517865746268182)) (node (lf 26941055131661) (lf 15906676941) (lf 126458870415456) (lf 666609713483513868)) (node (lf 48933703852103) (lf 3187075) (lf 1080956278002286632) (lf 48933703852103))) (node (node (lf 581639) (lf 66526963769429) (lf 3219847) (lf 1080980466318393428)) (node (lf 50031738724379) (lf 61029942616103) (lf 589888) (lf 16844636196)) (node (lf 3557072917) (lf 132507057856721) (lf 6346436651858344083484) (lf 3557072917)) (node (lf 129206375243971) (lf 3244303) (lf 8634112148975479734316) (lf 129206375243971))) (node (node (lf 81000834017446539126980612) (lf 745549) (lf 10469720092) (lf 1080992560946430042)) (node (lf 1319068) (lf 66527500755017) (lf 15033172040) (lf 16844718122)) (node (lf 13624713411) (lf 1859795) (lf 1035913684658733084) (lf 13624713411)) (node (lf 7449747535) (lf 3211569) (lf 1080962874132135988) (lf 7449747535))) (node (node (lf 3288473609) (lf 1835231) (lf 136350717116456) (lf 137997836992520)) (node (lf 22542605918217) (lf 1117024664621465828) (lf 136353669906516) (lf 138001997742150)) (node (lf 125908377182341) (lf 2040055) (lf 92365017006120) (lf 125908377182341)) (node (lf 16107839692) (lf 3244369) (lf 1080990361923141690) (lf 16107839692)))) (node (node (node (lf 106663500726404) (lf 122610110881943) (lf 3408241) (lf 1117015860944044104)) (node (lf 810733704834072708) (lf 15772442787) (lf 123157382692916) (lf 137999044362266)) (node (lf 15839109260) (lf 69826572574827) (lf 131956697071716) (lf 7453151215494289850380)) (node (lf 44535120437257) (lf 3318163) (lf 94566456180780) (lf 44535120437257))) (node (node (lf 79791760605864921497911300) (lf 136903762043093) (lf 3408255) (lf 1035944470984310868)) (node (lf 88521223397517) (lf 65428391780391) (lf 737344) (lf 138002265882660)) (node (lf 16510238870) (lf 132506990739664) (lf 85767947288604) (lf 16510238870)) (node (lf 128656552321218) (lf 3293463) (lf 8855491092258906521644) (lf 128656552321218))) (node (node (lf 112161729912964) (lf 794653) (lf 94569274638376) (lf 9150666047623862812768)) (node (lf 2617548835) (lf 66528037642313) (lf 16107044936) (lf 138003608223786)) (node (lf 14161600707) (lf 2040053) (lf 774711500924616744) (lf 14161600707)) (node (lf 7449731143) (lf 3473717) (lf 9150503893848021368884) (lf 7449731143))) (node (node (lf 5436219409) (lf 53332690018385) (lf 11543314476) (lf 1130491476795719692)) (node (lf 2751782921) (lf 1630363545429098570) (lf 126458199326806) (lf 138002266177610)) (node (lf 56630687899719) (lf 2039929) (lf 954855485616947240) (lf 56630687899719)) (node (lf 14295916739) (lf 3318163) (lf 117653516124224) (lf 14295916739))))) (node (node (node (node (lf 548869) (lf 117112149942421) (lf 3457381) (lf 1053959967663112256)) (node (lf 10403111059) (lf 123709622460577) (lf 125355869110316) (lf 1130514566540247052)) (node (lf 15570641032) (lf 16175177963) (lf 15033172058) (lf 138003608354910)) (node (lf 127008023044291) (lf 2056427) (lf 9150539916047970631720) (lf 127008023044291))) (node (node (lf 10000343173) (lf 9076798002144061571222) (lf 3391859) (lf 8634085144969901506636)) (node (lf 1252047976952643590) (lf 1603338648727093284) (lf 136351522422836) (lf 1130517866014703642)) (node (lf 11216124835161333661736) (lf 13503521126143666995278) (lf 15436071014) (lf 666609718046916620)) (node (lf 99135754527527676485877768) (lf 3178761) (lf 8486466138791496826924) (lf 99135754527527676485877768))) (node (node (lf 11275411588) (lf 136354476007636) (lf 774711497837576203) (lf 1026943867054456922)) (node (lf 6375612447) (lf 135255501365474) (lf 16107044928) (lf 138001863180326)) (node (lf 32439015923739) (lf 2007267) (lf 954848888949997596) (lf 32439015923739)) (node (lf 114912724082829) (lf 3227943) (lf 1116987274044571692) (lf 114912724082829))) (node (node (lf 647199) (lf 53332690034775) (lf 117659019165736) (lf 1130491476527284232)) (node (lf 88253503491431971867082756) (lf 128108608659625) (lf 136353133035596) (lf 138003205521456)) (node (lf 55531042086981) (lf 8121147495) (lf 774711503340535848) (lf 55531042086981)) (node (lf 62128917192781) (lf 3293511) (lf 1116991672091082804) (lf 62128917192781)))) (node (node (node (lf 548899) (lf 1098997070629994644) (lf 3359083) (lf 136347495645248)) (node (lf 46732801187861) (lf 15504023779) (lf 12080070708) (lf 1130488178797658132)) (node (lf 10994736873683535806474) (lf 16175177957) (lf 16643981402) (lf 5903624713299868942348)) (node (lf 15436792007) (lf 210015244697710) (lf 9150593959243499175976) (lf 15436792007))) (node (node (lf 73735) (lf 66526963769431) (lf 3449251) (lf 1026937269984641108)) (node (lf 14362534034) (lf 1099008067021611204) (lf 16107044922) (lf 1130512368859136032)) (node (lf 1482931) (lf 1657386792662138960) (lf 136355548954736) (lf 1482931)) (node (lf 99740291179273090748661770) (lf 3195149) (lf 1116987273641672748) (lf 99740291179273090748661770))) (node (node (lf 352267) (lf 52232909840411) (lf 98966515908636) (lf 1053967664244621402)) (node (lf 53328528793629) (lf 57731273498697) (lf 14227767368) (lf 138003205521446)) (node (lf 4765294659) (lf 2056419) (lf 1116978477548650524) (lf 4765294659)) (node (lf 1062963875027648652) (lf 3162411) (lf 963869282075672628) (lf 1062963875027648652))) (node (node (lf 3288473613) (lf 105784551419033653416149022) (lf 126455112319016) (lf 1130514566271811592)) (node (lf 1384489) (lf 132506789388457) (lf 125358553464916) (lf 1130514570432561222)) (node (lf 125908377247941) (lf 7986798679) (lf 8486313014205142695976) (lf 125908377247941)) (node (lf 101553901350691461298454544) (lf 3195211) (lf 123151745499194) (lf 101553901350691461298454544)))) (node (node (node (lf 1335443) (lf 103367511432038939215151174) (lf 3285391) (lf 954875276826345544)) (node (lf 117108525670533) (lf 15772475619) (lf 116560312827956) (lf 137998776516630)) (node (lf 26941055082509) (lf 15906676909) (lf 131956428636256) (lf 666609713886167052)) (node (lf 44535120453641) (lf 3219847) (lf 1116985075021316136) (lf 44535120453641))) (node (node (lf 1122313) (lf 66526426865737) (lf 3416479) (lf 8412724220483030745172)) (node (lf 50031738740763) (lf 57731273252903) (lf 13690830912) (lf 16844668964)) (node (lf 1387137825643986964) (lf 132506990739664) (lf 8486276978811053899804) (lf 1387137825643986964)) (node (lf 128656552321218) (lf 3293455) (lf 8855473077860397006892) (lf 128656552321218))) (node (node (lf 112711552966797) (lf 745501) (lf 125354795368476) (lf 1117021358502264922)) (node (lf 15033704604) (lf 62129454227529) (lf 15301640264) (lf 138001997414442)) (node (lf 14161584323) (lf 1859763) (lf 774711498777133096) (lf 14161584323)) (node (lf 6375989323) (lf 3244337) (lf 1116991671687970868) (lf 6375989323))) (node (node (lf 5435957257) (lf 15034212566) (lf 11275321384) (lf 1103463281961631756)) (node (lf 3288670247) (lf 1117024664621465768) (lf 14228111444) (lf 1130517869235929162)) (node (lf 954875284410613892) (lf 16577781975) (lf 1035920280117526568) (lf 954875284410613892)) (node (lf 5839167571) (lf 3424599) (lf 126452293746746) (lf 5839167571)))) (node (node (node (lf 4630585349) (lf 119311441649815) (lf 3441009) (lf 1117024657037197384)) (node (lf 954862087519248530) (lf 1876069) (lf 125356405981236) (lf 137999044395034)) (node (lf 62125695672361) (lf 69826572574823) (lf 136354743648356) (lf 7674512144379207122956)) (node (lf 48933166948361) (lf 3416479) (lf 94564040310828) (lf 48933166948361))) (node (node (lf 9740205152083120300038) (lf 136904298930391) (lf 3441023) (lf 8855491114249139077204)) (node (lf 87971467575436) (lf 61029808136231) (lf 15033172032) (lf 138003608223780)) (node (lf 4362510377) (lf 974947) (lf 1008892084880932892) (lf 4362510377)) (node (lf 15705137346) (lf 3293473) (lf 9150638997438796218412) (lf 15705137346))) (node (node (lf 112161730035853) (lf 696397) (lf 98967321215016) (lf 8855491124144743727206)) (node (lf 2885984291) (lf 66528037642281) (lf 16643981384) (lf 16845226026)) (node (lf 15235342531) (lf 2007269) (lf 8486276985408123666472) (lf 15235342531)) (node (lf 7449862223) (lf 3359035) (lf 9150539922645040398388) (lf 7449862223))) (node (node (lf 1204243) (lf 53332690018337) (lf 112161729380396) (lf 137998104838156)) (node (lf 3288670245) (lf 1630363545429098538) (lf 128657222615126) (lf 1130525566220091472)) (node (lf 98530627489893313900199942) (lf 1693419988264484952) (lf 963862685005905960) (lf 98530627489893313900199942)) (node (lf 14295916691) (lf 3514795) (lf 963882476215304256) (lf 14295916691))))) (node (node (node (node (lf 286731) (lf 1098997070630109380) (lf 3359079) (lf 1080981565829988416)) (node (lf 12013723795) (lf 6913040483) (lf 128654404042796) (lf 1130517865075179532)) (node (lf 58827831877675) (lf 15906726117) (lf 15301640282) (lf 5460866824533992112136)) (node (lf 14362927298) (lf 2056429) (lf 1035920280117788712) (lf 14362927298))) (node (node (lf 13221568645) (lf 9076770979996205891734) (lf 3252619) (lf 9150593979034708475980)) (node (lf 1252047977422446598) (lf 9003074085041039229124) (lf 12080627764) (lf 137999044952090)) (node (lf 11216124826914660876304) (lf 1974385) (lf 131957099724906) (lf 7969714097152671875092)) (node (lf 1663051) (lf 3227913) (lf 9150548925446248644652) (lf 1663051))) (node (node (lf 1376393) (lf 6376087627) (lf 128649974726663) (lf 1053965465221333082)) (node (lf 2080595991) (lf 135255434215622) (lf 16643981376) (lf 138001997414438)) (node (lf 172627285327898) (lf 2056439) (lf 8265096193911231774748) (lf 172627285327898)) (node (lf 114912724033677) (lf 3260711) (lf 98960878862388) (lf 114912724033677))) (node (node (lf 9961593097067841011718) (lf 69825498701915) (lf 11275026472) (lf 137997836402696)) (node (lf 1324080283297005574) (lf 132506789404841) (lf 117661971955796) (lf 138003608223792)) (node (lf 117111747289283) (lf 8121147479) (lf 810740296735686696) (lf 117111747289283)) (node (lf 62128917192777) (lf 3342663) (lf 136347495432250) (lf 62128917192777)))) (node (node (node (lf 1204357) (lf 1761367) (lf 3391851) (lf 1117015860944044096)) (node (lf 117108525670547) (lf 15772459235) (lf 12080119860) (lf 137998642298900)) (node (lf 10994736881380117200906) (lf 16175177933) (lf 1032282) (lf 666609713080860684)) (node (lf 126458200121538) (lf 210015244697694) (lf 8855473075661373751336) (lf 126458200121538))) (node (node (lf 188423) (lf 66526426882121) (lf 3473785) (lf 1035944469373599828)) (node (lf 1269787) (lf 1892455) (lf 16643981370) (lf 1130514567882424352)) (node (lf 1466531) (lf 1657386792662138928) (lf 16107159664) (lf 1466531)) (node (lf 99740291233317385855918090) (lf 3162383) (lf 94566456442924) (lf 99740291233317385855918090))) (node (node (lf 614411) (lf 794715) (lf 10469507100) (lf 1053968763756265562)) (node (lf 53330676293661) (lf 66528037642343) (lf 14362001480) (lf 138003608223782)) (node (lf 5033746499) (lf 2056403) (lf 8634112140179386712092) (lf 5033746499)) (node (lf 5436465227) (lf 3195179) (lf 1008905279020466228) (lf 5436465227))) (node (node (lf 5435957261) (lf 15034212566) (lf 128654135607336) (lf 1130525561388253192)) (node (lf 26940786663461) (lf 136904835899561) (lf 126458065109076) (lf 1130517868967493702)) (node (lf 117111747289221) (lf 16712130791) (lf 8633886966795087544360) (lf 117111747289221)) (node (lf 132506252353741) (lf 3244363) (lf 128649974726714) (lf 132506252353741)))) (node (node (node (lf 1597587) (lf 103367511432038939215151126) (lf 3342703) (lf 1117004865827602504)) (node (lf 117110136348821) (lf 15504007331) (lf 117659824472116) (lf 1130491477735243802)) (node (lf 1933485) (lf 15906480301) (lf 136354475212896) (lf 7231790286609372577804)) (node (lf 48933166964745) (lf 3252619) (lf 810742496966901804) (lf 48933166964745))) (node (node (lf 40134926016521) (lf 66526963769417) (lf 3359103) (lf 8634112170965712289876)) (node (lf 1278107) (lf 61029808365639) (lf 14227767360) (lf 16844718116)) (node (lf 16376045746) (lf 16175169768) (lf 810733700873879580) (lf 16376045746)) (node (lf 13691871426) (lf 3162391) (lf 9150620983040286703660) (lf 13691871426))) (node (node (lf 94568470126724) (lf 794709) (lf 126454307012636) (lf 128651317035098)) (node (lf 15033704604) (lf 66527500738633) (lf 15435874376) (lf 138002265882666)) (node (lf 15235326147) (lf 1728691) (lf 774711499716657192) (lf 15235326147)) (node (lf 7449731147) (lf 3309873) (lf 98964502741044) (lf 7449731147))) (node (node (lf 3288604689) (lf 1827030) (lf 98967589650476) (lf 1130484879725854732)) (node (lf 26940786663433) (lf 1925227) (lf 14362034262) (lf 1130522267282505802)) (node (lf 1026932878448541828) (lf 2023655) (lf 92367432925224) (lf 1026932878448541828)) (node (lf 6107619411) (lf 3490135) (lf 1080992560946430010) (lf 6107619411)))) (node (node (node (lf 4630618117) (lf 122609976631495) (lf 3457393) (lf 8486457149184428113996)) (node (lf 954862087519248516) (lf 1603338648727339076) (lf 126455917625396) (lf 137999044444186)) (node (lf 62126769446957) (lf 69826438324327) (lf 128658296356966) (lf 7969660049559096819724)) (node (lf 48933703852041) (lf 3449251) (lf 1035922479140831276) (lf 48933703852041))) (node (node (lf 11275411588) (lf 136904298930389) (lf 3473791) (lf 1053958869493825620)) (node (lf 86321998758028) (lf 108203214782563847118798918) (lf 15301640256) (lf 16845226020)) (node (lf 8120705077) (lf 811059) (lf 918820090991411228) (lf 8120705077)) (node (lf 1679437) (lf 3178789) (lf 1053936879261270060) (lf 1679437))) (node (node (lf 253969) (lf 696349) (lf 11274813480) (lf 1117019159881777254)) (node (lf 2886000675) (lf 66527500509225) (lf 1032264) (lf 138001997414448)) (node (lf 1613893) (lf 2007253) (lf 8633850937998068514856) (lf 1613893)) (node (lf 1712209) (lf 3350935) (lf 963869284760207412) (lf 1712209))) (node (node (lf 1812127763) (lf 123710025179345) (lf 116559775957036) (lf 137998104870924)) (node (lf 3288670217) (lf 1126029664987136202) (lf 131955757547606) (lf 138002668830800)) (node (lf 98531217785703672605851654) (lf 136905708437736) (lf 1008898681950699560) (lf 98531217785703672605851654)) (node (lf 14430134419) (lf 3375461) (lf 1117004865827602496) (lf 14430134419))))))
set_option maxRecDepth 524288 in
private def p12386 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x74c0ee81db0dde0a0c378410b881a0d3c1a3807b00e601b434386610506122c02080d5001e0a140854101832202c41a3834d058e103402480ed00420e1c0808339086e045408986830cf21a1c19581950aa2122c3304115870a16cc2dc831b07a5040623e840d069e0d1c1a182830202044c2d485b90b4203641c082230b6e1694135822f0e010406026867d0cf21a24242819281b30a1406c40b1820211f41a3834d058e1034010804901da0e1c1db86c10d3a1b540ed848b0162045c35a80db01d20f041c983d100ae19fc0368115024d015e0118056816303b41c38385022e1ad406d80e9078a0e5c1d985570162153c18d8552816302c40598067024216a22abc3850bea0c6c2f845518ca217cc0598550891701040118025017d0ee60eb81db0dd90e6e1e083c907260e6c1d283e50771121e07586db090b0f14064839709070ecc03343b9877200ea23fc42707c510de026847d068e0d341638387067210dc23f819307820f141c9839707a20ecc241832b0dde1a9437e81db0192019a241c3850cba17cc083812688ff01341c286cb0d361b3c0e9832b019219742f98067020e0ed41eb812688fb00c401986c6886f01341c2843703a60cac32e86510be6041c09383d107260ebc1e08067032602d434d44378d961bbc0c981db07920e6c1f28181041e09da0c9c0df01d10126024807f020101861c28060816f041c2f940a3816e1aaa037c22104ed01ae01380408093008403786e30d861b4c06f80ed0062039c1e2839707661a04024841506a20d1c0c9806700d61aac051813a882b0e140eb81db01a71b843a286de81471a0402482830dce077403380690cd6103406980a3017d064e3ac840d0d3e032406086e705061aaa037c6c30da6037c076803101ce0f141cb83b30d02012403781d300ce1d64206869f0192030437386ab07920e6c1f281d3006209cc13b8281041e088437286df03260af40c043d3870a16d42dd831f0b85028e0128040800300e400080a2875b0eb421983d287c3052435643d787360f5a1dfc0ff0cc50ee6002817e876f012c026869c873f1a740638690872300e4033839f07490ad60838577063e15d20ecc3850abe159418f855c83ab019c1d981c5872e0f14031402180420e1c08b410b844602b205dc0310216019a05bc0bb016d048e0a48122835710c41e04191870e046a010c6dd0dd2008408886be824b10c41f0410b886e0ed2072c3b9082a0f1a054c0a300720edc21883a48043042c24180210915020e21c842280ff008c0204061838a06e2010c02100c2064424283850da2103437486dd0062037c07386a7009a0f041e183c507260e541cb83d1079e0ecc086828900fe1c140ea824d00ce1bec03d806d03721bfc0e2868a80ff1b44018834d068e098c13b82210de60b1c03f814903561ac4033828300f61bfa03fc0310b3e07640928369056a1d22010c0610d2a008438282770dba083c23e807d00fe11fa010c695005e01841358391049a1a9c05c807d01061b7434780a9076e0e4c35f83bf01ba04cc01080e488fb00bc05486d10776037c21bc0e7083f0e6c1e44391870a1bec12486a70172005c0de41ab83aa06ac1c882fb0876103e21a840e87330f24033839b07690186030810b8da203c435f406381be039a030c06300c2107c36886dd0e0a037c13b820f01ce0f0c1e3839507320f3c1dc810b086e1a9c05c807d010a029434a4437816a120a20fc0cb01921a54353840d810a02e21d0c06707a20e7e21883ae83b30e1403d812307a20e4c1d78067039e07441cf41d5870a07640ea839f8de61d1437d433d8e8e0e320c8c191073e0cf42068672873f0d1c1a182ef06fd0cf60c8834706860dfc0c8838505920bac171847d0ac2155c2b2855d073e157a0ccc3a1083d06460cc81910b8a0e142de85a3067a19cc21b856308fb03fc374443785920bb417285c10b6e0e7e1458369071a10dc21e83a3073e1064204832d032a0afa19ec33d00810646164819104520894245440d808a0cf61c3834d0686009c155422586c60e34398837c83330e1c1a68343055106461c3834d06860aa423e83850eae16f4164847d0e06168c2e281990b820bb417085b706d20a2c112843d073e102415f8197032219cc3758027008508961c685c4833311f42d685c505920d3c1a38199065a10641d1840d086e0e441c6826304d60cf42d382fb044a0934055847f81721a9a0ccc5a30e06064c0cc819f0de61bac339873b004e0b94021447d8eb211f43818481045e11ea23ec703070a02ac3ad86f308fa1bec0de81530dd6064423d447d8e06120c1c2848708f606a411a819108fa11fc0b686ea8eb702e435383850e8a088437d8705049a120a3acc351068e04ea3abc34706860e0211dc35f04760e023aac35f07111d4e1b282d306f91d461b1838e87b310d41ec474f86c21d3a10ac36d02f608523a7c12d02711d361b9874b86b60e023a4c38b0e8f0cb421b843908311d160ac81bc826f0d8409b4743824e1d061e0843107a10b0e20a83b885830b0416183588cdf0a0c337473f87c210c41f8466f8cda0934337473d86c20ab239cc1530e711cee0a8818885070a0c1394739838606da39bc42b0e6b10d42004733862e0e22398c4290e5f10e421b472d83f607f400d4331823e0cc2313c1e303ce189a0d0c17b0341) (ReplayFast.packedGroup 6 0x5f61c281bc828b076c13b820f04e600b40be8183032e0af40a241e983b6155c0c0873f03d906d60ed8179070a0ebc1d98431084e0fc41f181e902fa06040df814b036a01220ecc58f0b220c7c2c941b98766109c1f183af08620fc40ca802d029e07640be82bd041e1b0c138832b03710a1615e82850d850ac62ab85f284db1aac14186e2849b0aec3494203832e065437b827f0de906e613c81ec828b1b3413f86ca80d30d341a3838504921c1410187450de209b403481b9016a1b9c00f81450d9e0b1c15e857483731c1436781db009600b406f82bd049a02a2034c06900ea06e2142c387070a077c19583390bf20c7c2fb426d84921b6a126c0f70dcd092e03986e08407092412586f883b3073c016814f032a05fa0eac07300d21a020dcc68900c21bf20d8c0b703ae1b72012c0f5004a1a9a0d2c3b70d3a037c054c39901d1002e21a842506810006016800107f60f24073800b000602a2000c02d07560eec00041a387be0f9a07ac0f5026710343ac40f581ea1a7c1df81330d1a03d407680bc8267022c0d181a502661a620d2c3850941068e1a18351027106361da806681eb0e1400f846e817f0fdc1fe8440804f0c74010402386a20d341a38387070a007c01080f50aca15542ad855f088a110c0ec831b06460b1c2b087450672008c01380250087103409d4027816a063403980770509009634e82f90d45008e1a1834f0086003c0128023004e02e410580bf0ab2097c29940f581ea03f4359414581ea1b3a05ec025008902de1c286d70e8a1b52058c427078901fe21383a680db0e140eb81db0d921d14363405388720f7200fc01f0eb1012636482bd0dd9007e058840d004201240768387070a0edc03f80bd01aa02dc364874508fa1b1c0ed806d028a0c6418f81a30672018439c867d03721b14089801f037e049c1d68052834719642fc8107016a06361d08126828b01240368021028a0632036c07b00da1b2c030867c831b0124076818d024e0f441c98202831b04443594145870a0cac18e86cb00c2064433e81130b7d02de010840d016202f406a807f076e012407680b700420af406f803101da1bb40a281a500420af402480ed06420c6418f81a300c2064434185af0b3601b40c641a3809203b41c383390dde19642fc807b031b02d405d414580420af402481110d7103561c2869b0d460af43a286a0817b01fc20683b70092008417c80bd0d360354088869881ab037c01881a2817b008403f80b10092051420683b705f20354367806f0d8e0adc15882f904960e1c1c28381022202f206ac1d7055e0e1c1c2834f068603241268657063a194c19b82ed0c9a186406a86c70e760634362821d02c6075206ac3850c32111c0a7817b03620fb41ca83b107f2019c136807700e609e4354866709160352101c3cd021a03743594145804201fc17c840d076e02c402482b905660514101811104960e061c383850cae0c74329833705e20bb432a864d05421d4439783fe85771bbc03786fc850b19bc332420381be00c417c81a381da0692041c34101060ffa0a2c0b100420af415982b9057601fc06f803105f2075c20683b7009203b41c383850192093432b85ef063a0514329833706720bb40ef864d0c3202cc03981a3034b04341e783950786039a0d1c385069e0d0c08882a107fe10041d1839d08460fa41a081a3034a080c0af822903ab081c31840b38062075203fc40d076e02c4010804901da0e14360869d00620af436a874500de01fc36b86db03ae032403383b3072e0f1405980e683a70c7418c86568167036c35a40b1881a008402480ed070a02c43a2806f01661b0436d869d0dae0774090c04f00fe00c4037848682030404033407f80e601b4334807f0cfd04061d98397078a03aa059c0b100de1034010804901da02cc05b82f9022a1a6c08086ce822b013401880df032604341e1810b88660f3a080c02101da012405880b3016e0be41c38385049a02f608b85aa816f013403783850e8a103435186c90df2032406f81dd017601cc036866d00fe1a12059c04d00de0e143a2840d01da04440598121016e1a8c36486f9019200c40c981dd073102de1c282f90d7a02f401880b7088d02f607681d70d7a013408083b300ce032434c40b380de103407680b303ae0be41928413072e0f1405e86cf021300c40c940bd81da0e1c1c28109066e0b9c22480bd0c9d04261c2844b0ca602f60c980b7849a1a6a059c111070a1d1435d40b1881a008402480ed070e0d341a382c7016202f40598111021202dc19c806102160be435d410b877211f41c2864f064a104c1cb83c503261a6c12586c882130e142ab811f020e1842080c397078a064c35940b7870a02dc32e40b3870e045c05940cd8d9219b40c980730e8502ce05e80b1009a0d1c1a682c7081a01240768021070e0e142d485990b6616e408a810905f20c8c19c80610d921a8c05a80b3017614d403b8073091619bc35740bd8162013423e8347069a0b1c2068021009203b41c383850322040405e810b050a044c03685a90b3216cc08a853502120ce405981d30d361a5c2d880cd01750a16026867d0cf219ec0c9807701820e620e9c3850b5216642d981150a6a0be40f780b303721a8a085c38503a607740ed83b90d061bbc37881b9022609cc0f7811482030124010810b0202)) (q (ReplayFast.packedGroup 6 0xa5e1bb829706b10f6e1ed853904aa17821edc24f04b614da1e9c53b049e14f2149c29302410f461ba8358879f057c04580cc879b18bc129861e87930f2412782550a8d0f26315825b0a890f0612f83c0878b094412e86208783094412b8548877f094424c43bb863e0da41c543b984a2095c32543b7828615c21dac28b063e0afa19dc2ed06750ece1bb813a85e30dcc178433583de0cd2067c0cf09350bc617880ae82f305e409a43b1828215fa1d3c13f074d0ebe14f873705650d9e1b38608875b04f42c143ab828215e2170c28d05c204821d3c13d0b1908260b78208832710440c982b48747050c2b443a1827e05042c0439f827e12da1cec13f09890e6e09f84c287330b6c1be4397863a0b3c112439585de03d21c9c41b06590e361b4831d07150e1e31e831d0c6d0e0e18d831f0c710e060ff835886ff0c6431d42bf82f60afa1b8c2b306fa0d9c2ef436f827e18120b8c17101e50d8616a82b686430234067872683730da4190412380ee048a07cc0f903710ae61af82b885330b2c14c420b860e082a174c2bd006509b61b3837c818f0ba41364037818e0402019c037006503c606d80f101cd0d1e1288346869f04fc246434784be09742a1434386da0d9c1b5865e868313a412a8450866f0b3c26b40e5896604fc24840a781ca029a199c2bd01d10c0e06d8302865309fc137432386a60332086c10d06590c8618e82be85470c74151430981be02a2181c0ef01510c061468120854b038c1524037801a000c01b421583ea085217fc373015d00ce01980e885d7036c074415782ae0fca15dc459089e04fc22642b983f20de41ac42b782c60ad6144829e85670d8c1be422386f2088a158c31b04e70a2413982fa855b064c20e42ab83c60cb2136c36f015d08f611e826c85531cbc1c6413786aa04da0bcc17907b508ee11c823a85030c341c44275850209d20a7c1d7029e0af40c142a386d20e320dbc289054504360cc842e818f031c18481b681bb0374088810c854f1cc41c74299850e0a820bfc14507fd027e1b9817e813b027c007809c850b0c6c1c6428386a603ea13cc305071109de0ac818884e70a7c0c9841084db0dc43a5424d870a0e22125c34d071108ee0fc80fe841b05b4079420b851e02da104c0950199081e1498291003505fe17580ae812f025c3a7400780620f9423f841f0906001c07440598052016201bc17f006e00ea0aec295016d012614d804882b705740ad8358840707e406941e9825a04da0ecc309016d02ee06f804d0175075610780ac83a70abc0c441d182a2061a0e2c3330711006600c8176807b067c01e41bd86b60e220dcc2b306521d0c074415780fe00ea02dc1c700b505560ab815506b106d60588062815300c4054403380660e6a01dc02d007500e60168038807b00b401e40e78062039a086c04d021905fe019817e835b013c0d641838066060a074c03101d103ae01880ea814b00bc05240a7805e029a0d7c04f035d043e026810e836310b420441a5885a0fd20c9c42d08050646210840a830310841f5417988421012099c4390265051621c840682730f7c20b413388460d02031c03100c504961b8823a82430d741544101870a0c0207fc35f041103ee1ae82a681eb0d7415640f386ba0aaa06ac35f0419034e1af8206819b0d7c10540c7870a0c0a05bc38505fd02ce1b08138815f0d6c1bf40a386b60e0a038c159030d0096012866a80db00943344067804a1982030c0250ce1012614c801a800303dc03980008087165c2d6813f0b3900d61688748804b04cc01a869d006a1a7c34d80f7070a00943a286a1034e010c032805f01ea00b41a683470042007c16380d5056a15740c98191073601840ca86a4804b04cc01240438086012403640438266010c1c28745006a00b434d86a10d3e03dc01081db057a0692021c351068e019c021806d80e600d434f4067826600d434f86a30d36019c0eb802080cf03dc01a86a3009e00b403383b3038a1a72024c07100e6028c0ea4025806a009201bc125074900d61c28049006a01cc03a81d50dc601841258021003e1b4c17c8589006e186201ac049015e008400f80b303b601b40d880f7006902ce20a86e8815f01240598021003e02bc07f8035805a00d41a68347070a15cc2c58589063e041c17c831b0b0e03343a282c6815f007c01080b30092012c057802d069a0d1c1c286c101ee162c2c4831f0b0e0b1c0bc80b702420e7c080406f83a601ba059c049070a1ba400f86c3018e02cc36982f901f61622063c6c3003e1ba41a6834702f20af4163858701e61ada059c38501a501be1c286590ca60c7c328406988660fb2024c069009201c4039807504d901260a2804900d2098c01080b3050601bc00f86c70dbe03dc1f0845e8167012c1c286cb0dc61bbc12680f70e8a031c37a81d701661b620a2c04900d2008400f814500df01bc3ac414583be0e1c19c834d068e0e1436386df058e03dc19581d8809305140bc8069009600b41a6834700420b1c0ed804907c6109c1d98067018202d4136801f03020a0c35482bd01ee15d20c0c34702f20d3416383870d960ce415e82b0828b06540e8806904e609e413b820f009600b40108145016a019c0dc81b4828b0d1c0bc834d058e0a140f4404983b605e413b820f04e600b40a2814b029e05f402482030301) (ReplayFast.packedGroup 6 0xc4384820f04221c7c02f807506521c7202fc00f0e3200c438482110e3e083c004872100be030c13a870c80bf0c1438a871100621c24017848301621c940078719057a0c04075404b8e361ce438b40098e221c54392807300621c24065800f0e32084c003c2bd0602001c0048182807f0cac392400f801e08cc38a8073002e06241578187007e0b0c0748710800703dc05c800301cd00fe018870900fa083c05240318e4a1c54388800f006203b407b803e8063017c042870b0096005c018872103ba021c38c81d300e601e2043c073057a0522018c0170062076c06d8718806300c4039805f010a1c2c025818d083e08c4389405f810a1c2c0448087002e017c06480c10e421c3402387250e0e1c5438880f702221c641068195032e1c7406c871e822319dc33a80f904421c8c160818e81b708840c340b981ee072a020c0410e321c3c38a80fd0e221c54392870f008e1c3406d833301620f54053c1110e2501de05c870a8083010403b871080f309bc3894077830e0884023870d0e12030c053407580ea01e4091407380ee01cc091c70d008e1c1a088c1110245049e0e8871681f31c4438a807301f100fe01f8706808f011c38840418026010206ec2770e35011e023871905d61c92023c7130e1e011c38a80db01da039c1e1810b01ba0bdc16a872480f70cac03d87110e260c0438781090e82049a026c04d02930c0c38740378e4a076c0eb87190e3606143a28295006d045615787150e4a0dd411381490e8a1c6c17c811482930abc17b8115822a1c3a053c20f014e03c438740d182920342175c71500d61c5c184870f01df1c44077814d057a0f9420f82ea8613083c1848709015a003c0204309841e0844109871f04ff09d4390403b80ea00ea093c11101de049a137c04d0611086e06280c30e421c2413f821b04dd0c160268712860303bc387419580f603dc0ca820c8377070c0dd411581de044408a42d585f21d1438d40f98e26037c07c81110e1d000600087088467010438342318e1e03bc031414d857a05340ed8182839f08c411983f7046e13aa0e0c4e5092604fc25a415780ea055c0e081ce858f07e41e842ad87a6096c12a860a84cf0b5415640b7858e01c405b41c7828211aa041c083053d01660e3805884cb099c132851885f70864038401986be04ec1d882b901590046008801885d30c5418042e5827e12f2167c16d01a5024e049801a842f0b4410b40bf86d602fc1c7402b847608e401580d282030a54080428d85960c741b48748841b076c17440e981ee03a20bbc23f0e9902a6007801702ed003618581bc8013002400680a883d70a3410641cf839e07aa156c1e302c20cb4156829e849b064421f424b83c60b3a112c72f054508361728120839b0bbc17f41cb80e600ea099c12b026505f618a832301e50406182810082eb0f041e44171862e05c20a3c3150729050e189820c81d30f1c1d48039000603a2089c02b02e902ae0558189044d025e1bb80ab0275024e02d83808047008c1ae830d05da092a014c36305f5008e0148023061a0462011c023012e019e1f6804588160fc4208402385c200a4089830d06ba0e241a88093008a008c0334113882e00a40898143061a07bc0e581cd02d205f41404143849a050c20683a70449050e1d083a3028609740a343a784ba0eb42ed422584ba17fa0a3c3ab0b91044e1d3822507d60e9a036c107028d009601285ed04a617aa012c24f04b217a2011c0250046044c036415382a6006a20bc3f507da08d41d142fb86860bea205c3f1091d089612b840c805300a4186835d07120d340794143827e08940a1856f063e15b21f0c37700b60d62112c417044908b611683e087d7095c1d1c3eb0746172a1d8c13b01120d621c0c379070104de09b812080530ec4186802906710a9e1b182a70565016e097840a805300a402d440b8262006a119c4cd0466134a1d8c30d022d0e9e1d3840a849b0c34126424b849604821d0c3b10742165409e861283ff0de40ff813106b103fe396801b011e03fa20bc143027e15b41698566881b1034300441580aa072a209c4c90a6204fc2534403893209ac24b41a183c60682133c26708061412132c50f04ca140a1f6c4a507da131a208c14308b910362c2813d0bb90ede09e84c887630edc2f243a7874e0ec4307440b8bc615ac0a185ce849b0d7412643938a1a0944279436785660df409f836685fb143412984e485f70da4321415182a2062a15fc28905f5085e18c82be836f1cd41c9417981c605e40db40bf817e085a0c9c19305f9102612884ba880f094432242a985521062202c50504a213aa201c26b09f11006127825709d109a6127850684cf099c13484f685fb0a2417e43fd815a04ea1f4c25707d10fee12b824f0c590cbe127862e823b047419741c9834e057c0e44093812602ca08fc11f065d0fe60a2841885c30c3417040f5861a03d21fbc233046a134a1fac0e509b90fc609f814108bd08c628b84dd046213ca1f6c13d08e50fae09f81410af50fa6127863287cf0b6c23843e385160c6417e410d83c604321dbc3b70bad08b61168237099d0f86269822f09f10f7e30682530bfd0a061ae8280858b0ddc14682e505890b3e18e82cf06590f760bd81b8867f0cfc1ee86468377054c0dd43dd84a6189219fc259049e188a09ac33f0269))) (q (q (ReplayFast.packedGroup 6 0x2f2087c5d30b9206842e840dd89fe120406e84e281d3181c301824b0bf903661b784a0819b0d4c07480cc817b05cc0b580ee802708ec01581f90472004c055809a800f001c074817c80c30bd405e806101b102de14a80b68093093c25d401b8092043c00d4121865a046e0ef80ea8233093c28640b9899a02e426a411382260e0c1c34115849a0a8a089c64106fe18fa085c6270215044612a850c81ef03dc1a0410f83660762086c51b02c613c2020c385052a0102085c61d0c2e079430d407180e2082a07ec4d3049e1342039c0fd00e50426127846681fb08b407e40f581ea13ca080c31b067903f628b822b0a0103e6189875481ef097c128845281eb097c128854c81e3078431440ef840e016c15c40ed8926094c24c40eb8e6a103c15a81c9057d02160f3842f03320212065c0cb07f6101a074c095011e081a073c1e70109033e067844c81c30c6415540df84aa1262023c2ed008d02361b6808c81bb078c19840db82c6058427040d986b20554102811281a708bc25c40d18a16093c28a40cb87f618d205fc51104b6115205ac0b509d902ce0b680f4808f0c440234031817e02cc162803105b60cda018c0b3017e00c4162852105a6136a064c3e90a2902ce0f480b305be0b7401885d9028202ce01883e708c1024e0b4809280eb0e7c24a4031817e00c4164830d02420d343aa4031817e00c41bd802305c201d416480c280eb01d41a382d3079902461ae8385051e07fa018c0bf061a00c406482c9052604b439e812101660a4404881128193039406480ca81570de405540cb85a6031624f813f098100c605f82c9061a04dc05f830d05920324068837b0046032c069822d013a09c4062803105a60392069c16d05060b3a068c37b019602fc01180bf001205d2065c37b017e0c34164824502da03ec1a6830d0ea9032617080be818b099439440bf817e07a404c82d705b2118204cc1c70939024604c8090817f0b240814059870a0162048c0910035028613581f70276028405f40b584be09442a54075816a01d2061c30f0669030611c8202816312cc05884908177038c23d407580ea185205cc165099502d612f825d0a7d02c609e846080ab015408c40ad835209ca053c16701a502961cc82db02190236145821681130a1c1d7401780aa005a043c3150379021618c832c80ff0a1c165829e80fb095c197400f8616003a03dc52d00f3131403bc13f094501d6130825d0a8101ce11684dc80d70a6c0704069859e0d4c0a1405980b6006c14d82b8808f03d40238059023501961a784ae80c713cc22c808d0949013e02784be80bf1314238813d0945013e235813d0939013628e804b893a04fc25f403b859600ea023c30d067501061af82c6805b0d14016400d870a0032015c1f9005500fe09883b0807b04bc14b402d86920d541a6802c80770a1c1c6824d037100e618d81b7056900de183800e8067038c39a83d9026a0a82018c45709de023424f402f820e0f8a016c15b031500761c28278802f0c5c08d4013802e004c04d400983f20b3a003c31501e5001618b841480070c540f540018e2a1c44017870701ee00041d281ab00c61c4a000c003000e1c740008719005e1c1c38a871101ee00240934003800e1c740008719005e1c1c38a871101ee01cc3898003055e04240d583a5000a087401e871e800b1c4400087190e26000c00e870901961c8410f82190229000e00e80070e3a000438c802f0e0e1c5438880030e12032c39082190e3e1cec0254003800e1c7400280010e321c4438a802f0e0e0874110871f0e42067c13d800307e600fa00ec713000a1c54388802f0e0e03dc03980ba801300740cd803a800f00bc38387150e2203dc3898007036a0fba003c0010e32002415781890296001c38d87250e260be40188723000a19dc33a81ad037e07140f94009800e1c6c392802d0e260be438880df000a1c54017870701ee002408483c30796042c0348139021e0c9419381f3037e06bc05a8076805b001438a8711005e1c1c07b807300f21c543888073000e1c6c027802f0e0e00b400280010e3203dc157873b0e2e00741c840318e4a00bc07c8706800f000438c8159000a00bc38387150e2203dc0398713030e09dc15780410212013438b81ab003a0e9405c819d0e3e087417d870901961c82002c0010e32001439281d701b9001600087190e4a075c38d803700e10006004800500ca0002002c711008e1c74018802f0e0e1c5407b80eb03560e941e581a3000e01cc01981970e3e002401c80050436060c386820f015a1c24065827e800f0024000c00103aa001a018c2bd0e49001e01887150e2201cc003872480031c54388802f0001011e38a8711005e1c1c0ca87248083010408081ba8083070c0f9402f8e2a1c9402f8709008e1c34020872103ba1c3c061802f00e61c4407880b1060a120a02fc05f041e1c3c39280750e3e087403587190e2a03bc38b407580821c8403a870f008e1c3413e871501fa01ec1de83d7014d01ee03980d080eb011c38680c500821c8202fc0090159000e03f80b1000500fe039803f03d9012e38b801d033e03dc01f815701b9003e14780f2800300043834009801e1c64004803183b61c92004c0090e22003c38c8725057a1c54389830100f6042438e83cb0346053c0a6804a80130024390800f0e32) (ReplayFast.packedGroup 6 0x118a00fc495027a12da00ec467093204f425d401b88ea0edc253401583d2005200cc479027a11da00ac00500220054024813d008100560028109002311a425e813d0935002e097806a800b0014005823d024a1004202400d83620232005c00d000a0dcc008874b047e0bc40638373015e0b241ad81e900160084089825100de1422005c0150016006400d84fb0056139a00dc29d06d6006c030808909220a6403f80e300ee1ccc23d401b8512135c277849f06c207d41ff81330955006627e851f00c21362005c4db09fe13c4293800b0a41005629584df0a5e13d4292836107fe02240a2852b011a140a006c00505e2003411e80c7024a005402980c90772006c0b1825709a5005603e8512801b00141b982f103d2005405780c70592006400e801f0056003403084908057133c044816300fd003603080890532003405d401f850e137c253850302c607d41b6807f07fe04cc258401d850e080414e84db021a14bc25184ff06d207d4041812b095900661288508802b00141b982f100221d2c05780c7047e0b2426684ef09ce13c403084f48023001406382f1002203f40688265008a00ec146817b03ce13e2008c513049e1422005c36d059a0adc0bf83b4800b00441c9808b03d2004400580190a52143400e801500ca07a420980110a460c7c060815f07ea004c16680ad032609cc0e08107034e07bc0028488803b00440f4800b011600642868529082603040af802b047608e4296801d0a46024403f82b107fe091c021401d802207a4296831b051207e41af808107ea026c13381c1011e007c01e401986be0074045800b0182057c0f48413002214b400c85230037022403f40198022002c045802b03f208e41af8039006e0bf2005c01103d2140404584130016148c00d8529063e0064286826b04a60eec0e0843b03de0c3c1fa82cd01d5006600881e90a46104c28080190a59006e008835f00360074296401b83d2104c00880198a1a09ac01d817b07e9002e005801585ce040a005c01103d20064294828906ee0054280841306d614b418d801b03821434135825503ee0e2c15d843b011e002c11481290141006e0f4826707e900661bb801506be07a41c28295003200fc1ab850d04aa094c15d81c10412006a032c0650bcd024629682cb0a45023e01b80ff02de025406a408b8022046428b4081826202041d94089844a0ffa036c2a9023d018608a809080b7039c1fc808c80b3042c32d80f10c39014e274824f09d50116287824f0a3100460f4801080670dec15d826104be070403a8239005608ec00980370136016c04b401180660dec00882bb04aa12ea019c13f06f6004406f82ba8023004403a8053081100460198053008a0dec11c802b04760304045808f02be12ec0088253038100460088479006e0164017848f095204ac0bc403380a600cc204807480670dec05c8053091e004423c8031006612e4215826c806700c4019834b06ae07f41fe40338e6a00cc1e782a480a7014c03a813f077d014e008813f08ee0114018837b00c208ec060808f0826057c044802f056a12641ff872f00a6019403682490ea10226015823900b200dc076406186f602e41bd8413027e00c420182a6808b036402480d9027e01061278498802307a40084039870a029a008c01106f6040c033401183d201140088311022d004614e837b05e6018404481e900f2004418b84130072005c07b403986c600c411c802b006e016c02080db005d00460f4837b07ea00c414e81c103c60584209825d007201d401780c100560c2c00880a902a6057205bc0b701b101860308317022d02f612c81c0811302f400b8088816f095c03a408983d20dec0e081e906f60fd40b080d3006202dc17380c50112104a05bc1e906f60fd40b08031053a0bcc03c837703c6104c01c802f061602da030c37b03d201840e040bd83d200c41bd83f501a602f41738079024e0c5c20980e1085610bc0cc80e901ba00ba074c31b024103761bb80b6817b0dec14e82f3062204b405e81e901b903861b3837081bb0ab409f83da802b005409783fc81b70c6c1428101023610ea05ec1ef067102e606983f48157098415d40a7852a0f82048c28707b901de06d80b880871cbc1c6403783f6029a012c31d0555001e00381e906f60b14033400783d200c41bd812d0156009401181c1018a01e4003836501220394017831900860292017c39b0941009609681e900620dec0e080c506ca008c012803701ca01e403b80d306fa029421783190322066401784c280ef02ac0f4802506f60704060806184b20362012c37b025a02ac0f480230062039404880250087038403080d2804b03940af80c506ca0dec0e0837d085e06040c88199004a00bc05e80ef021d00be09f807701ba02342504025818a0d941be842b081e0dec0e0806104a6010c19f8259004a00bc324409183d202ac072815f06f604b401180c500620e14048841301a60acc214872f01d20a8c03b40e981ca034c159842f03320604062837b0382043c07480ef83420e72055c1e906f601d412e81c080c305ac0b981f9047608e4055816b06f20d74077805b040e007c030410f8b9a043c2e3412d83d2049e1bd8123857609840e040e183d2039411b80d985ca126a069c22f01a604fc24b40bd81b2181c30185fd01c217ea048c0370122)) (q (ReplayFast.packedGroup 5 0x394062802f046e02143a9400b80160d741c2828f001e05c4049401d804200740e680bd0a2d00760008021004a00a40e78245002e0072014c143069a03e2012c1cd00430014026800d024a008200fc017000d003600682f10002007c0118046803f00341788015800a0132006c001002a000c0e6800d000e104c1fa801900f607042808029063a078c168874904d61432006c001002e00540e683f5001a00b407a400d839a01ec0008003003205b4034800f0452104c1518397087a14040068528803303142914015802a0014026817709da0f14000831700aa001400a804d02ee02d200ac001005600540038037000601640f8824300e60fd4280852d0a2e148c01d817b0a5201c439540158002005c00c8015039a048a00cc001002a0064121807300d202dc00ec09d01ae145c031803d0e4e033c2ea401986e60bbc0a380a302da0902000c00106f6001402580190046000403c800106f6019c002804b003a0b14062801f0382104c18e8363006200441fa81e3014a1d2411a8263009201d200ec01900020dec002804b004600041bd801f0382104c018801d056610bc0cc807901ca0014025837b00ce00c401282c50189007e000801f005b01d4128803e803f0004002804b0072006200ec0d301c90066000837b0576095401f40018002004400c823d00cd006602080010022019c00d801906e61d2c0578177013e08a416482e3003e017c0588013005a0114135801c808b119424b813d097100b618e838d087a10fc0d28199042a047408f857c802711b4260813d093d000602082c500820114176802d00220734011801301860002022c01100820734016852d0a460fd42098369008a070401ac1e3006a098c024825d09e5012611c80c103f21cec11140458726002611c80088003070424482bb013a018c000402d808207341c98041002205dc02282e105da0c34059802d0a020fd42448523038205ec01182bb00ba01443418280808b0104162801102ee14041fa84130a5a12242918343063a0b44036801102ee0104022803907bd011608882ba80830104002804389da09442834041800a00440bb851c8003014400080570209004602080d900210106008824f007d00f60e7824509e6035c15d809d0642131a008c011007a145a01fc4bb027e126201ec011023100ee168805a807305b4066831301e500b6016815101f500d618e8034803f007c2314011806e0044127801c806f0734015c00504d2144200cc01908b5008600280ca802b02fc002c1e9002a0014033401583d2001400a82510039005600a83730e96008411f801e8043001400a83730e9608fc0f4801d04a2) (ReplayFast.packedGroup 3 0x1e90012000c000800500160bfc174800680170024001806700220b8c002817700850026001806700020024001809f010e004c02f8027003500260018005009d001e04c851c8007001400182f1000e008c02640078002000c1788005008e0132001c0010012000c00f800a8007001c006823d00f60004003800d047a003c0e0800b000600642098369006a0fd2007c001002e0026003800d006600240068007047a070411e80aa8013002c0068007047a002415d825f09e5002e0068007047a0052003c01d000200340108007000600c400580d900f2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12386 : (runProg 5 (evenMask 217) (s12386,get4 s12386 0) p12386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h87 h91 h94 h95 h100 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u95 (R u87 (R u71 Z1163 71) 87) 95)
  have u85 := (R u95 (R u87 (R u71 Z1169 71) 87) 95)
  have u83 := (R u95 (R u87 (R u71 Z1172 71) 87) 95)
  have u119 := (R u95 (R u87 (R u71 Z1175 71) 87) 95)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u91 (R u87 Z1584 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1590 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1597 87) 91) 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s12386 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2136,Z3776,(R Z5615 u96 96)⟩,⟨(R u65 Z415 65),Z2487,(R (R Z4775 u12 12) u76 76),(R Z6060 u88 88)⟩,⟨(R (R (R (R Z1017 u82 82) u83 83) u88 88) u92 92),(R (R Z2767 u85 85) u119 119),(R (R Z4874 u12 12) u76 76),Z6692⟩,⟨Z1790,(R (R Z3120 u92 92) u128 128),(R (R Z5126 u96 96) u127 127),Z1790⟩⟩,⟨⟨(R u1 Z43 1),Z2233,Z3830,(R Z5726 u109 109)⟩,⟨Z493,(R (R Z2582 u54 54) u58 58),(R (R Z4795 u12 12) u76 76),Z6268⟩,⟨Z1198,Z2837,(R (R Z4895 u12 12) u76 76),Z6898⟩,⟨Z1839,Z3335,(R Z5253 u100 100),Z1839⟩⟩,⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z2290 u76 76) u100 100),Z3885,(R Z5787 u127 127)⟩,⟨(R u7 Z707 7),Z2642,(R (R (R Z4833 u12 12) u76 76) u96 96),(R (R Z6404 u83 83) u85 85)⟩,⟨(R u28 Z1409 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4992 u100 100),(R u28 Z1409 28)⟩,⟨Z1925,Z3498,Z5310,Z1925⟩⟩,⟨⟨(R u7 Z308 7),(R u62 (R u46 Z2368 46) 62),(R (R (R Z4756 u12 12) u76 76) u100 100),Z5956⟩,⟨(R (R (R Z859 u82 82) u83 83) u85 85),Z2693,(R (R Z4849 u12 12) u76 76),(R Z6512 u88 88)⟩,⟨Z1724,(R u126 (R u121 Z2998 121) 126),Z5070,Z1724⟩,⟨Z2041,Z3642,(R Z5390 u109 109),Z2041⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R Z2185 u110 110),Z3787,(R (R Z5624 u96 96) u127 127)⟩,⟨(R u65 Z428 65),(R u57 Z2512 57),(R (R Z4782 u12 12) u76 76),Z6092⟩,⟨Z1041,(R u126 Z2806 126),(R (R (R Z4878 u12 12) u76 76) u109 109),Z6884⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5168 u109 109),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z68 65),Z2242,Z3858,Z5750⟩,⟨(R Z519 u27 27),(R Z2608 u82 82),(R (R (R (R Z4813 u12 12) u76 76) u93 93) u96 96),(R Z6300 u83 83)⟩,⟨Z1235,Z2885,(R (R Z4899 u12 12) u76 76),Z7167⟩,⟨Z1879,Z3355,(R Z5287 u109 109),Z1879⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u46 Z2299 46),Z4693,(R Z5820 u109 109)⟩,⟨(R u7 Z720 7),Z2666,(R (R (R (R Z4837 u12 12) u76 76) u96 96) u127 127),(R Z6428 u83 83)⟩,⟨(R u28 Z1623 28),(R u121 Z2955 121),(R Z5029 u109 109),(R u28 Z1623 28)⟩,⟨(R Z1971 u110 110),Z3505,(R Z5341 u96 96),(R Z1971 u110 110)⟩⟩,⟨⟨(R u7 Z335 7),Z2407,(R (R Z4761 u12 12) u76 76),(R Z5984 u85 85)⟩,⟨(R Z940 u23 23),Z2701,(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R Z6532 u88 88) u119 119)⟩,⟨Z1744,(R u57 Z3029 57),Z5078,Z1744⟩,⟨Z2052,Z3653,(R (R Z5534 u93 93) u109 109),Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2198,Z3805,(R Z5643 u96 96)⟩,⟨Z476,(R u121 Z2541 121),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z6188 u85 85)⟩,⟨Z1077,(R u126 Z2813 126),(R (R Z4883 u12 12) u76 76),(R Z6888 u83 83)⟩,⟨Z1820,(R (R (R Z3235 u31 31) u61 61) u64 64),Z5187,Z1820⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2253,Z3866,(R Z5764 u109 109)⟩,⟨Z602,Z2619,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R Z6348 u119 119)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2904 u54 54) u64 64),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1897,Z3384,Z5293,Z1897⟩⟩,⟨⟨Z267,(R u62 (R u46 Z2354 46) 62),(R (R Z4741 u12 12) u76 76),(R Z5829 u109 109)⟩,⟨(R Z783 u12 12),Z2672,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R (R Z6448 u83 83) u119 119)⟩,⟨(R u65 Z1689 65),(R u121 Z2960 121),Z5048,(R u65 Z1689 65)⟩,⟨(R u7 Z1984 7),Z3545,(R Z5347 u96 96),(R u7 Z1984 7)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z4765 u12 12) u76 76),Z6024⟩,⟨(R u28 Z972 28),Z2710,(R (R Z4865 u12 12) u76 76),Z6644⟩,⟨Z1757,(R u121 Z3047 121),(R Z5087 u127 127),Z1757⟩,⟨(R (R Z2077 u100 100) u103 103),Z3689,(R Z5577 u93 93),(R (R Z2077 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2220,Z3826,(R (R Z5683 u100 100) u109 109)⟩,⟨Z486,(R u121 Z2550 121),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z6240 u82 82)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),Z2826,(R (R (R Z4888 u12 12) u76 76) u127 127),Z6894⟩,⟨Z1829,Z3324,(R Z5230 u93 93),Z1829⟩⟩,⟨⟨(R Z162 u12 12),Z2269,Z3881,Z5780⟩,⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z2626,(R (R (R Z4829 u12 12) u76 76) u96 96),(R Z6376 u82 82)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z2928 u88 88) u119 119) u128 128),Z4945,(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z3427,(R Z5306 u127 127),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R u62 (R u46 Z2362 46) 62),(R (R Z4749 u12 12) u76 76),(R (R Z5836 u109 109) u127 127)⟩,⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z2681,(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z6476 u85 85)⟩,⟨(R u65 Z1698 65),(R u121 Z2964 121),Z5063,(R u65 Z1698 65)⟩,⟨(R u7 Z1995 7),Z3564,(R Z5360 u100 100),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 Z343 7),Z2454,(R (R (R Z4771 u12 12) u76 76) u96 96),Z6040⟩,⟨Z977,Z2735,(R (R Z4869 u12 12) u76 76),Z6664⟩,⟨Z1765,(R u121 (R u91 Z3060 91) 121),(R Z5116 u96 96),Z1765⟩,⟨(R u121 Z2112 121),Z3752,(R (R Z5585 u93 93) u127 127),(R u121 Z2112 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u46 Z2137 46),Z3778,(R Z5620 u96 96)⟩,⟨(R u65 Z418 65),Z2489,(R (R (R Z4776 u12 12) u76 76) u109 109),Z6076⟩,⟨(R (R (R (R Z1018 u82 82) u83 83) u88 88) u92 92),(R (R Z2771 u85 85) u119 119),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z6700 u119 119)⟩,⟨Z1791,(R Z3121 u92 92),Z5146,Z1791⟩⟩,⟨⟨(R u65 Z62 65),Z2236,Z3833,(R Z5728 u109 109)⟩,⟨(R (R Z514 u12 12) u27 27),(R (R Z2585 u54 54) u58 58),(R (R Z4796 u12 12) u76 76),Z6272⟩,⟨(R Z1203 u23 23),Z2839,(R (R Z4896 u12 12) u76 76),Z6899⟩,⟨Z1841,Z3341,(R Z5256 u100 100),Z1841⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z2293 u76 76) u100 100),Z4121,Z5809⟩,⟨(R u7 Z710 7),Z2647,(R (R (R Z4834 u12 12) u76 76) u96 96),(R (R Z6408 u83 83) u88 88)⟩,⟨(R u28 Z1412 28),(R u121 Z2950 121),(R Z5004 u109 109),(R u28 Z1412 28)⟩,⟨Z1951,Z3500,(R Z5311 u127 127),Z1951⟩⟩,⟨⟨(R u7 Z311 7),Z2401,(R (R Z4758 u12 12) u76 76),Z5968⟩,⟨Z882,Z2694,(R (R Z4850 u12 12) u76 76),(R Z6516 u88 88)⟩,⟨Z1726,(R u57 Z3019 57),Z5071,Z1726⟩,⟨Z2042,Z3645,Z5401,Z2042⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z2187 u110 110),Z3789,(R (R Z5625 u96 96) u109 109)⟩,⟨Z440,(R u57 Z2518 57),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z6100 u119 119)⟩,⟨(R Z1044 u23 23),(R u126 Z2807 126),(R (R (R Z4880 u12 12) u76 76) u109 109),Z6885⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z3232 u61 61) u64 64),(R (R Z5171 u109 109) u127 127),(R (R Z1815 u67 67) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),Z2247,Z3859,(R Z5761 u109 109)⟩,⟨(R u91 Z535 91),(R Z2611 u82 82),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z6308 u88 88)⟩,⟨(R u57 Z1242 57),Z2888,(R (R (R Z4900 u12 12) u76 76) u127 127),Z7823⟩,⟨Z1885,Z3357,(R Z5288 u109 109),Z1885⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u46 Z2304 46),Z4709,(R (R Z5822 u109 109) u127 127)⟩,⟨(R u7 Z723 7),Z2667,(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z6432 u83 83)⟩,⟨Z1659,(R u121 Z2956 121),(R Z5030 u109 109),Z1659⟩,⟨(R Z1974 u110 110),Z3506,(R Z5342 u96 96),(R Z1974 u110 110)⟩⟩,⟨⟨(R u7 Z336 7),Z2413,(R (R Z4762 u12 12) u76 76),(R Z5988 u88 88)⟩,⟨(R (R Z942 u23 23) u27 27),Z2703,(R (R Z4861 u12 12) u76 76),(R Z6628 u119 119)⟩,⟨Z1746,(R u57 Z3030 57),Z5081,Z1746⟩,⟨Z2053,Z3656,(R Z5535 u93 93),Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2207,Z3821,(R (R Z5652 u96 96) u127 127)⟩,⟨Z483,(R u121 Z2542 121),(R (R Z4788 u12 12) u76 76),Z6216⟩,⟨Z1079,(R u126 Z2815 126),(R (R Z4884 u12 12) u76 76),(R Z6889 u85 85)⟩,⟨Z1823,Z3318,(R Z5191 u127 127),Z1823⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2254,Z3868,(R Z5765 u109 109)⟩,⟨Z609,Z2620,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R (R Z6352 u82 82) u83 83)⟩,⟨(R u28 Z1302 28),Z2916,Z4904,(R u28 Z1302 28)⟩,⟨Z1903,Z3385,Z5303,Z1903⟩⟩,⟨⟨Z270,(R u62 (R u46 Z2356 46) 62),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z5832 u109 109)⟩,⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),Z2674,(R (R (R Z4842 u12 12) u76 76) u100 100),(R (R Z6452 u85 85) u88 88)⟩,⟨(R u65 Z1692 65),(R u121 Z2961 121),(R Z5050 u127 127),(R u65 Z1692 65)⟩,⟨(R u7 Z1987 7),Z3546,(R Z5349 u96 96),(R u7 Z1987 7)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R Z4766 u12 12) u76 76),(R Z6028 u119 119)⟩,⟨Z973,(R Z2713 u100 100),(R (R Z4866 u12 12) u76 76),(R Z6652 u119 119)⟩,⟨Z1758,(R u121 (R u91 Z3048 91) 121),(R (R Z5107 u93 93) u109 109),Z1758⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z3691,(R Z5578 u93 93),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2222,Z3827,(R Z5691 u100 100)⟩,⟨(R Z487 u76 76),(R u121 Z2551 121),(R (R Z4792 u12 12) u76 76),(R Z6244 u83 83)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z2827,(R (R Z4891 u12 12) u76 76),Z6895⟩,⟨Z1831,Z3326,(R (R Z5234 u93 93) u127 127),Z1831⟩⟩,⟨⟨Z164,Z2271,Z3882,(R Z5782 u127 127)⟩,⟨Z680,Z2631,(R (R (R (R Z4830 u12 12) u76 76) u96 96) u109 109),(R Z6380 u82 82)⟩,⟨(R (R u91 (R Z1391 u83 83) 91) u92 92),(R (R Z2930 u88 88) u128 128),(R (R Z4983 u96 96) u109 109),(R (R u91 (R Z1391 u83 83) 91) u92 92)⟩,⟨(R (R Z1922 u69 69) u109 109),Z3428,Z5307,(R (R Z1922 u69 69) u109 109)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R u62 (R u46 Z2364 46) 62),(R (R Z4751 u12 12) u76 76),Z5850⟩,⟨(R u1 Z814 1),Z2683,(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z6484 u85 85)⟩,⟨(R u65 Z1700 65),(R u126 (R u121 Z2992 121) 126),(R Z5065 u109 109),(R u65 Z1700 65)⟩,⟨(R u7 Z1996 7),Z3568,Z5371,(R u7 Z1996 7)⟩⟩,⟨⟨(R u7 Z344 7),Z2459,(R (R (R Z4772 u12 12) u76 76) u100 100),Z6044⟩,⟨(R u28 Z978 28),(R (R Z2740 u54 54) u61 61),(R (R Z4871 u12 12) u76 76),(R Z6672 u119 119)⟩,⟨Z1773,Z3071,(R Z5117 u96 96),Z1773⟩,⟨(R u121 Z2117 121),Z3756,(R (R Z5589 u96 96) u100 100),(R u121 Z2117 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2171,Z3780,(R Z5621 u96 96)⟩,⟨(R u65 Z424 65),Z2498,(R (R Z4778 u12 12) u76 76),Z6080⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R u126 Z2800 126),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z6708 u119 119)⟩,⟨Z1805,(R u126 (R u121 Z3155 121) 126),Z5155,Z1805⟩⟩,⟨⟨(R u65 Z63 65),Z2238,Z3835,Z5734⟩,⟨(R (R Z517 u12 12) u27 27),(R (R Z2586 u54 54) u58 58),(R (R Z4797 u12 12) u76 76),Z6276⟩,⟨(R Z1204 u23 23),(R Z2848 u23 23),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z6900 u119 119)⟩,⟨Z1843,Z3351,Z5280,Z1843⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z2294 u76 76) u100 100),Z4123,(R Z5817 u109 109)⟩,⟨(R u7 Z714 7),(R (R Z2661 u83 83) u119 119),(R (R (R Z4835 u12 12) u76 76) u96 96),(R Z6420 u83 83)⟩,⟨Z1464,(R u121 Z2951 121),(R Z5013 u109 109),Z1464⟩,⟨Z1954,Z3501,(R Z5312 u127 127),Z1954⟩⟩,⟨⟨(R u7 Z315 7),Z2402,(R (R Z4759 u12 12) u76 76),Z5972⟩,⟨Z885,Z2696,(R (R Z4857 u12 12) u76 76),(R Z6520 u88 88)⟩,⟨Z1729,(R u57 Z3020 57),(R Z5072 u127 127),Z1729⟩,⟨Z2044,Z3649,(R Z5417 u127 127),Z2044⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z2188 u110 110),Z3801,(R (R Z5630 u96 96) u109 109)⟩,⟨Z459,(R u121 Z2535 121),(R (R (R Z4785 u12 12) u76 76) u93 93),Z6108⟩,⟨(R Z1046 u23 23),(R u126 Z2809 126),(R (R (R Z4881 u12 12) u76 76) u109 109),Z6886⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z3233 u31 31) u61 61) u64 64),Z5176,(R (R (R Z1816 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2248,Z3861,(R Z5762 u109 109)⟩,⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z2612 u82 82),(R (R (R Z4823 u12 12) u76 76) u93 93),Z6324⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2899 u54 54) u64 64),(R (R Z4901 u12 12) u76 76),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1894,Z3373,(R Z5290 u109 109),Z1894⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2310,(R (R Z4735 u12 12) u76 76),(R Z5824 u109 109)⟩,⟨Z762,Z2669,(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z6436 u83 83)⟩,⟨(R u1 Z1663 1),(R u121 Z2958 121),(R Z5034 u109 109),(R u1 Z1663 1)⟩,⟨(R Z1976 u110 110),Z3517,(R Z5343 u96 96),(R Z1976 u110 110)⟩⟩,⟨⟨(R u7 Z337 7),Z2423,(R (R Z4763 u12 12) u76 76),Z6008⟩,⟨Z970,Z2705,(R (R Z4862 u12 12) u76 76),Z6632⟩,⟨Z1755,(R u57 Z3032 57),Z5083,Z1755⟩,⟨Z2055,Z3663,(R (R Z5559 u93 93) u109 109),Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2210,Z3823,(R Z5653 u100 100)⟩,⟨Z484,(R u121 Z2544 121),(R (R Z4789 u12 12) u76 76),(R Z6232 u119 119)⟩,⟨Z1088,(R u126 Z2816 126),(R (R Z4886 u12 12) u76 76),(R Z6890 u88 88)⟩,⟨Z1825,Z3320,(R Z5192 u127 127),Z1825⟩⟩,⟨⟨Z141,Z2256,Z3875,Z5768⟩,⟨Z615,Z2623,(R (R (R Z4827 u12 12) u76 76) u96 96),(R (R Z6356 u82 82) u85 85)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z2925 u119 119) u128 128),Z4932,(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z1918 u103 103) u109 109),Z3388,Z5304,(R (R Z1918 u103 103) u109 109)⟩⟩,⟨⟨Z293,(R u62 (R u46 Z2358 46) 62),(R (R Z4745 u12 12) u76 76),(R Z5833 u109 109)⟩,⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z2678,(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z6468 u85 85)⟩,⟨(R u65 Z1694 65),(R u121 Z2962 121),(R Z5059 u93 93),(R u65 Z1694 65)⟩,⟨(R u7 Z1992 7),Z3547,(R Z5350 u96 96),(R u7 Z1992 7)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z4767 u12 12) u76 76) u127 127),Z6030⟩,⟨(R u28 Z975 28),(R Z2717 u100 100),(R (R (R Z4867 u12 12) u76 76) u127 127),Z6656⟩,⟨(R Z1760 u100 100),(R u121 Z3058 121),(R Z5110 u93 93),(R Z1760 u100 100)⟩,⟨(R u57 Z2086 57),Z3719,(R (R Z5580 u93 93) u127 127),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2224,Z3828,(R Z5705 u100 100)⟩,⟨(R Z489 u76 76),Z2560,(R (R Z4793 u12 12) u76 76),(R Z6248 u85 85)⟩,⟨Z1195,Z2830,(R (R Z4892 u12 12) u76 76),Z6896⟩,⟨Z1833,Z3331,(R (R Z5239 u96 96) u109 109),Z1833⟩⟩,⟨⟨(R Z166 u12 12),Z2274,Z3883,Z5783⟩,⟨(R (R Z702 u94 94) u110 110),Z2632,(R (R (R Z4831 u12 12) u76 76) u96 96),(R Z6392 u82 82)⟩,⟨(R u28 Z1405 28),(R u57 Z2939 57),(R Z4984 u96 96),(R u28 Z1405 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z3473,Z5308,(R (R (R Z1923 u69 69) u103 103) u109 109)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R u62 (R u46 Z2365 46) 62),(R (R Z4752 u12 12) u76 76),Z5863⟩,⟨(R u1 Z817 1),Z2684,(R (R (R Z4847 u12 12) u76 76) u100 100),(R (R Z6492 u85 85) u119 119)⟩,⟨(R u65 Z1701 65),(R u126 (R u121 Z2996 121) 126),Z5068,(R u65 Z1701 65)⟩,⟨(R u7 Z1997 7),Z3589,Z5380,(R u7 Z1997 7)⟩⟩,⟨⟨Z387,Z2461,(R (R Z4773 u12 12) u76 76),(R Z6052 u83 83)⟩,⟨(R u28 Z981 28),(R (R Z2741 u54 54) u61 61),(R (R Z4872 u12 12) u76 76),Z6680⟩,⟨Z1787,(R (R Z3092 u58 58) u64 64),(R Z5118 u96 96),Z1787⟩,⟨(R u121 Z2119 121),Z3763,(R Z5599 u96 96),(R u121 Z2119 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z2183 u110 110),Z3784,(R Z5622 u96 96)⟩,⟨(R u65 Z427 65),(R u57 Z2509 57),(R (R Z4780 u12 12) u76 76),Z6084⟩,⟨Z1032,(R u126 Z2803 126),(R (R (R Z4877 u12 12) u76 76) u109 109),Z6713⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R u126 Z3197 126),(R Z5167 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z65 65),Z2239,Z3854,Z5736⟩,⟨(R (R Z518 u12 12) u27 27),Z2607,(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z6292 u119 119)⟩,⟨(R Z1205 u23 23),Z2878,(R (R Z4898 u12 12) u76 76),Z7078⟩,⟨Z1871,Z3353,Z5283,Z1871⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R u46 Z2297 46),(R Z4633 u109 109),(R Z5819 u109 109)⟩,⟨(R u7 Z716 7),(R (R Z2665 u83 83) u119 119),(R (R (R Z4836 u12 12) u76 76) u96 96),(R Z6424 u83 83)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R u121 Z2954 121),Z5014,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z1963,Z3503,(R (R Z5340 u96 96) u100 100),Z1963⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z2404,(R (R (R Z4760 u12 12) u76 76) u109 109),(R Z5980 u83 83)⟩,⟨(R (R Z938 u23 23) u27 27),Z2699,(R (R Z4859 u12 12) u76 76),(R Z6524 u88 88)⟩,⟨Z1743,(R u57 Z3021 57),(R Z5076 u100 100),Z1743⟩,⟨Z2047,Z3651,(R (R Z5519 u93 93) u96 96),Z2047⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2189,Z3803,(R Z5636 u96 96)⟩,⟨Z473,(R u121 Z2538 121),(R (R (R Z4786 u12 12) u76 76) u96 96),(R Z6168 u119 119)⟩,⟨(R Z1049 u23 23),(R u126 Z2812 126),(R (R (R (R Z4882 u12 12) u76 76) u109 109) u127 127),(R Z6887 u82 82)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z3234 u31 31) u61 61) u64 64),Z5184,(R (R Z1817 u67 67) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2250,Z3862,(R Z5763 u109 109)⟩,⟨Z599,Z2613,(R (R (R Z4824 u12 12) u76 76) u93 93),Z6328⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z2900 u54 54) u64 64),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z1895,Z3382,(R (R Z5291 u109 109) u127 127),Z1895⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 (R u46 Z2351 46) 62),(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z5828 u109 109)⟩,⟨Z774,Z2671,(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z6440 u83 83)⟩,⟨(R u1 Z1672 1),(R u121 Z2959 121),Z5047,(R u1 Z1672 1)⟩,⟨(R u7 Z1981 7),Z3519,(R Z5345 u96 96),(R u7 Z1981 7)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z4764 u12 12) u76 76),Z6020⟩,⟨Z971,Z2707,(R (R Z4863 u12 12) u76 76),Z6636⟩,⟨Z1756,(R u121 Z3046 121),Z5084,Z1756⟩,⟨Z2070,Z3665,(R (R Z5562 u93 93) u109 109),Z2070⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2212,Z3825,(R Z5661 u100 100)⟩,⟨Z485,(R u121 Z2548 121),(R (R Z4790 u12 12) u76 76),Z6236⟩,⟨(R (R (R (R Z1124 u82 82) u85 85) u88 88) u94 94),(R u126 Z2818 126),(R (R Z4887 u12 12) u76 76),Z6893⟩,⟨Z1827,Z3322,(R Z5200 u109 109),Z1827⟩⟩,⟨⟨Z160,Z2259,Z3880,Z5779⟩,⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z2625,(R (R (R Z4828 u12 12) u76 76) u96 96),(R (R Z6360 u82 82) u88 88)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z2926 u88 88) u119 119) u128 128),(R Z4944 u109 109),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z3422,Z5305,(R (R (R Z1919 u69 69) u103 103) u109 109)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u62 (R u46 Z2360 46) 62),(R (R Z4746 u12 12) u76 76),(R (R Z5834 u109 109) u127 127)⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z2680,(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z6472 u85 85)⟩,⟨(R u65 Z1695 65),(R u121 Z2963 121),(R Z5061 u100 100),(R u65 Z1695 65)⟩,⟨(R u7 Z1993 7),Z3550,(R (R Z5351 u96 96) u127 127),(R u7 Z1993 7)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z4768 u12 12) u76 76),Z6032⟩,⟨Z976,Z2719,(R (R (R Z4868 u12 12) u76 76) u109 109),Z6660⟩,⟨(R Z1761 u100 100),(R u121 (R u91 Z3059 91) 121),(R (R Z5114 u93 93) u127 127),(R Z1761 u100 100)⟩,⟨(R u57 Z2095 57),Z3722,(R Z5581 u93 93),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2226,Z3829,Z5712⟩,⟨(R Z492 u76 76),(R (R Z2581 u54 54) u58 58),(R (R Z4794 u12 12) u76 76),(R Z6252 u88 88)⟩,⟨Z1197,Z2836,(R (R Z4894 u12 12) u76 76),Z6897⟩,⟨Z1836,Z3333,(R Z5242 u96 96),Z1836⟩⟩,⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z2280,Z3884,(R Z5785 u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),Z2634,(R (R (R Z4832 u12 12) u76 76) u96 96),(R (R Z6400 u82 82) u119 119)⟩,⟨(R u28 Z1407 28),(R u57 Z2946 57),(R Z4991 u100 100),(R u28 Z1407 28)⟩,⟨Z1924,Z3488,(R Z5309 u127 127),Z1924⟩⟩,⟨⟨(R u7 Z304 7),(R u62 (R u46 Z2367 46) 62),(R (R (R Z4755 u12 12) u76 76) u96 96),(R Z5868 u127 127)⟩,⟨(R u1 Z823 1),Z2686,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R Z6508 u88 88)⟩,⟨Z1712,(R u126 (R u121 Z2997 121) 126),Z5069,Z1712⟩,⟨Z2030,Z3613,(R Z5389 u127 127),Z2030⟩⟩,⟨⟨(R u1 Z398 1),Z2485,(R (R Z4774 u12 12) u76 76),(R Z6056 u85 85)⟩,⟨(R u28 Z987 28),(R Z2766 u119 119),(R (R Z4873 u12 12) u76 76),(R Z6688 u119 119)⟩,⟨Z1788,(R (R Z3119 u92 92) u128 128),(R Z5120 u96 96),Z1788⟩,⟨(R u121 Z2125 121),Z3775,(R Z5606 u96 96),(R u121 Z2125 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12386 ok12386)
