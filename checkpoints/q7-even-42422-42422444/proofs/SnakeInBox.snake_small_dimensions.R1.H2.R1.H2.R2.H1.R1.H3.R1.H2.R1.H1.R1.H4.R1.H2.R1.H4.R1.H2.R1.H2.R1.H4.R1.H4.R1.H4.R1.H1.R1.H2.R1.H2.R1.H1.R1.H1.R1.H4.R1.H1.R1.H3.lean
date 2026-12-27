import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30534 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 6715425585324827770924) (lf 14966595743) (lf 14966595743)) (node (lf 1417373) (lf 7010429357724455305228) (lf 1417373) (lf 1417373)) (lf 123709957996704)) (node (node (lf 614411) (lf 94567328989228) (lf 614411) (lf 614411)) (node (lf 125905424130181) (lf 918833287144243252) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 7231862348601457147924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 925773)) (node (node (lf 1543675923) (lf 702645112806801432) (lf 1543675923) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7584096337) (lf 7453376426261984362564) (lf 7584096337) (lf 7584096337)) (lf 16577781975)) (node (node (lf 1677910025) (lf 963856090218020892) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 8855464099248444571744) (lf 12148170899) (lf 12148170899)) (lf 15034138776) (lf 3227943))) (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884619280) (lf 116559775957036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1144019321196298398) (lf 7231817308207136849932) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15369781412)) (node (node (lf 7527046280383705464964) (lf 102263910383674) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617059377319) (lf 112162400469046) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 7305703369191469744150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058063)) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611185293) (lf 131956697071716) (lf 11611185293) (lf 11611185293)) (lf 6107603027) (lf 140204243140798)) (node (node (lf 32437539397651) (lf 8486276985408123666472) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 5903588682303826657288) (lf 1499191) (lf 1499191)) (lf 120410617757850) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 8412670155297269645356) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7305703363693911605260) (lf 15235375299) (lf 15235375299)) (lf 131407143297191)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 1035927976967716918) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 720660609754202138) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665)) (node (node (lf 7822122132367603810436) (lf 1035911485232824344) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 954875279242330188) (lf 16040468655) (lf 16040468655)) (lf 186922681532436) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 112161460944936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986125593821334) (lf 675614717875765256) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 105785658223678075989245982) (lf 3547567))) (node (node (node (lf 1368199) (lf 756690508633669660) (lf 1368199) (lf 1368199)) (node (lf 29140078370853) (lf 94566053920812) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 6272586620770541846548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584161893)) (node (node (lf 5435957257) (lf 116557293224020) (lf 5435957257) (lf 5435957257)) (node (lf 92919941079177) (lf 13691076684) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 7231979450987862016036) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 1026937271326900308) (lf 97318390276241) (lf 97318390276241)) (lf 14967038103) (lf 3277083)) (node (node (lf 10805813389) (lf 8043744278822639026216) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 7674701293364533772296) (lf 1531963) (lf 1531963)) (lf 140202699579551) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 810742498040643628) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705583) (lf 7674512144379207122956) (lf 69823216705583) (lf 69823216705583)) (lf 15504023779)) (node (node (lf 1663115) (lf 12080734260) (lf 1663115) (lf 1663115)) (node (lf 6641602578041397330052) (lf 8412679166894570913844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094343) (lf 891794097059708948) (lf 7047094343) (lf 7047094343)) (lf 630829)) (node (node (lf 12013707411) (lf 8412490000317058220056) (lf 12013707411) (lf 12013707411)) (node (lf 837765199679471754) (lf 125358956118106) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353743) (lf 909835983359918150) (lf 132506252353743) (lf 132506252353743)) (lf 8121147497)) (node (node (lf 2214797321) (lf 8855464061865049227292) (lf 2214797321) (lf 2214797321)) (node (lf 12550824099) (lf 1035953266674679908) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3162411))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 125355869110316) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 6051252709085342334988) (lf 1597507) (lf 1597507)) (lf 61029942616135)) (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 7674728322658879438870) (lf 120410416455883) (lf 120410416455883)) (lf 140203773452495)) (node (node (lf 86321931657363) (lf 10201415704) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 14698586323) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 9371720700947792756776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691307031) (lf 6272559592575707807752) (lf 3691307031) (lf 3691307031)) (lf 53332690034767) (lf 3277113))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 6778626117) (lf 8191210129628363997196) (lf 6778626117) (lf 6778626117)) (lf 1071983720075411622)) (node (node (lf 1695883) (lf 1138794) (lf 1695883) (lf 1695883)) (node (lf 7046766631) (lf 125356808634426) (lf 7046766631) (lf 7046766631)) (node (lf 114362968260748) (lf 7231979448788838760480) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752)) (node (node (lf 7822230220957885309060) (lf 7895963154052764991516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 8486529206778466173004) (lf 12819226791) (lf 12819226791)) (lf 14295802005) (lf 3244303)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 3691421721) (lf 7305631303900850290696) (lf 3691421721) (lf 3691421721)) (lf 123710025195679) (lf 3293511))) (node (node (node (lf 79790579942186610048679940) (lf 774711504212951080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912860231) (lf 7453178241490100633620) (lf 6912860231) (lf 6912860231)) (lf 8121098345)) (node (node (lf 9731940489) (lf 119856096542810) (lf 9731940489) (lf 9731940489)) (node (lf 96768366002340) (lf 119860995244116) (lf 96768366002340) (lf 96768366002340)) (node (lf 14966989007) (lf 792726999885283370) (lf 14966989007) (lf 14966989007)) (lf 8523817079)) (node (node (lf 118209782210711) (lf 119857237147676) (lf 118209782210711) (lf 118209782210711)) (node (lf 797232803100295312) (lf 981902374564741206) (lf 797232803100295312) (lf 797232803100295312)) (lf 122609976631495) (lf 3440925)) (node (node (lf 2214846487) (lf 981877084857778216) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 8191237149027105013768) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9371954918371161129118) (lf 3473751)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 7896026213243641315372) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 6051207673089068548108) (lf 105015911309487) (lf 105015911309487)) (lf 15504007331)) (node (node (lf 81000833945388945089052676) (lf 12214919222) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 720658410730946582) (lf 5436383241) (lf 5436383241)) (lf 69826572574823)) (node (node (lf 14161207443) (lf 810731502924365848) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 14630715482) (lf 24741897609229) (lf 24741897609229)) (lf 132506252353681) (lf 1720444884563640414)) (node (node (lf 10805780631) (lf 6715389554328785485864) (lf 10805780631) (lf 10805780631)) (node (lf 3557187605) (lf 1080989262948466788) (lf 3557187605) (lf 3557187605)) (lf 1558295504352788506) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 11543707692) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 7231844329804901122060) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798918)) (node (node (lf 385035) (lf 14362435670) (lf 385035) (lf 385035)) (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982156300426) (lf 936831192845123606) (lf 981897982156300426) (lf 981897982156300426)) (lf 1080995317645164718)) (node (node (lf 117110136283283) (lf 7822338305145354944536) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 983146) (lf 4228243499) (lf 4228243499)) (lf 14430134467) (lf 3514795)) (node (node (lf 102814874558611) (lf 810740299956912168) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 7674512142180183867400) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701911) (lf 3440955))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 6272568606372032331796) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755045)) (node (node (lf 1433759) (lf 1106040) (lf 1433759) (lf 1433759)) (node (lf 2751766537) (lf 8855464078357723643962) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 909815092638990368) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 84022336846697872777953286) (lf 756690507358601244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 1035940072535146572) (lf 1450033) (lf 1450033)) (lf 12618104422856248672326) (lf 3227925)) (node (node (lf 18143888187405) (lf 131952670539816) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623129) (lf 6125057697579801018376) (lf 8120623129) (lf 8120623129)) (lf 140202833862863) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 92368305733672) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 6125039689778361270292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449960491)) (node (node (lf 10805715081) (lf 131950724382826) (lf 10805715081) (lf 10805715081)) (node (lf 96768365985928) (lf 14227947604) (lf 96768365985928) (lf 96768365985928)) (node (lf 16040714443) (lf 891806191687614506) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 7896026205551489900678) (lf 131951865233436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1080961229026295952) (lf 9371981935014948159574) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9076798001593970114710) (lf 3211553)) (node (node (lf 4228112411) (lf 1026913082071089192) (lf 4228112411) (lf 4228112411)) (node (lf 12550758555) (lf 936823496263729160) (lf 12550758555) (lf 12550758555)) (lf 53332689952801) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 8412553061706957799468) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833775) (lf 6051225687487578062860) (lf 140200551833775) (lf 140200551833775)) (lf 6778560549)) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120685952419553286) (lf 1080962874132480052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477237857080344584) (lf 7010501420816051503126) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 15033253984) (lf 11611234469) (lf 11611234469)) (lf 1080987069898670224) (lf 140204310388959)) (node (node (lf 10805780617) (lf 7895981175048344272936) (lf 10805780617) (lf 10805780617)) (node (lf 12148170901) (lf 131949449314410) (lf 12148170901) (lf 12148170901)) (lf 122610245001371) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505680) (lf 8412634126500250615852) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 738667311682322444) (lf 13624729795) (lf 13624729795)) (lf 131407143526567)) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786663461) (lf 8412634131997808754742) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 7010483408616565243930) (lf 44535388921869) (lf 44535388921869)) (lf 1974385)) (node (node (lf 117110136316053) (lf 954846691940007960) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 17046683768) (lf 7449600047) (lf 7449600047)) (lf 8043744303020015894674) (lf 3260681)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (node (lf 135801968320663) (lf 7231799291609604079624) (lf 135801968320663) (lf 135801968320663)) (lf 69825364418591) (lf 3244351))) (node (node (node (lf 319495) (lf 1008889888743620632) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 8855464070661142249516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 7674521155976508391444) (lf 125908377182341) (lf 125908377182341)) (lf 8121032807)) (node (node (lf 1187857) (lf 112159515033676) (lf 1187857) (lf 1187857)) (node (lf 7046832169) (lf 117661435084876) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 7010510435711887654948) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 8855211860285916020764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914660876304) (lf 963886876543598676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14430134471) (lf 3277079)) (node (node (lf 10805813403) (lf 8486421100596199784488) (lf 10805813403) (lf 10805813403)) (node (lf 8120508441) (lf 747672311913824264) (lf 8120508441) (lf 8120508441)) (lf 122610245099679) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 11543085063) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 95119098552453) (lf 12080463924) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583311200390) (lf 7305631310497920057364) (lf 963883583311200390) (lf 963883583311200390)) (lf 876645)) (node (node (lf 14027071633) (lf 85772107743256) (lf 14027071633) (lf 14027071633)) (node (lf 90067113590792198824411146) (lf 119861129461846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 7674737351848366751806) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 13745439023113) (lf 954848890023739420) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 8855464095949909688410) (lf 3959857203) (lf 3959857203)) (lf 15101239449) (lf 3195173)) (node (node (lf 6375858207) (lf 1080956277062713384) (lf 6375858207) (lf 6375858207)) (node (lf 1532077) (lf 6051198665889813790732) (lf 1532077) (lf 1532077)) (lf 15101321425) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 98967589650476) (lf 10671579287) (lf 10671579287)) (node (lf 102266662387868) (lf 7231790286609372577804) (lf 102266662387868) (lf 102266662387868)) (lf 1859683)) (node (node (lf 1155211) (lf 1080958477897957420) (lf 1155211) (lf 1155211)) (node (lf 125906229502117) (lf 918833288083767348) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399685) (lf 7305703368091958116372) (lf 5436399685) (lf 5436399685)) (lf 925741)) (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (node (lf 783720904639398026) (lf 14362280022) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965201) (lf 7674737355146901635140) (lf 7583965201) (lf 7583965201)) (lf 16577781943)) (node (node (lf 18143619751945) (lf 8486484144393913319452) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550856883) (lf 1080987063925211232) (lf 12550856883) (lf 12550856883)) (lf 15034122392) (lf 3260711))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 10625756950164750401552) (lf 117659287601196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1144019321196232862) (lf 7305604284502109274124) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 125909249589412)) (node (node (lf 7527046286980976582794) (lf 102263910498362) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338443943) (lf 116560447045686) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385855918090) (lf 7674638250666331865110) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507192058031)) (node (node (lf 29139004465157) (lf 123155503644696) (lf 29139004465157) (lf 29139004465157)) (node (lf 792728653582860428) (lf 15301804132) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107619411) (lf 140203706269886)) (node (node (lf 50031738724379) (lf 774711501998358568) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405351) (lf 5534689829625983565832) (lf 3691405351) (lf 3691405351)) (lf 999919527894007962) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 954857686116761644) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 7674638245168773726220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295)) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 100063612059702) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 7231979445490303877146) (lf 114912724033677) (lf 114912724033677)) (lf 132507191877809)) (node (node (lf 7822230220957885309074) (lf 83570937643032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11745452199) (lf 963882478497087564) (lf 11745452199) (lf 11745452199)) (lf 14295916741) (lf 3293453)) (node (node (lf 8043618172539944263818) (lf 116559507521576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220062870) (lf 5903651732698609958920) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025195735) (lf 3211591))) (node (node (node (lf 1630343) (lf 810733704162213916) (lf 1630343) (lf 1630343)) (node (lf 55528357437477) (lf 1144008871808679980) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839556) (lf 7010456383720266088468) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8121032805)) (node (node (lf 3288604689) (lf 117656804851798) (lf 3288604689) (lf 3288604689)) (node (lf 97318121824393) (lf 131955086458956) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 792724800862027814) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 118209782161559) (lf 102265050841116) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 1080980466318524500) (lf 132503030833321) (lf 132503030833321)) (lf 16577650887) (lf 3293467)) (node (node (lf 720662262378037388) (lf 963862686348263464) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 855758702970912776) (lf 34638576050203) (lf 34638576050203)) (lf 9371954918371161194702) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 810742498980167724) (lf 14966579351) (lf 14966579351)) (node (lf 11732412989545260630046) (lf 8191020978444014092300) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789635)) (node (node (lf 1155085) (lf 918833289358835764) (lf 1155085) (lf 1155085)) (node (lf 8412490009117514285188) (lf 963869284357554228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436399625) (lf 936830093333495828) (lf 5436399625) (lf 5436399625)) (lf 1957999)) (node (node (lf 14161191059) (lf 8855211858086892765208) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 936857581124190278) (lf 132506252353741) (lf 132506252353741)) (lf 206716307161192)) (node (node (lf 84122774184073) (lf 1035913684256079900) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 1080989262411546724) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275530) (lf 3195179))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 126455380754476) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 6125039685380314759180) (lf 4765294659) (lf 4765294659)) (lf 61029942616103)) (node (node (lf 385041) (lf 14227767307) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 7674737329858134196246) (lf 120410282221763) (lf 120410282221763)) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 15436021862) (lf 4228259887) (lf 4228259887)) (lf 14295916739) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 98967321215016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 7010429355525432049672) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 3309881))) (node (node (node (lf 13221601413) (lf 819738704393715736) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 981879283881033772) (lf 12013838499) (lf 12013838499)) (node (lf 6778691653) (lf 909804097522712588) (lf 6778691653) (lf 6778691653)) (lf 1108012517094375590)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (node (lf 57727112241161) (lf 126456320278586) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 8191210140623480274976) (lf 112713499443340) (lf 112713499443340)) (lf 132507124760752)) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 1026932872340865100) (lf 16040452263) (lf 16040452263)) (lf 117112082825364) (lf 3260687)) (node (node (lf 18143888236565) (lf 125355600674856) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623157) (lf 7674566185375712411656) (lf 8120623157) (lf 8120623157)) (lf 123710025162959) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 837761898996252712) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528894275589) (lf 112162266251316) (lf 55528894275589) (lf 55528894275589)) (node (lf 6912925767) (lf 7674539170375017906196) (lf 6912925767) (lf 6912925767)) (lf 66528037642281)) (node (node (lf 10805715085) (lf 1144034160575987719) (lf 10805715085) (lf 10805715085)) (node (lf 792726454291169416) (lf 123159530176596) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040730831) (lf 7231979454286396899370) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 6715326495144419672198) (lf 125354795368476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328744) (lf 9371927891819419615318) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 118211661586583) (lf 3490077)) (node (node (lf 4228128799) (lf 1008898682622050344) (lf 4228128799) (lf 4228128799)) (node (lf 12819325099) (lf 882780300735184904) (lf 12819325099) (lf 12819325099)) (lf 9371954918370892693662) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 8486322023603420708908) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911309471) (lf 6272568601973985820684) (lf 105015911309471) (lf 105015911309471)) (lf 1035953273856082082)) (node (node (lf 81000834017446539126980612) (lf 12214255627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88858040197222780681601030) (lf 1026919679140855860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7046995977) (lf 6125057705276382412822) (lf 7046995977) (lf 7046995977)) (lf 69826438324327)) (node (node (lf 12013756563) (lf 810731503863889944) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 139652607492186) (lf 3020251173) (lf 3020251173)) (lf 1080987069898670284) (lf 1720444884563640382)) (node (node (lf 10268893321) (lf 6862963506918730334248) (lf 10268893321) (lf 10268893321)) (node (lf 3557072917) (lf 126451891126374) (lf 3557072917) (lf 3557072917)) (lf 12765570287405265141786) (lf 3178801))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 725166411895472272) (lf 139649520484396) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13624713411) (lf 7305631306099873546252) (lf 13624713411) (lf 13624713411)) (lf 108203214755541699262988326)) (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (node (lf 8486322024707362447494) (lf 12214796342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 981896882577490058) (lf 6051252716781923729434) (lf 981896882577490058) (lf 981896882577490058)) (lf 1144046262788145326)) (node (node (lf 117108525703317) (lf 8412634115505134338072) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 17046683754) (lf 7449468971) (lf 7449468971)) (lf 14430134419) (lf 3383707)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 666607518621007880) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451415) (lf 3506491))) (node (node (node (lf 7231862348606289805445) (lf 10200743947) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 1008900881645305900) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 7010438369321756573716) (lf 125908377247941) (lf 125908377247941)) (lf 7047274597)) (node (node (lf 1695903) (lf 1138808) (lf 1695903) (lf 1695903)) (node (lf 7046766629) (lf 9371972912422530613306) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 936836690403262496) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 84023517438318590189256710) (lf 94568469331996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 1080976068272013388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12618104422856248672278) (lf 3162391)) (node (node (lf 1279039888305635348) (lf 11275272232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 3557105689) (lf 6493992579054663139336) (lf 3557105689) (lf 3557105689)) (lf 140202833862815) (lf 3195211))) (node (node (node (lf 684626317392527492) (lf 1080956277062172679) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905424130211) (lf 123157382692916) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007486173379) (lf 6272613642368306118676) (lf 127007486173379) (lf 127007486173379)) (lf 7181262891)) (node (node (lf 11879456905) (lf 9329115242) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 7305793463174249873470) (lf 14966972615) (lf 14966972615)) (lf 8523800663)) (node (node (lf 7896026205551422750854) (lf 10469965852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961228892078224) (lf 1080981566367072342) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15101255893) (lf 3244321)) (node (node (lf 6375596059) (lf 8855473075661373751336) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 5534689831825006821388) (lf 105015911211163) (lf 105015911211163)) (lf 193520556818512) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 8855274919476792344620) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833759) (lf 6125012663782550487052) (lf 140200551833759) (lf 140200551833759)) (lf 13134550210374361710628)) (node (node (lf 112711552835717) (lf 12483387450) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 1080962874669400116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477237857751433224) (lf 8191102048734865047574) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 110621361578709332299202606)) (node (node (lf 29139004465171) (lf 112160387203096) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 15033368672) (lf 11879686309) (lf 11879686309)) (lf 1080987069898653840) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 8043555127638289121320) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517816152213) (lf 139646433427562) (lf 99517816152213) (lf 99517816152213)) (lf 122060489244874) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821472912) (lf 918828889097732140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 7305676342096147333132) (lf 14161600707) (lf 14161600707)) (lf 127008828350631)) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 2751782949) (lf 918834386655871030) (lf 2751782949) (lf 2751782949)) (node (lf 5167996941) (lf 7231844337501482516506) (lf 5167996941) (lf 5167996941)) (lf 62129856913489)) (node (node (lf 117108525670533) (lf 8486484142194890063896) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 8412670172889455689804) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 3293449)) (node (node (lf 120409073901723) (lf 7896044225443127574568) (lf 120409073901723) (lf 120409073901723)) (node (lf 855784546461073558) (lf 7305586267904576503816) (lf 855784546461073558) (lf 855784546461073558)) (lf 105784551419033653416149022) (lf 3277119))) (node (node (node (lf 581639) (lf 1035911486507892760) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 1026915281094344748) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 675621314945531924) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66527500754985)) (node (node (lf 2214731789) (lf 1080976070084001868) (lf 2214731789) (lf 2214731789)) (node (lf 57727649128457) (lf 119860458373196) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 747687705076613156) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 981901275053113428) (lf 97318524526761) (lf 97318524526761)) (lf 14430134423) (lf 3293463)) (node (node (lf 10537361557) (lf 918826690074476584) (lf 10537361557) (lf 10537361557)) (node (lf 1405152774043533336) (lf 792708308187611144) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 140202699612367) (lf 3375445))) (node (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177349128326) (lf 7453205263087864905748) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 876621)) (node (node (lf 14027202705) (lf 8412417942723020161048) (lf 14027202705) (lf 14027202705)) (node (lf 90068884478223274941366282) (lf 125358687682646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223439) (lf 891817186803892286) (lf 6510223439) (lf 6510223439)) (lf 17114783975)) (node (node (lf 1677910037) (lf 954848890963263516) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 1035947768177016922) (lf 3959873587) (lf 3959873587)) (lf 15034138836) (lf 3227941)) (node (node (lf 10805829787) (lf 92367030665256) (lf 10805829787) (lf 10805829787)) (node (lf 1532061) (lf 6124985642184786214924) (lf 1532061) (lf 1532061)) (lf 15101321377) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 7527082324569524437036) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (lf 6913040483)) (node (node (lf 1269899) (lf 94567329103916) (lf 1269899) (lf 1269899)) (node (lf 125905692565637) (lf 954862084163272756) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047012421) (lf 7231979442191768993812) (lf 7047012421) (lf 7047012421)) (lf 827469)) (node (node (lf 10134659219) (lf 8486258962213521129496) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654346) (lf 139652339056726) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573325) (lf 891820485338775620) (lf 123709085573325) (lf 123709085573325)) (lf 16577650871)) (node (node (lf 2214797333) (lf 981870488727535644) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 1144037459111116896) (lf 12282388643) (lf 12282388643)) (lf 1794139) (lf 3309863))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 119858310889516) (lf 88521357631641) (lf 88521357631641)) (node (lf 1144019320927797406) (lf 7453178237092054122508) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15369535652)) (node (node (lf 7527046286980775231620) (lf 1144016569262653498) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 7231979443291280621590) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203907735759)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 6107586627) (lf 1148553160883421374)) (node (node (lf 50031738740763) (lf 8855211866882985787432) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309031) (lf 5682263782215928414216) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3522869))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 792710507210866700) (lf 1613893) (lf 1613893)) (lf 1108016365720846534)) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968260804) (lf 7305703374689027883040) (lf 114362968260804) (lf 114362968260804)) (lf 16175186128)) (node (node (lf 7822230218758660702340) (lf 6346436651858344083484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 981896876067078220) (lf 12819226795) (lf 12819226795)) (lf 14295916693) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 117659019165736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 7010483398720960593928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195727) (lf 3227975))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 1080958476622889004) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7231817312605183361044) (lf 1630279) (lf 1630279)) (lf 66527500738601)) (node (node (lf 5436088337) (lf 117657073287254) (lf 5436088337) (lf 5436088337)) (node (lf 97318121808009) (lf 13691191372) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448523) (lf 8191246172719034187814) (lf 14027448523) (lf 14027448523)) (lf 135255098540210)) (node (node (lf 100615985488019) (lf 112160655638556) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833297) (lf 116556286476372) (lf 132503030833297) (lf 132503030833297)) (lf 14430036119) (lf 3375389)) (node (node (lf 1302559) (lf 963862687287787560) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 7305793433487435923464) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8265145767599913156766) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (node (lf 11732696719070564040734) (lf 666609717644263436) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15369789603)) (node (node (lf 42334217805837) (lf 981883684142137396) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412526037914533249156) (lf 981883682867068980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047012361) (lf 7010483406417541988374) (lf 7047012361) (lf 7047012361)) (lf 62129856929895)) (node (node (lf 10403111059) (lf 774702706844860440) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 14630600794) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 1071965570348154950) (lf 123709085556881) (lf 123709085556881)) (lf 2089087)) (node (node (lf 10268893333) (lf 85769960898588) (lf 10268893333) (lf 10268893333)) (node (lf 6863008549520194945170) (lf 125352379498596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558297154224275482) (lf 3244331))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 11543593004) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 6272613637970259607564) (lf 5033730115) (lf 5033730115)) (lf 57731273252903)) (node (node (lf 647185) (lf 14228217940) (lf 647185) (lf 647185)) (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043708269824413548682) (lf 8191246163922941165590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144046262788341966)) (node (node (lf 117108257235091) (lf 10201530392) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 14295916691) (lf 3252619)) (node (node (lf 87421711769747) (lf 8486313014205142695976) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 7231790284410349322248) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034719) (lf 3359035))) (node (node (node (lf 11074183301) (lf 837753102903230488) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 8855419034664868462636) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 936825695286984716) (lf 117111747289283) (lf 117111747289283)) (lf 1108016365720617126)) (node (node (lf 1433735) (lf 16107266160) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 12483117114) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968211596) (lf 855771897110446112) (lf 114362968211596) (lf 114362968211596)) (lf 16174940336)) (node (node (lf 30238650343447) (lf 8264898035527627112476) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 8855464088253328293964) (lf 16040583343) (lf 16040583343)) (lf 1761367) (lf 3293455)) (node (node (lf 18143888236557) (lf 126455112319016) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691323417) (lf 8191075019440519381000) (lf 3691323417) (lf 3691323417)) (lf 140202833862871) (lf 3408201))) (node (node (node (lf 92919001325701) (lf 11275395112) (lf 92919001325701) (lf 92919001325701)) (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 693635713455046676) (lf 56630687883331) (lf 56630687883331)) (lf 7584161833)) (node (node (lf 11879456909) (lf 126453166194790) (lf 11879456909) (lf 11879456909)) (node (lf 92919873962120) (lf 125358553464916) (lf 92919873962120) (lf 92919873962120)) (node (lf 13893198023) (lf 855777394668585002) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 7895918115861830975622) (lf 126454307012636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 1008923972329013334) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804653068487) (lf 3522845)) (node (node (lf 6375612447) (lf 8486529186987256873000) (lf 6375612447) (lf 6375612447)) (node (lf 12819325083) (lf 7674737322161552801800) (lf 12819325083) (lf 12819325083)) (lf 9371950412022486253726) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 819749697295401004) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 6493929530858903093260) (lf 140200551866551) (lf 140200551866551)) (lf 1876069)) (node (node (lf 112709673787525) (lf 12214951990) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811084653856798556166) (lf 9371972909123995729972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 6272631657866327261206) (lf 7047094281) (lf 7047094281)) (lf 61030076833871)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229322190992) (lf 1720444884563509310)) (node (node (lf 10805780629) (lf 94569274638376) (lf 10805780629) (lf 10805780629)) (node (lf 1387137825643986964) (lf 1080990362460094566) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610245066955) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 8264866511433774596240) (lf 7822338316140471222316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 7453205258689818394636) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118569510)) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 139650191573046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 6125039693076896153626) (lf 981897982089117834) (lf 981897982089117834)) (lf 9372026984762097385646)) (node (node (lf 99516071190661) (lf 918817894920978456) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243495) (lf 16107110512) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 3178761)) (node (node (lf 120409073885339) (lf 819747498272145448) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 5903633718300100444168) (lf 135802505322663) (lf 135802505322663)) (lf 69825364451407) (lf 3522875))) (node (node (node (lf 73735) (lf 10201686040) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 8855446056262632734764) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 7231799298206673846292) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642343)) (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (node (lf 57727112224777) (lf 1080966173204283450) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 999887085186564128) (lf 6376005711) (lf 6376005711)) (lf 679987)) (node (node (lf 84023517546404981246148614) (lf 8412490002516081475612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 112158239965260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12618104419007622332438) (lf 3211543)) (node (node (lf 1279039888305635340) (lf 139649252048936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120606761) (lf 738665112659066888) (lf 8120606761) (lf 8120606761)) (lf 122610245099727) (lf 3244363))) (node (node (node (lf 756683911430455428) (lf 1080956277062172683) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 7010483405318030360596) (lf 127008023044291) (lf 127008023044291)) (lf 61030076604459)) (node (node (lf 14026940553) (lf 131950724448368) (lf 14026940553) (lf 14026940553)) (node (lf 58827831877675) (lf 14228062292) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 7674728344649111994430) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 1253401) (lf 7896125283639350624284) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 1144031961552978006) (lf 1466419) (lf 1466419)) (lf 14430150809) (lf 3277089)) (node (node (lf 4228112407) (lf 1035920281325846568) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 5682263784414951669772) (lf 855786745484361882) (lf 855786745484361882)) (lf 193520556818464) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 10625473221738958618640) (lf 837764096744439852) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 860289795624386718) (lf 6272586616372495335436) (lf 860289795624386718) (lf 860289795624386718)) (lf 125909316706469)) (node (node (lf 6346382602072256233604) (lf 981886982677020730) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100616656707747) (lf 102266795671606) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 6494019608349008805910) (lf 1663051) (lf 1663051)) (lf 110621361574202983892762670)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (lf 1728595) (lf 140204243271902)) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 5460866824533992112136) (lf 12148056213) (lf 12148056213)) (lf 122060489244826) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837687255184) (lf 8855355984270085161004) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 7453250294686092181516) (lf 15235342531) (lf 15235342531)) (lf 135805726941383)) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 22542605918217) (lf 8486466144289054965814) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 7305631313796454940698) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913457)) (node (node (lf 117110136283269) (lf 8855464059666025971736) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702695) (lf 8486457149184428113996) (lf 11879702695) (lf 11879702695)) (lf 186922681647172) (lf 3178765)) (node (node (lf 120409073868947) (lf 837761896781660200) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 7674521149379438624776) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105785658228184424664121374) (lf 3309887))) (node (node (node (lf 1122439) (lf 83571944390680) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 1035922480349102124) (lf 29140078338083) (lf 29140078338083)) (node (lf 954875284410613892) (lf 6051225691885624573972) (lf 954875284410613892) (lf 954875284410613892)) (lf 7047274537)) (node (node (lf 2214731785) (lf 112159515148364) (lf 2214731785) (lf 2214731785)) (node (lf 7046766601) (lf 125358016593996) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 765702103586127908) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 100615582834835) (lf 810733701947621404) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 8486529211176512684116) (lf 132503030849709) (lf 132503030849709)) (lf 14967038151) (lf 3326231)) (node (node (lf 10537361549) (lf 918826691014000680) (lf 10537361549) (lf 10537361549)) (node (lf 1405189058061565976) (lf 7231979435594699227144) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 140202699612319) (lf 3391829))) (node (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 99517145063557) (lf 12080578612) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 7674566191972782178324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 876589)) (node (node (lf 7674638256168252833928) (lf 702645111867277336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90068884532267569981440010) (lf 126458199326806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223437) (lf 909831585313407038) (lf 6510223437) (lf 6510223437)) (lf 17114783959)) (node (node (lf 18143619768329) (lf 8043744272225569259548) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 9371981937213971415130) (lf 12282405043) (lf 12282405043)) (lf 123159665344664) (lf 3162407)) (node (node (lf 10805829783) (lf 1144006672785424424) (lf 10805829783) (lf 10805829783)) (node (lf 1482925) (lf 6272559594774731063308) (lf 1482925) (lf 1482925)) (lf 123710025113761) (lf 3408225))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 7453151215494289850380) (lf 69823216705591) (lf 69823216705591)) (lf 7181492323)) (node (node (lf 1400971) (lf 12080701492) (lf 1400971) (lf 1400971)) (node (lf 125906229436549) (lf 954862085102796852) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294601) (lf 8191210134026410508308) (lf 4765294601) (lf 4765294601)) (lf 827437)) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (node (lf 837764100167843978) (lf 123159932829786) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178595533) (lf 936856481612562500) (lf 132505178595533) (lf 132505178595533)) (lf 1144050110474928310)) (node (node (lf 1677893641) (lf 1026906484061798428) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 8855473108646722584676) (lf 12282388627) (lf 12282388627)) (lf 52232909905995) (lf 3326247))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 123156845821996) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371806279240076607646) (lf 7674539165976971395084) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1892455)) (node (node (lf 139275) (lf 13691347020) (lf 139275) (lf 139275)) (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 113813212455107) (lf 7305793441184017317910) (lf 113813212455107) (lf 113813212455107)) (lf 140203907735727)) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 15435907174) (lf 3288719403) (lf 3288719403)) (lf 14430150867) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 774711502937882664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309015) (lf 5903624711100845686792) (lf 4228309015) (lf 4228309015)) (lf 53332690034775) (lf 3227961))) (node (node (node (lf 10000375941) (lf 756688309610414104) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 954857687056285740) (lf 11208532131) (lf 11208532131)) (node (lf 5704884293) (lf 7231979437793722482700) (lf 5704884293) (lf 5704884293)) (lf 1108016365720846502)) (node (node (lf 1433739) (lf 1106026) (lf 1433739) (lf 1433739)) (node (lf 2751782921) (lf 119859250413626) (lf 2751782921) (lf 2751782921)) (node (lf 936861435992506508) (lf 7674638256163890004000) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175186096)) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 1008918474770874444) (lf 16040452267) (lf 16040452267)) (lf 117112149942421) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 119858042454056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3691421737) (lf 7231844327605877866504) (lf 3691421737) (lf 3691421737)) (lf 140202833862875) (lf 3260743))) (node (node (node (lf 2751668233) (lf 85771236081692) (lf 2751668233) (lf 2751668233)) (node (lf 29140078338053) (lf 100067638165556) (lf 29140078338053) (lf 29140078338053)) (node (lf 5839118407) (lf 7305604288900155785236) (lf 5839118407) (lf 5839118407)) (lf 7047258153)) (node (node (lf 5436219409) (lf 1144031961552699403) (lf 5436219409) (lf 5436219409)) (node (lf 792726454291169416) (lf 139651667968076) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448519) (lf 891803992664358950) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030800529) (lf 1080980466855444564) (lf 132503030800529) (lf 132503030800529)) (lf 16577650839) (lf 3391773)) (node (node (lf 2214846491) (lf 8486484150990983086120) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 7674728314962298044424) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9371954918371161194654) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3506535) (lf 548883) (lf 548883)) (node (lf 8191210140627843104918) (lf 7527091331768779194412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251522628260181950494) (lf 8781316788803793485836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15504007363)) (node (node (lf 80999653353768227677749252) (lf 98965375500340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 1026919678201331764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094341) (lf 8191075027137100775446) (lf 7047094341) (lf 7047094341)) (lf 69826572574827)) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 131956025983066) (lf 26941055131661) (lf 26941055131661)) (lf 132505178579089) (lf 69826438225983)) (node (node (lf 88520954929289) (lf 6641602578033813061672) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 1144039658134257764) (lf 1482805) (lf 1482805)) (lf 1558297154224209946) (lf 3260715))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 131952938975276) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 7010483400919983849484) (lf 5033746499) (lf 5033746499)) (lf 61029808136231)) (node (node (lf 253963) (lf 14362402902) (lf 253963) (lf 253963)) (node (lf 8486285992611741450374) (lf 12214681654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 927853687049044106) (lf 891795196571336726) (lf 927853687049044106) (lf 927853687049044106)) (lf 1144046262788341934)) (node (node (lf 117108525670547) (lf 139648178307096) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 16107044970) (lf 3154468903) (lf 3154468903)) (lf 14698602707) (lf 3318163)) (node (node (lf 120407194837147) (lf 8855247895680004816936) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 7305577260705321746440) (lf 105015642841239) (lf 105015642841239)) (lf 53332690001999) (lf 3391803))) (node (node (node (lf 13221666949) (lf 10200743943) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 981879284820557868) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 5903633724897170210836) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694)) (node (node (lf 1695879) (lf 983047) (lf 1695879) (lf 1695879)) (node (lf 57727649128485) (lf 12483231802) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 891800694129475616) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 47832447000599) (lf 756690506419077148) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 1026932873280389196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 52232641372183) (lf 3326223)) (node (node (lf 15944730714125) (lf 11275157544) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 720650714149552136) (lf 8120623145) (lf 8120623145)) (lf 123710025162911) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 11275427880) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687948871) (lf 6051252713483388846100) (lf 56630687948871) (lf 56630687948871)) (lf 8121032745)) (node (node (lf 14026940557) (lf 126453166309478) (lf 14026940557) (lf 14026940557)) (node (lf 96768366002312) (lf 126458065109076) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972619) (lf 7453376411968333201450) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 7896026202252887867526) (lf 10469851164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961229026328720) (lf 1026938370838528086) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122609976533143) (lf 3178785)) (node (node (lf 2080595991) (lf 8855464068462118993960) (lf 2080595991) (lf 2080595991)) (node (lf 12550824107) (lf 891787499989942280) (lf 12550824107) (lf 12550824107)) (lf 1843297) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 18143888220177) (lf 102266124582956) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551866527) (lf 675616916899020812) (lf 140200551866527) (lf 140200551866527)) (lf 57731139018789)) (node (node (lf 112710479126669) (lf 100064618807350) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811120682653817520134) (lf 8855473082258443518004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857751449668) (lf 6493992586751244533782) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 69826438324303)) (node (node (lf 7748434236364146507923) (lf 8412535036313332006936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (lf 1080978823360118928) (lf 1720444884026638398)) (node (node (lf 10268876937) (lf 7527046293573482151976) (lf 10268876937) (lf 10268876937)) (node (lf 12148170917) (lf 1144040757646000230) (lf 12148170917) (lf 12148170917)) (lf 122610245066907) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505688) (lf 8043699245025388494892) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15235326147) (lf 720652913172807692) (lf 15235326147) (lf 15235326147)) (lf 131407143526599)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 7822338321638029361206) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 6272613645666841002010) (lf 1679437) (lf 1679437)) (lf 1144045712428351662)) (node (node (lf 117108257235077) (lf 954846691000483864) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 3227913)) (node (node (lf 102815008776339) (lf 819747499211669544) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 7010438362724686807048) (lf 135802505322647) (lf 135802505322647)) (lf 69825364451359) (lf 3162431))) (node (node (node (lf 188423) (lf 981868290979348504) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 1026915280154820652) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 7305586274501646270484) (lf 125907840311429) (lf 125907840311429)) (lf 7584161895)) (node (node (lf 7600842271574581133446) (lf 17046790270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288670217) (lf 116561923440716) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 6494001601647080685604) (lf 7449747535) (lf 7449747535)) (lf 1666396739890462770)) (node (node (lf 84023517546408279848181766) (lf 774704904928591900) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795094032) (lf 1080976068808933452) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12618104422856248573974) (lf 3227927)) (node (node (lf 1279038238836817932) (lf 7896125290236420390952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120606745) (lf 6494001586253917896712) (lf 8120606745) (lf 8120606745)) (lf 140202699612375) (lf 3260747))) (node (node (node (lf 756688309476966532) (lf 810742500255236140) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 7231844334202947633172) (lf 127008023109831) (lf 127008023109831)) (lf 925803)) (node (node (lf 11879587985) (lf 139647037456504) (lf 11879587985) (lf 11879587985)) (node (lf 58827831861283) (lf 139652204838996) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 882809987549134910) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 18143619768341) (lf 918820093944234012) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 1008926171352268890) (lf 3691421747) (lf 3691421747)) (lf 15101255833) (lf 3293473)) (node (node (lf 6375596055) (lf 9371981909726180720680) (lf 6375596055) (lf 6375596055)) (node (lf 1532085) (lf 5903624713299868942348) (lf 1532085) (lf 1532085)) (lf 193520556703776) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652048) (lf 112161729380396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196298414) (lf 7010456379322219577356) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15369781444)) (node (node (lf 7526974222789667537028) (lf 1008908580441292858) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127004935774371) (lf 837769593363054646) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979623499) (lf 7305676347593705472022) (lf 58829979623499) (lf 58829979623499)) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686285) (lf 15301689444) (lf 11879686285) (lf 11879686285)) (lf 5839167571) (lf 140204243271870)) (node (node (lf 32437673631771) (lf 8412490009113151242280) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517749035156) (lf 5682227753418909384712) (lf 99517749035156) (lf 99517749035156)) (lf 122060489179290) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 918828890037256236) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 765688909446594572) (lf 14161633475) (lf 14161633475)) (lf 135805726941351)) (node (node (lf 1302673) (lf 15301959780) (lf 1302673) (lf 1302673)) (node (lf 57727112241189) (lf 9371909859828724056118) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 7453205266386399789082) (lf 114912724082829) (lf 114912724082829)) (lf 62129856716849)) (node (node (lf 6641530511650192507012) (lf 1026904285978066968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 954875278302806092) (lf 12819243183) (lf 12819243183)) (lf 186922681647124) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 837761897721184296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974220161174) (lf 8191029983444245594120) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 105785658228184424395685918) (lf 3350935))) (node (node (node (lf 1237127) (lf 1143997877564981272) (lf 1237127) (lf 1237127)) (node (lf 55528894275619) (lf 1080958476085968940) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 6125012668180596998164) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66528037642341)) (node (node (lf 3288473609) (lf 1008922874092453972) (lf 3288473609) (lf 3288473609)) (node (lf 97318121824421) (lf 126457528238156) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 792723701350400036) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 118207768879251) (lf 810733702887145500) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 8855464092651374805076) (lf 132503030849705) (lf 132503030849705)) (lf 16577716439) (lf 3195163)) (node (node (lf 88521223348365) (lf 8486457129393218813992) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405189058061467672) (lf 7305766411889671651336) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 140202699579599) (lf 3424597))) (node (node (node (lf 352267) (lf 1035922481624170540) (lf 352267) (lf 352267)) (node (lf 125906229469349) (lf 139650057355316) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575865442438) (lf 720657311219318804) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 925797)) (node (node (lf 1204243) (lf 8855139800492854706200) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 14362165334) (lf 102816082649251) (lf 102816082649251)) (node (lf 7583965261) (lf 1071961172301643838) (lf 7583965261) (lf 7583965261)) (lf 17114783927)) (node (node (lf 2214797335) (lf 963856089278496796) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 1144034160576233562) (lf 12148170915) (lf 12148170915)) (lf 14363033752) (lf 3211559)) (node (node (lf 12819112095) (lf 1080956277599633448) (lf 12819112095) (lf 12819112095)) (node (lf 1482909) (lf 6493920523659648335884) (lf 1482909) (lf 1482909)) (lf 15101206689) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p30534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x396e6e587b89c4717a42f58e158a5e16823dec7f70f79368e19a805903e2388c3c08da28f0b38543c24e59875236ca72bc33503e20f8c6d1840f0f031e0441287b88fb31efc3ec4d598086356272ac10102ee0542729c085040e377a03ac05d00e934c60218d309ca307f406b4e4f82ba045a726c247051537de6fb82fc9a3b021c68e4d23808a348a71cc3470d6d1d2e02c8e3880e7017403940b98e9602e2039c57700e5392e07d8e4989ce035a6efc0fb0eaf13a406b47499bbe024a3a2c055017201543a28749106a209439a875700d2054415b83a10559391e03f8dec8f871d7c3e1495d92ba0882722c42f1c55390e02a8189058e01a400282929b8b371405c4e41865e368a71fc0fb1c752df62358b7c9c7b1f0c3e9c8370fa538ee043833b01ad12c604484b09c730e9414d436586ca035a71bc70f0b81371e05c8dc702a512d604484b49c6b018419e80d69c670eac6d94e31875637b23a7c74f017138be387840e9c5b01540be81529c5719d4252497982fa25e2714c745017137ae05c8745106a37aa713cda70529207641c881d0dad389602a82bd006a01a2711c3e3081538860be80dd05860ca46d94e1f817e0344387869b0d720dc26d9c0551baa1fdc3c28293001a00146d94dd580aa1cec3ad8dd49b8b371414c4e1d8e1e10326ddc0b9081a1d2c3ddc8130f7536d605c8db504411ca600980b91b761ca23c8c7f70f21386e10483bc9c330d0435b4e1780be082c2b0816c8f971efc3e54e158fee1d8a6efcddf01711d1e3a380b89c270d043624df19be20872708c0bf06d1383e081815085f30f8c17c4d9780c2365a6f1c33f08452a1603f82f88f5f20e43d7497980aa03740f4821d02a225766e587728e871e443fb8742926f03b418e83689223020c076831d1bc523f647e8911150a047c4ae48fd91fa0474090897891fb24dc09288fc9c1b0cf415647318e621f8a6cbc33d1b2d1fbe41c87ee905720b4415474d8e9a02e2705c7eb1006210a3eec8390fb9382615083bc9c0f0a941de4e0584120f02701c6f30b621c52700c205084d37fe1bd840707c9077e07581de907720f441d8d7c9bfb13ac06b4dfb808201da6eec0e91bb9366e05f80c51b3537e617d8df7817236ec3c54789906a1e226fac2450c5e0a6a6f9c8250f0137c63b98737904a1cda6f7c17d043937b602b80b91b8e05626f5c79306ad1eb641e87ac9bd303e42ff823a9bcf1e2c6e983548e7f20dc39f4de59b3e0d52399c73310761c526f1c0490139378641b878a9b8b37143c04dd980b237626efc745106a1cf26eec083007e02726edc74901711f1641287c49bb3091414a4dd7885e153c238472d83023672393c05701be0b5c0c080b90e8a1d24393872d0e6a1d5c6eac069000605426e9c8370f2937460448dcf89ca035a6e6cdc701711e6e3cd80b89b9720943ab4dc981c636826e3c7571b8b20943a4479b8e9635340a8472f8e5e1e6a0efc08303be366a3a9c8350ea536be02b803501ba05f46cec0690172367439a476190261d823becdaf0ef9370e0f781509b8301740394dbf906a1df2038c05d00e11d7e41b875e9b7b02e43af8dbb906e1d1a6dcc05905820a4c10e877d106a1dba6dbc21d017236d66ce876e838702140e147598eb2204c3c14db382a201a46d8c7531b5f20d439a4da5810e36926a2c0891a8936b639787849b57108c6d4c3490781369e3c280b90e5e1d326d2c3450609368e12282929b430d4c6cfc0b90f26367641a87449b37011c04e4d9980c20d246cbc247055901de02e80769b2b01841a48247055d364e2d286009b231ba43898d179a2e1c2a6c7c01d1a5700bc1444421808a34aa0e3c085038d107e21080d1083d363634f871e9b17140433487fe9b13094412986e49b0f14042f947318e6220c26c2c2190be9360e0b183c09b031bac32c870a9aff068c0e94d7d8dd21c523cfc8390f3d35ee37b846b0aa135e66a480309aef1bd438a4d758be61f7441c87fc903f207c36b4d738ed21f7e41687de9ae31f6c3f6c83d0fd935be07b83689adb163436b87f1105a207a6b5c5510fb61f9e41e87e68f4320b43d04d69805600b43094d6784ae0d1c1814d65868a0c026b1c3430605358622984c48fff1c2c28dc5f3105620b43ff45138a26030c28d4d5f8a3e14f26aec019005a117218cc24906320c026adc56f0ad2045a6acc05d01e60b94038439b8736042409f4d57811213b421c84b49aab0d543be88350f251ede41a87b69aa7030c06982349aa3018c23d870108f1353e3e38d4d90261d626a5c0c9019e00c26a4c24b049a1b926a3c06309da11e26a2c4ef09692b5653283f915a9350e07881fd031e08ca6a0c6c50d9a0d0469fc4f701ad34f608585389a7708042f24d3981e201740cc8072847b02f40658238846f08f405f82369a6f28c41fc8ace9a6b17f427485189a67034411c4d3180ba03cc17280749a5f09fc31244ad811210cc2564d2d89ce179e031843108f5178e2f380d30bc534ae02e80f500e934a610085fd1a4f13a42f44d2580ba139c23d4d2380ba03d403944ad897a13942564d2189ce11e268fc28704ee00c268ec3470609346e12783008b6b1b8c36d82a50781164e2da859309ba1c4268cc6411a21345e4138d15907a20ea689c52b0a5a00c2688c24f06860ad25a3c4ff0a022d1a687c46b092d) (ReplayFast.packedGroup 6 0x5ca79cc55d09e611fa231c4ed08c537360f48dcd02ad3cde10283f3068a107279ac3f31ac90dce07680a086d70dcc060836a9e67147c29f48418a3e2102798c80110852106701853f0fbe2102797c52f0b39052608381be8287052400c81429e5b1b7c30f4463887211ea22dc45b003a118a795c0ef0141130602584c11e5310cc22e4f278b5617d2792c5290a953c8e2948f2188a6152a78fc1631e3b1c142b84f1b86fa3c4278cc705077d3c5e36f86210c3e014421a845c9e2b0df41cf4f1388a6188a788c70502c60efa787c60b0c3d3c363ee85b10ffa17ca785c60d00613c2629087f10fbe14fa783c345084504ee09d854a9e0b183430580309e0713e42f943658a52166a1aec35d06c93c0635386a501ae089c2888600845f1a9c06b4227845e089c06b4eff869a1ac277ec12503ad3bee3d687649df30de41f44ef784920c0a77ac4e90a22035a779c4f10d613bc629085909c030d141f98e008f9301643e487c51b5a376c777c00905293bb604084dd10053bae00c82889037203440d4ee98096027a207c3e3081d3b9e25884b51dcb10cc2664eab81f23aaa771c20101f21d5a6a7c0570a9e207c6a78158903300e402b80db011e20643a9873c811f07440474ee18656102a76fc32b0e9a1ef4205403d807a01ea76ec03f013d3b6e1a086c309d61ac276cc5d50a5e166a76bc203021a06fa76ac5e50dfa1c7a769c3a702a13b463728d490062182c1474ecf8a5e170c2cd4ecd837e070c08a859a9bcf0c341218de68b7f15342df463d8c6e18f43724ecb8c261b92764c3ab1cd53b1e19f836e9d8b1bfc38e4ec3887a10ec3724df780fe0cc41f18df69c1f0eac707875905253b0671b845c9d7f139c23d4ebd8d4a1c7275dc4f508f53ae627984809d6f1bf42e687209d6b0fec2114e45865e091403f80591bb61d346f987911c893ace1a083689d630adc03a4eaf874a3902728c05f1ca13ab62c281aa9d5717f411c4ea987c607c40d34ea7867e08346ef4d3f841a34fa714c24305f638a41364ea581e63702751c05108b9399e104805f1ccd3a86313847a8ee305b401684788e7f1cfc3b84e9f808601d274ece3708c11ad627b86b49d3710c423c4e99865218ac35e86989a7f0d3469f4e9589e63a523a8c7510e813a5e3ac82989d2b15bc23f4e9389e611e235ac71b0d693a461d48dc29d1f15bc23c4e8d89ce1452745c4311d13157423c4e8788621172742c02f08bd3a0e6a4828a9aab0ca431586bd1aaa0a52740c54f02b11ad61a686b49cff0e8420e4e759cea107273ec431090139161498e4505f939ee38d85ec9cf3352414745e789ea179a73bc71b084539d61a6871c9ce71bf438e4e71869a39be27a80d69bcf0c9c6f382fa9cdb078404e4e578e360d342124e558fd61b5a725c0e900e939161d08e4387c210723a1c74305f538de21b84350dc938b60348db11b8538ae37e85cd0e3938a63bd878c9c4f20042f94e2187be195441a4e1f81f214526fac0431b81375e0be8dc298f701240f08c7a878705b438283bc87770eec36e83c28e8b01843a24db989c6387a3a4c0e31b7101ee03d87489b8b01647134daf80b2371241ec0dd1c8520e60f48dae906f016472b42f980fe0be241ac32b06ad20b60408e2a904b0204722482389c638da410c05b1be9207e26d8dd6903307a472a481780c6392a40ac1e91c59204e0f48e2080d3015403441a780fa069a149c0590525024e03d809285f701fc17d41a980fa06a20d5c07d0355023e03d808e89430204250447180b611c214bc059052d0a6e02c829a852b016414a429980b20a620acc05702b1054e02b815282ab015c0aa415780ae055a0a8c05702a1128e04084a2812301ec04842fd80fe0bf2252c08109492046416881e8f9f20b43e7476790721d9a009c82500251e9e41287a68ef720943bd4751904a1d42401c8351c511f0641a88108f6b1f043da47a58f821e923b6c7c10ed9200640188008fe7200c3f947eb90061faa3f1c8030fc51dae401876a901b206440647d190321f42403c819100d1cae41e872a901320f440447bf8f7e205a3fcc7bf0ff11fde3fb88148f571fdc3d547f590261fd23d4c8130f511dd640987748ef320dc3bc46d790461b5a40dc8210dad1cae40d86d680271cac0094df181ba01546f84e6b87c607c4198840a9c8301647204dc38206015c6e14e0d80c238326b3c0871acd358e0438d629acb021c6b2439b809a0e6a18cc087063134860318d209a6b03e469a40a581060292050c083014134660308d18855b018415644af811212ba259c08909650ad603082b48563018415842af80c20aba159c06105650c2604383088603021c1804303810e0c0a182c0870609346e0438d1a860f021c183447b80c611ea0b5c05f02d505c602f817082e7017c0b9407980ba01e204fc083013d0276041809c8147020c051416f80be05ba0b6c05f02d9070604281c0837f02140df41c5810a071223ec06308f911fe031847e88f3018c23c4d478872351a69cc0451a7134460308d109cd300fc0748dc09ccf0d346fe4df19be201a263dc0eb01060c8404e4c35986a07340e58c06986b30d40e78c7a9ccb0cac731c0e306a5374e1d28da28f17374c3c54e0f83e201641d58e0e9cc3007c016847a9cbf17fc28c4235840217ec11a4e5d8bf608da240c0630901)) (q (ReplayFast.packedGroup 6 0x3b4e0fa8ed285f30cc417c483581c620d2811c4dd1059209626c8824904707e441148218666208240fc05b103d405e10390229faf081c80b4f4d86963d3272bc20d1cad3aae1008eaa9c97081c7eb4319868a0c62440c689110100fe01f8e4a9a370d0c68d505b896212bc29490598866152a6a9c1911aa5415e27b834701ad3a2e2798e8a836b06d4819505587060ef26b3c3f507f2359a736c0eb1cd9414e1dd8896a0a31b84325504f82fa19323bec2990efa01a2826c6e30781365e16f8d96a09703bc0515049861a3992823c4f7041a1c6c2f44fc5848a3f12822c5d71e5d410e82190450d0219fc5a55045a0862e2c3428b52a08719dc33d867916992d8e521868316c52e5e37b86ed0de62e5a820c6610cae19a45c4503f8916340a81ec7030c12191281dc7050ade0f0281cc66d0cd227c27ebc1151fad40de3ac81569dbb090419a829281d303a476e5035808204140c58140a06714a42ce5031840e0522817c6e51c6e40b630880309a2f1ba468b8710a05710c46905029849e358a813c335074a36ba812c18901ba01a2762c4231d8a1072811c4ef0b3217a2357c24705691ab635680d50d5d4086025809ca03f007423c4fdf8c5e3f7a80ec5210a794046414852120210ae612082b8a03707247b350198bf216142f250178b32070218cc3eb063140560f480e31b8d404e1d08f36a0231f7429e500f8a721b92806c5790465402e0fb8d058a9e054a681cd030922124c6854d039a06125468250098a3e3952048c03901b60242803c61f17971b7c2a54bc98b061604293854a978f2f1c5e58483179140162418bbc97cf12245f350038756204a800c6090c3d3ffe031805f0dbe3ff636c85709ff31cc43854ff581be0b0c19488031b8e1cd400180689fe709146e24dd9865e37627b6c03b00f50ae615c8fe69e431bfc7f947c78f8e1f146a68ddb000e054a5f3c48517cd38ce304862097b72f6c5ec4cbd8c12188a619c7d30efd193619a8e328c93193436c864898472fdc0f48bf2812307440484bc3978632f40e78c32978707440e58c22974f149c7904ba58dd21c425d0c6fb1fe92e7e0f78f6c8ea308ec5d38b9d039a2e9211dc23b1742073c5e1423b83a2072c5cf4127819602f40ba823b1ff102460488751024d3fee08c821103352ebe28f8d7a975b2ebc2418bac9ff3017c02e8c4f1ff206145d1c17f17453fe602f8c4f00ba2ed65da817b174d313e0c481870302313a7fbc29b0eb20562672c3bb07820e0c2114cad80c6018402f8cad07523392713c7151c4e210a5edc2b917b53fd603180610d3e19327f9c06100be10541c183c49fe3018402f837d07813fbe304864a9fdb0a347f5c3fd0515395637b8e551af53fa600d82ac9dc307ac7704fe78652371272cc1811cb13f9618483f906053f8e2b2819302d93f861208fdf866e0a527eec04500ed3f6e6a5847a9b6f07ac6db4fd98dfe1c7a7ebc597038d3f566c482ac9fa70b641ab4fd18b1206aa717c1f9067238ba7e7c1ef020605627e6c05703ee1d327e5c1f5020205ec7694fc98a623f1e22086e49f8b0cbc14d4fc383ea056276cc4a91db13f062788441095d3efe3d987f30b193ef677384c89f770184157802701ad35b61bd81a31ad93ee634f8fb78df61c727dac6eb0e153ece2938fb18e0a1b927d7c1630e0a3eb6297859b08c615c27d5c1ff1e953ea6374870a9e53188430f80511e513e9e2d5858a9f4b012c0524cd9874e33627d1c7e70aa53e8608f8f329b1b1bec6c64f9f811202142cf4f9d8b4a167a7cdcd150e251b5e36b87e30a793e6634587129f2f09fc31048818cf622027cac27b06453e4e63781cd17f13e4604480830a1613227c7c2f51859318604480850b8e167a616c08718c230b40e681cf18e530b66308083010e2ff40e58c2c9f1b127c2c54f8b8a4214fa65bc089010a32da7c1c7a50fc932de29485a098c3020c0438085183a32dc0e88c609ef7225420388d691db182437248d98cee1a0446c487790ee19f4447487f91da19f443f4883910623c43418880910719dc33e8882985f020c0428c1f985e307a65ccf8311360094062816b018e020c042818d032232e420e8f7b10ca068c60f4f7b912a226c062802502e6031c20e85670ac2101c39088d69973009406281731f0a22d2617cf7b18ea073c6174c1f983e32e27c4c51909913e1e2d5858c9f0b02240428e149f0700940628f7f02d53e06398853e9eff020c042818d0322078a7bec08901061322631c0c90176146260fcc6303a2307a7bdc1cb039a300244ec5ab11393de61a1824f055d3dde6d881509eeb0cf412382df055d3dce12a82570dc938f63f787fd0be9129603f83270e9910be26c842f08e238f42524f718bf617aa7b7c4dd085e18bc2384f6d8206371a7b5cf2f09693da619a81f91bb53d9e10283f3037d3d9637887129ec703dc7b0c1ff01ad3d7e07b820101ad3d7627a847e862f0cec18b8f5b84920c027acc02d1e8a344c0a04f579eae2f6c1638ce29eaf0b6416082d717b120ee41d88269eab13d438e4f5381f203ac6044f518aba10f438e863708f53d3e24f8c249e9b190415a4f4b810e0d1406b4f498202040c5fa4dc780ae371a7a3c05100613d16307878b8e061b921a9c32706a61e2c5424f4381aa030c7a0c2af1e7f006c03a4f3d8d7e0d5a79dc203021a) (ReplayFast.packedGroup 6 0x35c15386a707d90a9e01e83f9097a0a9c8009110854f03ac29484bd0a9600f40da859d118e022425481bb0a1e035c25590db22722e3c2c08137032e0634018838907f20a9c3838ed11b12420c1af82e6854f0a9c20883ba971f14a425e854b118e022425481bb0a1e035c2ba813f0036320402090e3171e420c1af82f0a27314a42a588c721b644e409b80310c1a187a89cc1b5118e436c09f8c811e15386670c86c4a26f0cf4363513582661602899c703226318443724b6d8b6616ac5b6512f87960f5c48a510789fa17ca87dc133200d2e3e1c18fb2807b2e3c01e83f914c5077e30682730c4100f688380eb21f6114c80085290a9604640da859d095212dc0dd819d011219f489783f912a621e443d81df1456289c6c08659105220bc41887670fa220040eb81d30796022c10c80db042a283426689071f5e13e42878a230be6035c2d78d0f064a00f2897c3f91405077e285860103be133288ec50b223a1802896c3d7124944a638086e4a23b15e488e8232a24f0a7c3088258a22b19e433e8954a2130f4453350eda1da12bc0178023003a15e482c50ed8186139486bd00d0c012dbe49f857516dd32062948051009a152a075c0eb19022bc228dc51b1f5123b61c183f481d703ac47686f8a0ff147c5b448eda0fe23b4892507f953203ac86b9114930f0f2c55640eb91da449464080eb07f20fec4abc9570d0e261a784c44b0a7928262728a08990323b45c7d125220d2a3e34986f10e21298e33e8a3094a719e454740eb91da44940754a098a1612c2075c1c901d6127447683f91412049453190ed096a12c4017802d003a10cc1478147171e142c58f8a5304d2112c6404b8f893a2e3c58f868714a704945258f0914a52e3e876907f0961298e5c7868714c541fe30090ed096a44a483f4a078fbe4422075c1c9224e0fe450388ed093a19e489784f1096a007484f8b25225a142c83f860101d60272896c125225944be4768a07224e0fe433c9125024a1274362850b164a44b633e8a491e122942893c8ed224d44ae70990caa25300747365127a1da12c2503c8ed07f2281c892d09f21da12d2891c54f181544862d88710882f06ec20b859d0db61c8237cc6f914f1447e33e8a02a0bf20bc40686308df3435c82f437786ee1be439551158cf241a21f6c7230e3a1b6c1f6859ca1ff0d9c3664a078cf219f450350fd8c0e1a4c83d4f0b8c4a188422b8f0a9c27384c36648ed87f20fec47690ff12dd386670c86cc91db43f4476850b0c020724254911d223e02241fc857f0452064488a91230cfa231c59880d707aa417489089cea24728c443d80d707960f5450689952243104415083baa23f3cbc2bb81bb0465447607b86cca2370e0c88cc7030781444e12d862091db23b488991178cfa2cc2889c3f9146123b61fc9113222a445c1e5867d11da2aba88bc3cb141a23b61c188eca22b0fe4501867d14f123b62c1857b0a5e3ebc38288eca2270fe48839111963e443e3438a2ca21b19e4591510b8a161802884c44b0a81441e33c83f9151f19f45144a0994121a1c54751058dc60fd2881c50b0d8943be1b3835f01ad43968728a7e969743bc5a551018092029287fc67d12a543f687b83f921f62d2a7e3c43f1f8d43ee87b83f921dd43e63818644a1df19e487750f7a13e43b42574a058cfa19ec50250f581f60da27cccf990d8943ce27c86cca1e313c406b4b4b96961a1c3428a3a9697295c3448b4aa1df19f433d8a38a1db1394875c4f10d892a0650486891501027e024809ea1d32bd4856d0ad14d9439e1ea89c8a1cb1a4c53b4b058dda2c12871c4410c2543861e789aaa1bf3c740b18582a1bb0f544e0507d89ca41f286dc537037a167286cc4e5095d435e20a90d58dfe1c82869c3630d9943463808644a19f0e0c7a250cd887213b425750cb89e21ada864c6e90de22e22863c34d0d95431637e86e4a187064c17350c18cde19644f650bf825e00c285ec4b509ca133282cc089006204fc82c413b88aa04ea85dc887217323441e58890a16f12d4069816aa16b081421150b387aa271a858c3d513a942be1eb891ca15b0f2c55150ab87962a9a854c3d71251429e2988030a14b089406b46cf8d9e1c2a851c4410969428637f83bca13f1104219861ea13b19a4385509b8d2219546c85099840604340e05097888a188a7e4c0f90a313e9e7e484b49e133c247d3509584f61892849c6f10d221c42848c3351cb11a3e3478693152d3e9e2908fa6a11f34f4372508d80620e2c845c5330dc942262b8815f0b05421e29981671e3942160288460a1072cc45579081879e273a83fc50b1dcd41f627886caa0f711ac3185079824a3cca83bc7e310623ea283ac4790c9d41ce27c86caa0e31f8c4188d80a0df0a143114f658d223d926e6c0571b99212648f846b124d049e02f805d024e066c424506d93960f54591506b87aa273a834cb2320cf0f2c5555065868e1b1a831c24f06860c22830c1fb04713bee77d81d6a0bf2cc482ec3cb155d2a6653c867914e92a4654c8a8f0cee2a4254cc67f0cf22a627a8c5631ea137de0f88df69cb30b1c72c4fd386563f4a79ec0e71e793da602c8f689a9f07dc6a7440f8662103a707c3351c1d35561628d549acf1b846b3503f89f240fa5f3c48d17cd3f460f98fd09ec70cfc7b14f7184023dc2047c039011d))) (q (q (ReplayFast.packedGroup 6 0x12ca369c6d307c9422e344867d15c1293e380908a948f16840428030943b291c5278521143947ce04491f2a4173c5c2cd907d07d93ffe36f86d90c1a437c2b88cb91ffd48268d88fb0a40f29b480e8a70a40b38542cf920389d217aa89dc0bb018e0da259fc6db167d27de337865913ed44d60d9913a9f6314bc7d84ca7994e44d28acc0d522b1480619d83009a5740046958e32a2af02fc8ab51b3a36646dc36351ff840605b28fec0510c3d38460688e109a570144695845ca3f747048fcc33f06d13ace8db8eb2a2b3030c1b4424b8dc2092c8ac51f7840604340b551f5840a071a775c02b1dd547ce2198030a3e30d1418451ef87820ef4104816ca3db152c09991e2a3d7476c8aad1c322a945fe05f917ea01342c45478af5166229f45678b2b20122c0a8f4cae5162229f45678b2b15ea111c1bc86f10a421b5a804c3790c0e40228f3c1631b063c648f2c349055d478e8c489aba27a243c1ec89aaa3c30d3435b51df8fce2eba8eec4f308f542262a78b9e9fff1b6436f90891ffd476e1be8fb0a3b3445c51843c387860eea8ebc67d13f92a9e55385ab15512b9e5738b129fff352c7ff8030a1cb3afc75d86c896b714dc0d98b5b20ff452c2d04b5b8b36167425781b31a952d665ac907f16b52a3e7d48d17104e439468a906b07aa2a3c4e651b38d9a46cc36351d58e06474e8d886e4a3a346f437251cf8cde26aa8d6d1ad1365473629e851f239729bc1ea89c4a39344e453651c78782471608886e4a383030405f8422a37f46fc33791c0a3871c1484551c18cb226828dfca5d0cba269a8dec37f070200c28d8c385236146ee03080cd227d46e68db86ca94c3159c2ad86e4943b298452e8a1d1416291c30386f106f21b5a8dbc0c101861ada8dac5cf0c0146ce2758514a3630e1c01851af89d214528d6c407137146ae1a582aea35313a43644ff580b23fd28d3cacf080e2aca8d2c4fd0bed2da62d88b68a1cb439453c50e7a1ce29ca858ca7f21622ce2112c1ad025208940f151a38e0a14cc1c386e4a343148c2d98d7aa33f0f548cec6591399466e32c89aca33316ac8a64ae795ce111c57b519782c60eea8cac6e30779464e4978b3907ae29fa808c5831e3e15ea589cb39165a2bdc58990111b010516027845d028a0df471b518994fa274c1e9892c879b2acc4e983cd1259411e8239188a32305a478e4f579eae0b7416c82c917ad0426084810b0dc9463e08883c4a14b0e1c1de422b845642928c6c1ff084538161de8e050845462e0e381e29aeb2a845518d75154d462610583baa27b0f5c89e518787aa2742873d0e7163546165398a7114d629b42d58d74a27f017c0658423077544ee29b859ca25f173c0b4857096e31bac5b843c7a1c20f1c53e50e1a27e4382654c535095d129e2648ee7094e3512653c7010c8d2ee66548bb90916329a582cfa9160a1c2a884d12f221244ea132c26904ca269a8c1c43108f946061778df505d12e563298b949f331ba441f8f98a0f7417453c468d8d1a41ea8bfc0c30bd93c06780871c96b314842918b588a0b143428280d6a2fb419c53a517b8e021b94816c60f205945e68998030a2ef11342a551758a4e152c028845f005e0a2a2a9ce0b0aa545ce36a858ca2e3052c1dd4fa39f46209a1e4c3c914f945be138827d006145b653f83cb1569360e3828d82a2d71a1c33c8a60a2d342ac53851678d3e3ee43638ea70d8945963f38826a2c713e426451618da21632153c2a70cee19f433c8a58a2bf13c47e384b49cdf018c737515d805e14e28a6d14d228d456e76184809fab0d2c7ea51598c3e0144144515781a614528aac5311a3d454e29890c49f3710147cd87da9e07200478144b189de12c28a8c5310dc9453e27284b09e1b3c346af4d75888e13f46ba901ca29b1fc43ef901ca29713bc2574ff98dda3fe46af5149888e357a59fc52f171d2aee345871c942b0f2c55d86890cf6285255dcabb0cfa283a540c48f0be5290e54086890cf6290a540cb3f0cfa28d2502ca051501451e290858ca28b006c017845c95b7111c56d478b8c121e2a841d0830cf619f451b4f878a423e1a4efc65913bd450e140862496c72d8c33b867d148943868708a6693bf19bc4ef51418c1a09cc31147818f02102a1e3cab3078e274a89fc3d5079626ca89ec3d5120544ee1e4890ea2730f544e14f898106022405d80c91f1144d623c8648a24b44d42a54fff819617a47ff49af8cd219bc4d7511d81861792888c389071600c287bc6ef0dda2a921e4d12f15660f2449650bda17a132a5aac33b0605299621984ae8df31be433d867d0cee28f252fca5f0cfa19dc5324a3f96aa19ec33e8a3e96ab29843448b54a1db1c0c15286090c8d420e52586891689381e3818e069fb718343048fdaa05f13ac28c4ed196360f2c5544b9985522e3e3258647171713d423c4b538b62345a52fcb990d06298252bc031071240ba37cc6f916a61a2452f4a3b886612ca37cc6810d0628ea153c2a70d0619fc52b42a797161a1c52f41b5808e027201ec3f9036a00f488841b5a24a03ac15385290b3a06ec86d81b5223a43b2153c3f9007a0a9c87b911087db427c25742a7807a1be4153803d01d606d425483ed07f244421f6c52908a60fe4800854b099a011c04e80c101da1adc36442a7807a03ac294859d118e12a40dd80890a1e) (ReplayFast.packedGroup 6 0x4342bd860b0db21b7c80084c1098a141c75f85e91ffd062e4d580230456077c227818b0dbe1b84112889523e6291a44ac129226a06cc08b85a102be056c25485ea844b062c011844f07f626ac1158225004a03140648fdb0bd23ffc2bd42258316187437086df0046113c22283fb13563c2c094822510ef045c0af857a844b1b64370810d044a06743048b1323b242b46ba919922d113066ab8d450ae10d3e0ae83c0844b0f041df82a12169062e01183fb1356062c04280830112031406380c90992108c90285e9044a21dc260857b031a1c141a78f188983234c1e58894844b021404181e30422032406285e9088a0894042808303c6031406384230af63dfc69c8f2d0e0a0d3e8cb86e3054a34b42b8422591ae13040eec8f30cfa22120c5c9ab0c42008c22783fb03be0c1c11580310316111456781dd0af604a40af8225098631ec36682e503350776094819d03ba06b40868113022a076426486e5033615ec283850f0e0a1c0417082e501ae107c589834f0d162872260d0ad1aea13042fa87fd0fba481c80e90aa943b2a9c88b8a1c954f42b46ba84c1229a488c68b44c18b562a9c1e58a70831714dc0d985a1098212f42548e130315089609484c9044a078c283850f01ae34e41af82ef15cf0d2c3634acf897a43ac25a4a158db61b7408b455f88a6187a115c4572285062e04491f3044a035c11583671731008e20089ab03be008c91280a103160fec0c7855f196e00c489a85c90bf21b341b38d408abf26ac0c581df0046489405085790792157c50a8acf15b7182428a4acf87f6077c183847d24522c445818a3116622cac5728acf093e11ac17a8cee9447246c33d8928942b062c2b98022831726ac01183fb031e4894050818b0c1228541e485151f6646c4440c881114d28562ba8a150a2b1c0c1528b8e831f46ec85d418b9356008c0ef83fb060e28548d9836706be2db490b85148143182c228861e804726ac01190011d0e2852011c9ab00460fec50a91bb233e062c0c780a10d8e1b348db850920124602050c3fb1e2e077c1af80a116da07646ae81dba3e616820c7c023031626ac1fd8a152376467c116918501430fec0ef836706be02845b691511aba47cc0ed418b942a26ac01183fb233e288c79586c70d9a46dc28486b723c2034415083bb05de46040ae818f0316462a511ca3f233e26ac01183fb142a0d7c5b6845d08622dc416f8f1715b615fc4d58f1700460fec50a919f16e20d9c1af82df16da11742188adb0052357405082e52376462408c818d244210145114adb8e0a44bc75a91972451288e5738a231afa290c41f87dd15b5288e841908b0b66288a8c2c6cd0bf2482a7d7c67d1419285651f8a15140935d67688a7296e31894310860b08b90f2688483c8804746cc1fd857b233e26ac0ef835f0046187c5b6860b21762dc46ba455f87da48345ad8d4a804726ac1af83fb0af6467c78b81df1aba008c22e91f30c1610c431082df1f5e0e3471b855f0b3635d65738a3f230a3b441e58aa71ae9467e4d58f1703be005c00a80190502450c02580450c420bb417886d9067a0ad41b3922707f6467c2bf91e90a1234b489780d6a3d3464c30186c51f823b3c8f49229a4520f5c5025229a116241a913c9ab03be0a048a1804505e20bb419e82b50c421b8402783fb1e5b160c796857aa44b11648a152238cb22c2a5b6c6250c3e0b7c5b6521788b211444d5835f0192033c06991b10846485c067845108b203248d88d4b244616040b38f18a447057491045158d6e1452910c3bb05be188490cc6e10db20efa90bc60d04e6484e14e8258a42337041764f2b81423cac8dc51ed8542108a8e9c161084518fe31f86e4a39f065c1774023802a008c22e515183c602148a881e2a31308b48c4519f845a005c022804f2313066c0f18161038e45460d780d70a121714300500985421ada743ce330c120a9469582811d0d3ebe2c1857b2022465c7c2c20d08453cb60b18f191c0b46340cd45158a2a1b12695c7030c952e6603780fc935710044d54b978e06344c8e94b778c1a09d43104b6d8dc21b647024b6996da2da45bb4b719f0a2d6c0184a8f8e0a454252bcb9716e126ae52b89ab200238cc304845108b20ffc1e391e305121c0c2ba8b9893570ffc52b89ab08a647b42298f2c9357295c8588a3f151e439c2bc89aa951f26ac2ba919f237e3ea427e8831100217cc2d891ca94af2a3c1ff8e332002014430483c71a563bac12582890e060aa42278021004e0f041de864b0c8e2e3c0b4856b0d46295c2114a8f87fe2a3a6bdc3d112052b6e29f85410a422b6a547d0b11f5e0fec6bd850b151e462411686010aee16949099008951f142c8cf89ab045a18042d28a8e9af73ebc1fd90b123c6485c11691cf15ea2cc459592131af6181c76791e8a39f42c48f191c9233e46fc2bb91ce9af72cac9088b030a3e357c3f087db0fa21f9c6878d7b1b2713e46c951cf9f5220a43ee86892432357c51151bfa1ba29aa7d7d1d921ce0f1c85891e3237e42cc8cf8a8f0b4a16c47d791caa33f467c8e751bfa162439c2d58a8f237e473c33e906aa43f091c6c150b3a16629c290ec37d1e89076e02781db08ba10d42d0521b8b863cba90cca21088e287a90bc3ed242b456483e5213965619744e9521195ea111c572520f88a214ac2a5520da13e)) (q (ReplayFast.packedGroup 6 0x2f0e0e78c2a8cbf2f0c32f4f958106021c7ca50518dba414230bcbf90c2e300a930c087010a1054476525f87c6226a92ec54908c1496e152864b0dc20ef292cc7ad21551f0e40f87c31fa1495e152836305d12f2e2298bcb1e2544c637d9130a4ab00b429a92178b42485c2cd5253889a12ac265506f88b241ba13ac60d04ea3c4a739c5d71ce54946171819aa49f0ea44ae524d8be207b41104a898cc62a22925c5991a753ba639a80688987130c77452498bbe3af24afc97b0242257a923c6a70d8d49161af82a105dd490e0f086c4a4831a8c3634d9f81ce367a91fc703078948f62ae8d46a477106c0b6443f887e165425a5239821200c291bc5a1206340c42cd52359ee60c0a742c01b1d09465602380a4a2c30a0c7194d8784f61882112c2250061078627b81e08bc31bf42f0872099c71c842d28d868d1b195c3464bdb94562c9c17a8aca8fff1ffc5ed8bd48fff1ffc16182bd19bd1ffe66d82cd19c51c5637685a70ffd154e37985530e293e3628f86f31c0616c42a94d6b9abe147c6b54cbb8a463e32638c50b0989317e1d28c30983707440e58c1a98630cd414c4c218db64652556c30b07c20c02549cb2d1596101c55646ad8d5a1ac427b872093ff0d1c18449ed89ce11fa39fc5ab1a2a1fb48b087108ccb19940e781cb1861199661081d11975197e32f8c048cb7196c5fd465f98f20734633465b98be073463846518ca219b2134c9f1136209a44d3426184c2098c54946518cb619444f7865513d91946328865f13e5196e32d86650cd62e1a336c66d13e219844ff466d8cda199c5c842238e7e088a915c035245548ce1a686b2a4631dd43cc522f85863afa22fc02908bd322e7b983009913322c2458c88a45b372c769522b859a01a2914c775044129962728a64a44f122c62b5223837e484600c9210a43f0dec1f25217840e06fa87dc20b02e12e8e0c28211189e2e8a79ec61d21f5367e1968d9f1e790d4e121830d06a54846016845ea41b00bc016838d1c6d25760f4895ca41707a40bf895d92ba05426d0c07f064e0c346d05207864e0d5a649c3a51925481607a8078a3ff010c30f828ca3d303d428c803f0a2613942654d278416349a8dac24f06860ab28d9c10d23fd46be27684390901467e00580111b894666219914a8d3b138c34e518b8ca218ca8c4c5c70b394616082816ea2a308240b8513f95420f2c53551358d3e191288bcf212362360a87dc051051d43ae1548288a197013c1cf5077823e1502829c27f1c653c8630784750c953a0628f90770a7d373e1be921f23cd339613f81df1a5e18841cf8437009e04ac0184cad8dbe16742d084412295206e40d863099370d2c1744be98f5a0f9247bc05123e503e60fd808501f2373a471c1fb037d23860438083064621a2465c2e1048e0ab245ccd111c02190c38e475781ea01741068756912f021c1a180d690bb07dc740484181ea17e48d740cf91a2033c4658677118d033e067840110f619f446340cf819e221c1e583d511223c84436806100ba0bbc1b184028f9b1f743e640cf819e063c44380cd00c2017c1e5889121d644fa067c8af019e05d42c040cf819e032c2f5818f11720334030805f10ba238c4208ce5112d210647b86f302320174656884111c2152464d8e270916120c5f4484191ee326c42048e3a19622e242ec85d019e032c2f588b900c2017c02e819b042223dc47185f50ff6345470184051936414a875c3830781432e2d888d4831f063c46850bba17621420c7c887031e22e486588af0b62235437f90b8a1971c1485c418f80c2017c44383cb11221c0c37f83bb118223542028659031d42ee1eb8886a15b06fc2ce50ab86f20f92683c4871a0d238e47b85b111c5326e030805f074e0e9464d5083824a15025e7c17902ee2f3a7ffc19b1f0304e42bd4f7f9f021c2a504ca091dcd3d6632091aa9e7b0cb479e440f83e2103a047c0db011d3cb60178f589b730ce46dc479b80ae1e6a76fc1eb1dbd1d2619487488f8f015c3e34edd874a3b72795c32b0e9a1cbc7e94ebf8f061ce4034800505292e7e03e8b9e9d6b142c2574e23808635e26bbc5cd0c01025e04b84a69ae7013c6ae81409a2f1924323860f08f11aae37d86ab0e3d33be8b38d8c9733013c22e4b6d8ba618024d5c0f91bf908be352822e907712a42cd42278a42047c29f8d731afd07861a08f5e835b171c300418f90763ea20c5c5ab1aed04be06080c30d6504a606880d30d65008e1ff8401004604bc1fd818b031e114c094418b8a16384c362900121961312094c9ab004604bc2858f910456077c22780310252062c2bf41298d9a0d9c70986c5045a04a42bb86011a8213dc0d6815b142a1adc719860905be2e3a0c5c50b0d9a0d9c70986c51f22062c2e584f10c020784264418b844e46d406b412f9356008c11581df07f6062c22980a10c3e1b7c2a5812f1626063c0184b13810602242654acf810a02242d04aa788c63afc262418b8316160a50eca1d01820d7c523cdc105e1287615a921106ce0ba246bc703054a22560b383c090ef0f5c53b4225a362470a0c5c0230316114c87d418b87f6063c4d580230456077c0c5861f0dbe1b843058225112a00c46a584c1810a02240628e231f3d08964d5818b0c3e182c37086df07f6077c011822b217a020c018812910ee26ac30f822b035a) (ReplayFast.packedGroup 6 0xcf419f8bfb180209141d58fcf85361d647e752c7981e13842718c05258b157460552c38a323022960c1e903d62fcc1d98c00859f01fc3208c0500b6303406c80c3017e030405d92bd173a03d407892a918122fdc5ff84d30d820c9c18682cf1bca4afe0f6929318154af632092b2a5770ecc0b991c5821e471295cc0f3173a00d407b8bf701f6302406c80c103d205f495c8bfb257a134426992bb180e301415782b5235e0adc1d0854d00d236c462752bd81b203cc5ce80f717ee4ae45fd817d03d200d403f80c301824afc60292bd055e0ad415b83a100d220e439a83310ea630040ab83ad076a15348ad52bf81e62e7407d848b18114af601780c308f54aee26884d309aa301c6028c0b0ad246ba95cc1e9065e396295bc17502fa390e0b58bf2950b0c9c1868e4315094ad63a992b507420ecc5f9818102ad4ad668c92b3a4c63012958c4d7181147762d085ec9c970fcc725820d068a10741d683b51d861b9431d91dca55f39645fd52ad8f0635341d48156a557003414a52a980ba03cc06b527787420ecc93b8bf2a54f0f84952c1c9037d4a8e07d86ad18114a860f5832b100536de0f5807f066202e46db87bb039239ac2058bf507c206fa94fc3f913fd385e03f83311bb5078605684d309a2135426b8c05180e302c6078089235e07847e98bfe8b2b064c5ce84cf02c6165460484d3180a20f674d86ad8922300a2cac193173a02b405b84cf02c6058402f81750efa301494f84df09b213846058c07181e17e441e80890bd617945fd86ff0b2a0ec41a586e501ae3f0431c850f0d591df61d08e9b13da11e460186270e063b0c01b83b117f60b1c3be483d816a02dc267816302ba05841d0929f1802385c5fb85f90bd61c3420687b90e6e37cc41e4e3f86520cbc5ff8e3f17f94a76275929ca53f058c0b084cf09be13846058c0f253b1c6c2fc85eaa537322c1a68c0ea53310e4690529785ba303270bc1911c2d3d1e71b8f46a52b0184915806917f200cc1238037006238dc601529383ca07a40f38bf317ea064c2b0810d02d94a461d98bfaa51f082c0b6528d83262fca945c62d1819094600d802f04a6094450b8479018601d2891cd3f22454a2612382e1055d322e26f8c8b18154a1e93f8c08a50b0034149528386563002940c2471fd949fe2458483173a34e46014fe99fd201d293ec485180549ee277843ea4f305841df527782fe370a216c42d17a2300a7f9c07f1fe549d603f808117fa301c2728f4aa4e749c419b862f09c21a2c1488465008603d46068649118612146e08c031a72064c5fb8bf301c607a41d48daea4e30b146064a65897a2992937c0e303da0c1279dc88f1819322e26c84d3180e30240448756876f0edc5fe8dd90f0e1efc34c8675180e16646ab43b789e6083402e83451e960fcc0788e4b17ee07a45f9856f1dae3cec1db8401191549b61d08424860b18ac162831900fe01f40048bfd17ea35541f9834506160c1218cc3291b8a0ae41228bf906322ff20aac43909da018c31582c5111e3d2c5fe82451bb235543c1830d1a9a2fe486684bd1806124c5ce8d211bea44d46a8854d0a5e05d45f98e23075203fc0aa4fd3840213cc0318c0d111e3f4c77180d7181203c424a8b9c9fa730343208bfb058a189c1a683470d4630045fe8dd91be61e5c69a8c090d823f4a935c489181949a61668bf8a4cf1cbc1ab5265841249942b08170a4cb498c0c98b9ca4c7123460651a99a620aec5fc518b8aca11e289ac5651a4142b644786bb0d7a30245ff833f102d3e56317842b09c211c26b2c3eb080235927c9c5fb0ae13e3e06b822f23523af26f7c3670d9a03d4178491b923629ac1eb8ae499b72aac2038ac8942f158c2ac86e48adb283450b8407146515a62b4856d1b1132fe65f82b2992f469c59c46058c0a462a60ac0dd1bdd30466088311061a3052608cc11061e325a65fc6af05e132ce57a8973024a29f2637d1b11e3131a63208f5c989f05f40ab4bd9803a11ea5ebc5d11d7903ae257914b0966034c07590ac97a7013c0a34bd1808a01d2549c4e310711c5e38b8cdb05ba2f4238bc2d105a62f62388cbd312051bc62f987fb1a2a1c5c38886f115252f4e4e48219128d2ed62f484c101ad1ffe08981be83431ffc5eb81a1176a1ffc5eb81a117a52f5e3ff82cf05aa0afc5eb4bb5858a2f425d1cc4f17462ed25f5c48b09062faa61ec4610866132261ac3a712292336794845a911f223c466886e9857182434f86fb18de191260ec6090d3e3ee437d8c2b0c89223e4478c1d10d321a443e867d119130962939128983b32cc469488b911621f2466c66f11a5228606280bb0471223e44788cc91371b7c36d913490e30a948cb486986c63e52430c083010a078c43088691f1e21c2447c66911a52236290811f0a7d222e43288c9116a229c44d82f50112020c0438085011a30f460e849f03462282431c88d10c6222c447849f0112020c0428c3518d232fc0e88c2498d302240418085186a31a2681c4531625335e469885507ae2222659c663117d30ae7459000898303242604ba9810602140f1808718562ea2639c31b1c6531be06480290d3e38ac23c4c5d8dba1b843224c51854a0bba616c48d1a0530ae0438c2d18e631440be884498533e4c62e4729985232cc0e78c6e83430b2c16d82d519ad067e0cf81a10e51)))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc16981e504a24b6c5ff80e3065a1af40bf8fe902ae0d5c397875a8f8f232c1d08bc917ee0b546078bf303ca138474c92db17fe038c1968fe90f8d3a6605f8f3e85ab0b547ac4e2d83022e7221fcbf317920c4e0bf8bf685ab02fc00d807505672fcc5ce82d505662fca16ac18117ee07fc6008201181607ec5fa80d106260abc1568f590c4e0e846078dc309c60ce43ad92b90fee037c16a431397ee07fc60081fb1e922fd411f8247049e2fe45fe831305f248b43c642b3973a0b4c06e817d0566303c7ac824717f200d403487350ea610fc0f2820500423d240a942b3973a05f406e82d303ca1d141598e2d0002000c01a879b17f20cb4199843f17fe3a645fe4e2d82fa0b4c15980dd03ca38b403480071eed38b66dc805505a6079406e82b31c5a36745fa8339040a30027f4c8cb029615340688f41180a153c605820d180248642348bf9048e4a247ac90f89e83034c05f901f00e9232e05f80d11fd10b4e0688fab1e82232c1694f41856e3eac7a08bf3017e0584038804305a70b4c5fc4f41a4023d047d55201856e0344156801b017e01d47d54f419e820aa40a58c0d25b6470e16c8bfe9e830adc05f80d11e813eae60682dd17393d667ac8fab1809448e105820d04022fcc1078bf69f57303496e8c0d017e2f4493e4db983122fdc0fe87b783022fca3a2c4e109c613746028569981648f460342d59b722ffa053c2b7014e07fc102820d17ee2fd460582d500fa05f47bc8b9c814f0adc0f28c010672029c5e482e317ee30345ff817f0d7a038c1d383570f2e1e4c6e587b71b8610345fa870f0ad1029e60082b7173a1d1403e8001000e029c5fa81fb17ee05f40348a938e6a1d4c7694745973a06045ce8c01067210fc5fb81fb04022fd460584e30e8a00d45fc82df2572037c5ff47458402302c38784e303f63d245fa8339056e015c0f280d3017e367406f80e117fe30241d38ed30eb61ef42078e2f17fa0f84127920106c6397a16ac205041a2fd4605807d1ef22e74710874515260b527bcc4e305c630345ff832d0d7a038c9338fcc8e8b083460584e3040a2fd403e8f4903ca034c0688b9d01ba38848448745180938867d58c0c85670e8405f80d1055a46d4159824717fa2fe403f8333189e2a4c8918b9c989f0e9c60047c78f8e373403f800b17fa11c43138f78887f3034107cb9d05ba30041d3820f181e2e7406e81e5087e2fe401a8e2d00d22fd439a82070ea6302c627854d0a9e31a4602443f841e303c5ce843f186b12346024569840e302a107cb9d01ba083c5fa82071f560b7460083a71802302c38780dd03ca37543de840c887f30d41d08b9d01ba0844123814b180207943208f591eea0adc5ff819b1baa249c39787ab1c41083e6008fab041e301427092b885ab091c5fc420f8422052c0ce820f00fa3eac0698b9d238600bc123856917f2120416a86431072362426e843f180d470e6008fab173a4ae426b84dd1812301c8e18bf9006a0b541d38e2ca3e71af41ab51c38872034c065888f173a30d42498c0300a234b48f991b10c76470c23c4c358422052c600819b18694ae6081807d03ca0e9c3cd4fab81a602fc0658b9d01560ccc19c832d17fa30045ff8fab041208141068bf717e63d24605817d1d322fe401a82d500d21cd43a98815201615346028e9b1dd3124c6014e999b2e104c18b474580fa2e7c3a2854d006e3a6c6014e7180aa0cdc3158dc510060014774415580c6223c06b8f4b064a0d2419f8bfd17f62ffc1228e71052a037c3c387bf0926125474c8c03181219d4603815509592a4e0ff820d17ee2a4c6055123853e3cfa167c075173900861278bfd048e2fe4013802125721904167912318094ae61278bfd048e2fe42a6802f004e008496f8c050a9e302c27b8d3f0e36083495c8f71253a03f296fc4f509014b762468b9ca5b703cc171833d055e01d46068045180600743138bf317922fdc96082e3067a223c1d0817f091e12146048c050c82205c690863b181e15342ae8a1702ae302c1d6875b18021fdc6dc524d85a22fe2728c0f71ca1480e07081892499444e03083b10dca38dc0888d130a711aee35d8c0c9df713d43584da184824a2c14b446988d2358e9358c0885a70b4c6064d39800e0542234c3a717922fdc0bf81e908d22fec12082bb066a0a4c707878317ea35343dd8157081a15342a7870d1816081c2fc920288d30e9c5e48bf7080a052c69c8c0308420adc1718bff0cc211a41299219141a0c346b18bfc8cc3038c19583a704b605fc0f4830b0646399417987970f261e646e587a70f6e1dd46e183db0816087477d8ef888d3303415b83a702fe444c2348aab0cc2198c41a83df0f521e62234c0e3056e0e9c0f482a508d22ff468d83e11dc21eec3cc9041106911a602d830d1b4211a451552d9874e2fca96bce9f17f14b563db840ca5a74b4c6924d39890a30325e4cd39180630340cc848f181217fc5e452d3803a01d2968c48f18053a5e74b8156a59f123c60452cd892611ec2188c02a317123c6064e71911e18b43158c051ce2303a073cc0f0d7e135c0738627064a03542a6918b17e6015c0fa8ff717f60d0c5fe84a50fee1a6c38792c49fef07d402b83ab0012376c6f68df3001a0a6a004c00700123fda8c5c47523154b2e03f824505723f9c5fc82b705863a7c5ce52c9864a) (ReplayFast.packedGroup 6 0x11fc231854d180e16242dd42d597ea01f47a4807318121354070802117f607941d4879a85a701cc60480e5892a3032058c02117f601cc60480e10162079419a819f180a0eac7fb8daf0a9a0adc7a040b180e63024070819f180a00845fd80d3010201f40588c0717ea10e4101820517e630047fb854d08f1038607080e5014d067e6b1807380422fec60682c905aa0b4c5ff8c0d033e2e740108bfb01a602fc6988bf91dba0904600820917e60ea414982971b420cdc3138317180a303c00e847f0d8601cc28c42d5833e2e745e48bf700422fec0f280d30f0635343d487bb06da2fcc0bf82d51d220ea46058bf502a2055c10280ff0a9a153c60083bb180a0cd4205847f1a4210341ed83e1005e10ec387838f071a18f4607436d80422fec1048c01066a080c5fa819f173a0b4c5ff8d3117f209043c187bb0efe1de460681e5017e03440c98d231b820e946e98617003600cc2058bfd155a09b2169c19f173a2f245fb80e3181a00845fd82c503ca034c05f836d0a3217bc21f817505a611bc2428c0104421dcc3d383a518be19541ef448582ea17bc5e48bf701c600845fd8209040a2fcc7a4924e88df05d45e48bf701c607949148782887f02fc0108bfb06523034162819f173a03446918dc11bea185c00d801d00662fe41208317052a1dfc3bc826d06160c3433043178c4e18b418b436d8d720b4a18bcd2518090b4e0108bfb033e2e7460682c5062e0b4c1a882e8862f2f245fb80e300422fec19481e5017e37d40ba83570f2e372c6f9819317e60ea4942815085ab08344658c0085a700845fd8329181a0b140cf8b9d03ca02fc210807900ea3a7c6018175003a2fe41208485180a34840c98d250a9a2fcc31392ad0529067e606802117f60b2c0cf80dd17ee07f40fd81ff17e62fd460083ab1b720b54707875b1a9a00146d68739087e189c61842018d8614620cfcc351b720b4c603808100422fec165819f181608040f280d3019603147388c0f06da124c712806918062fe401980051d3610c469687010ab2189c31b86e51b8a3f9c888832f17fe0c5c5fe436d810200845fd87350e6e1d4c7b48c01041208145f98e9117e90b4e77484bd219908060108bfb0596034c05f80ad033e302c26f84db180a301c21c8493180612f48ab8eb50a2d067e0108bfb03ca082c106820117e6067c60042b3861212d41f08eac833f413c5fb40218042067c5fb8bc903fa1edc5ce420f892612346018c050c8234b20cfc02105660794108819f173a0b8c0bf8c0d17fe2fcc07182090406082c6008bf5181601f41078c0909aa17c43608f2b0c0222da107c021033e2e740bf8bf3181a05d405f8d231b82007493e91351809067e0c48021856607943e38753033e2ffc1718c0d173a0084891805506da300460587390e6e1dd41698bf701ba088410792030bde2fcc604820317ea01f423786c3181e38842718dda88df034c05f851885a707f496c82d4833f0b4c06fc0e301be029e5fb8bc9173900863e38753033e0acc0f28209040a34145f98f49180a029c0a98c0f00423d32169c7c70ea60acc0f282d30f2e1e6439b877506da2e745e482e117ee30345fc822110a611bc60248538bde2f245fb81e501a602fc6828c011196302c2f8885318121ae428c48cb8416081c5f98f491da5214e02d84df1e56214c234928c88df17bc1598c0d0f8e1f040cf88cb0c4e19042378c0f014e2fcc104820b1802302c38784e3065a1a6a465c0d301a20ad4017847a85a70d440cf82b305a6232c7328c0505e2091c7a68c0d08da303a732c8cb1a23498c5ce48cb8f8e1d4c0cf82b305a603445e482e117ee30345fc846d181e232c5fe824f1a3230146828c011cca0c2c1814d0583ca0824102820d17e63d246828c0a8f8f067c15982d303ca1cd43b7879306da2e745e482e305c22fdc5ff8bf901c608842f787c71a222ff4465c327061a398a3e3c2d3056630341718bff17922fdc07180d1053e11bc1ac9207061619861818bfc88df034c05f86b90d824b0a236c32d23e50db660682b305a60db45ff82df17f200d421f902517ee12340fe8c0517e619040538c0e86db067c15980d301a2037c249922b180612345fc8c050d5e190474d8c0f0aca029c5f9419f85660a940cf8b9d181a124c6018495091a0db4604443f80d20384249848d1812300c1b6cd2d18090b560fe81fb17e6370c5fa419f85660a941d081e517920b8c170819f17ee2fe45f980a7181e0b543ad8dc302ae2fd42a682051eba30042348c0485ab0acc0538c0f17fe2fe415283a105a61ef439782d518021984770904917fa0f8468d42d581a6106c8f042678cb2249a12ec47f1809067e15982e11e2a0a941d08bc917ee0b8c5ff80e317f20b4c0f280d30412080c1d883b902d205846008bf503c6213c487891f11f2456c429892706563014237846d1b923b7c12e8267033d0ace15982d5173a232c0b080bf00f10b5615981fd17ee062416a82b303fa2fdc06e80550416302c1018bf50412300416981e5017e034403487350e761cdc3c4872f087e0ab48da823f048e2ff45fc90491c2e0be45ff84e309aa0c2c1b68c0f0d86302221fc2b305a6058448142d58566034406580c5006a00dc5fc8c03048e0abc1568703076205947a342b385660b54602843f0f8d0b5660688cb07422f245fb82d5181e)) (q (ReplayFast.packedGroup 6 0x35c2de8c0b0f321e0c0158c091bbe03d45ff8b9d05860d5c35c86b10c4e376420746978e321b922dec4df180a18f475d4263803e009401080d901c2035c2758c08835304345fa81f101fe007c012802b0042303c13180d901c2035c60484e709d213946028c0b180e1c3c2c481a90fae2094207cfe517f906a60708c0909d2302c2728c070b1202b43b087f5035216f40e485ef0436354c5fb4263981e04345fa81f10f522fec02c807d065e098c34b874d1bb636b43e2840f0a9a1594602862f08e200443a5440f821a2fd403e832f03e21ea45fd80590d2e1d346d6802d081e18bc23e8c04881f1ea45fd802b1fca2ff47e283a1081d1c966988b9c8d2f043c08684e309c213746058c05180e356c8d74263981e189c1318703081f04345fa87a917f6043c197802b1fca2ff41d2840e84c7189c607810d17ea07c420287a917f6016403e8111021e0cbc07f802d003200ac37286091fca2ff41fa824507c61a5c17c82fd061619d4603878f01723fcc3b082b703560a2c2c28bf91a8a098c60587250e1e2b4a3c7c10f021a00b427184d709c2302c6048c051ab6348234bc07d065e03fc3c78de10ec21d1c0d584e109ba16146028d57180d103e0f8840500b201f417983e31f8a0fd454f87831be61eec6ed8697081d1ea60868bf500fa0444087832f0ff20e840ae83b3180207c445b8c0500b62124152863f181e1ea483184e117fa0f8c475874d0f7a39aa475d06317fa006400f80250042036407080d700e230242728b9d180e4a5c33a89bc909322dc60287f9076630040b383b9021a2fd4088801f004a008442480d901c2035c60484e509d613a460385a3181e302c39285890e1e2df45b5484980560abc45b8c0500b604345fa87f9076630040f883a100fa0cbc4758c0f10923024269874d0f7a07c4197802b1cd6102c5fe83e113fd21260868bf50ff20e841d98c01116e301401582af11d6303c0ae8167003e009401089ab09d62fdc06b80f5173a062442448eb856e016c0f8807d065e007c012802b004213843a687bd0e5e49ac60488eb01ae3d4c07d8bf717fe398c770830b1cd60f841808bfc91d730240f8832f09d2387460548cb8c52303245bc10d17ea1fe41d98c0103e2043c08883b90dca059c1d0807d065e00b431d92df235e12046078c07099e139c2798c091816168c39280e10b121c3c4758dba8ff30444087802b056a1fe460288538c76190c37247f98222043c01582b5055a04345fa832f0ff121061f083088ff318fc6888c0f09c2016c23282b700fa2f2418b8bf717fe30340f380e30e9a1cbc23647c7891230223e1c4890c6f302407a92dc87d70b8c6884339803e009407a8e488667302c7e88c06865f0cbc1f58c0f06662ff483183390c6d1ede9358c048f530e1c08683b30cc10fae1f584f50ef330142758d6287d70cbc192801f004a00ac01080d707d60c245fe832717fe4aa45ce92bd0d620d9c15743eb804a0c9400f802101ae0cbc0168019005644441f5863f056a1ac415786b706ce10549418bfe8c7f18e431f43eb805a009400f801922220f84197832501fe00ac01081110a6e04542998bf3096a2fd460383eb0c4e190460286610f8639ec605466187f240a41fa43eb856a1adc20a8fe511d90cbe5fd8335065e30045fe83eb17f60c941978bfd00560c2231bc3eb1801185e19b8c0f004213ac71f45bb89e23daa27dc3370a9e18bc7e7448580ae01649488bf288ff135c27084dd181230146038089102d0dc61a0822f06e1083e03280fd041e3032237c17d03d203fc0018f49254a37c221fc0e5173910ee2458c0487b713d401083411e764aa2101c32901c607a412082950f0636b43fa8203181613547e685f10102301c6a38d570a9a16142dd42039d16080a007cbfb048230147ef87830f0e36b46a687cb001e0f6c605854f25190f6e5fd8c0504823f7c3c18d4d1be6138419b817500b22f245fb82d3181203840c9929317e6376c1d48d38801f138419b862f02ea01645e48bf708e2002c00783db18160b4c60480e125261d321edc17520164a321c6c3411bf90db60c88de8862f0b8c32442d580fe0c346f242d389d203d42fc8519057e301402e8021181a223c06b82d3181e18a416a8bff1c6a0d7c5fd86490592273216acc0d05a613a407a85f90a320d4436342d380ba13a407a8021111e035c2fc851917922fdc94982bf180a0d2c1a3822f17f62ff42f580b10c5a37642a68561255a2fca15fcc0d057e10c460192cf057e10e421884cb10810afe2798e88852f0084192832d25522ffa0cfc3ab206e30c2058c2bf058a2fe46988bfe80e736b47e2402183ca00845fd8073181203841698b9d17922fdc0588c0b041608341038bf318022fd47a48335075601f40cf879b09f625720cfc0b118160b4c5ce819f180a034c05f81751b82007474440b185a62e740398c09017e02c40ba8dc1008a080e8c58c02816301cc60482d3173a2f245fb85f109aa03840108bfb00b207940588bf30412080c6008bf5066a01f46da40b180e6302426a82d3173a2f245fb80e1033e30140108bfb01a60a5c1028c01066a0eac058862708fe118c2a68c070102373214bc02117f60b4c5ce82d506522ffc6988bf904822fd40398c0917922fdc2f884d5033e30140f280d307523a4415d875b0eba36b43fc82970c4e) (ReplayFast.packedGroup 6 0x5540af8c0f06820d341a3834b17fe30045fe8bfb01be0f8c02c810f035230143a58c0b0b76301c7e884db1b7906a6071815f181e0d045ff834b17f60b041a68c01068e2ff475780e302be303c1a58bfb00b204345fa834d18020d1c5fe83e306822ffc06f815501aa01f419780ff005a1dfc6f9875f1092376a087c0e302be303c1a58bfb068e2ff4122834117fe037c1a68c0101aa04345fa8111021e0cbc313863d180a303416288b70f0a0a520afc0e302be2ffc19f833b067a30045fe8bfb03521dfc1588627074a3f12158c1a90efe038c0af8bff067a2fec19f8c0106762ff41588c05074a2082158c0e301aa39820d4c10d17ea038c0af8bff067e300419d8bfd07c60cf45fd824502aa035419780ff005a37843af82fd035619d43cc415f81c60354088810f005a00ac0af8bfb0352301415988530902059c15842b3835230140af8bfb01c6035401682a308f506a60d48b9d05ae01540868bf501be055403e832f09c21d3439780df08da30320d4c10d17ea038c0af8bfb069230041a18bfd07c6043c1fa80c100323ac406f835317f20b844dc415f81c6030400c815f056e0b0c167415f81be055407180d5021a2fd403e832f005a06a460584e302be2e740f88c051d42037c7f98bfd068a409c60041f181be18bc15c8bf924d649cc604415f82aa01640868bf500fa0cbc6ed87c50e9a36b4010815f180a18bc7ef8daf002200141d084711b3a15340ba817082bf038c06a802102be15943b8415f805a057c23c41a9805a06a426b84e118120be460241a981be05540d48c0102aa04345fa807d01c603540168e8f180a18bc81341a981be0c14606415581c60354060810d17ea007c0128021016a07cc0f381f118162fdc6008d3f17923d8c1a48c0f173a2ffc5fd82c302aa3014245836d1811055601081551819038e0868bf5005a038c2e08c05035207cc7478c0a8353009400f802101c6035c1598bf71ea61acc6078e5117fe135c3c880d9035230043d48bfb021a2fd403e87c706310ace3598c0f0f1e0aca17cc56f1a410ace0868bf503ce1f1c17c8c070f22009400f802101c6035c06c87a917f6016403e832f01fe00b401580b90ec23fcc1598bfc8f8f170460280e3005a3a822e0c2f9180e1acc6078791004a007c01080e301ae03640d48c010f522fec0868bf502220cbc016862f09c2260c5fb81e712761f5a17cc6b3181e1e44012801f0042038c06b80d9035230043d48bfb00b204345fa807d065e03fc01584dd0b823014317898317ee079c05c893b1fe61d8460582f917f91706071802d08f21f1c38686b3181e1374012801f0042038c06b80d90f522fec02c810d17ea01f4087832f0a9a356c60581f30b1202e43fa85c08f8f1acc60784dd004a007c01080e301ae03640d48c010f522fec02c810d17ea01f4087832f01fe1f1c60287f902ce356c2138c0b07c207cc6de8fd08ff31f1c60286b3181e137424e8791004a007c01080e301ae03640d48c010f522fec0868bf502220cbc07f802d0902189c47591dd18151f1e3598c0f0f522fec31789e68d671fe4012801f0042038c06b81a918020444087802d23c21acc313863d180a30344f38c07095e143c3e349e78f22009400f802101c6035c06c81a918021ea45fd810d17ea0cbc07f84d911d6302c49d81e717ee260e93f8f52927701f46d783a124c923ae02c807d03e636bc05c83a10ec2109c1f08fd08ff31e44012801f0042038c06b80d9035230043d48bfb00b204345fa807d02220cbc07f802d00561c6c60581f30fae301c26d80b90e9a1d846d68fd107c20c245fe8e7f1c811e4601280e30f522fec207c7911819038e3d48bfb0b7a1ea45fd80e3081e2ff426781a9180204345fa80210ff2301427984ed09ea302c6038c0f03e619d472247f99ac6038c2078bfd099e030c0d48c010f522fec0868bf5065e00942738e6709d230146078c0b0c5e07cc7f940e38f522fec0868111004203841318c0909d213942d185bd01c62e7406e836d17ed038e5fa80e11812139460384e9181616242738c0f1792078c3248bc917ee038c5ff8bfb01c230242738c050c5e260c4f3821705ca24ec0078bf88b7b49c45ff82c723522e72207c10d17ea103c0f981e718162fdc27984e9250e3012207c019081e13b42728c051812030c2458b9d03263702207c10d17ea01f419784cf0f522fec02c80b90ec2030c0d48c0101fe00640158c0706120f847e88c0b09e613a46028c0909162e74932815d1b810be64208fd0835304345fa80ff005606a42de876105f213dc27887f918150be62de87610352098c0868bf50f522fec088810f004a00ac17c86270c7a30146068791081e22de0f8832f01fe00b41f18ff3109306ac26c87998b0a12d4603479180420b141658bff25522e7217cc02d0352098c0868bf500fa0cbc0f887a917f60164012801f0042035c3cc874d0f2200ac7f28bfd048a0be433e8df68ff3301c7e883e3081d1f5e2ce84b48f331e6460584df09b6301460385bb8b764b7a3ccc74b180a134c604879909b2301a3ccc6b10a1e452a3a5c56f25bd16f60d48263021a2fd40f887a917f6016403e8111021e0cbc01680b90b7a302c3a584d309a23014603856f0c7a46ba3a5c02d021e04440d4810d17ea07c403e832f0f522fec02c82630172009400f8021099e))) (q (q (ReplayFast.packedGroup 6 0x1f40f780b917f60acc5ff81a701be189c0338c0b0a9e137c844874f02ea1f2c23880110856371460182b705863f745ce406782be300401282b317fe043400f802103e2035c0338c0f01722fec071810f180a2fcc38d80a709a6322c7a98b9d17ee49b440940a780ce303c0af8c010e3600941598bff021a007c01080df03e2035c0718bf303de01f40ce8057065e03fc01680190e8e1d7c05383a1084e0f8488881ab022e1614299917e814f0acc5ff80df014d057e1598bff01722fec0718bf30756057a159c067181e02e45fd80e317e607bc197802500420d0413181f1255239645ce41f180ce303c0878778834f038c5f980b917f60ea45ff810d01722fec0878c0501c62fcc00f80250042057c60081a7099e134c64580d71ea62e744098bf6834f2ffc0af8c0101be019c60780e317e607bc03e810f180a0cbc07f80211bda15342a78c0b0d6a4a74366415f821a037c05c8bfb0056057c15981a710822ff20afc10f180a038c5f9801f004a008426784d301ae302407a8f53173a400c5fb410d81be019c60780b917f6038c5f981ef021e301407f802d01aa0d341a38c0117fa0eac1f1810d10920aca033c0b917f6038c5f981ef00fa043c602832f0c5e13840af836d17fe037c0f88067173a0eac19c8c0086db057c06a810f180a02e45fd862f01c62fcc0f780ff00420cec19f8bfd1802091496483e3075613ec2a6882100ce302c3bf80e10ebe302480c81aa82bf043c60280b917f618bc0718bf302be0ea40a9415f81c62fcc05c8bfb0752019e0878c0509c2038c5f981ef065e01f402b874d1b5a02e45fd862f01fe1e6c6d7829b24e209045ff8bf900ce1c920a9c10f180a038c5f980ff003e009401080d901c2035c60484e909ca302c6a78c068173043c60280e317e603fc00f8025005600840a980b901b2038406f8c0917fe0cf471a838d1bbe0ad42728c0f18160e846038c0d0c52353a05cc15f01c62fcc05c834306920cf45fe8c0117fe0e9c15940b980fa038c5f981ef065e015c0ce815302be02e46a6810f180a03fc0158021056a0e841c3926b1bda217408b8c090a9a302c29b84e906a717e42f243338e360efa0afc10f180a007c0128021099e138426f84d3181e302c604834b1356377c06b80f5041e2e72053c0e317e607bc03e832f01fe1e6c393817f014d054e0ce80e3021e054c1998c0902be0d240878c05003e009401084eb05630ac46064333821e1eda0afc15f1819069e0878c0501c62fcc03e81ef01fe0cbc6f6854f18161e6c0ba80570e8e1d7c76f81a717ee072472e42b3821e30140718bf300fa07bc07f832f1bda153c605879b02ea015c3a3875f1d520f8c0e48edf1cba2fda0afcc01033a043c60280e3003e009401081530696057c26784d3056318dc06b415f81c6043c0ce81530696098c5f981ef00fa301402b832f01fe007c0128021017235340aa885d181613dc3e180d682a7285462e86450dbe045a087c15f021e0554600410f81c62fcc02b8153056616245fd835317ea07bc197807d0b761d343fb87470ebe30343208c0f05620a8c321863b0c4e057c1d080ff005a006400f802500560084856836d07c2444484688530a6e06ac34d810f1aae1c342f683328b770ac4159858917f60a8c00f80250042036407080d7094b139c604436d884e1c3438e869b09e61efc06b80d90e9d0d4e089811510a50b5607183a917e50ac60af80e317e60b541584339867e0d145ff8bfd01be0b0c7f942d585aa2e740a982b302be0e840718bf300ae00ac3208e0d236a0ab46078c0d17fe2ff41a486bd01be0b6c60081f5094a1cbc90342d582be038c5f98c4f01c62fcc5e48bf703d2054c159815f0742015c197802106a60adc1b68339181203842c48bfb0c820b841718c0f17f22ffc35d82bf05aa367c5fe807d11722fd22c4c0e317e60ea40af436d8c4e030419f82a3068a2ffc5fd8bfd01be4b2a1a9c15f0742038c5f98019005601d406082ad0561054e0af80e317e6313c0a98b9d099e00b400f802500420d4c06b834d258e303c69092b086a703d415f8c0909aa302a0a9c0e317e60d4c0c0815286a7133c0af83a1004a00ac01083530182303416d82cb17fe38d45fd4353856e0ab45fd8305859630320a9c0ad016a133c159862701c62fcc19780ff005a11e42a681531a9a3afc5fd82f98c820b3e3a28c0e858330047a58bfc8573038c5f9801f004a008415c42b3805a0acc23d42b99d4e03ec6008e3507562fea159c15f0742038c5f9802b01aa0ad4158c3a917f5057e0af84f31816038c5f984cf03ee139c60480e101fe0cbc2768c0701021e6c0ba80c300323704716415f81c62fcc197802d0032008423c847b0a9a189c1588c0902be2e745e4833901ea2fdc03a8dc103d20adc15181751d2e2fea0afc15f17fe00b423c85330a9a11ec0718bf301fe157460581f702b235340c080df0c4e038c5f9832f245e2fec42986410226303c5fa84e3173d0ac60168479258a0384016847b0c4e11e4299854d01c62fcc19780ff03ee13546f6807d00122fd45fd811310a5057e0718bf301fe00b40af833d067e0cec5fd8c0117fa11e423d854d0c4e3f0c0d4c7591f89057e0128021102e4aa421f8c0882ab038c96c410f89e613b46058589180d04363b187bd1d91038e19780ff005a04345fa807d01c6) (ReplayFast.packedGroup 6 0x1534249902b180502de05b8487180902de19e82ad0766008460692db111e2e74056c817014f125460440739aca3d9a033c1c717e9015e07d838c80232e7405680b5016e015c79d802100220d046ef405780c24aba008cbf7173a2ffc00584cf0042035c008820f17f5004605680b5016e3962005c34b069a2fec8018c00801300b40878c0500222fd400484cf09be13640aa8c0a801300445fa80e317e60cbc07f801f004a00840048c0b00ae01cc0338c0f017213dc06b800b18123d4c72980f517ee2ffc5ce817d2029002e03980091816019c60780b90016015c0718bf3065e03fc0538bf703d2069a033c009181601cc005805700222fd40878c0501c62fcc19780ff0032007c012802101f22ffc7298c0900ce0adc0868bf703d2122c5ce92a901e613bc0388c0702ea02046e3410d80e60024605801f00222fd407c8bff1ca63024053c10f24fe3012033c0730012302c00f801117ea03e45ff8e531812043c60280a717f618bc005805701c62fcc197806703d249fc5fb40f9821e30140538bfb0c5e002460580730016015c0718bf3065e007c012927100ce07a40868bf680e7015c0538bfb021e30140718bf3065e03e40398153181e18bc7fb8c01067e0d145ff8bfd24e249ac6ec8c090f0e1f2c7b78f95180e12b4601407381aa015c0538bfb0012302c0878c0501c62fcc07f80a901c2037c6048bff05720d0419d8159181e2ff43ad862f00e5054e02b80a717f6038c5f9832f01fe0d341a38c0117fa07d41d58e4681f3015c0538bfb0012302c0088bf501c62fcc19780ff0b32301c04080f902a6303c1a68c0103ea38c20a9c0f900222fd40048c0b0b32301c2c28057014e2fec0878c0501c62fcc197862f1fee10bc6008675068a2ff207cc0d500ae002460580e317e603fc05480e101be30245ff82b906820cec0ac8c0f17fa1d543e9815280af029c5fd80091816043c60280210a9a015c07080df001630245ff80d50bf20ae41a0833b0bca303c5fe862f1f8a30cc0a94057821e30140718bf30a9a0024605801117ea007c012805703d22fdc07c810d9dc64a1a07cc5fb0182035469d81b320c1015e0718bf3014e2fec1d4815f1802038c5f9854d0012302c19780ff01f2015c60780b9021a0c4c3cd415f821e30140718bf3014e2fec0048c0b075603e402b8c0f017213dc945832f014e2fec012840f1b5d015e07c80a717f60024605801117ea043c60280e317e6015c19780ff003e18bc0af8ddb0f3636bc6f9817524e20a6c5ff82411ca62fe4604848b1ab22e720afc009181600445fa802d0102301c0a7c4ef029d03e60048c0b00222fd401680d501f202040aacc07029f166425a40f981f22ffc06080a717f6038c5f98057065e03fc00c8ddb0f3637cc0ba814f181e0d1c5fe8e41056e0b0c0388b9c829f043c602832f0c5e49c414c40f9814e2fec0878c0501c62fcc02b832f06820cec6078bfd0c5e01fc6d38fc4814f002460580a706862ff41a58c0f00fe0cbc19e8bff01be038c5f98057069230040fa874f0fb2054c401876f0e9a1ef406a80ff004203e45fb81a703ea15342f285ed0bde1c34110814f0819054e0088bf5021e30142c28599104a301a07cc0a706862ff403f832f067a2ffc06f80e317e6015c1a48c0103ea1d3c3ec834b181e03540048c0b00222fd40878c0502a615342fd80f91a76301c2c2882482a72f245ce80a7067a2ffc06f80e317e60d2460081f506862ff403f834b01aa03040048c0b00222fd40878c05065e03fc0108dc702ea08d42fd848b0366302476a8d28814f043c602926b014d043627b871b1ee103e6277924a814f0024605810f180a007c0128021181213a4158400b803e009401080d901c2035c2748c088013043c602802b00122fec0058349014e0e8415680f901be0fac5ff40f980222fd42d2800b014e0e84015800917f60d2415a8115022618fc0868bfd00fe189c0718bf303ee043c602854f00ae0cbc07f801f1b8e1d3c93587cb1812207c603817f01f22fda086cfb71c01029e0048bfb00160d240718bf303ee043c602854f00222fd419780ff014e37b403f8bfd07e6418a053c10f180a098c053400b80122fec0878c05003e00940108c0102aa002c06c80e101be30245ff838d067a029e60788cb02a5002e600810f180a03fc0718bf302aa21743ae87cb1b9600245fd81f70a9e00445fa811300ae0cbc0158ded1c2e002c5fe84710686189c05c82b5181e0efc78c86ff0e1e239a004c2d5014e2ffc0878c05021a303c317815f01c62fcc0fb854f065e03fc0a980091bd9057e0878c0501c62fcc07f833b067e2ff460083ab03522172086c0a717fe038c5f981f7021e30142a7801117ea0cbc07f80210682098c05c8dc71bda04340ba83a107562fdc60080f7083a06c411940b980222fd4016802b00fe02045fe80b9180d04360538bff0682098c0718bf303ee043c602854f065e03fc0d340a781c62fcc0fb810f180a153c19780ff01be029c5ce8bc917ee057c607810d034f05fc6e3410d805601fc5fe810d13fd057e06f80e317e607dc0878c050a9e0cbc317927100cd04360088bf5021e30140718bf301fe0f841f98c010756217472d8ee0814f037c05340b989e20c240de84b4814f038c5f9832f03ee3962033c7c9233e11c2008c10f180a038c5f98057065e)) (q (ReplayFast.packedGroup 6 0x2ae2718c0d111e2f245fb802124de2ffc19f92a880b73034447829717922fdc010805b016a07ac0f38c0117ea42b41db405b981a223c14b805b17fe037c35e81b301530164606888f00ba00243cb87931be63bb414a8fe1180e08fc5fc8439008600c202dcc0d111e0a5c02e802101e638ec9548bfd067e30041d28dd90f061eec3bf87d301e6003c00480211b46102c5fa83e1038e16142cc8c0709ba10b4416400f981a223c02e8021056e016c5ff82e501e60b8c5fc8bfb02aa02ac05480e11812015c607862b1fc21e0c3dd800f09ce205c19f835f0a3230041d2840d0e1e17e4605400f856e016c5ff82e517f20b8c5fd8021181a223c02e815501c2302402b8c0f0c563f843c187bb015202ac0798317001e38ec9548bfd067e0d6c60083a508160f845ed400f980a0adc02d8bff05ca2fe41718bfb00423034447805d02aa03846048057181e18ac7f087870f96002427284e9180e302c7b7881f0a9a2fcc007816c82ab016c5ff82e317f6303402e81550c2e0cdc6048c0f07b606c20aacc0d111e008402d8bff00ba0554607805707b606c46044155981a223c010805b17fe055495484cf05c62fec02c82e517f20adc5e48bf70c563f846f9819f257e376a0cfcc0d17f618ac34580811186301c276864882ab016c5ff82e317f60adc6068bc917ee0c941a0833f0676303c6008bfd0c5607ac3a28ff280b70adc606888f00ba008406f8155181203d402d84e701ae0c940cf8c0f03520b845fd80590c56069c15f846d18161e5c39784e31be63bbc3a641a9981a067c60786bd111e01740aa8c0901ea008402d84e701ae0c9406f8351056e2fe40d48bfb112e0a8c5fe8323034e01fc1868de710f2379434a8a2a8353303435e832501be2f245fb862b04820a546aa8df3061a1e5c5fe8835068a30020cfcc0d111e01740aa8c0901ea008402d84e701ae0d441a582e917922fdc606888f00ba055460480f50042016c27380d7069a30040f5834b17f60d1c5fe8245064a0adc0048df502ea0e946e982930e922fd43c181c90f76043608681be80b7055460480f501be0adc606888f17922fdc02e8009004230140cf805b0352303c27580d706960d1c1a68bfb17fa300403f82451bb207ac7f3878309b2137c3ba8c071816087c0e48fd71ba62fd20d4c05b180a055460482b7181a2f245fb86bd065a49f4691817505a6302c0f681b3246206a202dc155181230140cf8c0d0bde016c0ba8d2324f9067e07a8c0d111e0174010862d0c522fec607834b1bf9016e602819f17e6055460480f5056e3034447805d004206ac02d807f0102230c5fe8c0709ca035c44b83470c9106ae26f82d31815016e5e48bf703563004195805b01ea037c60692a10f2606cc23686b9205e303a0d5c05b01ea037c606888f17922fdc02e802124ea399c60786290d7a0cb427081b30f2a1e4c3e987c110061a6c0f681e70e1a302c5fa8d2709d2405c2c28f4b180e20945fe419f81be06ac600819f05c211a45fc419f98020e9c5e48bf703d2052c15b8c0d17f60eec3168893204e119c0cf41ab97922fdc0f48155181203d406f8351056e303402e802124ea06ac5fd82e90c2e18b41d49273253636ba0d5c02100ba03d493a82b7181a223c5e48bf706921d5c06b8c0b09d63de46074155856e2f245fb81ab17f605545f981e902fe1edc60686c101be2f245fb81f104421dcc3bb8dcb0e5e481c41a835908da2ff4600830b181e093c68c8f3524ee2fd20f8cbc917ee17c415f8c0a82ab30340c98155036107be6cf8c0e83573034004802103562fcc2448fe3180906ce06f8356835730340d581b1891230120d5cbc917ee07a41948059181a1b0406f82b7035637ac26884d50ad106ae0408c0709da10e45e48bf7181a223c02e80091a8e118c6a885590c4e388c1018bf88353037c11041a797924afc5fb415f89e20d049544155801200840a9c56502d9043e01080e31c6904361f08ee081f32ff45ff81531802057c0aa8bff02a630040c492c104220e8406f805500ca0024010810d1b6e0a9407c8919124e0f8c5fa81bf039208743b987770f4e1cbc08783de82bf30045fe808517ea23b492f4153864e01fc0c492c104220e8406f806500120ecc1da83ad02a62fcc0cd872702be4a5442382a510b5057e26783a100421cd439c87530eea05440ab822108de15342f785af082a17ac6054159854a2ffc0c4821100ca05640af8c010766066c493415f854a2ffc0ac88c3010e0a7415082d703124b04108805500ca0cac0aa8301124e0c2c0cd85951b910566043829d05420b5c0c483a102a63004195815506020c2c73187970f4e0f7c32c8c0c82ab062496083a101be00241f083831dc21ee43de87371baa4a541dc8bf282a70b5c0c492c104220e8406f806500120ecc1da83ad17e6066c6ea872f0f560f7c0878bfd17524a5439a87390ea61dd46e18c1520362fd2087c0df240e1954606410d97fe0b5c10883a101be01540328009004236dc48180f98b2a066a071cc0d01f6029a06ecd2d180502e65ce8c35173a037c5ff833d17f60b2c1a08c0f0c560cec5fe8dd90f061fd43dd833f180203745fb80b903220024010816d02d615342b783a118161c3c7178823106e0f842c2806681732fcc06f8bff067a2fec1658341181e18ac19f8c0101c230240548181033e) (ReplayFast.packedGroup 6 0x24010816d02ea05cc00580d9018602f40078b9d01f61df45ff8d2113da38fc195860f0e06016c5fd400b801200840538c050016019c2798c0b03da07dc5fb8bf3015202e2033c0a900ce30240538c05001e20f45ce40a98016029c602805717e607dc9624057814e1594602400b80ce30240078b9d0d5a029c602843101ba2ff404380671812029c602806300ae0084005847b1e96035c23c8c01068e039a005c00b014e30140078b9d00ae02a45fd82c301be13b4603808101c211f431380b106323002070c05701522fec19480df001e2e7402a800b014e30142768c0701020b0c0338c0909ea303c35f8de50616035406e8bfd0ab2158c91a40dd80ce302400580a7180a015c0548bfb0652003c5ce82c301be015403f8ff30c4e124460184311d7607ba033c00b014e3014031805701522fec194800f173a0b0c06f802109ce019c606888f01ae0d1c5fe80e11fe6189c24980dc81c3019c0538c0500c6139c0108c0d111e035c1a6810e80cf029c60284e700c6003c5ce805701522fec16180df004205340878f4b17fa019c3138d2d180600dc07287d50e6e37cc03480e11c8103960538c0509ce019c313847b085227b40728c07181e0084031814d021e3d2c5fe86750016002481184a10b0a12dc7468153181607b40f98bf717ea07640e041538ade17f4611406781ca301c60780a7180a139c0108063029a043c7a58bfd0cea02a45fd82450016015c194800f173a0b0c0048dd90efe1e1c6f087d30f7e0bf434c83e10d72145c25b84a30b0a0694033414d81ca301c04080a7180a139c005806300ae02a45fd8329001e2e7416180df004205347f980b10581053602b80a917f60ca406f80e5180e02040078b9d00aa002c0538c05058600843138d2d13da300c01b85651b3a2fcc0ba817d1bd22fda058c00b00ae02a45fd8329001e2e7416180df00aa00240108dc51b5e00141d083ab1b3a02c45f9410f9802139c01081f503f207ac5f98c0b17ee3a542b78d350bfa36342f540e5814e301423186270152029c602805701ca30040058bfb0652037c6a3854d1fee15945f940e5814e301421c84e70016018c02b80a917f6037c0108f4b17fa348423186272596159491e8bf303ee302a005c0e517e6133c0538c0500c6015c0078b9d00421d14607810f1816135426d8c09180e3744231800b0d46397c5fb410f8e8a303c0728bf3014e301402b80df001e3a2c2ae8c03231630240088fd31eb903960538c05001200840a980a7180a002401085950aca05ca070c3a1001200840ba814d1c8502e60c8816c815302a403c8c08815b3ce460540a981520d0c5fe834b181e015c06f800f173a303416d86bd015a2fe46f38675180e299477440ad981a091c0078b9d0152031c03080090926300c0288031086230d2054c0a9014e3012054c0791812018401084e71e76035a053c00f1a2101e6007843e80af2ffc02b8c0c80b34adc5fb4057801e2e74010888f00b201e45fd8061021e02a46028629181e015c05340a9801e2e7407284a480f3016444780210c5618b46078c05068239ba02cc059001e2e740318c3480b3003c5ce82dd00b2303c447800f004202a40568bfb0c9201e471d80d717fa02e419f807f1bb230046f9800f173a124c6018e8b0e8a3da460540ad801e2e740568c34816305d40b540ad801e2e7419e888f004202b2055cd89055d02a60078b9d00f230d400792cd173901e6447800f173a008406a848d015a301202cc88f001e2e7401080570682302406b84f50875003e02c8c05001e303403c80a9181101e602c87b680b74aec600405980f2303402d8c0f00b203d460484f5015611ea03ccc0d00b6303c1ed8bff00b203d4604888f00ba0024313864117f60ca416280790f2e37cc14a823f04822fe40218031015710c4968407980b6303c1ed8bff181a19045fd82c50652016407a8c090d8206ca02cc05b181e0f6c5ff84f5001e30344478bc917ee017401080d7064a0d2c1a3834d17f62ff460082c5048a016431382951be61e5c82492d680b32f245fb805b181e0d3460081eb068e2ff403f83db17fe30341a58bfb058a016419280df001e01e460486c1106a1e5c3c98df31006390426884d50756301c6058bf308721d2a02dcc0d00b618a4602862b17f6189c00780ab0182094415740ab981a003c02d86270c5230143158bfb00ea3d0c5ec407981ea4b4a02dc0791812303402d8c05001e02a6210927c80f31edc02dc00f181a016c06184e718122f44968405b981a016c8e1805b181a223c01080f31c6a02c45fd405b981a223c010805b17f601e45ff80f31c6901e6007805b17f609445e48bf70152302c0558c0103d601e460484d701c101e600780f500f205d416940e1981a1af41a8868b001e3024364887510e6367a055cc0d0d7a0d44345800f111e2f245fb83490eae0ab460486c92582121426b80aa8153303435e8351111e0a5c345800f17922fdc02e802109c607b40548c010692035c15680f5090a302436480ab90ea367a054c4e30e1e20d434d87c10f25016e606888f052e2f245fb805b181607b40558c0101c22ffc06f86bd015220d2070c05b181602ac600870f17922fdc0f684e3181a223c14b805d004203cc71d8bfd1bb23fcc3c1878701c21fd43df8c090d361a7435c86750a32301c2f785bf2531))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5560278e9c82a7012c74e41519cea1c820a6c20906921072087c10b214d0436235905f1b0103e61be921d22f1039e8188e1481cb3b0c23e40e38b5638f42c640e196d22e1206fc2c90e2d02de82080b70cc619645c340b7a08202dc5c840dd8e2e0b1c15d8bd4816f18548208b94816b00ac00c828a80ef010c03b40b3888212ca058c5270a561452057c35f248d02b622a854a81530df409a839e814f0fdc211408186fa360a03ec37d0c1247ac719407987ee4702039c433096901a60448061069643c2003c007188a30e41868c3e80cf019c62c81871779019e0bd81811761016e2a5857e80b301646478181179901660c4817f177d015e36d86e3077d01562358634806f01840534035841a17aa019c0311a2645da010c4c50023132c007c0ef0139003637086d90779002e13d8e3280130d347b04007800e33a41888cde800f0c541878cdc800b0d04361836e8007156c2b38d888003000c0078b9d00b62ffc00092b28007003c7d5400180020cac600832717fa0cb4607832917f602cc02b8bf30016036406180bb001e2e7400486411a320eb41da915b0302153494a92b50e69000602b8bf3001603640078b9d000202d40028003006a3d4a002c03717fe003c5ce82c3000a2fea001c001001e00dc00580fd000e301c5fb800d180a015c5f98b9d00422fec00187350ea636fc6a384630a9a189c9558814800f015c5f9800f09ba136c003400397ee00845fd805717e6003c5ce817d006e002c07e8bff002200040068c0501b201a402c8003180634b481586270a9a48bc6a6881480430044000800d180a00845fc82471e9a0b3a010c05717e6003c5ce817d006e2ffc008800b01b20304010922b0e6a1cec3c4872f00aa2ff482480331801015639d872f006e2ffc0088001001a301400580d91a32303c60686bd06aa0c2c8144005806e2ffc000800f173a00149344037800202d402b8bf3001603640078b9d01f6302401ac035255d004600080b500ae2fcc00580d90186030405d800f173a0e840088bfb006e03dc5fb817d081e36ca01bc001074200445fd803709aa302c27c800d180a002c05e800f01fa15740f0403780ae2fcc005800f173a30247a980fb17ee204c5ff40118742003460280b500ae2fcc00580d9001e2e740088bf9006a30247a980fb17ee2ffc0be82cd2456037c6ea80f90e6a3d24397875302ae1534606803718d2303a01bc00b006a302407d8bff1ea62fdc0068c050d7a138c41a8c0b1c96300201ac00d180a135426b8c0b181e190479c4011801a3014005800500220b7c152803517ee3d4c26a80ac806b003c5ce815901f1004600580c1001a301412382f9055d003602b8bf30016003c26984e109be30247a98007981e00446054005848e002c060800f173a0adc157800517fe0b6c60640058016030401080fb08fe302460784d30c823012000c00b017a02ec0078b9d001200040028bfb000e0adc00683ad076a0b5c1688bff17f2091c05380b71805003615b800f173a3664926400780ae2fcc0078b9d0302001c006403384862a12006c001000a2fec006800b01b2003c5ce80551b3a00cc01b80350102300a006c00900fe01f45fe8bf5049e01ca002c00f173a015c5f981810b7a00040068005000f002c02b8bf303d22fdc7a981f71816003c5ce8491180649fc7458c04800b001c5ff85bd00ae2fcc00580d90186003c5ce80551bb636747fa8df3000a153414a846b0c4e0972006c05717e6002c06c800f173a01fc03e80af17fa2fd48098db2800f015c5f9800b01b2003c5ce80f717ee07a472c400180ae2fcc00580d9001e2e7460081f500022ffc07b8bf702fa001c5fd83050c99001e02b8bf3001e2e74005800117fe03dc5fb817d00ce300406c8d9717f200d4006883900d2001c549400d801e2e746cb924c8003019c0078b9d00020b3416180a917f2091c5fd4001801603640078b9d00aa015c5f98c0103ea00046ed8df31b96200c3b7873500ce030c02c8c0300f22fec1d58daf01ba02c4313800d09163f0c602854d1cf901e6033805717e630040fa800f173a015400580d90002200c39a8059180601e4019803501032fe4123800b017a02ec0078b9d001200c421892b280f3015c5f98c0103ea003c5ce805500160364000872c80b3003c5ce803700b100060338c0100ae2fcc00580bd001e2e74004807f010200040038bfd180e01e45fc824911ee300c05480590e6a1d4c0c08ed281bb0eac14940a9801603040078b9d056e0b0c1568bfa80b3002c06c800f173a0024010849100d23d4c02c40799802003c5ce805717e606040078b9d000e015c5f981f5001603641d380de80cf015c5f98c0103ea002c06c80bd001e2e7400483a100ce2fec054807f0102001c5fe8c07049e037460188f717f201e46048f5301f62fdc5ff817d01bf05446d8922a81bb002c0078b9d01ba2ffc07d849118110376054807d17ea001c1d0805717e607d4005800f173a0024010918b1ea62fdc0be815112f21d6c0e487bd021902c602b8bf303ea002c06c800f173a0154004802118123d4c07d8bf717fe375c76f8bf5254e3052054c05717e607d40078b9d0742016c3938bfe814f091c7a3406780ae0a441dd405b8016003c0718b9c80af015c0078b9d25660024010800b0186003c5ce80b91d36016c95180fc80b7) (ReplayFast.packedGroup 6 0x36c03d411f868e257c08f811d150d0d1e49c8901024a244a192c0db01250c561fe834b21d10c4e2eb90450dfa1c84196835085f731fc5e78c9083e319c417d40eb92b623e41eb897280d70d5c1fc8401064a1574075806b06ae17642ea85c307f210041aa832d0e0a14bc56783a723760c54189834680d701ac0f883fd221a07da1acce691fba481426640eb80d603ac572406b83e20fe4200832506ae17642ea85c306aa0cb4382806b01d614bc56783fd075a0d648dd831506260ed41a3c3f92376100416d91b1068e026c13c8322876b29ac56e8ad712ca2b7c2258d810e62420a1acc3ad00d60d5c2e1858303e20fe420083250bb217541aa832d0e0a03ac2978acf07fa0c548df83f9237610041fe82db23620d640fb8347013619e4590835d0d9a0c8c755804d0086066a1d6c3f90a5e2b3c1aa870508020cb41ab83250aba170c1d381f10bb217542d283fd06b2439c85881f7237619e4590835d075a1b846d59218875b43443458ba50d9a3c0c42143a7854a46ec1dd83c1238234fc370864e83e30d5c1fc8401064a17641aa832d0e0a14bc8dd83a70dc21ffc1c283871c2a07c447b862083e31b841aa80eb0a5e2b3c1fe8623064209ec14291b103e20eae53590dd15c90e9e3c5831486af0d5c1aa852f0b3610041fc8f2f1dae3c7421c8063159e0e9c3c58e33050a46c21d3c52f0b3610041fc8f2f1dae118c78e435786aa1c1420083f91e5e3b5c1ab83bb07fa3eb4152837b071b19e40fb437ba0da29d21b7c50b0d990d6633f8677163d0d5e1aa840107f23cbc76b832d0e0a42d410283490ffe0f02196c52f0bae39cc822832d0b3613c476b8f511e390d561fc835507fa0d6453e83fd01d60d645358ed914ce29fc37a830b07f20d5c2038887221215dc53990e106de16942ec83131b16389c8798a7a86df101c1fe80eb14d614bc797859b033a29e46ff86790cee1ebc53a8a7b1f3212f484a435987fa0f2418583f907fa03ac1ab852f159e15dc85c835915ca2ce455991a716363b6437a836f0b4a176471384f90a022cd41ae86cc86df01ac57a840107fa32cc5598f2f033a2cc490f86790f622c8c3ef854106da0f1a1acd0b90aee0fe4200832507960f544d9836f06b2002c7d686d91b0d0dbe55a86e901d62a8476c8aa90b4a17646c5831315622ad41fc86c70d9a1a2c27c835900161bc21abca9d06ae29a21b6c44521290d665558679155d0d5e1e58d36868f3c1c83183ba80d701ac1a343558bae411437e872106a308140a8406b87fa01ac1a5c575079101ae1fe857523c60fe41fe840105b63b641a587050a5e2b3c2b9832506a2018415082a51f5a175c2ec83150626035c8d8806b19020bc21a8c5750e0a14bc1e086e1070e0cb490b91bb20b202b4640804105d90d2e382852f070a362419283c0868f0ff4075857512350d0e89f8ae4862b0f041df91ed03650c4e1ad8361176903ae297840107f212dc18980eb014215d418a854b0c3e0c9407390cd22963ff218ac31301d6116405083f907fa100425b8315064a0f24382852f159e46ec90491b118de182465683c1216a0a840d940eb81d61a0433d8b2e81d70c4c33d83fd01d642540fb40eb896e14bc20083fd07f2357490b843301d50ce62a08f8303910cde1ea89b8865f3e0c1ca432d8a5e175c82286fd0e42431410287fe86530c947d64065888e13f424d91a50a8201947fd4327a436170c471860086270c4c342840107fa0c9c194832b92d6049457643298d0a29d2193c68507fa29d4342868116420fe45648b230802419c1ea896b15da272c22390830fca1f8c3d288310392360412d925716390c962b08ed71e5d0c668968a74862f336c592431387fa0c4a18ac52f0bae411437e83651dae43342b843138aea1a145918a750d0a44b2187c5df1ea9044e08981c4861b1bb429185a70e1645942a843058dde1ba455f430196d22dfa17ec12d026e00c217cc6f322410b762448bea85b712ac92a42d78dd61812162c02b05890b0e36f82c285830b046c641ef81f607ba0a6c3b30299057e044815e800b03ec00240b983fa02e216ac24d1e790b4e3808f2085770aec76e42d18dfa4922167c0ef09850b360148f2c85970df48aa41459aba0512164c387238d0b1600c8b5a858714d459f42c19742459a15fc6e914ad0ae6382912e856f182c7ed42b38bba105a158c38522650a8e33190c08537351c81584c8853345a45884297809a35e214ac6db20990a4e36c86e101c9098e40388310d9e186a12ec4530142187c36f860d0a9604ec85f4251855e3dd43068620848b176c75e42418e360ef211fc2a904b108d67d1870a8443351c262421f845a180210ec04b1cd9083e7439000840703b425342018132129a0fcc52919023a0a0edc6e307060e140df81da83a704940e941f7966241ac53c41f594f62ac41e58b3483e745b459c41f18956113c26541ef89d608020f6c679221d07ae4b5867f12e107a637f83bd24760f020f3d29f0645078692186cc80ff01fc6fc41d9809e49720cfc19f1822304a0e4c379072906ce1df83c1069202aa0d8c37d23d5037e1bd881c81bb037c06e4121823a04844b341ab8df61744354871c835335f40d3c83f0f5e1fbc8b983e480e713bc03941a5837e0714103859a833f022c6088c95062a32720b5cec308f1056600d802b0281)) (q (ReplayFast.packedGroup 6 0x4c00f8065024601ac0a3830b0226084434283d5047a101485587b10f661e8441587cf0ed61fcc0e4870b1afe075c30c826b0da20c942c687410be21cdc812849a847b19e482e887121510846089801f07aa19e44e7411380d6004c00f80650802048c0a383f90422002c45e88bf0e0241a48968113054a31b488b8197009a0bb2108c013003e01941ea89cb1c66182412d861f088a44f419c85751385051e1bc86690cb219bc33181a903aa068c0a341d59612002c4e341a98802273459483df1639051e447814710da0e9c4e88e3319de096c18d89d5072a1b1c3ce868b0e7d051e0058b2105820d8c59286cd0d8e16ac27c868b0be61cfc3fd412380ca007c009807b00d60ff458381a3024619643378663162e27240058b1482472c1c09183d71da2439c49182a5232e10142ba90ab15d6049e3d887df1f15048e1eb8b0712462c5c375857515d614847bf411d8dfa10c4187847a81c7096c92b406587f2007c19b80651596002c5648679159901961fc806b002601945628ac720e23e2a032c3f9003e0f5c18a401f80ca0ff403d801300d60fe400f8175079229a45398a710e0a08640d18d7f0ed21d943b6882b0f5a20146c28f2701c5007e1fe811d121d005600a801f00ba017c11e819b0aea051a08ec3fd07f229a4032807b00d60ff400981231aea0a640d1857521d23e2c3ed87ed023a3e1c37e81f2824715d403583fd14e201ec38280650026068c08ec3fd14e629b47c587db0fc61fb43d68831228e3e1c071c5a514fe1c8409384050da61c2a032c3fd0802256a009c40107fa004c4ad80e303a2072c0c2821102461c1408e807b00d60ff4200801302320fe45398a7114da243c0b181130336019453f8f870b561fc43f7914d10561ff45408fa880cb0ff42908889110e29cc09381a914ee3604414882f10621f743f787d110024074778858d00ca111424e85a514d61314390871d01ea106c117902e83530ff454c83fd1112221c539800b19de00fc53d8501184e10848f4412787fa222444381270cc6196453a800b14ed038e08e83fd00f6004c1a8806b035229cc5388a6d034614840718a7f03aa19643348a77058229ea0eac01307fa01ac538807b14e60d440d1811d14da14840718a7f110e06a40ea8fb514ee098c6778a7a84c70ff40f8c67714f1075641488310ece1fbc40081d51de246942fb808b093a458c53540f181e23a7a0d4c01307fa2222089c11303860814788412787fa26bc67786590cde26b2091c1a907fa004c533411d87f20ff4200806b00f60464009811d1531048600b845e823b15d411b81270a4e152c9078ba708b20d2c4318120802706a408c806b08020ff41fc82630026149c2a58575241e116409190bb0242258408e89148247219408e88548243149c8d88fb30f163c141d681c301a6081c08dc47b2321004e1958af106a201ec035840104c60cac5758ae912ce0d541f585250a3a06a4551870502422474185801307ce16942d58f1f15ee44e41878f511b0d004e0d1811b024622a4455837921560fa4202833105ee0f8c009858f0f1a1ee43f987ef03e2210c3fe8ba50bea085420643eb8802259c0d183790b0e2bc41f3867307d10f9e3d988010be619dc89c84f921a62bca1aac40106560d440358ae912ce068c131837906aa361c89c43e38b4a16ac3908af686ab180c57883550c121bac577435590221ec43f883e90ce61642195c40104c60d441bc806b024a25a429083d5128e002c13d896d0dd6360441487dd103a4074301909684c701ac20083550a76049419589690a420e4c3318f0908961f843f1826286ab10041aa857507c6249408e896a87c710042ba8679125204744b7435595da19e4578435187f210041fe835083530fe41fe840103520d464b18a69024a047456283158aea24620d4c3fd080201ec18a81a900d61bbc1d08d7505320f2c4ad8d8b213a16ac0f986fd1062200441487af024a29cc53881a3243e101467141a980f601ac20083fd062a0d441d0812514e629c453d852106aa07cc20385ab03510d560d186ef07c6101490f83550f6216944158fb91b0229da1f1c6fd1b1a1c8453b8a790b4a181c6b6431587420c521efc27b06c6189436382cf96ee1b340f3c2cf03cd0f6e211833f218d0ee60748322876f30bc43343b5805a00740a343ad8dc21b7c0b38116874f198c4e543578cc62c221aacfbf243d0d461e5895a8693251c33589708353068c0d4407b8aee01ea1a3c05706920a5206dc0c72362036a137c67f0cee38a210bc26f04f200c2109cd5d17a5036e3828da918dd01ee2b9806b08020ff41fc830b00f603ac2b9821301b642bc092919307ae1bf42e68721124224642028f8b06f2068c5f487da842715cc5388a7f14da29a448785210dfa173439081a3111a10143ed87ed0f5a16441f3867314f1036e2b98b1115ea047c59c8d371f161bf42e6872103461f6c202925880f70ff420080eb07f20c2c03d8a7114da29f4487888d0fc620c48f18d811f5229dc331800b14e901ee075807b16222bd408f8d37119e24b40d18521111a089c3ed87e50426085c3f687ad0eda1e942c8858d21563bf40e484db081212ec7b6407b81d61ba41eb8921109e247448c81a30a42049429f87db0fca34543f687ad0eda1e942c8858d0b2642ac6bf8efd039216dc20484bb0076) (ReplayFast.packedGroup 6 0x42e444388c707fa19f443d4015817a230402e88d1019a032c030805f07820eec7f88375070642ec21180630e3a231c30380cf0b9a005433e840110f5033e2d288af019e39542e385231165018e030805f00ba0f041c18899019a0eec06584231fe2221c2028375052a234405e88c10dd61964031868b0e36231c2b88607115e033c23586311036202c29187af116642ac0ce9188817b017403180611fde02f202ec8d100ba2304381889121720f3c443886d20a602f645e8679118d017617b818f05f2160406580bd00be01741ff82391ffd0be6468818f0db21c1444883cf10da0ff443d86871f2e22f217bc8d105ee22bc382889107a215dc42842f791a21964030805f05ee1bfc1dd88d5080a364434988c685ef11ac468865900c601844488ce711a211ac32c806300be0ea465742e185c219743338b8885c327c432989f485bb0a345f88d071a150b6637086dd0dc6192c7ea8c5c851b40fc16e8bee8447114c8034211837a100a0f5ccff19fa19d467641cb8c1a091c310411588361782081cc290e5207440e58c18820316cc65d40f18cda198c81c866f13dd00fe719846080730174021824705c201d410880bb0182030c94480390c7603c421891b1044a11e201cc24700860b84108807501824a2417c86390072010c03a805d01760df4381834b0dca344c07a80c3007e03c47de8ec081e3010c06cc61f1fd9023e8418125065d00e602e8043048e0b8410880750176030494482f90c720a34195808f05120fe401c4093a2be1322047c451172d00e612382e1007e34c4021807501ea030494482f905120a34195812700ba084403b80bb0e0618e41f3830b074203c40818039011e3134658881919a5023e18583a1011e0b6417b408f85b2331a01cc04305120c2c03b8175074201d406c80bf018234c4078803f011e04546488ccf186e040401c81eb01261d046e5900b1f96335473b8ccc83d712dc25c88cd19a1023e021828906160a3403b8175074201d406c80bb1a6203c401f805d011e04562448323064a3282047c3a1011e17bc28084fd0af608948d8844f15c5023e04781012415023e60b81d10446023a081c24705c200fc021807501ea030494482f905120a34195812700ba084403b80bb0e0618e41f383a101b203c408a819d06920c540cb857b03d617bc63f8c5b0206482a18ac04300ea03d406c80f100ee065c1da42d9862a0b6433489d2876b05d462c8c7d0af6040c2f7895c8693091c170804300ca0a220f5c1e30912197c1a48972822b091c170804300ea03d4060928905f20cac10880bb0e0618e41da805d1c6e3d1c37281eb022a0fa21dac04300ea03d414480bf017601748d884010ffe0ed41f4cc6718da122463543e78762058c1a5911285f3091c02182e1042201d406082f925110c966628c41032e0c92053c0c5014d0c16376830487cb344c2a54225951e08921f1caa516060f3c4e243d38e060d421aac1c3022d0d461be83be86971b9419bc5370a6a00c2198c94712c20f3c4b9432b80860a3430491fe864b206464143238d820c5616c89d085f3091c81e8e4d07fa0a3217bcca31032310a179c5471a7903f6037823101f90b3e59a829992560f5c53d426f8a221b2a136c46b0cbd09ae14e82e684c706040bd8baa84bf314c0c38bb68487346c6d283bc847b06f429b8116844f021c82b421b967a112c5a44219807a0d9210ac3a919b1084603a80c1055907ae02e80412471075e0dc85d91e5d075628586cd099203b40e441d38dba1b8432341c98992408426241a9a2d6051e52d867d1719049e719831b0d99038e6af87cd092d01fe37f85c70e4101ee1c38e4e80d71a2c17c4065802601ec58d806500d6004c58840658026038c59a812700ca00ee1b1803b0d8d0196009807f15ea01944e983d30aea24b2093c01302472c8c089c6791661038e009801e80ff0194009840107fa0c2c03f8d37034625ca03fc5210a7634dc4b988cf1966049c7c590ab1df21f6c3f283310fda1db43d2858d1de2074c0e485a90b5a19cc10d824300fd022e10c822680cb0ff40098a7c8077100413d82cf2129007e33b8b30802701ac20083fd0026007c032803b12d20f544a3808b001625ac1e580eb12c215d44b3844b0672038c0f5408b92da360441480eb0fba15d47c58966807701ac00f806500260f541eb803b0346271c490808b16163604414879f0fba07240898b090aea2ba41b68540822718642a0857515d1022e035801f002601941eb803b034624841fe916907aa271c0ea857515d2112c19c825b0cfe495c587403b803e004c032806b07ae0f541fe811322d224844e3803b161607541529197080a15d48558ae9140e1ec201dc9c706f20c2c6c088290ece1e7c3d781d703920f9477c808b04b600ec179833104de0c8c1b18b0e8227007c0098065024601ac0a383d707aa0de41858113042208543fe88290e163ea46c086e7165a249c11e87b507ca101467181a8842b0de43b3879f0f5e35fc0eb81c907ca3be401d8243066209b4714877b0cf61d04192421186f21a1410881c904be09ac10a88290ece1ebc6bf81d707ca3be433c832506621d0a10ac37904220724135868507ae0f2c7d48d81124e08f43b687b51afe075c1f28ef9042a0c9419892d50e7908f63f28f8b0aea2bba108c7a51066360433c8b268227))) (q (q (ReplayFast.packedGroup 6 0x574214459d8e061a8c15586468b2b077c447837d04fe34bc310839f0c160c945cc44ed8cb213b22c8c4310c3d0e6e447837d083900de01b839b0b21164e30f8ea30c41164632c8adf0cf62c9a2c7c5430dc915ae370856a8b1b223c312862108b210a22c5c88f0ad1161e2c3856e8b13223c21484390c3d161e1ec919c8b0b14940828f148adf19bc32c89048aa7189430f86e10db218342a983c48ad71b642b14569806210a42b3c44f0c3d1546195860b0361149644783eb8c4a113c1f5439b8a4a00dc0198023111e160c2c080a108a6149c11187050c4a187c553804d073610a40b3908703661c141df820d111e036c1e0853505be1b32292c0330a4a15442bd456387820efc0e591e48abb14d43664553a3563dd43634551911e153e05084530446187c30682fc8a4b15d40198037111e14942278457081615440ef8d8300620a8478885330aa6404410685350a9e1b122a9cd2d1d761b122a8c88f006614942278457081600dc8f381cb1b0514960b18705006e00cc44786250c3e1b7c370860b0a4a360c1df82a105be4394808820d0a6a1b242a7c4f723c114d6287850701ad1496019861f0dc21894126803723cd0d5e32c8b2c806f00dc01990011c6601443048703111e14942bd41d38186034c11c40378066400471980510c12223c1ab857503a600cc01b90011c6601448a2845d1e2e0b4c23a90cf055640447c28f1b0027004c1444525814214565c782a909710d5e2c180a10a4e10aa01bc88f200238cc028844f08161824381878b234600dc1ab83c08a0b35a4084446f8dfe106c23744fb88d213ce28886cc89db21dc49344e7a206142c89581d489cb02bc447811505a2138e23480d70a1e1b32270cd69234500ce32c866300662c7226fc88f06ba1b3226dc02f003a0a2a26cd03309de134226ac19b17a2152a269cf25244640ca268c529246d133e35084770c89130e19486e4897714a437244b9865210aa259c191078111060b083ba882302d429c43a78822104c06b42cd803a0b32192c13d09850b0e2f582070b41054e1c19055064a1982058c4c502a61322019c0330161080e101836e816319bc1d34033896600cc0e980b103a60a941be82c30d3e3ee481d864886af1b7c2b58d2a852f0a5c2a541d3854a1c0c44781631b0611048cb911b03a601b434f86a305da4634026819a806712cc26e803301620b0e152870309a900ce25984dd006612e41ab84d105862a2426d82a5097629c21abc4df0a121b12161c38f016212cc26784dd09b20e3c01982a509760d5c16184d10c92137c6a384f30b35134635186a109a60a9444782c309c21724268834889c3166c2ce803d2169137e15287031a2d137615287030d3e3ee432386490c1e3a4a019c2a50e0600cc26a80b089b7198c54a44cf8cc62bea058c663063100ce26c86630966134c20282a50e060d3c267888f162a2bec57684bb0b62380c0588b0910862004158910715ba00cc26b836305d2085c86782da806704cc01944d98cc62c9226bca53163d13561be83f7077a0f048e082091bc64602267c4b3111e0b0433184ce89a70a94381888f077a496c1dd81d309ea058435180d709a311a40378c50899f0a9426744b9854a1c0c1a7888f0971133e58a8afb09a22c9225cc37d08be12e20e2c107038912ee2918703097616cc37084ce8967198c25944d18a3e16c438184cf0dc200341e0840502963e32267c6e90e0634ac32384650d1615447058ba4898704c401844bb8b66148c1de83c1080a052c2a9434f870e0d3a25cc4671a563b0c28a44b38cd22c82256c2c923dd117e13e80a8880f043c89441a78a62117a0c5c407031616ac0d181a6894b3dcc18344a38706082c1038661078908062e88200894310e41cf449b8a4e117a24bc1391e291256202800c892702f41dd4485815a00c218ac5d706290d6e1ad836101ad03060608d3288ff1c8c0ff8ec488fb030c069823288e3403411c41c7a3ea071c237c5d30e4104ee20c86aa806704ec019446d85da3a9417443e585da0ba40228ea481631b7c05840a381da028a00ac01507c9089e00a8226869700541a54337802a0cda112c01504490a5e00a8296842f005410b42fd802a0bf206dc01501b5076e00a81da83c300540f0425d802a0972234c01521dd01f600a807c821f00540874467802a40b222fc01522f5110600a9116887f00548e840f9802a03e221dc0151ba110e600a8f4686e300541b84009802a0022019c015006510be00a8c6e885b00547c7442b802a4752214c0151e09109e00a908c884300544d5441d802a3392117c015045d0b2e00a82ca882f005490441b1802a06c2207c0152379103600a8504881700548d84409802a45ba1f9c01522210fae00a8f0a87d3005471d42cd802a0b321f3c0151ebd0d7600a835c876b005477a4349802a34fa1a2c0151d4d0cbe00a8d408657005468f40d7802a035a018c01500610ca600a8d12864b46cc1df43238b8e4624654859e862b1bf41944309802a1bfc390841b1e010be6766859e840300547c8850b0ba60d743658201045d0bde89d86c6852b0c244ff83450e3d085600a86ff1fb23a9c38e419da03a35c42c5418f80564572067c231035903362e3871c819704140b640bda38a05b2031c6070d19018610a8c931931017e78b8f1c80bb1b8c2a54015802a) (ReplayFast.packedGroup 6 0x24c8a280130c421b84120d1e70b05004e028801281270a5c01b81ff092604741688115111e122406b80330dfe115c227853508161b34362825101da090430e8417012509064478489022a14d436286ff0a4a0904843449380660a5c30f860d0dc20e3c8f383c3878615ba246c88f0a6a1b3449b84cc891310643538fd8852f00cc4478609052e149c1d8c2b10727187c07cc45101f10a5e01986092346223c14b82a506af0b4c1728cbd007e011417643418cde274214bc88f006e0b041ea8296867f15dc89e42b984fe3c542a48d2e825f19a41ab41298af2449201bc669025200dc18f4129867e0ae401b8033111e1c0c30482a521da3fbc097812909ea035c919834109261c0c1528fef0c12223c1a782e90b220b921abc659152d0cfe15c8033006e0bae175833b8cd20c7e32c8b2885d7182415282d32346223c71982e583be0a040184169911e02840b442b98cde00dc14bc66913a10a0e305860d0649082636c86e10dbe06cc082816d01a208242dd4267934a19f44fc41ff8cde19a432c89f283cf0d3c1954169971e0aa407c861e820f400401940f98c12116425c40378066041c01d8033006e03e408381690af2161a0b4c169111e2ddc19480a103cd041e07c8033004600dc08386cd0d8a099c1b381ff09ce0a5c2ca8282852f034c27b90d6850705a4050888f03be00c436683671c260a0c06b41ff82d2223c0ef8329014207fa133c0370066041c70986cd111e03e4050816908160da46b786010ae615e48bf85290f16161a109c5c90c0105a600c845903821632083c033006e008c07c85110a1205a428585950142489444781df065207fc018840b020e15e46e0821301a2059435b81170d8e08149104213911e0ae2083c50904ce14444478107042623b42014267860638e419d86c684270e9c20141ff911e079e304842a82d300dc285803301f205a42f041c18142223c30f86df0db20a5a0b4c0a1111e1c0c8008e330c1201442b9851481f300cc01180f907be00cc01b802301f2079c0b481c103fe1b347ba84e70502084c30f8d5d04ce0eec70986c50d6e034c0b681910d8a384c35b84f70c01099e0198037004603e40f384e70b2a07fc14081690d9a3dd40e086c51c261adc109861f088a13dc2788f1706ad084e019888f0db210a41a7857e838303e40ff8033006e05a436682e51c261b1401181e709ce0a0405285950d6e034c27884f509ee3b3c2bb90870382050c1334169806600dc01180f903ce139c0ff828104261b1c0b4850923c21adc06882a105d635741dd816d03260bba175c00d0c3d05a62848511111e17bc0b181691b820ae692280d68427142401982810b2a223c7ba82e508d205a415c861f04260c7c19f857e85731b8436c842902ca0f020b4c1690bdd07fe0198037004603e40f384e70c4a2dc402281ff0d9a1b1c1758509201107fe0198621006e008c07c81e709ce189422285951e2e07fc3628e191f8213dc15c83b124420d5e202859b07263e641ab43938fba17545028a430726148429e43b19c3218946ae80d302da1b1427b81910c0108ee32f848d091208ec5d842b9806e03e401986c50046079c70c84e70c423f0431285e716e201142ca82131f4a17c476785772132099e23e891b01d6197c2eb848d09122ec20ffc03301f20d7c1b38625006e008c0f384e716e20114310859504263c5c44785091a5a035c15c831f24320cfc0ff8ba304cd0c7e0b0857e8507100c0b283a72441079e38190010c120a94107844f099e2e3a07cc0f903ce1b3418d80370066079c07c8023024e0c7c4fb89df16ee16f43128621088a0ff414184951f321f748e642838aee478a0f3c03701f200cc011812707621b1c0f382830b59079e5bb81e70c490ec607c831b006e142444780f906ba00cc0118127063e2ddc2de8621001a08242b5431f80663c5c5bb888f0e064004719860922c2357410980510b3a164c7948431219e3fbc81e80390d420c7c36685110bbe035c90b911323c60cfe114819a863f31cc0194127a2060dbc28581272256142c18f84c8824f142c09340f980660ec401b8023067e03e42f0c66f0cb216de4d0868913b10ec6019803700460cfc27380f9911e40047198051076200b421a80f91b1d0ec68008e3300a21824381888f171e164c20582a922060dbc0ea834b0d422444504433f806600dc01185b707620cfc3628eb30d990f0e1ec83d723350cfe0198037004616dc447850b0786451419f801d0c162dc40d88288867f00cc01180370b6e0ec4285859307861b848a285bd02d21444447850901ae058c0b3833e878705a4288888f0a12035c01983b102ce058c30f86e10c1a16f419fc33f0d8e399c1e1433f867e0f0a1d8c7050c12133c169853107621b922dbc033004600dc2f085ef0d8a16dc2f385f18bde386427385cb00bd17be28585091e2e17e478e847b1a5a3c3a2f0c7051c6618242ce84cf08ea14c48678d8f0ae20df47c28f18899f38cc2ef86cd1222400402887050c12133c4478593082e3b9c0ea45df8c12167438284cf111e142c2888f170b26035c23a82b88baf19ec47e45d58fba17062a08a428b7f059c0d945bd855e46ac89b45bb8c1a0abc00645b78ad6187a11ed01d0a82357c08c823d15f116be8c683ba8b5b46fc33d81f68a431b54290851f011e25f22d4c88f0ad6)) (q (ReplayFast.packedGroup 6 0x19bc083805f07c60dc46af868b0fb634541fb81b703e5017e719827704fe0ab480080510c12223c380805f05a603d41a5833b0b25041e01b83f7020e15ea0f9d1d7135106de8d68712820f09440098e33006e09fc3378333136a19f44c84037870a223c12882c1004600dc0db8385111e09441608e332002014400981f3221215dc1b8868b0d421a8c77b801322121c240838240836f077c719900100a2223c160801307260dc434586a10d463bdc0098305088a07cc8848d75020e44fc27e8f0d06ae1a24508410783be1114447844f0b16041c1f981b702b60fd47cd823c8727223c719825b20020144222860900261c042138e370ace0dd489f835712c2023c3448a00870b223c12882c10046100a1b8c6c71b2e1b14815864886af0f2c5024341866e06e42d042ad9b2e4904156433b889e12d40ea4333911e094416087011c66400402880230c12004c199827700be0d2c19d89fd13d626f44a7818b13d10cee19d867d135225144ce818b13350cee33e899286670f2c53c867d131d0ae61e8892484a307fc125c66304960ff410a424b80262aaa10ac3cb14e907fe3318a290cc619f458f41c188ce101a0b4c4670c8d03d635084770c91017e44782d908ea103a01bc01321c100ce12382ae802700cc02f81ff0572070410a80f500be00cc00980370dfe05a210ac03300be07fc15c81c1006e223c16084ec83ff00dc01986ff0026017c10a81ff02d318240b44215842a070402f80370dfe00cc44780a104960df413b8287064a0ca4372861d0029092e447803705820f0a10ac0331c66161c0e0c0330382017c0098037111e0854050828104e60ca437f82e508160bf42bc824a842b0704019805f002638cc01b833b0dfe223c9128215066602840ef840b0b120ca417e824b82ba1b941df81170c3a106c20a8f25224a070a0e0c05f0066223c128824b03820df413b828706521e2c0ff41c18496017c019888f03fe18240e08b770725092e128805f006e1bfc019888f05820284125888f03ce09dc2de424b911e00dc02f80330142122416082510dfe07045bb828508020ca417e840b0b121b940ae861d0b76045c792841b082a070a0e0c2510066092c775805f006e1bfc0e0833f8c3a163a128c05f0066189422c8e330b521882097c3b905e103d607a812e820f223c271405f80be00dc1288333020e0cea199c46f0dfe223c175c48917ae13ec06b406f86c201bc1784215842a1a9424486ff111e18846f786e101ae0a5e20d9278821308ec30f4107806e017c01986ff054a004c11d810681e704240a0405f80be03ca088c111077d08ee3048fef08622e3a079c6690681017e02f80f3111e00dc01982c10dfe09dc2de828706fa162401681e70b0d076e4a389b90346271a02fc0f300be014401b82150d4a223c00986ff0476451414481db0e42106c11784df0a2215ea0edc0f300be014444780370476451414482150d4a12240ed846f076a137a0edc0370dfe017c0798051111e0b04009823b1d82451414485bd1aba0a5c10a86a50bca10040ed4297806e08542ee904680bf00dc10a82970e36017a10ac88f0d8a08543634297806e03cc44780330582004c11d8f1700be106c30f86e10dfe35242de871d045e0944288857f0966180202fc88f006e00cc160805f0c3d08ee009888f006e00cc16084890dfe08ec30e8051089e102c3728297083614d436686c506e21c6c07b910b0af50a5e24486ff1fb21c8493d82970a7200ac2de918e852f223c2ee8535045e1b3407684c88477122411d841b091908ee244888f05821bfc390855304161232079c033006e004c44782c10c4a460c310860d0b7a182c37084890dfe09442378bd701ae144436686c501ee03b407981ad141213245cc8d5d052e105438d91f5061208ea14bd0a1006d08ee337823b128d0946009857a80bf12242dd401380be004c175803280bf00cc19980138066004c02f85750b0d017e293888f0c120ec2009c05f0066004c14b833f04a209fc0974251867e0a5c019801300be00dc097839b0b2a18842c2862508ae113c36f80db0b061734128433f8066004c199c05f006e223c08a82d10912139406b85951bde09ec50242978066004c4478609054a468c1ab4241a116287c33d8a2c8027004c0b182970b0d004e1998037052e07fc01986ff0482158c44780330c3a06c41c2801284830b4430f86df0dc2182c306847b04810cce01b829703fe00cc02f888f0c4a188430685bd0666058c0b38fdd085203740278f1523350cce310860d0dc21b7c312811d04833c742e68240852f017c01b8033111e182416091a3135e154471942518dfe1c7477d8f1c81271b840d9405f852e017c2ba80f500be00cc1288459111e00dc228840b1f661874049811505a2122418fcdef01ad03d61eb831f0caa249a02fc03301260a5c01b86ff111e094407a8eb70b9a0474843805f04e60b9421c8531075e3c7202fc577210e149402f83b307c903d607a8297067503d62c1803705a20454447848901ae024c01984e51e2e0a5c128811d21be11a4363871b0d9a387c07a844502c6066c6f78f110232096c13d8375072a1e8c3f185c084a300cc0498297006e0cec37f888f022a0b4430f914308d21b8430584290d8e43940b38333210d024e04982970aea0e3c1e14093867e0a5c2498033071e) (ReplayFast.packedGroup 6 0x14964a1867b1269110e8a7844281171a0c33f8909143229045248a510116255227ec4fd0a49163648589591436291452a808b1499156e16d84c100610c0618086830d0219fc51c4301860229643448b4c86031a143438a3c81c32da407083010b4e2dd2292c6830d0e24f227ec6830d0e26245c08ad116be022c5bc44918ab60f02245c18d0ae10af615e80f4858f1d4416382ac890f2d1c5ab84fd170511d623a82d885f7028419542bd8a9235ca0c1c2bd0ea105f617d818302fa316a241c48b0906121c2488cf8891733d45ee848b19e505e671584eb06ad05de2928179178e05dc2c841cd8cbe1d4424386650002163c0e68c64834f293c0d3803082f305e42c6858e8b232eb45d8458f98ee121c63c458d830605f462a848718ad157e0d080070abd162e262846301e9082630482088b0f2f3c5e045859a422e2c36242bd82060af4156456f8bfe03d2241cbdf09062f822b6c51701e914965dc8525200a2eea171c2e320a10ec61d88ab88acf013c0794563809e11822afc99f0cf2268a2a9c02d003a0502298c54116c50b762898c6306d903d607a82dc8a4b12442438caa8a47061c0c092268a43279423589f48a2b3434684867519e1141640487da89f73ce422144f588d21b3213ac42908163eca077c0ef1795080628582010c0103be6818453241e42f4024801504ea027406180ef096a3582066c46f0dfe13b42e380cd05f213c42578323005a06fa276c41500fd139637f80cc819f11bc0d5813b081a033c06b44df87060b6c20544d99e8a133e233842a883b1bac3768afc842b1bb426740df81be085455743ed87da0c8c2cd86db02a10f3e6818bcb1e2604b409b8428842b08541fe80df1f5d085606f82150cfa19dc0fa84d91419085633c917c80bb01741cf405f9a06017a06fc41d042a0f3c06f88c906ca420202fc13900bd107611e83fd079f41ec10ac21509ca037c26f83cf0839139610a823c89bf08541e5911e89b300ec1e3421580ca085226bc35d0d950dce304837289a711a436544cf8c0e0432261c27f06ca189400b80291f22117224ac48f03aa440c1b784f108d212d411485c92215085606f8215079e07fc1fe841d892a19f443e8365883a09fc111c6e10c41017e2298283091a017c2a542158dde00dc1e5870b10521f7433e8679042a0d9487483c703be222406f80a10cf60bf411183428407080c197436d891e0cac1f5436594060f1c537836d1abd0ad6294907f2065037e1b280df0569128e3048c24892b19f44ca447d88a2103a1c9c67b132d0ad61e78d7a81bf0ad406f8aae83af077c2858f91045607541b79103091e384c1b384f10062035c0eb84b481bf0ad406f8fae856b0ad41c944778a0a05021d1c67d0cee28ba06fc06501bd0ad61d19109056a09fc312844507fa1bbc23b80370e1620a433e87dd1442241c83b895288ef0ff413f82830cfa19ec50f43d79c560d5c275847d1aed0ea633d8ae2867b241c1eb8a02856b44240ffc3fd0479037e06f8aaf01be0e4a0fec67d0cf6283a0e3c33d0569037e87b81c7006e1c2c41487dd21ee44241dc80df154624545528fa107fe125206fc1ff07a2181c48e891f0a3e037c251417182e243ec0fe860087470ffc88441c788ee071c1b2c365141a19f4557436587fa44220e3d109038e00dc38588270fce20bc40683d103fe24a448f860708d60434319868b0d260e8c1d4892f0e56155c29185a512421c8c819836522a23cdc6a383fd193e241c17a84a387ee246224ac24b11f10c3e2358cf085073c4c6818283179509761878f50836f09740db42e18826128a100c5c704010a8e15182e0823b04748c144358a161332179c43505e50c3e37e830e892730ac16042c5805a0b12247c60b0acd12362959176821b196408642cb8dbe0b2a073c52f01cd11ee1be91e684bb340c12e40638dee018a23bc3b92211109e02390bc880f33ec5f1848719ed0f9626884af01a6052426c43b987fa0ee21f1c44b089224c21e1c0d309a50ebe37d83ae8773414c11e43b58dc614b42958409073d0c5e18b86870ad90ec62258ab6875f119c261439b8c1e454a053c0c7014d01ce6ab80730ae10e56371917706fe0c94056840e87270f44494438587a224ca1b9c6fb06950c7618e837286af3adc77f8e2a867706ec2d04333807a167a182ccbf05dd068e04681a31e9d0ab632d8c1b178632d20e3c6eb038d094617882ef15ce1aba125c3d112c108f60f684d6843744544ab41f38cfa276a083c6df246d00de08383fd006d071e37686ef157900de01b8107111e094405081f304fe48940ef840f064a0e7a01bc1c71696041c01b827f0c421b8469790cb16e100de32c866f006e16da0e3c1c704a219640838037111e07cc11581df0b160e0420e81ff87a2249a0f9c6590cde00dc4e641c78cb200dc0098ac10cfa284a0dbc50b08a60dbc26689110c4906be223821a820f196401b8a77006e1964009898680bf14b41954037806e004c02f824b006d03d66168be717ca123c5f6409f81de027a01bc1ff006e18242af8240806f041c01b82510cde19a40db80f482a3071c0d785c702a106de13f89d0820f00dc009866903e903d67198250806f0944009803700bf002c8b090e0806f09447198037002643a413f866f138500de1288e33006e09fc8008445111e0b0401180130e12)))) (q (q (q (ReplayFast.packedGroup 6 0x8940878031087a15c2073cfb121c6039a0ccc613211d0036053800c831306441dd417b86fa0ffc1e08e1b02f5061e014846116250616285857a82fb184c7d9417b86fa0ef478a83f71bc605520b8c2db0c263ec20adc6ff083238220aac3c1206a0b9a090c0e10c2600c437285471625045e1da80150dca35a425040ff996e12ec7928d69087103862268fc70041024637f8329002a10e40ae8e4f077e106c0e1407380fe11bc2e384e508323bcc17c406789ee17b202cc0f5142e15fa002c17d0b0e2eca001c0030b3a001402c84c300cd01661fe8059030205fa02cc003032e0e7402c806703be071a033c3fd02fd0166002839d000604d4095839900b2414c176829f0af61c040aa8b13038101661fe805903022d2a02cc00500060e7409a8b7100b10016001857900ce000c09c859d07ee0ffc0028117073e34c436386cd09d6024403980c70d6d01ce00181390aea024438383f707fe019c08b839f04e201cc0c08455091a0ed4309843e8123000c09c806700e6167400283f707fe045c1cf8d310d9a12f4363827107fa377422a848d096e15d429d8175083e1a8c06f8c97076e102429a80ff068206642f180e1190e332c0488c48822f107c1ca80df192e0eda002c3f7000604e40c08067091a15d41ff80050e0e045c1da8395073e1b941388612822f32e4450819a800b000c09c806700e612342ba859d07ee107c1fe83ff0b0a037c64b83b7076a0e541cf840906e21a8431f82ef000a11a4488815b1f7a06e408b4073962616a2033c0030272060402cc3fd1695000e0bd859d00060604090806707fa0ffc0b8850b00b237740228c3c80b316740018181024205c428583f707fa01640bd806707fe061410e84c90866118400c827d073e1b8c36e8072830b142c7c88317083e442c2bf85610b96173c2e1846903861b2c1f1804b236e02720bdc0670b3a000c0c0812108aa123402c81710ae63e4438383b5081e1b941cf824d0c2505c61fb859d000606040338059083e0ff41ff8237034a09440bd8911062e05c415c80df22d5060613f822282f70e7c1bf81c68243019c02c859d034a048422d914504fe071a090c0670b3a01640c08121034a3a140e39211072e10e40bd85730e0d060613f9225028d05ee001817b07fe08dc1fe80671f4a0fdc20f8171031105ee1fb80df192d05c6193817a80cf34bc033416f92220dba052cdf51a6213ca033c3f707fe0ff42ce80590006019c2c180a50a1613346ee858a814b0c5c20f80a51bba05c42c88181190a05bc15c8d430b29060629185930cb206ba0b8c317083e05c467b40a5862e107c052850b18e2118c24140a5862e107c0b88c8517ba02940c3816f188e23e42ff85fb039e120c661846303f63b32052c0a3209602943658483003a3aea0b8c52307a214942238385076105be6238c85199206140e8406780060fdc20f83ff0b52037c04280830176031464b886708e2307a001c003009e0e7402c859d07fe051c2a48066828f077c50e40678aa6158a001c39d0b3a000c0208def1b81000e1ce83ff0006056402c81c680070e742ce8059027a000c2b987071bde11b46e081c700bb15146c4400381be16741ce8def07fe08dc09e8625073201641fb846d1b82071c129841f192e1604001854d142e060420389410ca62dba02cc59d07ee0ff41ff80590b060174033814704fe09f422d8461086607520a3ce33073e116c37186dd070201cc0ea406787fe0e740278553007d01761fe80df1a5e051a02cc3f70b3a037c64b841f00b201742a481a50ae60ff41fb83ff02de09fc1cb83710d4215cc06f85431d3618fc002817100ce45ac15c416f8ae638cc1e1839f03aa0e040b7825f0885017602c83f70b3a037c64b841f0ae6092c2d4805d005202ec44781eb171637d4203424b87ee34bc2b983fd01be0ffc1cc839d027a46146f7846d1b82027468d84350496163c2a285a70d89092e486893f126a112418841a5808a348c87f8dc080b30ff402c827f02ff037c0a3405980b215241ff83f7083e0ff406f8c97076e0ed411b8e3307860e7c1c08395034a3e94125818880b30fdc06f8c97083e0ffc02c83b70b5101662ce83ff07ee0e641ce8131027a37bc6e08059093616020bdc17b030a05fc629417b98ea05ec646408b89fa022c2c641d183a223e2111c223073d11f622c847c864f47dc12540738afe10cc5328327216e01ca1e1c089073e0e541e145a9876a152a2c7c5ff03010f8e5d1858e87a30f8c22483d08b4f18fc236459d87fa037c52f43c3947646641e1905a8b2b05ec65242639d86352c8ad425f84c6097a1e8c3d115410c466758ce10622311a0f5c88f0112021c20f88f3192e07aa0a3d16b028d0016324800505dd164e32c866316b914962c986850d0e28d2291c5230a4a2d822c9ca410d122cea2c8c6630ca6148c6238b5114ba02344c5414781be051a0e3c2f1038e0bb2292c44708962d3a291c44908962d0227dc88505ea228a1dbc8a1076d092e60f824a80b3107c65b80588887037c292406784c6019c2918bb68317062c30084b109f5062e4f6844280b332e406480c5046e17a40c5818100b23dec44f889d1149062e425885910be2134422818b10ad062606f890d0cfa250a0c0c181031205fc5db4181991a06045e242b9927e0ae448b458f983e23e2125c24b12e5) (ReplayFast.packedGroup 6 0xdac09e813102d644c43c583af040a0a2c0788083000e21f20b5c05b000604c408e846f02da151437f837d0365016e1fb805a81df00940148538817b1a7c17b82c080ff136c208405b8b020ff403f81c100b603bc05e857f0006136c0d5811d027611bc36f86ff06fa150c03b816b171e03d47268017081902f60e0800301de02d426d805b023a02f40668538817b0704880811d08de000c07780b5037e1bfc02d86df017a01fc0d5837d0a52150c03b816b046e3ee42fd8353039a05dc47c423781e215bc0d4c005039a06a2077c0ef00b6070403f81ab092615fc001852b0a8614b417d847900ee02ec2b6407f8b020ff411b81c1023a1bfc1be8003016a096403f8d9523dd096612c81c1046e000c05a84db023a016c10e853884b3047423781c1046e000c05a81bf09b61bfc02d86df017a0df488080cd0a72150c15180e500ee15bc0e6800511f108de02d81c1023a1bfc36f846f017a09dc36f837d000612b41a382ae843b11bc37f854316260d642c581e18bf2103420c8720817f02fc2f28369019210b202dc05b0afd077600181e0817f02fc88e405b80b6047437f854b03ba3c520f0c63f235507760018d4900a23faa0ebd1ab039f479438f40ef81de15fa02dc11d06fa1bfc37281c10c3a016a0e0cf15023906be06486b0835323ec33f88fe8347144c07a419986d60682074c12b026a00c204fc0e9013e03d20c0c1d31a7505f66a48eca82f7012418e411d87fa037c531811c82f33dcc14a4155996e182423e84ba828f08dc3888cc081df3c8c07741078866041a08ec0df1661045e4f0894913c6275c0d189ba820b04144a8410f9d560782083d215095d04164fd89a7137e277429082f5011a30ea07fca430d1219f480e8b4481cf483c26d40cf81be0f32001c10507fa000c0d4409598c2033c0664003a0a60fdc0014011881a1322001c3ff053e004400183fd06fa0b9c04a8117021e039c138827d09c2061c18940e780061c141be829f1e2a05ec14e82a101ce03fc23b8553020d043e00183fd053e09fc310822b03ae0604305810f0b05045e0088095053e0b9c1fe826a812b0ff4082829f012a06a2083c04f084d03fe0e78002812b09fc141401187fa0a7c173814701fe004404a821d028e04140bc81dd06c9025614f837d0dfe3ecc09e839d01c20a0c30980270129004607f814706fa056c37f829f05ce045c00882db048a0e74083811d025604d4061818708d200c414e8154823b1bfc23b8019009e011c15c84cd0996106c287843a820f00440a380ff02f2041c04483648023051c37f80ff053e045c1be8243023a06640958135073a0042061c6ff052d004637f837d030e3a7406180311f8e004405840c3805e0a740618258823b0b9c0a386ff01fe0a7c08b827f0c42182c08e857a82f30a7c0bc8d2e823b0c5c0ea411786fa0a7c09c8131073a47bc141829d0241032e06583c081ff051c1be86ff053e3c540c0827104fa03fc08b84e1062600a40be818681ff0b6c07f8613030e0d2a08bc1471e2a09f417381810dfe047408b857b06fa0a7c0d7857e822f1bfc1be810501ca070408b808311ca219c47788a104d907060e0829e828f04140a381a9020a234c1b2414785ce04140a381a8862f351425a910b01aa1a9423f4147853e09fc115814685cf0ff41734313844a00c4871843700410c46111862285df2cd433f8b2285cf041452f411786fa3c54138827f04fa045a0ccc1590331041e13f81070c410b5e1f28fc709a10afe1fe8a3e85731bfc1df928f0e4106662a98198853f0ff40828a3e84bf11ac28a42518a92188a102cd1d1b4a1c7a08ec1c3040a081c390410587fa0ee411e8d2f023a08f413f82510506037c1ff83f71e2a013c2278105021e097c135c4e70af5043e09581630102036c14e810e84bf111408c8013057e097a082c23d04a209fc08e828307fe0414085c4e70b05041611e827f01be3c541288283009e0ffc0a08105023a0fdc085921923823b1c523410b847a09fc06f8f1504a20a0c027837d07fe050408584450232004c37286e704bf1c2c41487dd0a61047611e811d1a5d030e85e8047001e027426280c32145047606f823d04fe1bfc12882831e2a04641ff8013088a013c08e817904be18846f783650dbe02740448f91099213e42bd848b0b4a09ac7da887e84d720a441887dd100215042f988de84bf08f413f80df1e2a09441fb837d0dfe090c0bc812b089e013c14183ff04be09ac441842884d71bfc372853900e63e24909803084bf09fc78a812b01020a740188d4b06ae3e220bcc27f1e2a013c1be815b0dfe0a0c1ff85670282009408283bf0836097c0bc82d1063d097e13f825d850615fa128c23d1a5e08f413f80df1e2a094409c804f16e1094611e827f01be3c541ff8d73047a09fc06f8f15009e0fdc1ff845102620f94310824b911610a20bcc6df0dfe04142c1825d02f23e4c6bb42239c6e403a04ac3ff0e0a0df424482d1022a0c542708fa701ae11a429a84c9098a377404a844d00621024135421d8e0a0df424482d1022a0c4c7d380b10a6a07ae00b818683a30d9c0e441cf8256043a0e0cf910dfe11bc5eb846906dd048609e8131024106e6237822e835f3e4428586ff091211bc5eb8e9d098a035c7e38231035a12d20d2c46b05ad043e382837d08be3c6c0b180a71f0a)) (q (ReplayFast.packedGroup 6 0x35aa070c0d901c20b1c08b899881c325fc33d897481b31bb411a405b8dfe0df41e0819309660d3c02d407f8af2001202ec041023a0014244800300ba072c157405d823a0df478a86ff00e101061fe80050082017408e808102c615dc154837d000601fc0708039051604d4028819b03a63f2406c40e18082001402e807f023a0df41cd808105523c5407480bb025602a46a58577032e076428c80d981ea1564429407f823a0df4020805d0f1638cc44182ca80bb0ff4020811d0dfe001402e807f01b202542bd40d9800604e40fc81551e4901fe1fe805d073a017406c80390082047400286ff06fa000c072863f0c7219048af80e700fe0364020811d06fa001402e803901ca18fc37f86390c82457c07380ef0d520aac06180e102ba066c2108c7b1f7a1be2073c0390006039c940804900a2132c2bc81a281cf0cfc30f40e58dfe3f6438e814d033617ec0c040d981b20e7402e40d9823a0df402080050dfe0d3c06c805d054e038630480590c3d036608e805d00821bfc00180d9004e005c7f6860902110366001811d000a0df402e80e700821bfc1a78b8f0dbe184421c854a80ef017c445405d800a010408e8f1502720df4054812b07fa0a9c37f86090622188c760809504863e2411f83728083010408e8003000a11ec04083fd03960a9a020c11d0006010402e811d000a01040658f15027201da065cf1502721bfc00180cb029a1c7c8d5818f1b11032e1be800306a206cc0c791e4817b094c21480c7055d01c60c683c08083047437f837d000a0f040c6811d008201dc0018005023a0ff478a807109b601041be86ff069e022e29c817c80e3010408e807100ef01cc2bd4071823a0df437f8005069e3c54020805907fa000c1b583c10966064c02dcf15050e09dc1fe80031eae0364214886110d5016630e8222808304741fe8f150dfe0df40018041097607e430e8f2480830474002837d00060ff41b58f1501861bfc1a781bf0082194402c8043009201447ab84b30af2039414681cd129225344a5871512a101660018041023a00141be8f1507fa039c37f80c3078205b42bc80590e3a3ae42f284e9009d016608e800500060df437f83bd08323c541fe804102da039c1e092df0d6213ac027c1930a8603d2020c003023a00141be8f1507fa039c37f834f03ce09dc143805f01760324131851700ea0cfc07a400587ee01040028011800607a2002c3fd023a016c0208005054e1bfc1be8609094603cc2b382870c4500161fe8005009e160a002c1c10022000c0028e4d00a2012405a8039009e0474020805b06fa11bc7158eb7037e18e4320814d01e201646f481a8800b013c08e80110082016c1be878b038200e41658583018a02ec119888f1d6e05340028854809f010402d81c107fa013a008c3fd00820044023c00301790046008805b0082011c02785828023016c0238003011602d408e846f037e0df4020839b0b9a06ac7b5813b06d61bfc03886df00ee05b47ab801700920044070408b823a010402d860900e30df45309118809f047437f837d0006128c293816d027a032a023c3fd0082000c05e81c100e2016c08e804106fa44640b38141008e40d40ac8003009e0c1c1b580f10abd01c61fe811d00b601041be8fb30c22149c1cd86ff000612940e0813d064a02ec89d8071111e020c0bb404f80b604741be80410946182437f81a10381010608e80030082013c02ec2471b2a46ac7ec404f823a013c02086ff000607040ac81d6809f000c020805b023a1bfc1be8fb30a4e094c0ee81ce808301741ce80fb0b06016c08e808b022a1224168805d0dfe03ec0908477002e035c027804102b2154c309837d0a220162090c0fb00ba047402d86ff06fa0f040b38141009e189207dc3fd0262047437f808b00b6149c0bc82d106fa122408a805d00060f04090913b06d24aa407d85490aca03d2090c11d0912016c08a86ff06fa051c09080270ab9051e00191951bf60a8c06e8007132904c608e805b062a017409e813106fa3ecc141824a81170ff402e839d023a017402d86ff06fa022c0a3855302b2184c53083c0828f016c04580030ca2017418a8573038a37ec0cc81db028d022e02e805b01160f5c2c1408b80b604741be80031f6615cc098813d05060adc6fd82dd057901761fe81c100b6000c02e84db023a1bfc1be849102f9017602e858300b6047419681c100b6022c08e816b02e33e44445408b8382017408e805b06fa06bc0e183d701163ec4126817083870c040d7c1c1023a06bc02d416b86fa15440b581b0835f1bfc1be83bd078210642b081670e3a06bc2a8405d87fa01720b5c6ff075a059c0e1841b0789017602d8527023a0df47d980030382093402e828b019702b48ba405d80b6149c08e837d1f6618742a5405b87ee04740b5848900b6000c02e815901960abc0f4c3fd0179032e065805d0af903864e586851381017608e816b00b60df4098813d00ba07a42c083fd023a0df437f80e100063e4401882a9043a362202ec05b023a1bfc1be82d700ba0b3410282a9064a0ff4445405d80b6047437f816b0912000c102805d055d081608e837d0dfe016c09891ee82d705ac2bf40cb823a032c02d41a18ace188a065c6ff06fa11bc065416b87fa05ac2c04177800e0684470416d80063a0a0b5c11d06fa1bfc02d85450006) (ReplayFast.packedGroup 6 0x2840b68117002a017a019c03323b201760fb867d00b900ce0a380331465051e0bb823d029205848ec80131f5220bc413880d1a2a062c12081df0706051c30586030dbe1ba40b08705002608ac0be816707823c6406d8291080a104c6be81690b4a16ac2b88a2508ca19f43198b7a82c30584719418b82ee08f404d8181848205f60ef822b0ad10586140816082f3272c1ea8a7482ef15ec11e824102db153c2c04161854a0b4c20588d705c9032e381900102c21c0c8008e33047601448754093a44a032c05081df056a01fc0188093042105ae33e81f682d33b6429a91e109a50586152823a81a30344034415988d21b1a0aaca31026f1a2448d40cb8a52114c2c091411e4a032c03f813702a904ce341805c802b04cc907801508160cfa0aac4ab0041054e0358b22829b16c42f98f312125026e00c802d02ce14cc04d842e82930e8c5168683165d051e30f862100a20892055c2af031e02aa0a0c2670d0619dc4d1413d889e115c205413985560ecc702413187f226fa096c98d024a2d92094c7330fb5033620280cc82370e1c44a410d8b8a12a417c40ff854a440c1b786a108d2058411483bb041a442a007c049001d01b60368279042e119c3258d4708e6043407f41138a3e1bdc36b410d8132146426240ff9a8e0a6c265406d85d20bb4036846702d22e3c32581ef08620882079c6ff01fd035607980d50132494a06ac11d08161bfc29480f302fa01ba035c06b0225014e38182a5069e085c1fc8053099e14ac06a410982120bb206ac6e30dbe1b6c15285b51c0e03548e9410983260eea073c6ff082a054a04bc511012d017602e899480d701ac0f640ad8a52042405690cf05620bf2056c529021202b41c184d881a71a3c53c406b87fa01aa066c29122e101ae032806a8137036c069406b8136033403591e306c60dbc08640cd80d619fc14c409b8b0201ae1c6806501ce026c1b180130e060a941a782e904f21374035836f0af20332035cb05104e345433c8aff16322324599806b02d1039e032838d01ce026c1b1836f0026046c066412188de1bfc0f040fd8a1a02641b080fc823b09e4029411b8af2039e03280e681f7131c45340d388463e14069811a81cf039c30a80fb0d0a07ac45340fb81f6039c04883630d9a13e40098cb7117622c438a88b481f7039c7c480fa81cf039c1c6411780620ca408b4107869e00c2073c0e70cf2004c582882f101a041c57f8291034a2c9a073c09b06c6004c24486cd09f2039c29a841b21aa177433c8b19161a1c5457f40f381e6137c0ad80c301ad014e0368052822f0e1c0ae812d01860d52083c013160a041c413410d8d0a246a082c2a5020a06ac09d840d01ae0d6c04c80fc8217142c1b180d107f20f6c1dd815d0216430a068c0d101a61ada085c21706423b9426440cd8d0a033206ac0d5069a41d2084c52905b60ac417e8484813719e433f8b2e80a7026c09b845500a5041e3f38d15083a2ccc58c8aff164e380c2d8846b080a45c42ab41058836110202bc42300ad03fe20a905481f719fc3428ae281e714a42ed883a81e3272c1ec892481cf1a1433c8ae0819b2b5c0668ad881cb29bc1e58aa481c3023424f8c4a819b112c7fc40cb8aea04a205fc00308f502f60018dce817305b473c40b58dda0432049c45108b232dc20582c5085212ea02fc09300bd02c64e683d514ed024e00685ad00760902048c88907aa21ba045c8d911b501fe79282fd0b0101c68c38a7a80bf017c1d48b2e80bf1a0433b8ae080b31b6437083bd00b2057405e405d87aa280a02cc6df0125011e22c845104e9004650283d500210106852928f077500de2b58620802300441c989a280231a240f9400d87fa0ffc71983f7000a037c008800d0c4100ce33e8b328023189402380110066010400280371f5220a43ee810b088a000c6ae810700b214bc90b405981fe290c80e8a370cf6292a023c0410afd00ce0238032801b183430580031e2a02a409580e9017a0032023c3d9125219dc495404181be125c141803307b2288a019c003008d0046002800313aa00141ec892e800b0ffc1fb80410022001408e803300820b440b180810aea12241be80c30dfe000c23d8fbb036614bc7d381cb00b2016e28780b080b3000c08e80050066020423d83fd03962d2a027ca270cfa2c62023c9950cfa273a019c3fd0082011c1fe811d0082013c02c800300b602d437f837d091200cc1e0805d03f215ea02ec5c7019a02e4885405b823a1bfc0028041009e3c541be80c302923e0412285c706460654885404f800a010402c805b00ba047437f837d0006122401983c109b602d406180bf0e3a4b7c0be85390a86013c5a58b130a69017608e86ff06fa000c26d80b50af2022a02dc11d06fa001437f8f15019601c202cc11d000a0104244800300ba00cc02c805b023a1bfc1be83c1031a15ec19f8f2480b7016408e804100ba000c2448033023a1bfc1be8005078206342bd837d04ee0a1c02f888b0121016602e839d023a00141be86ff00822f5c061800309120174019834f037e12cc02c85c722160c8a02cc005023a1bfc1be80030082122402e80330782064c259807f17ae052c13b8287069e162406181bf04c63d6c02c805b2276244487a832b0852282426586010316169428e80e1020a0b1c4c5898112f625dc23586f7088e))) (q (q (ReplayFast.packedGroup 6 0x197402c89731362111409290830fb61f9c2aa814b006e096c19c813080ab015400480150146025c058807100ba1bdc235800100ae1bfc2378bd709120d7406b81f7046209bc30382010d160eac31885052291015e02a80150012017404b80b100e21bdc235800121620fe402b808d0756111c6b58d9301c5023637b80b1221616945d7808d0fd1015e00490b100e21bdc02b83ab22921f84046c80d21fa07da02bc015014608a400080090a160f6c11890b100e21bdc0c885fb077607dc87e880f0fd6468405582f9021a034426b40558012028c04b80b100e20174235806b06f60004037865700b22ddc222805521621bfc02b808d0755015632b8054812f00542bc80a280ab1a4428f846b0dee357c6b580e30fc21f6c2dc85030fa2203468a87e7093201547b290910aa901665bb80970c4a187c8f2828500b100560008401002901768e58b0280a701740564015802a00045bb8052802b000403280148163472457a40aba1662c4200ac57b00a6000400a860920de187c30484510971025e30f860b012d01c60588b2a802b000403280010012014c05180150af501be0388b3480bb03040c882af0b5d015e227813d08ae01ba00ac05700ba02842a7803108160bf403d815d036600dc37f83f9015a005405540ad8336135401c91c1077502ae0e98f7103f6416c76640a38012478a036c6df0c1601b204bc61f0c4a1b64142810680e72ddc018828507d501be018815d069e47941df406d8e0a102c2df8030802b2ddc050805d0062059c00a80db055d017614284590c49015e36f906f0651014e004806b06f5002600080650011007e1a38056802b1c1408d40098002002401d806b002a014c56e4015802a01ac0048afb0002007c3768319002603fc07e9103163a1a2c0dc846b164a3ea4417880d0c6a0a44085401f8002002401d806b003e2b7403580538cf62c7a00fc01500d6002457d86ed00262c5438588270fce20a43ee831900020d8c00f8b250dfe0b042008b1d12d611ac1868b0900a62bb483c8baf14f2169455d821480a70b0408e80d4803f2d4c2d8868b20e6146a00ac001001200ec0a9400980ba000400a827b0016002400f806d00be0f3c029841d002601cc5798b3700de11147fc406f8dfe002c13d86230dc201ba039c27b00be0f3c009870b10521f74200867714f22bc483c896e80a71074029805d95fe19dc580405380263ea441487dd00a62bcc6af8f330a3e11143118603103a0e4406980b5152d014e0098fa910521f740298aef1abe3ccc28f84450c46180c40e839114ed014e0098fa9105e203402e805280db01b459a406f81fa11bc200815b01ae10341fc84c500e617448af871c80db0054000827b001601b45818625088a01bc33b8b9280df2bd46af87e1101a018c598406d801215e400fc01f0af5014e0318af0803f0004004801504f60f3c02f8b35003e0024000801504f60f3c02f80530dfe09ec1e78b771b0e028431282fd0dc21164061842902ba0d3c90c841523e21004037823924a204ba029c6771735007e000801504f600241e7805f003e2d0c3408b72803f0024000801504f60f3c02f8b350012000400a827b079e017c243800b003e1a045a8401f829a2c6a00ad043003e01ac0048001002a2bec029806d020a2c94177801312d62bb47408125152101b60358afb164202dc58e86f705de25ac576851f1efe04940f8405d8a3e0332029c0090af2005200fc40100010056000840100d62c842bd806b162a2bec0048501003e2c9437f8015054a0d3c0568b230026014a00ac06b003e2c9458a85010002002408e8afb016e005406a80538e2a2c2200fc06b15f62c5400080090e1a007c38182a500a60d3c226806c803f01ac86485b100d6362c00ac67717190026000800904f6005402f801f059d005600480150afd00ce08886e4802b000413d801188a61892004c06b06322c8a000c01500ba15dc051800100220054073806b0002028c0bc805d0a16002411680230c0200cc37f846f09122f5c04b80d68013039c0358001014605e4065805d002a002437f84890af2100c27680ab01e5002600080a301ce01ac0bc80cb0162472c00a850b00ba004c85880091f52442c2bc88270b4a477c8e440e78002028c0998070814700540a4805d047a028c011849504810336376909d104e1f9c417880d002611ac84d86910aaa033431a405d8002005402e91e3067a028c073405d80ba000403583190046000419e80e78d060a6202ec001067a04dc000919300d60c648f18013002a017414c850b02fa0dbc0ea91031c260d9c34584f101ae36440b2840524410176000868306790006000805c80d338448ac85ec80bb05ac5184009846208a4004915923f238d40c440098462072411486cb20fa002403481888003054c02e8161002a00040518a5e8003054c52f805d002a008c2b984e70aee000202ec01514be0174051c6ff08de0baa02ec15314be017400a80230afe125451f409394161a24541408d89fe038a000c91b146203ac0a1811f000101760a9801514be06dc2bc8154809f17e427a4033824206b2000c08d00023774051910105e1005602791d900ba00cc0a48489002a0b4408a846901ae1b342878240802b00cc11e86ff002a0e0c20a80e7077e05740c04015847a00cc8ec85810af6077c37f92250126) (ReplayFast.packedGroup 6 0x4400083f70666188431286df0056168453286c48057395c6b3401180220fdc013401187f200441fd802b015e0acc01a8535009b005c65b8186806b0744366402b80220fe401583fb03aa1304026836706be072429a8507037601842cf8e15006901361fc802b07f600440ea84c10d8e1b340268061193614d2030c1bb220a0cea026c50f06920d342cf81bb0a69009626481c9003703b48dc401180560fdc04484a9095600f42cc805b0022006c1c49127004a0134106815880b700f404486dd07ea00fe106846900b60134363401180560fdc01e859907f612ac2548089007e043c02d85c9041a082c2ec82e107ea00941c58061002211545e9804503360022008c5d90dc211e40084061811212ac36684bd00fe15ea02dc4e308d2490201fd0e307ee00f493d83f90dca0e0c0bf40378bba02bc271402b87e20fe402d806d05fe095c12a802b205212a4043807124f601bc01f83f72206142c90d85c906de38e4113815f08d203b42668e9b1a5610940b980df006e037403089b680df177429a86970d8900fe1fc805b095601c403684a900de1b3470c825704aa006c1fc902900e60fa42f580ed184a00fc266407387f20834105923f02fd01be1fc83fb00b612ac038806d05fe095c81484a9010e143c25f84bd0a6a17641fb806f194e1b0c2bd85811e4a473c013406f80da0bfc12b82550056006c81480871c7201bc363407187ee00f2037c1e507c249ec1f383450bb20fdc372836900de04fc084870680df086c60f8103055a0cd41d28781057501b61818b5520c9016e1fc83fb07e238542d0852900b606140e4405b87e2168429486db07de016a035c5750011004e69186008013004c0044063800207d202ec46b130100be017801d051d016624f8d08809b13dc38d91e080730b0c2f140118c8a0b6417180f50bf207ba005c0030012016413d86250016361c301801108020f7c001800700ca460c222830b1656017401c8445008e11ac37b86570a3e35ac29e80e30b4a1f8427c87d1101a180424c8063032a0134644405d95aa2d9c54d8b7306f2044a02cc27b00ca0156008857a80a700040e3404d825a29e2009c0030025011e00090e8807300040728b02806f09a401b826104ca282a01bc9f104c2296a019c02908ea069a013c001078d00961f983f480270004067400980020f22003c0df00030004009800700123c6c00280a6801300040038005014e01ac45f88d311620df44478089010a009400483d30f16052c28e80ef1f3a0362004c0070006000405d83f707fe00241fe8005014e032406380c5011202147dd8c210b4205c40648003018a02ec0638fbb002e01d489d8f57006d0096003800100d6004c45f83fd006500260038005000e0df4004806b000222fc3c583f707fe0ff40128017004e00e4077855b048100e6003800107fa004c019c3ff07ee32dc03b40098002032406285eb000e029c00983ff0006031c05d8089010a01ac7dd8c210b4615ec45f83fd07ee01da003c0070066000403588bf10d20022019c0650291007e06480290902223c04388ef11ca007c1874015819200a4240888f0112021c47988ef04be2392003c001001201ac45f802915b6004c00385790002234c44780890106107445888ad0e1620a441787dd0fa245244538f7d099613e42228d0f1189001e0008007002a002200fc4fb11e500562bd800100d622fc01d8d031101002604888d2800f001c000888f019202ec04480830a32005445888ad1ff2111422380fa800f00040038d030012000200ac8f30cee23d2009c0010026000c42a88d307b221ba009ccd70001002646c808b0cf623c2003c00100d622fa000c007002a000403e8012800f0054382854d0002000c1c783a1000e0ff4004803302ea0ffc05f80bd1e3602040b1824f07ee00346c480051462007c8fd81e51b36067c0ab875b0f560f72019c001002a001c01c800900060134019403980020054003800907ee0014382862501360fac0238144806709dc03681b080130df4001839f04ee0a1c0368224800f0054000800300d600241ff80bf017a3c6c040824f07ee3c541fe8a29000a01e48fd81b50546001a004c0090001005600a870300261824000837d1c6640040288277069600143c5843901f20bcc164803307ee00e409c857e802b00041ff801500020e7400a80010026014c001805500b204d45b84059841235cc31140558006125c104825080a70004009801504ba04ac1b64015800200541fe800500a601541204057839a25ea02ac3fd09cd014e00083fd029100de0018140802b000400980050b0215ec1be839f050e09dc1fb80030652483c029815d0655004e0ff80008013000c03580f1164500060008401014600542bb806b002a028c004837b00261824000805d006e3074719900121620a1409385790756357422e80b1119a3c5c8a490cf0fb6485c0fb87ed020202aa01bc009002a028c02e8013000201bc04b80b10a3e0154237813b012a06ac05580d7046200dc20680990c02132426685a5093a11140ce405580120174009806f012e02c4858803700d6028c004837b0c12000430f84451c660a145bb86f30e06123c09e80730696057405583bf0b6640742028128806f1a041d54013802a028c2bb8009014601c4000806b06f6017423586f7012e02c428f80550026)) (q (ReplayFast.packedGroup 5 0x5600c80170c1615e4002800b005e2e64025801507f6008c0f1830902a10056304800b00a2017c595804b0c1615e45cc8577052602cc306800f005e066c84c80530b7a00844a8898d130a25dc02e865d00b1004e8fe8620801f002c00780130c42189437086d9008a15e476040139a62010c366851100ea09ec00080df001628fa007c005005e02940098624800b001400584b10bf21b1436684f706c6003c2e785cd0ae611a40118e19041e020c00a400f800a17e4366836306ce1b1427b8003001600bc00784930ba61c6438d803708d205ec7ba80850036007c20180df03c648840c680408037001436686c509ee174c2348363001612c41fd9261002b037c01c400f83be1b341b1806d0d8a13dc001806700463864103820d1c66400416f8e8b080641441fa4005802a003c013800500d217e436640118af20022007c065001e17342e585f91c31003e8008e33001615cc028860908ba3c5c8a28d8f23b600ca006c9770cf62632005c02f0a16002c0d68b6d22163e44101400b804600fc017910b1c663ce428580490036002c04e8ddd004a06d400e845709de2f2c25a80110426003c2bf803d001a02a41ed8c97090500f6017910b007e38cc285800b004a012400d84ef013a007401e84b48017002c00a4049807e00bc285910b1c6613242778e18807f00bc885850b1f2205bc2648435094e10cc93d814f09de18740288213001e0dbc1978e1908d20c6c8e0842b0806037c64b839d183e0cc2017c03f0bfe1b3407b86c51c2600bc0008009045a08a448880d701be13c4264831b147d00fe2ff86cd0bf600bc04180891f223e7c18d913b0006000466b80df045a00e6447888510ce23cc46e80e111d100be0178009001a234c31086e10c161834074839e805f17fc3628039001208b4719802f007e012424a8026809300fc0058026807f00fc1ef8026807f017c51f403d801e100a01cc5ff001208a411886c5006f08bc7c8805f11e619ec46e403580020d0a017c0c701921ada015c287004d00860c185210cbd00561fe80268023170c300400f87ee0fec013802b001e49ec00883f907ee0054017814f09520134010805b0172012402884cd0a1e05fc1d388ec80430924036400f80560fe400a804d00220fdc01781d5006a141c00785291902008401b82d50072105c06f8122805700441fc83f7002a00bc01e8219006a003e842800f0995005600a8f9f21b605f200ac3f9002209cc036848f050200ac37185370a5e165c93d83371a9611e41fa81d50982226c930871b01be0052015c48f00220a0456783f302fa06f42d083f5095200fa008c011005602140de83ea8057) (q (ReplayFast.packedGroup 4 0xec0134001800215ea001c27b004d00060018001001600242cd85c70002002c00480030b3617142e48acf000a0034016801d0142485c5b883f707f2013c6c7400d8002000c00580090b3617e4000800b0012000c2cd85c51c3238cc800805100221172001d09f000500160028022801314a478b40058002002c16283fb005e06b42e38c610a120c241f64003801600bc8a590d90c01000600480010006002c06f82bf004d000e00580030db2188406f827b147d000e007800b0af23c5c00186e5004e0e5c3104003801615e478b800f0c3e000c310801308ba001413d844504b61b9400083750016037c0068093011e011a002c029000a0fec01183092419003e2bc800f000a002c3068609002a2dc400b821f0802008c1ff871d0d4e0a2476d80010609005e007802f0036005c00c401b80161b842bc80151d8218242bb82930166180c00381190af2002c2bb8b2b16b2006c1c78047071e14fc3ed83770002009c01d81fd1585006e2bc800b16562dc42bc857700160e7453c8a8d15062a1c545849f088e11ac68040198af2002c00a8b710dc23b043048577052602cc306860b1e2e003c0178019006201ec06f8b2b013e073402b898d130a25dc02e849f088e340200cc6090526001c04181cd10cd005600a91430056189200bd0990335) (ReplayFast.packedGroup 2 0x1002200241fe8009000e00140078009000e000403583fd00060152000c00700020026004800a8003019400980010019004e33b800a801f018c3408034801319f40044007800e048a006c0071669002e0038b308013001c518400587fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30534 : (runProg 6 (evenMask 217) (s30534,get4 s30534 0) p30534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h64 h94 h96 h100 h108 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30534 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z5193,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6892,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2504 u110 110) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z906,(R Z5369 u117 117),Z906,Z906⟩,⟨Z1817,Z7087,Z1817,Z1817⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4749 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1070,(R (R Z5622 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u36 Z2047 36),Z7797,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z554 28),(R Z5027 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z5840,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z783 u32 32),(R (R Z5237 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1602 u96 96),Z6924,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨Z296,(R Z4408 u117 117),Z296,Z296⟩,⟨Z948,(R (R Z5432 u32 32) u96 96),Z948,Z948⟩,⟨Z1894,Z7241,Z1894,Z1894⟩,Z2857⟩,⟨⟨Z456,(R (R Z4830 u32 32) u96 96),Z456,Z456⟩,⟨(R u94 Z1119 94),(R (R Z5640 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u57 Z2089 57),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z605,Z5068,Z605,Z605⟩,⟨Z1341,Z6716,Z1341,Z1341⟩,(R (R Z2346 u110 110) u125 125),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6985,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658⟩,⟨⟨(R u71 Z321 71),(R (R Z4450 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),(R Z5499 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,(R Z7305 u116 116),Z1957,Z1957⟩,Z2897⟩,⟨⟨Z488,(R Z4896 u124 124),Z488,Z488⟩,⟨(R u71 Z1165 71),(R Z5715 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3375⟩,⟨⟨Z647,(R (R Z5116 u32 32) u96 96),Z647,Z647⟩,⟨(R Z1391 u92 92),(R Z6762 u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2427,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,(R (R Z5308 u117 117) u124 124),Z875,Z875⟩,⟨(R Z1762 u100 100),Z7056,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u36 Z2678 36)⟩,⟨⟨(R u7 Z341 7),(R Z4582 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z999,(R (R (R Z5604 u32 32) u96 96) u117 117),Z999,Z999⟩,⟨(R u7 Z1996 7),Z7531,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z525,(R (R Z4953 u32 32) u96 96),Z525,Z525⟩,⟨Z1220,(R Z5777 u124 124),Z1220,Z1220⟩,(R u108 Z2222 108),Z3446⟩,⟨⟨(R u94 Z692 94),Z5157,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1447,Z6851,Z1447,Z1447⟩,Z2446,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z5204 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1568,Z6896,Z1568,Z1568⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4264 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z911,Z5384,Z911,Z911⟩,⟨(R u36 Z1824 36),(R Z7156 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u65 Z421 65),Z4778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1075 u117 117),(R (R Z5626 u32 32) u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2064,(R Z7821 u116 116),Z2064,Z2064⟩,(R u28 Z3080 28)⟩,⟨⟨(R u28 Z563 28),Z5044,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),(R Z5855 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,(R (R Z5241 u32 32) u96 96),Z791,Z791⟩,⟨Z1659,Z6932,Z1659,Z1659⟩,Z2619⟩,⟨⟨(R u7 Z304 7),(R (R Z4429 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,(R (R Z5436 u32 32) u96 96),Z958,Z958⟩,⟨Z1899,Z7267,Z1899,Z1899⟩,Z2868⟩,⟨⟨Z467,(R (R (R Z4834 u32 32) u96 96) u117 117),Z467,Z467⟩,⟨(R u7 Z1135 7),(R (R Z5644 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2115 121),Z3319⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u28 Z1349 28),Z6736,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2403,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1724 36),Z7006,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4456 u32 32) u96 96) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z979 28),(R (R Z5515 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7453,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z492,Z4912,Z492,Z492⟩,⟨(R u71 Z1172 71),Z5738,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2177 108),Z3385⟩,⟨⟨Z652,(R (R Z5120 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 Z1397 28),Z6786,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2431,Z3649⟩⟩,⟨⟨⟨Z162,Z4124,Z162,Z162⟩,⟨Z882,(R (R Z5327 u32 32) u96 96),Z882,Z882⟩,⟨(R u36 Z1771 36),Z7062,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z361 71),(R Z4644 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5609 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2012 71),(R Z7641 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z538,(R (R Z4983 u32 32) u96 96),Z538,Z538⟩,⟨(R Z1229 u96 96),(R Z5794 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2226,Z3454⟩,⟨⟨(R u7 Z710 7),(R Z5168 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6860,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2451,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,Z5213,Z758,Z758⟩,⟨Z1590,Z6903,Z1590,Z1590⟩,(R u121 Z2548 121)⟩,⟨⟨Z269,(R (R Z4318 u32 32) u96 96),Z269,Z269⟩,⟨Z917,Z5405,Z917,Z917⟩,⟨(R u36 Z1831 36),(R Z7200 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2830⟩,⟨⟨(R u65 Z428 65),(R Z4795 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1082,Z1082⟩,Z2076,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u108 Z579 108),Z5058,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u28 Z1291 28),(R Z5860 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2320 u46 46) u61 61),Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z802,(R (R (R Z5245 u32 32) u96 96) u124 124),Z802,Z802⟩,⟨(R u65 Z1689 65),Z6938,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2634⟩,⟨⟨(R u7 Z309 7),(R (R Z4436 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z967,(R (R Z5440 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1921 u117 117),(R Z7285 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z2874 u117 117)⟩,⟨⟨Z476,Z4849,Z476,Z476⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5648 u32 32) u96 96) u117 117) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2123 121),Z3337⟩,⟨⟨Z631,(R Z5086 u124 124),Z631,Z631⟩,⟨Z1381,Z6743,Z1381,Z1381⟩,Z2407,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3998 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z7041,Z1746,Z1746⟩,Z2668⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z984 28),Z5574,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z7477 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z514,(R Z4919 u124 124),Z514,Z514⟩,⟨Z1182,(R Z5745 u124 124),Z1182,Z1182⟩,(R Z2210 u44 44),Z3415⟩,⟨⟨Z663,(R (R Z5124 u32 32) u96 96),Z663,Z663⟩,⟨(R u28 Z1404 28),Z6793,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2435,Z3656⟩⟩,⟨⟨⟨Z188,(R Z4176 u117 117),Z188,Z188⟩,⟨Z892,(R (R Z5344 u32 32) u96 96),Z892,Z892⟩,⟨Z1791,Z7069,Z1791,Z1791⟩,(R u54 Z2723 54)⟩,⟨⟨(R u71 Z365 71),(R Z4712 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5613 u32 32) u96 96) u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7671 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z544,(R (R Z4988 u32 32) u96 96),Z544,Z544⟩,⟨(R Z1233 u96 96),Z5810,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2241,Z3470⟩,⟨⟨(R u7 Z719 7),(R Z5181 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1481 94),(R Z6876 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2463,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z5229,Z771,Z771⟩,⟨Z1597,Z6918,Z1597,Z1597⟩,(R u54 Z2579 54)⟩,⟨⟨Z289,(R (R Z4370 u32 32) u96 96),Z289,Z289⟩,⟨Z942,(R Z5412 u117 117),Z942,Z942⟩,⟨(R (R u36 Z1842 36) u44 44),Z7206,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z2848⟩,⟨⟨Z440,(R (R Z4813 u32 32) u96 96),Z440,Z440⟩,⟨(R u94 Z1107 94),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R Z2081 u100 100),Z3254⟩,⟨⟨(R u108 Z590 108),Z5064,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u94 Z1320 94),(R (R Z5869 u117 117) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2336,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z808 u96 96),Z5262,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1698 65),(R Z6957 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652⟩,⟨⟨(R u7 Z317 7),(R (R Z4442 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z971,Z5458,Z971,Z971⟩,⟨Z1928,Z7298,Z1928,Z1928⟩,Z2878⟩,⟨⟨Z482,(R Z4866 u124 124),Z482,Z482⟩,⟨(R u7 Z1149 7),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2131,Z3355⟩,⟨⟨Z638,(R (R Z5102 u32 32) u96 96),Z638,Z638⟩,⟨Z1387,Z6756,Z1387,Z1387⟩,Z2420,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z5300,Z859,Z859⟩,⟨Z1758,Z7048,Z1758,Z1758⟩,(R u36 Z2674 36)⟩,⟨⟨Z334,(R Z4540 u117 117),Z334,Z334⟩,⟨(R u28 Z988 28),(R (R Z5599 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),Z7492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z519,Z4934,Z519,Z519⟩,⟨(R Z1208 u32 32),(R Z5759 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u108 Z2217 108),Z3427⟩,⟨⟨(R u94 Z681 94),Z5143,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1414 28),(R Z6816 u116 116),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2440,Z3670⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4201 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z902,(R (R (R Z5348 u32 32) u96 96) u117 117),Z902,Z902⟩,⟨(R Z1813 u100 100),Z7075,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4738 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1044,(R (R Z5617 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2030,Z7777,Z2030,Z2030⟩,(R u57 Z3033 57)⟩,⟨⟨Z548,(R Z5017 u117 117),Z548,Z548⟩,⟨(R u57 Z1242 57),Z5825,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2281 108),Z3489⟩,⟨⟨(R u7 Z725 7),(R Z5187 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6887,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u108 Z2485 108),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R (R Z5195 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6893,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2507⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4244,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,(R Z5371 u124 124),Z908,Z908⟩,⟨(R u36 Z1819 36),Z7121,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u1 Z398 1),(R (R Z4755 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5623 u32 32) u96 96) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2049 36),Z7798,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3059 121)⟩,⟨⟨Z557,Z5031,Z557,Z557⟩,⟨(R u121 Z1274 121),(R Z5850 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z784 u32 32),(R (R Z5238 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1603 u96 96),Z6925,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z297,(R Z4416 u124 124),Z297,Z297⟩,⟨Z950,(R (R Z5433 u32 32) u96 96),Z950,Z950⟩,⟨Z1895,Z7243,Z1895,Z1895⟩,Z2858⟩,⟨⟨Z457,(R (R Z4831 u32 32) u96 96),Z457,Z457⟩,⟨(R Z1125 u118 118),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u57 Z2095 57),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z609,(R Z5069 u117 117),Z609,Z609⟩,⟨(R u28 Z1343 28),Z6731,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R Z2347 u125 125),Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z5273 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z6987,Z1706,Z1706⟩,Z2659⟩,⟨⟨(R u71 Z322 71),(R (R Z4451 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R (R Z5504 u117 117) u124 124),Z976,Z976⟩,⟨Z1963,Z7362,Z1963,Z1963⟩,Z2914⟩,⟨⟨Z489,(R (R Z4899 u117 117) u124 124),Z489,Z489⟩,⟨(R u71 Z1167 71),(R Z5723 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2164 108),Z3378⟩,⟨⟨Z649,(R (R Z5117 u32 32) u96 96),Z649,Z649⟩,⟨(R Z1392 u92 92),Z6764,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2428,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R Z5309 u117 117),Z877,Z877⟩,⟨(R Z1764 u100 100),Z7059,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u36 Z2680 36)⟩,⟨⟨(R u7 Z342 7),(R Z4614 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1002,(R (R Z5605 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u7 Z1997 7),(R Z7586 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z529,(R (R Z4966 u32 32) u96 96),Z529,Z529⟩,⟨Z1221,(R Z5783 u117 117),Z1221,Z1221⟩,(R u108 Z2223 108),Z3447⟩,⟨⟨(R Z700 u110 110),(R Z5161 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1461,(R Z6854 u116 116),Z1461,Z1461⟩,Z2448,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R Z5206 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1574 u32 32),Z6898,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2541 121)⟩,⟨⟨Z247,Z4272,Z247,Z247⟩,⟨Z913,(R Z5388 u124 124),Z913,Z913⟩,⟨(R u36 Z1825 36),(R Z7165 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2825⟩,⟨⟨(R u65 Z422 65),Z4781,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,(R (R Z5627 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2070,(R Z7825 u116 116),Z2070,Z2070⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z574,(R Z5049 u124 124),Z574,Z574⟩,⟨(R u121 Z1280 121),(R Z5857 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2316 u46 46) u61 61),Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R Z5242 u32 32) u96 96),Z795,Z795⟩,⟨(R u1 Z1663 1),Z6933,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620⟩,⟨⟨(R u7 Z305 7),(R (R Z4431 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,(R (R Z5437 u32 32) u96 96),Z961,Z961⟩,⟨Z1902,Z7273,Z1902,Z1902⟩,Z2869⟩,⟨⟨Z469,(R (R Z4835 u32 32) u96 96),Z469,Z469⟩,⟨(R u7 Z1137 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2117 121),Z3321⟩,⟨⟨Z625,(R (R Z5075 u32 32) u96 96),Z625,Z625⟩,⟨Z1358,Z6739,Z1358,Z1358⟩,Z2404,Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R Z5288 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1726 36),(R Z7025 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z327 71),(R (R Z4458 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z980,(R (R Z5516 u32 32) u96 96),Z980,Z980⟩,⟨(R (R Z1975 u110 110) u118 118),Z7458,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z493,Z4913,Z493,Z493⟩,⟨(R u71 Z1174 71),(R Z5739 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2187 u110 110) u122 122),Z3386⟩,⟨⟨Z653,(R (R Z5121 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1398 28),Z6788,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2432,Z3651⟩⟩,⟨⟨⟨Z179,Z4136,Z179,Z179⟩,⟨Z884,(R (R Z5341 u32 32) u96 96),Z884,Z884⟩,⟨(R u36 Z1773 36),Z7063,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2684⟩,⟨⟨(R u71 Z362 71),Z4645,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1019 u116 116),(R (R Z5610 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2013 71),Z7652,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z540,(R (R Z4985 u32 32) u96 96),Z540,Z540⟩,⟨(R Z1230 u96 96),Z5795,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2230,Z3456⟩,⟨⟨(R u7 Z713 7),(R Z5174 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1475 94),(R Z6861 u116 116),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2452,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z759,Z5217,Z759,Z759⟩,⟨Z1591,Z6905,Z1591,Z1591⟩,(R Z2556 u117 117)⟩,⟨⟨Z270,(R (R Z4319 u32 32) u96 96),Z270,Z270⟩,⟨Z938,(R Z5406 u124 124),Z938,Z938⟩,⟨(R u36 Z1834 36),Z7202,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2836⟩,⟨⟨(R u65 Z430 65),(R Z4797 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u54 Z1083 54),(R (R Z5631 u32 32) u96 96),(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R Z2077 u100 100),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 Z581 108),Z5059,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u28 Z1302 28),(R (R Z5864 u117 117) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2321 u61 61),Z3545⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R Z805 u96 96),(R (R Z5246 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1692 65),Z6939,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2637⟩,⟨⟨(R u7 Z314 7),(R (R Z4438 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z968,(R (R (R Z5441 u32 32) u96 96) u124 124),Z968,Z968⟩,⟨(R Z1922 u117 117),Z7293,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2875 u117 117)⟩,⟨⟨Z479,Z4853,Z479,Z479⟩,⟨(R u7 Z1145 7),(R (R (R Z5649 u32 32) u96 96) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2125 121),Z3341⟩,⟨⟨Z632,(R (R Z5089 u32 32) u96 96),Z632,Z632⟩,⟨Z1384,(R Z6746 u116 116),Z1384,Z1384⟩,Z2413,Z3595⟩⟩,⟨⟨⟨Z87,(R (R Z3999 u32 32) u96 96),Z87,Z87⟩,⟨(R u65 Z853 65),(R Z5294 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z7044,Z1755,Z1755⟩,(R u36 Z2669 36)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z985 28),Z5576,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1984 7),(R Z7481 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z515,(R (R Z4924 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1203 u32 32),(R Z5747 u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2212 u44 44),Z3422⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5125 u32 32) u96 96) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1408 28),Z6795,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2437,Z3663⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4177,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z894,(R (R Z5345 u32 32) u96 96),Z894,Z894⟩,⟨Z1803,Z7070,Z1803,Z1803⟩,(R u54 Z2729 54)⟩,⟨⟨(R u71 Z366 71),(R (R Z4716 u117 117) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,(R (R Z5614 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z545,(R (R (R Z4989 u32 32) u96 96) u124 124),Z545,Z545⟩,⟨(R Z1234 u96 96),(R Z5814 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u108 Z2269 108),Z3471⟩,⟨⟨(R u7 Z720 7),Z5184,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z6884,Z1487,Z1487⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z5232,Z773,Z773⟩,⟨Z1598,Z6919,Z1598,Z1598⟩,(R Z2584 u58 58)⟩,⟨⟨Z292,(R (R Z4372 u32 32) u96 96),Z292,Z292⟩,⟨Z943,(R Z5415 u124 124),Z943,Z943⟩,⟨(R (R u36 Z1844 36) u44 44),Z7224,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z2850⟩,⟨⟨Z446,(R (R Z4827 u32 32) u96 96),Z446,Z446⟩,⟨(R u94 Z1113 94),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R Z2082 u100 100),Z3257⟩,⟨⟨(R Z593 u92 92),Z5065,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1322,(R (R Z5871 u117 117) u124 124),Z1322,Z1322⟩,(R (R Z2342 u110 110) u125 125),Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z809 u96 96),(R Z5264 u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1700 65),Z6975,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655⟩,⟨⟨(R u71 Z318 71),(R (R Z4444 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z972 28),(R Z5460 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u54 Z1934 54),Z7299,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2884⟩,⟨⟨Z484,Z4878,Z484,Z484⟩,⟨(R u71 Z1158 71),Z5711,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,Z3357⟩,⟨⟨Z641,Z5106,Z641,Z641⟩,⟨(R Z1388 u92 92),Z6757,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2423,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z5301 u124 124),Z864,Z864⟩,⟨(R Z1759 u100 100),(R Z7051 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2675⟩,⟨⟨(R u7 Z336 7),Z4544,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z989,(R (R Z5600 u32 32) u96 96),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z7499 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z520,(R (R Z4939 u32 32) u96 96),Z520,Z520⟩,⟨Z1209,(R Z5766 u124 124),Z1209,Z1209⟩,(R u108 Z2219 108),Z3428⟩,⟨⟨(R u94 Z684 94),(R Z5144 u117 117),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z6837 u116 116),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2441,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z903,(R (R Z5349 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1814 u100 100),Z7076,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z370 71),Z4745,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1046,(R (R Z5619 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u36 Z2035 36),(R Z7780 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u28 Z549 28),(R Z5019 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),(R Z5828 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3491⟩,⟨⟨(R u71 Z733 71),(R (R Z5188 u117 117) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6888,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u108 Z2487 108),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z5197,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,(R Z5378 u117 117),Z909,Z909⟩,⟨(R u36 Z1821 36),Z7137,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u65 Z415 65),Z4763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1073 u117 117),(R (R Z5624 u32 32) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2058,(R Z7801 u116 116),Z2058,Z2058⟩,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z558 28),(R Z5034 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),(R Z5852 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2295,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R (R Z5239 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1604 u96 96),Z6926,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨Z298,Z4420,Z298,Z298⟩,⟨Z952,(R (R Z5434 u32 32) u96 96),Z952,Z952⟩,⟨Z1897,Z7257,Z1897,Z1897⟩,Z2859⟩,⟨⟨Z459,(R (R Z4832 u32 32) u96 96),Z459,Z459⟩,⟨Z1129,(R (R Z5642 u32 32) u96 96),Z1129,Z1129⟩,(R u57 Z2100 57),(R Z3263 u125 125)⟩,⟨⟨Z615,Z5070,Z615,Z615⟩,⟨(R u28 Z1346 28),Z6732,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2401,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z6990 u116 116),Z1712,Z1712⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z324 71),(R (R Z4452 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z977,(R (R Z5511 u32 32) u96 96),Z977,Z977⟩,⟨(R (R Z1971 u110 110) u118 118),Z7437,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z490,Z4904,Z490,Z490⟩,⟨(R u71 Z1169 71),(R Z5728 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2166 108),Z3382⟩,⟨⟨Z650,(R (R Z5118 u32 32) u96 96),Z650,Z650⟩,⟨Z1393,Z6784,Z1393,Z1393⟩,Z2429,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4072 u32 32) u96 96),Z141,Z141⟩,⟨Z879,(R Z5310 u124 124),Z879,Z879⟩,⟨Z1765,Z7060,Z1765,Z1765⟩,Z2681⟩,⟨⟨(R u7 Z343 7),(R Z4616 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1008,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1008,Z1008⟩,⟨(R u71 Z2007 71),Z7615,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z531,(R (R Z4980 u32 32) u96 96),Z531,Z531⟩,⟨Z1224,(R (R Z5784 u117 117) u124 124),Z1224,Z1224⟩,(R u108 Z2224 108),Z3451⟩,⟨⟨Z705,(R Z5163 u124 124),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z6856,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2449,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R Z5209 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u32 32),(R Z6899 u116 116),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u121 Z2542 121)⟩,⟨⟨Z267,Z4284,Z267,Z267⟩,⟨Z914,(R Z5395 u124 124),Z914,Z914⟩,⟨(R u36 Z1828 36),Z7193,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2826⟩,⟨⟨(R u65 Z424 65),(R Z4782 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1077,Z1077⟩,⟨Z2071,(R Z7832 u116 116),Z2071,Z2071⟩,Z3211⟩,⟨⟨(R u108 Z576 108),(R (R Z5052 u117 117) u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1282,(R (R Z5858 u117 117) u124 124),Z1282,Z1282⟩,(R (R Z2318 u46 46) u61 61),Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,(R (R (R Z5243 u32 32) u96 96) u117 117),Z797,Z797⟩,⟨(R u1 Z1666 1),Z6934,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623⟩,⟨⟨(R u7 Z306 7),(R (R Z4432 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z964,(R (R Z5438 u32 32) u96 96),Z964,Z964⟩,⟨Z1919,Z7275,Z1919,Z1919⟩,(R Z2872 u117 117)⟩,⟨⟨Z470,(R (R (R Z4836 u32 32) u96 96) u124 124),Z470,Z470⟩,⟨(R u7 Z1139 7),(R (R Z5646 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2119 121),Z3322⟩,⟨⟨Z626,Z5083,Z626,Z626⟩,⟨Z1378,Z6740,Z1378,Z1378⟩,Z2405,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z5289,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z7029 u116 116),Z1743,Z1743⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4460 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,(R (R (R Z5517 u32 32) u96 96) u117 117),Z982,Z982⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7459 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z499,Z4914,Z499,Z499⟩,⟨(R u71 Z1175 71),Z5740,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2189,Z3388⟩,⟨⟨Z654,(R (R Z5122 u32 32) u96 96),Z654,Z654⟩,⟨(R u28 Z1402 28),Z6790,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2433,Z3653⟩⟩,⟨⟨⟨Z181,(R (R Z4138 u32 32) u96 96),Z181,Z181⟩,⟨Z887,(R (R Z5342 u32 32) u96 96),Z887,Z887⟩,⟨Z1779,(R Z7066 u116 116),Z1779,Z1779⟩,(R u36 Z2685 36)⟩,⟨⟨(R u71 Z363 71),(R Z4696 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5611 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),(R Z7658 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z541,(R (R Z4986 u32 32) u96 96),Z541,Z541⟩,⟨Z1231,(R Z5800 u124 124),Z1231,Z1231⟩,Z2232,Z3458⟩,⟨⟨(R u7 Z714 7),Z5178,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1476 94),Z6864,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2453,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z762,(R Z5218 u117 117),Z762,Z762⟩,⟨Z1592,Z6906,Z1592,Z1592⟩,Z2560⟩,⟨⟨Z286,(R (R Z4320 u32 32) u96 96),Z286,Z286⟩,⟨Z940,Z5407,Z940,Z940⟩,⟨(R u36 Z1837 36),Z7203,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2837⟩,⟨⟨(R u65 Z431 65),(R (R Z4800 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,(R (R Z5632 u32 32) u96 96),Z1088,Z1088⟩,(R Z2078 u100 100),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u108 Z585 108),(R (R Z5060 u32 32) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5866 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2332,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z806,Z5258,Z806,Z806⟩,⟨(R u65 Z1694 65),Z6940,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2638⟩,⟨⟨(R u7 Z315 7),(R (R Z4440 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z969,(R (R Z5442 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1923 u117 117),Z7294,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2876⟩,⟨⟨Z480,(R Z4857 u124 124),Z480,Z480⟩,⟨(R u7 Z1146 7),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),Z3351⟩,⟨⟨Z635,(R Z5098 u117 117),Z635,Z635⟩,⟨Z1385,Z6749,Z1385,Z1385⟩,Z2415,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4000 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z5295,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z7045,Z1756,Z1756⟩,Z2671⟩,⟨⟨(R u71 Z332 71),(R (R Z4466 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z986,(R Z5584 u124 124),Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z7486 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z517,Z4931,Z517,Z517⟩,⟨Z1205,(R (R Z5748 u117 117) u124 124),Z1205,Z1205⟩,(R Z2213 u44 44),Z3424⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5126 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1409 28),(R Z6804 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2438,Z3665⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4179,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z897,(R (R Z5346 u32 32) u96 96),Z897,Z897⟩,⟨Z1805,Z7073,Z1805,Z1805⟩,Z2735⟩,⟨⟨(R u71 Z367 71),(R Z4724 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1032,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z7771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z546,Z5003,Z546,Z546⟩,⟨Z1235,(R Z5816 u124 124),Z1235,Z1235⟩,(R u108 Z2272 108),Z3472⟩,⟨⟨(R u7 Z722 7),(R Z5185 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z6885,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R Z5233 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1600 u96 96),Z6920,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2596⟩,⟨⟨Z294,Z4392,Z294,Z294⟩,⟨Z945,(R (R Z5418 u32 32) u96 96),Z945,Z945⟩,⟨Z1871,Z7227,Z1871,Z1871⟩,Z2851⟩,⟨⟨Z452,(R (R Z4828 u32 32) u96 96),Z452,Z452⟩,⟨Z1114,(R (R Z5638 u32 32) u96 96),Z1114,Z1114⟩,Z2083,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z599,Z5066,Z599,Z599⟩,⟨(R u94 Z1331 94),Z6713,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R Z2344 u110 110) u125 125),Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u96 96),Z5265,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1701 65),Z6976,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656⟩,⟨⟨(R u71 Z319 71),(R (R Z4446 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z973,Z5476,Z973,Z973⟩,⟨Z1951,Z7300,Z1951,Z1951⟩,Z2885⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨(R u71 Z1161 71),Z5712,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3372⟩,⟨⟨Z644,(R Z5111 u117 117),Z644,Z644⟩,⟨(R Z1389 u92 92),Z6759,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2425,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R Z5305 u124 124),Z869,Z869⟩,⟨(R Z1760 u100 100),Z7054,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u36 Z2676 36)⟩,⟨⟨(R u7 Z339 7),(R Z4548 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z990 28),(R (R Z5602 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),(R Z7510 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z522,(R Z4948 u117 117),Z522,Z522⟩,⟨Z1212,Z5774,Z1212,Z1212⟩,(R u108 Z2220 108),Z3430⟩,⟨⟨(R u94 Z686 94),(R Z5146 u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R u28 Z1417 28) u32 32),Z6848,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,Z2443,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4204 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z904,(R (R (R Z5350 u32 32) u96 96) u124 124),Z904,Z904⟩,⟨(R Z1815 u100 100),Z7077,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z386,(R Z4747 u117 117),Z386,Z386⟩,⟨Z1049,(R (R Z5620 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u36 Z2041 36),(R Z7785 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3056 121)⟩,⟨⟨Z551,Z5021,Z551,Z551⟩,⟨(R u121 Z1265 121),Z5831,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R u108 Z2291 108) u124 124),Z3498⟩,⟨⟨(R u71 Z736 71),(R Z5189 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6889,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2489,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,Z6895,Z1566,Z1566⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4262 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,(R Z5380 u124 124),Z910,Z910⟩,⟨(R u36 Z1822 36),Z7142,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z4771 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1074 u117 117),(R (R Z5625 u32 32) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2059,(R Z7810 u116 116),Z2059,Z2059⟩,(R Z3069 u124 124)⟩,⟨⟨(R u28 Z560 28),(R Z5043 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),Z5854,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2306,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,(R (R Z5240 u32 32) u96 96),Z788,Z788⟩,⟨Z1605,Z6927,Z1605,Z1605⟩,Z2613⟩,⟨⟨(R u7 Z302 7),(R (R Z4428 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z954,(R (R Z5435 u32 32) u96 96),Z954,Z954⟩,⟨Z1898,Z7265,Z1898,Z1898⟩,Z2860⟩,⟨⟨Z462,(R (R Z4833 u32 32) u96 96),Z462,Z462⟩,⟨(R u7 Z1132 7),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2112 121),Z3318⟩,⟨⟨Z620,(R Z5071 u124 124),Z620,Z620⟩,⟨(R u28 Z1347 28),Z6733,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2402,Z3583⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z5275 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1723 36),Z7001,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z978 28),(R (R Z5513 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1973 u118 118),Z7439,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z491,(R (R Z4908 u32 32) u96 96),Z491,Z491⟩,⟨(R u71 Z1171 71),(R Z5736 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2171,Z3384⟩,⟨⟨Z651,(R (R Z5119 u32 32) u96 96),Z651,Z651⟩,⟨(R u28 Z1396 28),Z6785,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2430,Z3647⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4116 u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z881,(R (R Z5314 u32 32) u96 96),Z881,Z881⟩,⟨(R u36 Z1770 36),Z7061,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u36 Z2682 36)⟩,⟨⟨(R u7 Z344 7),Z4619,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1017 u92 92),(R (R Z5607 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2010 71),(R Z7616 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨Z535,(R (R Z4981 u32 32) u96 96),Z535,Z535⟩,⟨Z1227,(R Z5786 u124 124),Z1227,Z1227⟩,(R u108 Z2225 108),Z3452⟩,⟨⟨(R u7 Z707 7),Z5167,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6858,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2450,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z754,Z5211,Z754,Z754⟩,⟨Z1579,Z6900,Z1579,Z1579⟩,(R u121 Z2547 121)⟩,⟨⟨Z268,(R Z4300 u117 117),Z268,Z268⟩,⟨Z915,(R Z5404 u117 117),Z915,Z915⟩,⟨(R u36 Z1830 36),Z7199,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2827⟩,⟨⟨(R u65 Z427 65),(R (R Z4786 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,(R (R Z5629 u32 32) u96 96),Z1079,Z1079⟩,Z2072,Z3231⟩,⟨⟨Z577,Z5057,Z577,Z577⟩,⟨Z1288,(R Z5859 u117 117),Z1288,Z1288⟩,(R (R Z2319 u46 46) u61 61),Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,(R (R Z5244 u32 32) u96 96),Z799,Z799⟩,⟨(R u1 Z1672 1),Z6937,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632⟩,⟨⟨(R u7 Z308 7),(R (R Z4434 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z966,(R (R (R Z5439 u32 32) u96 96) u117 117),Z966,Z966⟩,⟨(R Z1920 u117 117),(R Z7276 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2873 u117 117)⟩,⟨⟨Z473,(R (R Z4837 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1141 7),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2121 121),Z3326⟩,⟨⟨Z629,Z5085,Z629,Z629⟩,⟨Z1379,Z6741,Z1379,Z1379⟩,Z2406,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3997 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5290 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z7038,Z1744,Z1744⟩,Z2665⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z983,(R (R (R Z5519 u32 32) u96 96) u124 124),Z983,Z983⟩,⟨Z1977,(R Z7472 u116 116),Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨Z503,(R Z4917 u117 117),Z503,Z503⟩,⟨Z1177,(R Z5741 u124 124),Z1177,Z1177⟩,Z2207,Z3390⟩,⟨⟨Z657,(R (R (R Z5123 u32 32) u96 96) u117 117),Z657,Z657⟩,⟨(R u28 Z1403 28),(R Z6791 u116 116),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2434,Z3654⟩⟩,⟨⟨⟨Z184,(R (R Z4140 u32 32) u96 96),Z184,Z184⟩,⟨Z891,(R (R Z5343 u32 32) u96 96),Z891,Z891⟩,⟨Z1782,Z7068,Z1782,Z1782⟩,(R u36 Z2686 36)⟩,⟨⟨(R u71 Z364 71),(R Z4704 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5612 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z7667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z543,(R (R (R Z4987 u32 32) u96 96) u117 117),Z543,Z543⟩,⟨(R Z1232 u96 96),(R Z5805 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2233,Z3469⟩,⟨⟨(R u7 Z716 7),Z5180,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1478 94),(R Z6867 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2454,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z769,(R (R Z5222 u32 32) u96 96),Z769,Z769⟩,⟨Z1595,(R Z6915 u116 116),Z1595,Z1595⟩,Z2576⟩,⟨⟨Z288,(R Z4362 u124 124),Z288,Z288⟩,⟨Z941,Z5409,Z941,Z941⟩,⟨(R (R u36 Z1839 36) u44 44),Z7204,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,Z2839⟩,⟨⟨Z436,Z4807,Z436,Z436⟩,⟨Z1103,(R (R Z5633 u32 32) u96 96),Z1103,Z1103⟩,(R Z2079 u100 100),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u108 Z587 108),Z5062,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u94 Z1319 94),(R Z5868 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2334,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z807 u96 96),Z5260,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1695 65),(R Z6944 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651⟩,⟨⟨(R u7 Z316 7),(R (R Z4441 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z970,Z5454,Z970,Z970⟩,⟨Z1924,Z7295,Z1924,Z1924⟩,(R Z2877 u117 117)⟩,⟨⟨Z481,(R Z4864 u117 117),Z481,Z481⟩,⟨(R u7 Z1148 7),(R (R Z5651 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),Z3353⟩,⟨⟨Z637,(R Z5100 u124 124),Z637,Z637⟩,⟨Z1386,Z6755,Z1386,Z1386⟩,Z2417,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z5299 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z7046,Z1757,Z1757⟩,(R u36 Z2672 36)⟩,⟨⟨(R u71 Z333 71),(R (R Z4468 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z987 28),(R (R Z5598 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),Z7490,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z518,(R Z4933 u117 117),Z518,Z518⟩,⟨(R Z1207 u32 32),(R Z5750 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2214 u44 44),Z3425⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5139,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1410 28),Z6807,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2439,Z3666⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4192,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z899,(R (R Z5347 u32 32) u96 96),Z899,Z899⟩,⟨Z1808,Z7074,Z1808,Z1808⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u71 Z368 71),(R Z4730 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1041,(R (R Z5616 u32 32) u96 96),Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z7774 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z547,(R Z5010 u124 124),Z547,Z547⟩,⟨(R u57 Z1239 57),(R Z5821 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2275 108),Z3473⟩,⟨⟨(R u7 Z723 7),Z5186,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6886,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z782 u32 32),(R (R Z5236 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1601 u96 96),Z6923,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨Z295,Z4396,Z295,Z295⟩,⟨Z947,(R Z5427 u117 117),Z947,Z947⟩,⟨Z1879,Z7231,Z1879,Z1879⟩,Z2856⟩,⟨⟨Z453,(R (R Z4829 u32 32) u96 96),Z453,Z453⟩,⟨(R u94 Z1116 94),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u57 Z2086 57),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z602,Z5067,Z602,Z602⟩,⟨(R (R Z1338 u92 92) u122 122),Z6715,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R Z2345 u110 110) u125 125),Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R Z5266 u124 124),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z6980 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657⟩,⟨⟨(R u71 Z320 71),(R (R Z4448 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z974,Z5480,Z974,Z974⟩,⟨Z1954,Z7301,Z1954,Z1954⟩,Z2888⟩,⟨⟨Z487,(R Z4892 u124 124),Z487,Z487⟩,⟨(R u71 Z1163 71),(R Z5713 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3373⟩,⟨⟨Z646,(R Z5113 u124 124),Z646,Z646⟩,⟨(R Z1390 u92 92),Z6761,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2426,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4048,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,(R Z5307 u117 117),Z873,Z873⟩,⟨(R Z1761 u100 100),Z7055,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2677⟩,⟨⟨(R u7 Z340 7),Z4564,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z997,(R (R Z5603 u32 32) u96 96),Z997,Z997⟩,⟨(R u7 Z1995 7),(R Z7520 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z523,(R Z4950 u124 124),Z523,Z523⟩,⟨Z1215,Z5776,Z1215,Z1215⟩,(R u108 Z2221 108),Z3443⟩,⟨⟨Z689,Z5152,Z689,Z689⟩,⟨(R (R u28 Z1419 28) u32 32),Z6849,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2444,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z905,(R (R Z5351 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1816 u100 100),(R Z7080 u116 116),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨Z387,Z4748,Z387,Z387⟩,⟨Z1060,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1060,Z1060⟩,⟨(R u36 Z2042 36),(R Z7796 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u28 Z552 28),(R Z5025 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),(R Z5837 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3500⟩,⟨⟨(R u71 Z739 71),(R Z5190 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6890,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u108 Z2498 108),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30534 ok30534)
