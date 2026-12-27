import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29960 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088824) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 117660227829846) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614661) (lf 828759097586614280) (lf 114912455614661) (lf 114912455614661)) (lf 131407411962059)) (node (node (lf 7379382255801213173892) (lf 1026938371845161046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 8633995060882726027318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1044942875085275148) (lf 7449731143) (lf 7449731143)) (lf 16577847487)) (node (node (lf 14026940557) (lf 1026904285441196056) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8486457146985404858440) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 7674755344256643710998) (lf 47834326425623) (lf 47834326425623)) (lf 3260715)) (node (node (lf 118209782145171) (lf 1053968767111741542) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 1053962167626055770) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 936853188446388286) (lf 193520556818512) (lf 193520556818512)) (lf 3441003))) (node (node (node (lf 1204359) (lf 11543830624) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 954875282731991116) (lf 6509830169) (lf 6509830169)) (node (lf 8560226109437932765320) (lf 7674701293364533772296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13503516619794991923246)) (node (node (lf 95118293082253) (lf 125353386180708) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1026920778652483638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 7305658332095684329492) (lf 62128917192783) (lf 62128917192783)) (lf 3227913)) (node (node (lf 10403094675) (lf 119858311430234) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 8634040108973627719756) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1044931881311010848) (lf 122609976631495) (lf 122609976631495)) (lf 3211591)) (node (node (lf 88520954929289) (lf 1053942375476805672) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747289283) (lf 6493884492663606050824) (lf 117111747289283) (lf 117111747289283)) (node (lf 8634112179769926238370) (lf 7674737355146901635140) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 112162668904459) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 1026938374328189014) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 1044957168468213768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770)) (node (node (lf 647199) (lf 83570937102360) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1053954475473846348) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 8191246162823429537812) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178773)) (node (node (lf 86321931657363) (lf 112162669559884) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416630936) (lf 112158240014412) (lf 12416630936) (lf 12416630936)) (node (lf 52232909840411) (lf 127555698212902) (lf 52232909840411) (lf 52232909840411)) (lf 3244369)) (node (node (lf 1270031589404983306) (lf 112158239719464) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8412670170696942895236) (lf 7674512142180183867400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608643271) (lf 116557292929035))) (node (node (node (lf 1237127) (lf 963882479503720524) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 1053967668673855588) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 8781316788803793485836) (lf 112713566560397) (lf 112713566560397)) (lf 2023639)) (node (node (lf 1695919) (lf 102264782913560) (lf 1695919) (lf 1695919)) (node (lf 7583703081) (lf 125356808634464) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 7231916392896497319958) (lf 14698602707) (lf 14698602707)) (lf 3326235)) (node (node (lf 47830836387863) (lf 1053958871507091540) (lf 47830836387863) (lf 47830836387863)) (node (lf 860289795624386718) (lf 116556286525524) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034719) (lf 127555698294832) (lf 53332690034719) (lf 53332690034719)) (lf 3408225)) (node (node (lf 88521223397525) (lf 126451891093544) (lf 88521223397525) (lf 88521223397525)) (node (lf 118211393167559) (lf 6125039683181291503624) (lf 118211393167559) (lf 118211393167559)) (lf 9076870068535266394278) (lf 83571944390680)))) (node (node (node (node (lf 155659) (lf 112159246352424) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 126456320852070) (lf 10805829783) (lf 10805829783)) (node (lf 128107132035271) (lf 8191147077034557440008) (lf 128107132035271) (lf 128107132035271)) (lf 130857656139978)) (node (node (lf 106507) (lf 119855828041818) (lf 106507) (lf 106507)) (node (lf 162730942472200) (lf 954863184614424630) (lf 162730942472200) (lf 162730942472200)) (node (lf 14966989007) (lf 6493929535256949604372) (lf 14966989007) (lf 14966989007)) (lf 3162371)) (node (node (lf 11879587985) (lf 83570937692184) (lf 11879587985) (lf 11879587985)) (node (lf 1466517) (lf 981894677446475848) (lf 1466517) (lf 1466517)) (node (lf 12618104422856248672326) (lf 1044928582373425178) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522871)) (node (node (lf 7896026202252887867526) (lf 12483657768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235375299) (lf 125352379449440) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 999906881764573252) (lf 6913040483) (lf 6913040483)) (lf 3260783))) (node (node (node (lf 1335435) (lf 11543830640) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 1026932876770050124) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291179273090748661770) (lf 8191237149027105013768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943791)) (node (node (lf 112710479093893) (lf 126451354222603) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686315) (lf 954873084648259656) (lf 11879686315) (lf 11879686315)) (node (lf 62127843418129) (lf 7674638249566820237332) (lf 62127843418129) (lf 62127843418129)) (lf 3178765)) (node (node (lf 12013723795) (lf 128654404452458) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 981896876469731404) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 127555698163744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342663)) (node (node (lf 10268893321) (lf 116560715481128) (lf 10268893321) (lf 10268893321)) (node (lf 125907840344261) (lf 7453115184498247565320) (lf 125907840344261) (lf 125907840344261)) (node (lf 23891583044) (lf 1044949475913236548) (lf 23891583044) (lf 23891583044)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 12483354736) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 117659287879766) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 5903624713299868942348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859795)) (node (node (lf 1187975) (lf 94568201519128) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 981901279482298452) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1044949472692011028) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 14295408787) (lf 128655343976554) (lf 14295408787) (lf 14295408787)) (node (lf 104466155389082) (lf 8634058127770183745620) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558295504352788506) (lf 1044942876830105638) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490133)) (node (node (lf 120407194837147) (lf 117655261069352) (lf 120407194837147) (lf 120407194837147)) (node (lf 47833655337027) (lf 5903633718300100444168) (lf 47833655337027) (lf 47833655337027)) (lf 131407277777063) (lf 9060679691))) (node (node (node (lf 22541666164741) (lf 1053954472319729740) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 126455380901990) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362968260748) (lf 7674521151578461880332) (lf 114362968260748) (lf 114362968260748)) (lf 16577650871)) (node (node (lf 2214731789) (lf 8412670144302153367576) (lf 2214731789) (lf 2214731789)) (node (lf 11879694480) (lf 1053967669613379684) (lf 11879694480) (lf 11879694480)) (node (lf 14698569875) (lf 882806692101259286) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 117658214137942) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 401441) (lf 981902374564741206) (lf 401441) (lf 401441)) (node (lf 105784551419033653416149022) (lf 1044942877501194288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375461)) (node (node (lf 87971467575444) (lf 900819992575541302) (lf 87971467575444) (lf 87971467575444)) (node (lf 7896134315035445444742) (lf 7305631303900850290696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076870067985174806694) (lf 12483526795)))) (node (node (node (node (lf 548883) (lf 126450682626059) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 918844286689706056) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035269) (lf 891813890416492552) (lf 128107132035269) (lf 128107132035269)) (lf 1071985919098699946)) (node (node (lf 1155211) (lf 126452897726560) (lf 1155211) (lf 1155211)) (node (lf 1342130966160039946) (lf 8486466144289054965814) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16040714443) (lf 8191029990041315360788) (lf 16040714443) (lf 16040714443)) (lf 3260675)) (node (node (lf 1204243) (lf 125354795368488) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1026930673720262728) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134471) (lf 7305658338692754096160) (lf 14430134471) (lf 14430134471)) (lf 3408193)) (node (node (lf 18143619768341) (lf 119858310889512) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412161093) (lf 1053967664647323748) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 127556637884486) (lf 15772459235) (lf 15772459235)) (lf 3408241))) (node (node (node (lf 1597603) (lf 954863185621057590) (lf 1597603) (lf 1597603)) (node (lf 88521290481808) (lf 112161729740876) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206509478091) (lf 8191246156226359771144) (lf 129206509478091) (lf 129206509478091)) (lf 62129856716849)) (node (node (lf 7527046280383705464964) (lf 102265051611160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 109963645943880) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 127555698065428) (lf 62128917192721) (lf 62128917192721)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 918834390011314230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 112158239883340) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295834777) (lf 1044949473497317408) (lf 14295834777) (lf 14295834777)) (lf 3195211)) (node (node (lf 10268876937) (lf 126456320278568) (lf 10268876937) (lf 10268876937)) (node (lf 125907571875973) (lf 5903624711100845686792) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1044957172628963398) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 954873081225707592) (lf 13221666949) (lf 13221666949)) (node (lf 1876131) (lf 1053962171115716698) (lf 1876131) (lf 1876131)) (node (lf 42336231399437) (lf 828743704692031500) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 1302667) (lf 8486322012608304431128) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1053958873520357460) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 828750302432985110) (lf 5704933395) (lf 5704933395)) (lf 3293463)) (node (node (lf 14295441557) (lf 1026930676673052744) (lf 14295441557) (lf 14295441557)) (node (lf 4228309023) (lf 116556286394452) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 1044946175365038118) (lf 120410684874907) (lf 120410684874907)) (lf 3359067)) (node (node (lf 102815008776339) (lf 119854821228584) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (lf 131407143526599) (lf 900803497418096664))) (node (node (node (lf 40134926016521) (lf 116557293027412) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 900822192269885494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1044928581433901068) (lf 5436465227) (lf 5436465227)) (lf 3080313)) (node (node (lf 3288473609) (lf 8412697165899917639704) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 126456320426086) (lf 3691405331) (lf 3691405331)) (node (lf 186922681647124) (lf 7674701301061115166742) (lf 186922681647124) (lf 186922681647124)) (lf 3309863)) (node (node (lf 87421443301523) (lf 125354795368544) (lf 87421443301523) (lf 87421443301523)) (node (lf 5033730115) (lf 1026938370838528086) (lf 5033730115) (lf 5033730115)) (node (lf 14967070935) (lf 8781541988576371720240) (lf 14967070935) (lf 14967070935)) (lf 3506533)) (node (node (lf 1302559) (lf 100067101638710) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 6494001586253917896712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 128108541542600) (lf 116558702633044)))) (node (node (node (node (lf 1138821) (lf 112161729863756) (lf 1138821) (lf 1138821)) (node (lf 14966841503) (lf 1026930677746794568) (lf 14966841503) (lf 14966841503)) (node (lf 15638077641) (lf 127555697967112) (lf 15638077641) (lf 15638077641)) (lf 62129856897103)) (node (node (lf 1155085) (lf 9060679776) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 1026920777310273590) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 828750302298767380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3514795)) (node (node (lf 1812127763) (lf 109962706780232) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 8412670172889455689804) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 828759099197227040) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 11543642152) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 97926681079912863791333380) (lf 126451891175526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1071971072872398928) (lf 15504007363) (lf 15504007363)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 100064618807350) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 1026937274816561236) (lf 3422871587) (lf 3422871587)) (node (lf 120410416439491) (lf 1044946173351772168) (lf 120410416439491) (lf 120410416439491)) (lf 202317723467824)) (node (node (lf 385041) (lf 819738698689347608) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 981896881435787340) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 7674728321559367811092) (lf 114912858317001) (lf 114912858317001)) (lf 3244303)) (node (node (lf 1243039678253408274) (lf 1026920781068402742) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 9076626847213796245654) (lf 1026932873280389196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14362935448) (lf 1044931881713664038) (lf 14362935448) (lf 14362935448)) (lf 3391821)) (node (node (lf 12416458905) (lf 112156629106728) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182341) (lf 7010429355525432049672) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1044957173300052048) (lf 61029808136231) (lf 61029808136231)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 1026930675263766600) (lf 188423) (lf 188423)) (node (lf 125355869618308) (lf 126455380754528) (lf 125355869618308) (lf 125355869618308)) (node (lf 1495237412451287052) (lf 7453151215494289850380) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798679)) (node (node (lf 1433735) (lf 102264782716952) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1026938375267713110) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 6494001593950499291158) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 7822122132367603810436) (lf 1026932875696308300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325103) (lf 8634112170965712289876) (lf 12819325103) (lf 12819325103)) (node (lf 120410617757850) (lf 1044943976610185258) (lf 120410617757850) (lf 120410617757850)) (lf 3277151)) (node (node (lf 8043492070650799079562) (lf 8053850152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768226848774) (lf 5903651732698609958920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 135805726941351) (lf 83571944194072))) (node (node (node (lf 79791760605864921497911300) (lf 1053958870366240852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1053944579600760886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1044931879968833548) (lf 5302214727) (lf 5302214727)) (lf 1958111)) (node (node (lf 5436219409) (lf 83570400690200) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 8412634141893413404744) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 1044942875756363798) (lf 14295916693) (lf 14295916693)) (lf 3522857)) (node (node (lf 118208171548823) (lf 1035953269090599012) (lf 118208171548823) (lf 118208171548823)) (node (lf 13356277955) (lf 119854821277786) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 1044949474571059248) (lf 14967038159) (lf 14967038159)) (lf 3424615)) (node (node (lf 6375612447) (lf 100067101835318) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 7674593206973476683784) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459) (lf 125354795368459))))) (node (node (node (node (node (lf 155653) (lf 11543830568) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 119859251085402) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 7231916385199915925512) (lf 13490512069) (lf 13490512069)) (lf 131407411962027)) (node (node (lf 900799099506311300) (lf 1035945571099918422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 918834387595395126) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 7674737324360576057356) (lf 7449862223) (lf 7449862223)) (lf 16577716415)) (node (node (lf 10805715081) (lf 1026904285978066968) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 8634031099575349706824) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8191291199919214952470) (lf 52232641372183) (lf 52232641372183)) (lf 3309867)) (node (node (lf 118209782210711) (lf 126454307160166) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 1035953265466703968) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 127556101013566) (lf 193520556818464) (lf 193520556818464)) (lf 3457387))) (node (node (node (lf 1335431) (lf 126455381024870) (lf 1335431) (lf 1335431)) (node (lf 6509830161) (lf 963882481986748492) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1044939576281907208) (lf 1663051) (lf 1663051)) (lf 16040943847)) (node (node (lf 112710479126669) (lf 125353654616164) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1053942375879884854) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 7674593213570546450452) (lf 53331750395977) (lf 53331750395977)) (lf 3260681)) (node (node (lf 12013707411) (lf 11544002656) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 963882478497087564) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 882806692772347936) (lf 135804653068487) (lf 135804653068487)) (lf 3227975)) (node (node (lf 101715631349911) (lf 100063611633704) (lf 101715631349911) (lf 101715631349911)) (node (lf 125907840311491) (lf 828739306377019400) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 8191246189211708604484) (lf 1876069) (lf 1876069)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 116560715898964) (lf 10000343173) (lf 10000343173)) (node (lf 1859747) (lf 1035945573582946390) (lf 1859747) (lf 1859747)) (node (lf 8634004080183119200394) (lf 1071984263790706696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023651)) (node (node (lf 647215) (lf 954857689203769368) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 112162669199436) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199888) (lf 1044943975133790228) (lf 114912791199888) (lf 114912791199888)) (lf 3195157)) (node (node (lf 10268876947) (lf 116560716070996) (lf 10268876947) (lf 10268876947)) (node (lf 105015911211163) (lf 8412679184486756958292) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1044939578295173158) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342673)) (node (node (lf 10404368998033136959498) (lf 1026937269984591912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172895966150788) (lf 8191020976244990836744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608643239) (lf 117656804573195))) (node (node (node (lf 1368199) (lf 112159246516300) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 125355869208676) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260804) (lf 828744804203675660) (lf 114362968260804) (lf 114362968260804)) (lf 2023607)) (node (node (lf 7600842271574581133446) (lf 8633995044390051610648) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795094032) (lf 126456320278624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 7305703369191469744150) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 47832447000599) (lf 116558702510164) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 8412697199984778100822) (lf 516145) (lf 516145)) (node (lf 53332690001999) (lf 1044939578966261808) (lf 53332690001999) (lf 53332690001999)) (lf 3440993)) (node (node (lf 88521223397517) (lf 128650914381864) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486189767) (lf 6493974564656153624584) (lf 127007486189767) (lf 127007486189767)) (lf 8781695141208057757862) (lf 10470088744)))) (node (node (node (node (lf 286731) (lf 116557292929064) (lf 286731) (lf 286731)) (node (lf 12819112095) (lf 128655344107626) (lf 12819112095) (lf 12819112095)) (node (lf 15638012103) (lf 1044931879700398088) (lf 15638012103) (lf 15638012103)) (lf 130857656139946)) (node (node (lf 221195) (lf 119855828107354) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8043744286519220420662) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 828744804740546580) (lf 16040730831) (lf 16040730831)) (lf 3187075)) (node (node (lf 14027071633) (lf 11544002600) (lf 14027071633) (lf 14027071633)) (node (lf 1515669) (lf 981894677983346760) (lf 1515669) (lf 1515669)) (node (lf 12618104422856248672278) (lf 936849887898239002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277119)) (node (node (lf 7896026205551489900678) (lf 112161729380392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8338874188302428700867) (lf 1053968763756265568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 127556503666756) (lf 7181475939) (lf 7181475939)) (lf 3285391))) (node (node (node (lf 1597579) (lf 11543830648) (lf 1597579) (lf 1597579)) (node (lf 725166411895472272) (lf 1035940076024807500) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385855918090) (lf 1044942874816839688) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040911055)) (node (node (lf 112711552966797) (lf 9060679792) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234445) (lf 109963645812808) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 1044931880505704468) (lf 62128917192777) (lf 62128917192777)) (lf 3195149)) (node (node (lf 14161207443) (lf 11544002672) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 981896877006602316) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150857) (lf 7305793446681575456800) (lf 14430150857) (lf 14430150857)) (lf 3457353)) (node (node (lf 12416393367) (lf 117660227125288) (lf 12416393367) (lf 12416393367)) (node (lf 112713432342661) (lf 7674476113383164837896) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474425541) (lf 1071984267817238596) (lf 128108474425541) (lf 128108474425541)) (lf 3473785))) (node (node (node (lf 1155205) (lf 12483354744) (lf 1155205) (lf 1155205)) (node (lf 12013887651) (lf 119858310938714) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (lf 1859763)) (node (node (lf 1302673) (lf 7379517368183718068248) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 116560715579476) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 828747003898052630) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 10537345173) (lf 12483526776) (lf 10537345173) (lf 10537345173)) (node (lf 102816283967642) (lf 981901275053113428) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 7674737338654227218470) (lf 122610245066955) (lf 122610245066955)) (lf 3539285)) (node (node (lf 102814874558611) (lf 117655797940264) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 6493929528659879837704) (lf 47834058006599) (lf 47834058006599)) (lf 135805324288199) (lf 85772108619800))) (node (node (node (lf 40133852209157) (lf 112159246647372) (lf 40133852209157) (lf 40133852209157)) (node (lf 88858040197222780681601030) (lf 128654404092010) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713499443340) (lf 1044917586317459468) (lf 112713499443340) (lf 112713499443340)) (lf 25233924214)) (node (node (lf 3288473613) (lf 8634031073187070640152) (lf 3288473613) (lf 3288473613)) (node (lf 11879678096) (lf 125356808732772) (lf 11879678096) (lf 11879678096)) (node (lf 8043744303020015894674) (lf 891813891356016662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 1026940572277702746) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926021586976) (lf 1026938369496318038) (lf 175926021586976) (lf 175926021586976)) (node (lf 12913153249393488019486) (lf 7674737344151785357360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391845)) (node (node (lf 87971467575436) (lf 954863188104085558) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486430125394151096454) (lf 7674566185375712411656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608659657) (lf 109961632866376)))) (node (node (node (node (lf 548899) (lf 9060614184) (lf 548899) (lf 548899)) (node (lf 14966579355) (lf 954873083708735560) (lf 14966579355) (lf 14966579355)) (node (lf 15638012101) (lf 909828288926007304) (lf 15638012101) (lf 15638012101)) (lf 1957999)) (node (node (lf 1269899) (lf 126450683084811) (lf 1269899) (lf 1269899)) (node (lf 10994736874783047434250) (lf 8634040096878999814198) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 1044917586854330388) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 1543675923) (lf 10469965864) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1026930674257133640) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 7674593220167616217120) (lf 14430134423) (lf 14430134423)) (lf 3440961)) (node (node (lf 13745439023113) (lf 11543511080) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 1053967665184194660) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 936859785516154954) (lf 15369789635) (lf 15369789635)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 963870384875814966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521156264080) (lf 963886880033259604) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410282221763) (lf 1044943974328483848) (lf 120410282221763) (lf 120410282221763)) (lf 202317723713616)) (node (node (lf 7527046286980775231620) (lf 1026906487148806168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 109963646009416) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 7305766418486741418004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326221)) (node (node (lf 1220629) (lf 954863187030343734) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14363033800) (lf 1044957170078826528) (lf 14363033800) (lf 14363033800)) (lf 3244363)) (node (node (lf 12416393365) (lf 12483166248) (lf 12416393365) (lf 12416393365)) (node (lf 125908377247941) (lf 6124985639985762959368) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603460) (lf 1071984267951456326) (lf 127558718603460) (lf 127558718603460)) (lf 3219847))) (node (node (node (lf 1613957) (lf 963880280480464968) (lf 1613957) (lf 1613957)) (node (lf 1417349) (lf 119858311069786) (lf 1417349) (lf 1417349)) (node (lf 44535388872717) (lf 7010429357724455305228) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495)) (node (node (lf 1433739) (lf 819738702581776408) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 116560715710548) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 7305631311597431685142) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 10537312389) (lf 1053952274437324872) (lf 10537312389) (lf 10537312389)) (node (lf 1432179319744348190) (lf 8634103163766457532500) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489244874) (lf 1044949473899970598) (lf 122060489244874) (lf 122060489244874)) (lf 3391835)) (node (node (lf 120409073901723) (lf 125351037239336) (lf 120409073901723) (lf 120409073901723)) (node (lf 98530627489893313900199942) (lf 7674521149379438624776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407143526567) (lf 954846692946640920))) (node (node (node (lf 40134926082057) (lf 1026937272333533268) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 918836590779400246) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465223) (lf 828759097855049740) (lf 5436465223) (lf 5436465223)) (lf 2023663)) (node (node (lf 5435957257) (lf 8634058094784834912280) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 128655343681642) (lf 1499315) (lf 1499315)) (node (lf 1531270608053633044) (lf 7305793441184017317910) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326247)) (node (node (lf 100615582834835) (lf 126454307012704) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 117655798153302) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 7674755358550294872112) (lf 122610245099679) (lf 122610245099679)) (lf 3539301)) (node (node (lf 2214846491) (lf 1026920782142144566) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 828753600028393480) (lf 1646665) (lf 1646665)) (lf 15638249672) (lf 117658214260822)))) (node (node (node (node (lf 1204357) (lf 116559776374868) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1035937877001551944) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 1071957875511640072) (lf 14027399305) (lf 14027399305)) (lf 62129856897071)) (node (node (lf 1206973497100812292) (lf 1053967664244621319) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167038635) (lf 1053942375477149750) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 3547567)) (node (node (lf 3422740499) (lf 112161730035788) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 8634031101774372962380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650887) (lf 7305703374689027883040) (lf 16577650887) (lf 16577650887)) (lf 3195205)) (node (node (lf 1261025489527668744) (lf 11543707688) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 112713432342723) (lf 5460866824533992112136) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 127558248497246) (lf 15504007331) (lf 15504007331)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 109963646132296) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 1053958872580833364) (lf 6644097059) (lf 6644097059)) (node (lf 129206509461699) (lf 8191291192222633558024) (lf 129206509461699) (lf 129206509461699)) (lf 974947)) (node (node (lf 647185) (lf 102264782258200) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 112162669068364) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 1044942875622146068) (lf 114912724066449) (lf 114912724066449)) (lf 3260687)) (node (node (lf 10182981044251920580612) (lf 1053942378832674870) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 1035940072535146572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14228717720) (lf 882806693175001126) (lf 14228717720) (lf 14228717720)) (lf 3457357)) (node (node (lf 12416393353) (lf 1026932871938015272) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167502018) (lf 7231790284410349322248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 1071984268622544976) (lf 65427854647335) (lf 65427854647335)) (lf 10470088715))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 128654404042848) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 7674512144379207122956) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798647)) (node (node (lf 1695879) (lf 1026922979823222808) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 1053959973031985238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 828753600967917590) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 1237015) (lf 1053954473460580428) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1035944470581657684) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 1071984266072408106) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 1053967664244621352) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217821735768159698950) (lf 7231817306008113594376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143297191) (lf 83572212629528))) (node (node (node (lf 79791760605869320014209030) (lf 116557293158484) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 102266796113974) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 936849886958714892) (lf 6375989323) (lf 6375989323)) (lf 1958079)) (node (node (lf 9731940489) (lf 83570937561112) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8633995070778330677320) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 7674737329858134196246) (lf 14295802005) (lf 14295802005)) (lf 3162411)) (node (node (lf 118209782161559) (lf 1053967667600113764) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624713411) (lf 8634103167064992415834) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 1044957171152568368) (lf 14967038111) (lf 14967038111)) (lf 3457383)) (node (node (lf 2080595991) (lf 109963646435400) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1044926382142177288) (lf 44535120437257) (lf 44535120437257)) (lf 1630363545429098570) (lf 126454307012619))))) (node (node (node (node (node (lf 286725) (lf 12483354664) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 12483657824) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147973) (lf 7305703361494888349704) (lf 128106595147973) (lf 128106595147973)) (lf 131407411765419)) (node (node (lf 900803497552822404) (lf 117656804786262) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 162730942472230) (lf 8412670160794827784246) (lf 162730942472230) (lf 162730942472230)) (node (lf 14027448523) (lf 8191246158425383026700) (lf 14027448523) (lf 14027448523)) (lf 16040845503)) (node (node (lf 11879456905) (lf 1035911485232824344) (lf 11879456905) (lf 11879456905)) (node (lf 1515699) (lf 954873080219074632) (lf 1515699) (lf 1515699)) (node (lf 65427317907479) (lf 1044949472826228758) (lf 65427317907479) (lf 65427317907479)) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 128653330415722) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235342531) (lf 1053967664244621408) (lf 15235342531) (lf 15235342531)) (node (lf 193520556703776) (lf 891820490707484740) (lf 193520556703776) (lf 193520556703776)) (lf 3162479))) (node (node (node (lf 1597575) (lf 126455380754443) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884619280) (lf 981896880496263244) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979623499) (lf 7453367386077380771848) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799)) (node (node (lf 112711552868493) (lf 125353386246244) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 100063612108854) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 1044926382947483668) (lf 62127843418185) (lf 62127843418185)) (lf 3293449)) (node (node (lf 14161191059) (lf 125355869569124) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8412697194487219961932) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 891813892027105312) (lf 122609976533143) (lf 122609976533143)) (lf 3260743)) (node (node (lf 10805780631) (lf 109963645616168) (lf 10805780631) (lf 10805780631)) (node (lf 125908377182403) (lf 7231754255613330292744) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542276) (lf 1044943978355015748) (lf 195719848542276) (lf 195719848542276)) (lf 3408249))) (node (node (node (lf 1122437) (lf 117660227526742) (lf 1122437) (lf 1122437)) (node (lf 11476983971) (lf 1053959972092461142) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 5534689831825006821388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 1053936881006100504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 112162669264972) (lf 7449600047) (lf 7449600047)) (node (lf 114912791167120) (lf 8781541973183208931348) (lf 114912791167120) (lf 114912791167120)) (lf 3227925)) (node (node (lf 10537312403) (lf 125356809093220) (lf 10537312403) (lf 10537312403)) (node (lf 104466155454634) (lf 8634040113371674230868) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 7305793449980110340134) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829)) (node (node (lf 87421711769747) (lf 1053958868151468072) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670172896167501956) (lf 1044916486537379848) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 135805726957799) (lf 9060483083))) (node (node (node (lf 1630343) (lf 1026932874555457612) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 125355869274212) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 7231799293808627335180) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781975)) (node (node (lf 1187857) (lf 918817894920978456) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 128655343566944) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 7674638250666331865110) (lf 14430134419) (lf 14430134419)) (lf 3211553)) (node (node (lf 47832446984211) (lf 1026938373254447190) (lf 47832446984211) (lf 47832446984211)) (node (lf 516129) (lf 8634058128869695373398) (lf 516129) (lf 516129)) (node (lf 53332690001951) (lf 7305793455477668479024) (lf 53332690001951) (lf 53332690001951)) (lf 3490145)) (node (node (lf 86322065875085) (lf 8053981224) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 828750301493461000) (lf 127008023060679) (lf 127008023060679)) (lf 9076843046387410583718) (lf 11544002699)))) (node (node (node (node (lf 548875) (lf 9060483112) (lf 548875) (lf 548875)) (node (lf 14966595743) (lf 12483657840) (lf 14966595743) (lf 14966595743)) (node (lf 13490512009) (lf 855785093397463048) (lf 13490512009) (lf 13490512009)) (lf 130857655943338)) (node (node (lf 352267) (lf 125353386082400) (lf 352267) (lf 352267)) (node (lf 1342097980609806346) (lf 963870382258569270) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 13893198023) (lf 7305586274501646270484) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 14027202705) (lf 12483526696) (lf 14027202705) (lf 14027202705)) (node (lf 12349489300) (lf 1026930672914923592) (lf 12349489300) (lf 12349489300)) (node (lf 12618104419007622332438) (lf 6494001599448057430048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309887)) (node (node (lf 7896026205551422750854) (lf 116559775957032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 128650914381920) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 936857586492899398) (lf 7181492323) (lf 7181492323)) (lf 3309935))) (node (node (node (lf 1335443) (lf 102266796302390) (lf 1335443) (lf 1335443)) (node (lf 88521290514584) (lf 1053954474534322252) (lf 88521290514584) (lf 88521290514584)) (node (lf 99740291233317385788735498) (lf 7453376393276635529224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040911023)) (node (node (lf 6346382602072256233604) (lf 85772107841560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 1026930678686318664) (lf 11879686285) (lf 11879686285)) (node (lf 53331750363153) (lf 891813891221798932) (lf 53331750363153) (lf 53331750363153)) (lf 3244301)) (node (node (lf 12013756563) (lf 11544002680) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1026932871938179148) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 7674728328156437577760) (lf 14430150809) (lf 14430150809)) (lf 3490121)) (node (node (lf 88520954912905) (lf 12483035176) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 1044912088490803208) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241507) (lf 1044946177512521798) (lf 15638241507) (lf 15638241507)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 918844284206678088) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 1026940573351444570) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 6272559594774731063308) (lf 44535388921925) (lf 44535388921925)) (lf 1728691)) (node (node (lf 1433745) (lf 819738701508034584) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1026937275756085332) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1044919786011836438) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 117108525703317) (lf 918844285615964232) (lf 117108525703317) (lf 117108525703317)) (node (lf 855786745484361882) (lf 1026937269984690260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8191246172719034187814) (lf 122610245066907) (lf 122610245066907)) (lf 3359063)) (node (node (lf 120407060603027) (lf 1026940568519524392) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630151028807) (lf 828744803935240200) (lf 56630151028807) (lf 56630151028807)) (lf 135805324288167) (lf 819738704125280280))) (node (node (node (lf 40134925950981) (lf 112159246712908) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 128654404157546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968211596) (lf 7674593209172499939340) (lf 114362968211596) (lf 114362968211596)) (lf 25233924214)) (node (node (lf 5435957261) (lf 954846691940007960) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 125356808798308) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 936849887629803542) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 1053962170041974874) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1597507) (lf 1053959967663194198) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 8191246178216592326704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424613)) (node (node (lf 86321998758028) (lf 963870387358842934) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486466154191170060422) (lf 8191075019440519381000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638249700) (lf 109961632899144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 981894681473007688) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 936849886690279432) (lf 13490495625) (lf 13490495625)) (lf 62129856929895)) (node (node (lf 1400971) (lf 128651921014880) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 8412697182392592056374) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 7305604288900155785236) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 1812111379) (lf 100067102130230) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1053952272021405768) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 1044926383752790048) (lf 14967038151) (lf 14967038151)) (lf 3473729)) (node (node (lf 18143619768329) (lf 125355869110312) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 125352379547748) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 999913478834339920) (lf 15369789603) (lf 15369789603)) (lf 3457393))) (node (node (node (lf 872488965) (lf 981884783385329718) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 981901278542774356) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 8781541966586139164680) (lf 129206375243971) (lf 129206375243971)) (lf 202317723713584)) (node (node (lf 139275) (lf 1053928084913078296) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 954875283671515212) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 7305793440084505690132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162383)) (node (node (lf 1243006692703223812) (lf 963870386285101110) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 8634103159368411021388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14363033752) (lf 7305703377987562766374) (lf 14363033752) (lf 14363033752)) (lf 3260747)) (node (node (lf 101715631349897) (lf 12483231784) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 6493920521460625080328) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1044957172897398858) (lf 1892455) (lf 1892455)) (lf 3416479))) (node (node (node (lf 1105927) (lf 981894678989979720) (lf 1105927) (lf 1105927)) (node (lf 1876141) (lf 119858311135322) (lf 1876141) (lf 1876141)) (node (lf 1495239061920104516) (lf 7231790286609372577804) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147479)) (node (node (lf 1695883) (lf 819738703118647320) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 116560715776084) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 7674566193072293806102) (lf 5839151171) (lf 5839151171)) (lf 3490073)) (node (node (lf 14295474325) (lf 109961632743496) (lf 14295474325) (lf 14295474325)) (node (lf 105015911309471) (lf 1026937270790029396) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489244826) (lf 936849888971980842) (lf 122060489244826) (lf 122060489244826)) (lf 3440987)) (node (node (lf 120409073868947) (lf 126450683084840) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 127008828350631) (lf 963853892201398296))) (node (node (node (lf 79790579942186610048679940) (lf 1035944471588290644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 954865387798429750) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 7674638245168773726220) (lf 6376005711) (lf 6376005711)) (lf 2023647)) (node (node (lf 3288604689) (lf 981868289704280088) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 12483231856) (lf 1532083) (lf 1532083)) (node (lf 186922681532436) (lf 7453367393773962166294) (lf 186922681532436) (lf 186922681532436)) (lf 3408169)) (node (node (lf 118207768879251) (lf 128653330301024) (lf 118207768879251) (lf 118207768879251)) (node (lf 5570617411) (lf 1026940568519573594) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 1044946176036126768) (lf 14967070927) (lf 14967070927)) (lf 3359079)) (node (node (lf 2214846487) (lf 1053942379906416694) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 7231871349203642138632) (lf 44535120453701) (lf 44535120453701)) (lf 15638233288) (lf 10470088800)))) (node (node (node (node (lf 1335429) (lf 117659288002646) (lf 1335429) (lf 1335429)) (node (lf 2214846489) (lf 1053952275511066696) (lf 2214846489) (lf 2214846489)) (node (lf 128107132035209) (lf 7231979435594699227144) (lf 128107132035209) (lf 128107132035209)) (lf 13503521126143666798638)) (node (node (lf 9887797105876965343236) (lf 1053967664244621323) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 8634103147273783115830) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 1044923084412551188) (lf 62127843434573) (lf 62127843434573)) (lf 3178761)) (node (node (lf 5570224147) (lf 116559776546900) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 954875279242330188) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 7674638256163890004000) (lf 14430036119) (lf 14430036119)) (lf 3227973)) (node (node (lf 84122774184073) (lf 102266795638824) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111478853827) (lf 5903588682303826657288) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 1044949475510583358) (lf 15772442819) (lf 15772442819)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 109963646165064) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 116559776186452) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1044949471886704648) (lf 129207314800843) (lf 129207314800843)) (lf 974931)) (node (node (lf 253963) (lf 83569326489624) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1026932877709574220) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199944) (lf 7453376399873705295892) (lf 114912791199944) (lf 114912791199944)) (lf 3293455)) (node (node (lf 1243039678052057092) (lf 100066028093494) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653868811560468630) (lf 1053954470507790412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 891813892429758502) (lf 1794139) (lf 1794139)) (lf 3490125)) (node (node (lf 6789122479188201341064) (lf 1053954470104891432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7822338331541218279556) (lf 7305577260705321746440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13208400242012121219110) (lf 9060024331))) (node (node (node (lf 581639) (lf 109960223391816) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 11543642208) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 8191020978444014092300) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575)) (node (node (lf 1433759) (lf 1035930179077980184) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 117660227403862) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 7305658333195195957270) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 30238247673875) (lf 112160655999052) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292335) (lf 1053958868554301524) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 891813893100847152) (lf 1826911) (lf 1826911)) (lf 3342687)) (node (node (lf 8043618171440365453450) (lf 125351842578472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497987) (lf 7674539163777948139528) (lf 118210990497987) (lf 118210990497987)) (lf 135805189808295) (lf 1053925885017407512))) (node (node (node (lf 110511187435657) (lf 116557293224020) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 102266796179510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 7305793435686459179020) (lf 7449731147) (lf 7449731147)) (lf 1827007)) (node (node (lf 10805715085) (lf 8486529178191163850776) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 918844283200045128) (lf 12282388643) (lf 12282388643)) (node (lf 117112082825364) (lf 8191246163922941165590) (lf 117112082825364) (lf 117112082825364)) (lf 3195179)) (node (node (lf 100615985488019) (lf 125354795466852) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 1026940569324912730) (lf 14161584323) (lf 14161584323)) (node (lf 1004422578034032798) (lf 1071984266475061296) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359083)) (node (node (lf 4228112411) (lf 112162669690956) (lf 4228112411) (lf 4228112411)) (node (lf 1477220814650114056) (lf 7231889363602151653384) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1630363545429098538) (lf 128653330538602))))) (node (node (node (node (node (lf 548869) (lf 109960223064104) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 125356809224292) (lf 10805829787) (lf 10805829787)) (node (lf 14027399367) (lf 7674638242969750470664) (lf 14027399367) (lf 14027399367)) (lf 129207851638955)) (node (node (lf 900803498022609030) (lf 117656804851798) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 162730472685576) (lf 8634031089679745056822) (lf 162730472685576) (lf 162730472685576)) (node (lf 14027448519) (lf 1044949472155140108) (lf 14027448519) (lf 14027448519)) (lf 135255903944894)) (node (node (lf 14026940553) (lf 1053925883742339096) (lf 14026940553) (lf 14026940553)) (node (lf 12416606357) (lf 963880279473832008) (lf 12416606357) (lf 12416606357)) (node (lf 65426780905495) (lf 1071984264730230806) (lf 65426780905495) (lf 65426780905495)) (lf 3309873)) (node (node (lf 7895918115861830975622) (lf 10469965936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 125351842578528) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 936856486981271620) (lf 1859683) (lf 1859683)) (lf 3244399))) (node (node (node (lf 1204363) (lf 128654404280426) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 112161729544268) (lf 88521357631641) (lf 88521357631641)) (node (lf 99739700883462732043010058) (lf 7674728314962298044424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040943823)) (node (node (lf 95118293049477) (lf 126452897808486) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 918844287629230152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 7305703368091958116372) (lf 62128917192781) (lf 62128917192781)) (lf 3326217)) (node (node (lf 10403111059) (lf 126455381196902) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 8634058123372137234508) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 936849888300892192) (lf 135804116066455) (lf 135804116066455)) (lf 3293511)) (node (node (lf 101715094462601) (lf 112162668904488) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747322053) (lf 7305541231908302716936) (lf 117111747322053) (lf 117111747322053)) (node (lf 23891583074) (lf 1044946177378304068) (lf 23891583074) (lf 23891583074)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 12483354720) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 117659287814230) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 5682263784414951669772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023603)) (node (node (lf 1187979) (lf 94568201453592) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 963886880972783700) (lf 11879702699) (lf 11879702699)) (node (lf 114912656949392) (lf 7674755343157132083220) (lf 114912656949392) (lf 114912656949392)) (lf 3277077)) (node (node (lf 117108525670547) (lf 126456320720998) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155454618) (lf 963886876543598676) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 7674728331454972461094) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473749)) (node (node (lf 102815008792731) (lf 116556286296104) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 8781316786604770230280) (lf 1630279) (lf 1630279)) (lf 131407277777095) (lf 9060614155))) (node (node (node (lf 1122313) (lf 1035940071326973963) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 1053968768185483366) (lf 56628540137507) (lf 56628540137507)) (node (lf 936861435992506508) (lf 7453160222693544607756) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781943)) (node (node (lf 1140957193) (lf 954846690329395224) (lf 1140957193) (lf 1140957193)) (node (lf 11879694508) (lf 12483231840) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 1044931880639922198) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 47832447049751) (lf 1053959971018719318) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259873) (lf 981902374027870294) (lf 4228259873) (lf 4228259873)) (node (lf 52232909938767) (lf 7674728336952530599984) (lf 52232909938767) (lf 52232909938767)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 102266796605494) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023044291) (lf 7231844327605877866504) (lf 127008023044291) (lf 127008023044291)) (lf 9076870068535266164902) (lf 100066028216374)))) (node (node (node (node (lf 286739) (lf 125353386082344) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 12483657848) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 882806691161735176) (lf 128106595147913) (lf 128106595147913)) (lf 129207784521898)) (node (node (lf 614411) (lf 125353654517856) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 8412679167994082541622) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972619) (lf 7674521155976508391444) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 10469769256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 109959216627784) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 828753601639006240) (lf 14967038163) (lf 14967038163)) (lf 3350935)) (node (node (lf 1253401) (lf 117659287601192) (lf 1253401) (lf 1253401)) (node (lf 55531042021443) (lf 1035953266674679908) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 999907981276201030) (lf 15504023779) (lf 15504023779)) (lf 3342703))) (node (node (node (lf 1597587) (lf 900819990092513334) (lf 1597587) (lf 1597587)) (node (lf 88521290514576) (lf 112161729675340) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410416455883) (lf 7674737322161552801800) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782)) (node (node (lf 7526974222789667537028) (lf 94568470216728) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634470540) (lf 1053952276450590792) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843385361) (lf 936849887495585812) (lf 62127843385361) (lf 62127843385361)) (lf 3260685)) (node (node (lf 14161240211) (lf 900819991501799478) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1053954470105055308) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430052505) (lf 1044942876427452448) (lf 14430052505) (lf 14430052505)) (lf 3162443)) (node (node (lf 10805780629) (lf 125356808634408) (lf 10805780629) (lf 10805780629)) (node (lf 117111478853765) (lf 5534689829625983565832) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 1044949476047454278) (lf 15369789637) (lf 15369789637)) (lf 3539321))) (node (node (node (lf 1220741) (lf 918844284475113544) (lf 1220741) (lf 1220741)) (node (lf 1417379) (lf 1035947772606201946) (lf 1417379) (lf 1417379)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (lf 135255098540210)) (node (node (lf 1695889) (lf 8412535036313332006936) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1035944475010842708) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 6493974572352735019030) (lf 5704933443) (lf 5704933443)) (lf 3277079)) (node (node (lf 10268876933) (lf 954873082634993736) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 1053958868151566420) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1044943976341749798) (lf 122610245001371) (lf 122610245001371)) (lf 3490135)) (node (node (lf 120409073885339) (lf 119854284357672) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 7231799291609604079624) (lf 56630687899719) (lf 56630687899719)) (lf 128108608413863) (lf 102264783036440))) (node (node (node (lf 22541666230281) (lf 981901276059746388) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553286) (lf 11543707760) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1044926382410612748) (lf 1695823) (lf 1695823)) (lf 25233924214)) (node (node (lf 2214731785) (lf 8412679151501408124952) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 126456320360550) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647172) (lf 127555698081814) (lf 186922681647172) (lf 186922681647172)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 119857237393498) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 1026938370301657174) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1044943977012838448) (lf 122610245099727) (lf 122610245099727)) (lf 3457381)) (node (node (lf 87971467526284) (lf 981884785868357686) (lf 87971467526284) (lf 87971467526284)) (node (lf 8486466157489772093574) (lf 1044923083607244808) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 128108541542600) (lf 112160656121932)))) (node (node (node (node (lf 1106053) (lf 109962706608200) (lf 1106053) (lf 1106053)) (node (lf 14966579351) (lf 109962706288712) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 999900281473581064) (lf 128106595131529) (lf 128106595131529)) (lf 62129856929839)) (node (node (lf 1663115) (lf 9060614240) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 8634058111277509328950) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 6493974571253223391252) (lf 16040845519) (lf 16040845519)) (lf 3482023)) (node (node (lf 3422724115) (lf 12483657884) (lf 3422724115) (lf 3422724115)) (node (lf 65425170161703) (lf 109959216758856) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716439) (lf 1044928582776078368) (lf 16577716439) (lf 16577716439)) (lf 3522881)) (node (node (lf 18143619751945) (lf 128654404042792) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 1053968764695822438) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 127557308973136) (lf 15772475619) (lf 15772475619)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 100064618610742) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 116559776055380) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 7674755336560062316552) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792661942320)) (node (node (lf 253969) (lf 85772108496920) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 963882482926272588) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 7453367392674450538516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211535)) (node (node (lf 10182981044251920580612) (lf 100066027896886) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1026932872743518284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117661972889752) (lf 8191147093527231856678) (lf 117661972889752) (lf 117661972889752)) (lf 3342667)) (node (node (lf 10805780617) (lf 1026930672914726952) (lf 10805780617) (lf 10805780617)) (node (lf 125907840311429) (lf 828743704423596040) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 1071984268219891786) (lf 56631493189671) (lf 56631493189671)) (lf 3383707))) (node (node (node (lf 73735) (lf 109960223260744) (lf 73735) (lf 73735)) (node (lf 1876101) (lf 125355869110368) (lf 1876101) (lf 1876101)) (node (lf 1495239061920104460) (lf 7305577262904345001996) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147447)) (node (node (lf 1302663) (lf 900822190256619544) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 981902378993926230) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 1044923084546768918) (lf 5839151123) (lf 5839151123)) (lf 3162395)) (node (node (lf 14295408773) (lf 954875281658249292) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 1026937271326900308) (lf 12819325111) (lf 12819325111)) (node (lf 122060489179290) (lf 1044942877098541098) (lf 122060489179290) (lf 122060489179290)) (lf 3473755)) (node (node (lf 6862900449933387776138) (lf 7516979240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821732469624815622) (lf 1044917586049024008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 135805726941383) (lf 981868290710913048))) (node (node (node (lf 79791760533807327459983364) (lf 1053958868151468043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 1026922981836488758) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 8191147079233580695564) (lf 7449747535) (lf 7449747535)) (lf 2023615)) (node (node (lf 5436088337) (lf 1026904284635856920) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 8043699260418551283784) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 7674728322658879438870) (lf 14295916741) (lf 14295916741)) (lf 3457321)) (node (node (lf 100615985504407) (lf 10469965920) (lf 100615985504407) (lf 100615985504407)) (node (lf 6644359235) (lf 1053962166686449754) (lf 6644359235) (lf 6644359235)) (node (lf 14967070879) (lf 8191291214212866113584) (lf 14967070879) (lf 14967070879)) (lf 3408231)) (node (node (lf 4228128799) (lf 100067101769782) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 7305658325498614562824) (lf 40136939708425) (lf 40136939708425)) (lf 1925227) (lf 125354795368455)))) (node (node (node (node (lf 1597573) (lf 119858311258202) (lf 1597573) (lf 1597573)) (node (lf 6509830175) (lf 109962706485320) (lf 6509830175) (lf 6509830175)) (node (lf 15638012041) (lf 7305766411889671651336) (lf 15638012041) (lf 15638012041)) (lf 13503521126143398363182)) (node (node (lf 9887797105876965343236) (lf 1053967666459263076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167022243) (lf 1026920778115612726) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412361) (lf 6494001592850987663380) (lf 53331750412361) (lf 53331750412361)) (lf 3211529)) (node (node (lf 10134659219) (lf 117659288174678) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8412679180088710447180) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 8191147090228696973344) (lf 16577650839) (lf 16577650839)) (lf 3162439)) (node (node (lf 10268893333) (lf 963870381587218472) (lf 10268893333) (lf 10268893333)) (node (lf 125907571876035) (lf 6124949611188743929864) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 1044957172092092478) (lf 15772442787) (lf 15772442787)) (lf 3506547))) (node (node (node (lf 4630683653) (lf 112162668904455) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 116559776251988) (lf 1400995) (lf 1400995)) (node (lf 129207314768067) (lf 8781587002582412951560) (lf 129207314768067) (lf 129207314768067)) (lf 811091)) (node (node (lf 385055) (lf 1026904284635398168) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1035940076964331596) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 7674737328758622568468) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326223)) (node (node (lf 1243039678253408260) (lf 109963646304328) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 1053954471044661324) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 936849888703545382) (lf 52232909905995) (lf 52232909905995)) (lf 3178833)) (node (node (lf 1269787) (lf 112157702848552) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 7453151213295266594824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407277777123) (lf 112159246352395))) (node (node (node (lf 1122439) (lf 109960223457352) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 11543707744) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082829) (lf 1044916486805815308) (lf 114912724082829) (lf 114912724082829)) (lf 2023655)) (node (node (lf 1695903) (lf 1053944577587494936) (lf 1695903) (lf 1695903)) (node (lf 7583703087) (lf 119859250659418) (lf 7583703087) (lf 7583703087)) (node (lf 14295916691) (lf 7674593214670058078230) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 30238650343447) (lf 1026937273742819412) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 1053958869091172436) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 936849889374634032) (lf 53332690034775) (lf 53332690034775)) (lf 3375457)) (node (node (lf 8043618172539877081226) (lf 125352379449384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 1044919785072312328) (lf 127007083520195) (lf 127007083520195)) (lf 9076870068535266394310) (lf 83571944325144))) (node (node (node (lf 684626317392527492) (lf 117656804655190) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 8412634131997808754742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 7674728317161321299980) (lf 6375989319) (lf 6375989319)) (lf 16577847519)) (node (node (lf 11879456909) (lf 8634103130781108699160) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8412670170690432434248) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1044943975268007958) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 118208171532435) (lf 125354795532388) (lf 118208171532435) (lf 118208171532435)) (node (lf 15235326147) (lf 1026940569861783642) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 882809992917844030) (lf 53332689952801) (lf 53332689952801)) (lf 3391851)) (node (node (lf 6375596059) (lf 116560716202068) (lf 6375596059) (lf 6375596059)) (node (lf 1477224663142137864) (lf 1044928581165465608) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1630361895557480490) (lf 10470088816))))))
set_option maxRecDepth 524288 in
private def p29960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b604880ac831301840c4418780c2061a041c05f0105372e0498dca83b3024c0ec41d78126075a0eec09303b90fb603283ec87df01941f743e980ca0fa26f9c3811be5377e0228dde9bc7041c6f14de9808e37a26e1c0631b853bb6030820903460612755c59d00650b6e31482da9d0f00dc0788ea31d0d3a760788e868343018410481a1030901fe0308209034201fa386c1fd00b60c5474e45678ace05bc368870d06a5159e2b38eab06a50fc603283f08e1b1d6c38647378e1e1cda703c0451c0d1b5e3d886d69dd7391c1384ee9822606440b44ee7805e0f0a772c09304261ba2771c40d0bbd3b8610480e29dbf08f412c46bb80be011404140c58d7603120dac04503693b7620780829d6b043424380e28dd30434366c48901c5027e374809e80ff061400d807e8d8f1e2c36346b980ae031402b86b90f421b3475a81689db718c425a4ed9811a3a2a76bc71f0d391a5602b808f0d2a3afa76ac6d90e413b4e03184090b9e0fba75bc3731d6d39a673480c49c8b0aec7224ed1821a3b32767c7210e631ecc3984ecd812a0b1c0714445812e111235ac057018a1ad43d8869d00f200147584e6b818a39ac0b54723818a1ad435c87b10f421a743918077000e0f4a224c09708913b2e03182c901c53b1e0fe808b1d8d3b2618a86f09d8f0464762c3151d153b0e01a809e9d7f11c402b83731d7d3b0602b8ebf87f20f5275ec0c50d721a8403c46bf8d7e031275dc30b066d3ae602b819502d53ade2fc842c9d6b0c3c13c4eb38d6a0312758ce4704d93aae75580c49d5f055427e479d8f6a1e743204ead832a03bc14182b50de139d619f83369c7f037406b8e3e9ca3032c06e82e88de3015c73a875b0de209ac00780051ca139d602b86a50da239d2734ce6904dd3aae35d870b8f161c2a754ce6d0db5395e00a80c51cae1a32381c75b0e053a9e03082170a32061a38ec7a10e391ca638787288dd31ba406246b78d6e031272cc0c51cb20702752c03700ae03bc03b8ea38d8604d2730c23d1cc13a8602b80e7013601dc74fc6a10d593a7608c81689d37134c2af85449d2b018c74a428d811a0a3274cc2850dee1eaa358c7030eb61ac274bc0ff055a0b92742c09101fe0ab474246938d261d0a37bc7970ded390e0628e4300ed39ce06580d71ce51a6634c87489d2b0b2471f47538f6a1d4a749c6130bc11e9e3d487a68d7b1af406247458f6a1d12748c14b06191b0e36187b30d3d01fe08181a100fd3a3e24580e28dfb018410a832303090a3e14780c51cae1bf237dc7b10df538160228e049d1b08dc2dc82708ddb1e8437646a18f421a82743c05b05063a1a745c059018a39ac0b74e89821608c2743c03700e91aae3d986aa8e0b1c141714e85809602b2741c6eb1cf31ecc37e4e699cd21bb2732c05b1cf11ba635a87b10d511a563948693818a1a5435f468b8dd21bc434586930d3a1c9c7324e818d720312732ce6500f139fe06283d50d7239f63d087229cf71bc43ad87269cf308dc1364e7786e6140c1ed4e7580ea000c0b44de3808a378a739c04300fd39c604b848501c539be73580c49ccf399c0624e6d8f421b32735c6cd1cd31e8435c4e678d7637f40b447078d261c1a732c00707a91b263d886c89cc701d40628e439c861a72730c2d500c60c8413c46dd8f161b72726ce4d0dd1397e0fd81689cbb1ec43744e5b80be01fa36cc7b30db11c7e3d8871e9cb31b6472bc7b30d6d3956371822483b7024c0ed4e5381960b92367c6cf0f161bba728c16900ea393e3648e4d8f621a72725c7b30d8537c604b8df09c931a4c378477f8f6a1dfa723c6f1018a1a4c35e41df8126077a722c23704d5077e09381de8e0b03143828e438f621ad2720c06305aa38fe11e8278810b017c042479580c60b5411e827a8d2f1a5c3ca4e3d8936118a384c09303bd1a6e34d87089c77091c124864e8d331a643d64e3982f60ce271bc0a308d938d6329866a9c6708a40f74e318cb20f3c2844e2f85e60c32716cdf5006538ae11f804b04b138a6114814d03d1389e2268dc09c4b0bd40a8830c8dab1a6436a47518f6e1d423a6c7b70e99388e016802f0b41388612682d30545387e16882a09c3b0b3c1514e1b8766118a70cc43708c5385e3358e158b02131e3d387a90ec512f625e80cf098d384e26584ee9c23006c01783bc9c1f090411f834a9c1b0d1c1a58e0b812a08fc16882a29c13149429081309c0f017c082807e9c0b017c20f80849bb30e046ec4e03812e12341c084489c0301941f5866507d137fe3928dfd8f161b3a6fdc3eb1bf317042e5864e9bef035406d80329beb0904121864e9be7019424683e89be3123c2244def837214ea6f6c49701c537ae106857c836b040c02f81b500fd37a6081805f036e10540404de7835e14ea6f2c11f02b108ce06480d7045d08b611980cb0459378e02f841d0105378624484c49bbf017c0828082882f017c20b80829bbb04241744ddb8286093c0194dd9812e12342204dd7812e0dec6eb4401890e0194200837907d5375e22e84850881375627184e51ba7095c12880329ba30914150466d8cda169c6e7c7a50ed71ed43b54dcd884a1522337c6550cdd372e09781d89b93192432285e50bbe0b5c13c4dc78cae19ba6e2c4dd09be00ca6e1c245059e0a026e0c55f09a6150a6dfc265050936f625284ab1661) (ReplayFast.packedGroup 6 0x11227f5c1090416038a7f4c109041a038a7f3c49507dd3f9624384c09fc70b1c1548fe1847e0a827e2c20b1f893f7e0178fb91b8a0562763c1031d8d3f762c5866c9fb716a47eccdcf0cd53f5e27088929fab162c2d24fd39f82038c049834a9fa3113c2268c549f9f18d47e6c6970f553d667ac83d28d8704d436180769f97042c07e8c5a9f93150421346b181361ac41464fc78bb60a027e2c2cb06c13f0e74f809a9f83025416880e29f7f044c08c8c469f7b1a3434f4e6b80b239aa7ddc05300653ee62cc8fb78cce193a7dac51d1923083c093818c8f0312343c04c8d992214546464e6f83ea39bc0b64fb384220d0c7d8c2d106c10bae07f80b085cf0bac06682e69f5f02ac0f74fad8b12169a7d5c4cb09e13ea627085549f4f0ea42d9478187020faa1e2c76d0f010eee1dd801f07893e9634b86389f4704040584fa1809a11847cfc37b07793e763a2876b0b4a18fc2774f9b89b613f27ccc0ab1f2f073c0f64f958cd214a27c9c669066d3e46334817b066d3e3e17a8f8d85360d2a638c5910c1122a621b85529127073c2aa4867898e19aa412c74910231eb433547fb8f4a19aa39ec7610ec61d143d384f10c7a19aa22bc8250ff6115c43380ab115202240468255102217b41708c71055231e222bc8a91126129c22b873d0f32204417086389f1716542c980329f1313c42778133071a07bc236821b093616127c3c4db0aa53e1614d860a9f0706cc0f4473b8e761d5a7c0c2f506893dfe1698f7d847e0a8a22bc08f0112115a7bdc66b0f4e1e0222bc4a708ad3de634183469eef3a6c3aa8f758f4e19aa7b9c58b0bfd3dc626685489edf19843434f6d80b61c9c73e8e491ed73a04005826c9ed3023c23e87669ecf0de420183e89ecb0f5476b80789ec7124c10385210a9a15f27b0c20d02161b326ffc0590a061ec46ff816e9ebf00ec02c80e901361e7c36486a89ebb165c3044f5b80720fdc1ea8f599dae01da7abc2cb1e513d5602080ae8adf15bc7a9c4e10aa53d46107812703ad3d3e2a68dca882f041402384169e9b06347a385130aa53d2e100831502d13d262d88413077d3d1e28c818c9e8b096417b830c9e87075c0ed812f0aa53d06022841f01053aae20c85f28b3f167c7554f3f8ba2175c3274f3d8b42193a79dc09103d9106e20d80869e730e141c1864e9e6f1ca41e94f35811a0af472c4f33811a0af41474e4d9c9a09b2798c48707d53cbe0d58ea69e5b39341354f2b883e021a794c10d05d13c9e24983f09e4b10141f54f2380c208540714f21806a0fec22980771d3e027237ec1a70dfa006c72d4f1f8b2216ca770c0611dc13c7637f8e6d0e193c6e0fe81c09d63070475886da9e330b2c10c86e89bdb08646f64f178b2e183a372c225013a1aac3724f1586fe0f026f6c2d91bd93c4e2c8860e9e231b143564f0f82d23bf677e81349e1b1054042475f8ea21d7c2c04f0b890e0fa2784c40507d13c1e182864e9e0b00c41df4f018ece1afc34e87291e013c0e6fa82589e0301e477fc00707a53bf636486c09df7140c0b74e558ece3952754c16b1d52070a77cc4ff0af93bde28c818a9deb0de41f84ef385ea0d2a774c4ff0b6a0fc276ec6a100f13b1e0228e5a9d870dbc1ea4ec1842a047c0c24eb986f210141e04eb78b620f02320c74f0c813ad604d8eb38d5a3ac6362813486ff0dfc1be864e9cbf01d47278e5e835b040c0d680431cb53ab628e8ea588160fba750c1951cbd0cee28e83e886670ccc323833a9d1b39ec1ea46b980c61ae22b3c2050acd027e044809e9cef016c7584e6980b639a26fdc0651bf51a5623c86948d1701743454ddb829e376a3dbc08f1d6d1ed61608ec68f67017474647b188f639da3d4c1151d491e860448ea08f3f07d4774479b80ca3b723cbc0651d691e3e0fa8eb88f1b07d4756478b88e63b023c2c0891d8501e602b807880eb015c03a407780ae01da03dc05700f5070604581c084d7016c13541c38116070a1ebc05d07ad0f5602e83d48137022404d4429811e10a21e9c05d07a50f6e02e83da87b301741ec427180b609c2136c05b04d909be02d826e82df01640b7416b80b205aa0b6c05902d905a602c8168884f023c213442b811e10aa04ec08901390a4e0468292885b023c2164291811a0a423bcc7a90ef11db63d4876c8e731ed439c468f8f421a3a362c7a10d891d9e3d88eb28d131ec4344472f8f621e1238cc7b10e5d1c5e38c87168df31c6437c47658ece1d923a7c7670e9d1d263b387488e7b1d9c39e472d8ece1cb23c1c7970f051dee3cb877a8e771e5c39d472b8f2e1caa3b7c7970edd1a463db86908efb1edc3be47758f6e1dd2387c70f0f1d1d76387875c8e871c3c3a1475b8eb61e323acc78b0eb11a363d9868c8e371ecc38d46418f3e1902348c79b0c81005634880148d1f1a3c00a468d8d1a0052344c6890029391602d8e449cbf046402c8e5e9de303ec0208e5a9da7121c7694e21812a388270ec0951c39387e04a8e1e9ddf042c6f04441812e1102059c091016502c604880b084f3018c13c4443812e110a223c097088d0a06031828084fb018c13e427b80c609ea13fc06304fd0a9e04a82a68543025415042a3812a0a8a6e8c0951ba10a9604a82a487d701941f5418580c206120c5c06103150636030818c8103017c040408780be021a057c091015d)) (q (ReplayFast.packedGroup 6 0x70c6598c950d0a153c6628cbd05863da263ec06300ca328400b802300ea0a0c6538c358b620ab412c46a9811200d404e86ad0d521a84736876700ea09840b44c138fbe0fcc25684a3099e135460f853309da063c0328037022630b46098c8500c601946a6803701b204dc36386a31d3a3a5c6b64c2d8fbe0fcc25584a31852307c29981b901b6035c2be84db09fa21ac1d987ff002e008c7d78258985306cc60fc7df17bf0fcc29c47df89aa0fec26783f300ca01843ef818f17be2fdc7548cf3032a34aa5fbc0d7019208c25efc7df031e135426780d7019201845ef823117a92f7e0cb819519192f56032806119a6064c64d47df89fe13541fd84cf094612b41f9806500c60184012801700461f7c841852d17aa0f045dd8cf31a8a06e40898d2b0f1e1b2c6fe86ab0d463a746b28bdf04b12f565ea83fb00ca368c6d285170a1e16b47834bdf855a1e1463e4bd58b62421c28b850f0b5e3c1a5d3c7bd0ecd229e21b86088fbf12ac0d987de8c830c541608e6e89ab12ac25184cf00be019461887c700c62fdc0308bd1093e12b41f980db01ae015401288a7031e06cc0dc8bbd17d2044c0fa8bdf09fe14cc2be853d09b613f45ea8e671d021adc35f8313062a1cc43878c1f0d0a30d430e861f0bee1634133864109aa1a3c213803b185a2e9c230844297ab018c032805f17aa2fda5efc05f00ca01845e881f50226018c5fb8e6b17ab0b0c1608c350d0a307a453c065099e017c06b80c9114e08c45f448a787e60194267805f0a7601845e884ab210a06445de81550ffd2226055846c899f127c25583f907ea22ac33887a50f5a1d143b288a717be21ec70984f509de160c26884cf099a22245ea819118521f7a5eac88500c2017c2b88bd49853063c1f981f502d61b4c39483db17f716d42f94bdfa126128c255886b114e0fd41fc83f317f614b40d98bdf01b6035c02f8c2909fa136c2be4bfb914e12ac251886b07e614e426c87ff1d5e2f7e1d985f4914f12ac45586710f4a1d141fa83f9093e12b41f980d70192017c8438c19211630ac7548bc502262f7c4539085032208c483c48a780be018c1fc8bfb21161f1c032818f0a5a06e44429079079e07d4453909b0cbe179c160909497bf0fd424f84a309560fcc29d853310f6063c27f84ef17be133444450958d0a308a5efc3f900be0fcc1fa8c2b1d522f14845908701ae03245ef909920f13aa60d984fb0a752f7e0fa853d02263aa40b58bdf0d96153c39890951871426e02f806317f6015473386bf062a1c3c611861f0d0a310a84cc1b90461425e27b8532a12b0dcc2134fef83f63fba849c3f507f2017c60784fb00be0184255909111561f7c33881bd0f5a086c3b28582a123035c064818f04623262609c09d1e2204da3dfc05f0112023c3df8ba308c2304a3e1ce6b0f8614b43dc508f80be3062846c05f17893d9600980051ec9422e030805f17ad2eee0328bbb07f20fec65a4bbb80ca017c5de83f517753266030805f193105760af815d1cad42261fc83fb1b09421e032805f1b6231061fc8c40a10b1f64841c4ab0fbd3d6e1b78f5aa10320dc4488265101932666458c99176e018402f907f83222f3264cc0611916017c5f24c8b993206540cb8c8a993332640c98cd0a0fb09c4367816ea0f7073c0f4507980be2fba649c195032e324a690cd2117dd41de031806106ae0bec19e507580ca018402f8ceb18220654692507380c6018417983389c63163c2f2465980ca017c60882831ab9190632c86411c6141c606d80c9098941be351872507f20f4c0038076a0db181430385dea0d70ad473b468b8d1609b2834c2a720cf0bec1a34edd858609b23a0cedd0e813c360238f0ca0cb1c7439950639bee0faa830c49507d518462cb8610a0bf173c7fa4d219a420a0c68a46b18a9a1c22357ce3b04f1070635781c10006003c35846af8dbe1b7438186af051a001404d505d8a82070a358c2b30d61416e0fd811902dd416602c82030d79415e27190558712193a829c54f1bb1414615d8270a09f08040b7504d885e15ba754c1fb02320644754504b81f6020a824c4910c020e2422150478f4a1dac2d2504589b2410e334864ea083010c042503f872a3f5281ec33f1c5d40ee27085530f0214a281cc3930b4940de1ca8f9ca06b10dc235502b8b1e40aa7cfc5b300a63e7a819c6150b1a17ea818c0ab055d0ec61cf83b100653b9e00d8ee69e2f025c04a8f16a05f1db43c9502d84ca3502726ce4d00f140ae2f585b2a053025c049855698cb40a4634844d18c940a6227845119ed409e1b98e56a04b193418650238e9213ba810c7a50ce1407e2c586570cd94076048809302aa07b280dc61f0eb61af280cc4250a85405e04b80932025405626684f0a027136c2ac45bf8b7e193a808c095201f024415780c705d140362c585a6a0171c4c34dc7a70ce10c6e32b831b0cd61a6c3d74689846e1a22804c4c508d1400e04b80932005401e34c84f08fd3009c06881850fd20244049819f034a079a802c1ab0309400e27085710ab54006167824504f53ffe72781689ffb0b247fa4ffb809a02c2126c63b0c7e1422125c24b049a193a7fccdc10abe1d4c3b085829fef023415986bc9feb08f413d4ecf88f20dcc1ed8ecf08593c961bc8f249fe711f41b985b907b53fc62dc83d89fdf04647354fed9f52) (ReplayFast.packedGroup 6 0x99e27c87de8477036c06484be82370fcc06d80c9004a005c609811b077a13ec11d826707f212fc664426780be0fcc0128017077a13ec5e2423b87e6009400b85e702370fcc26a8ea90476304c1f9824d00c2046c2819071191d046e11d824d182611fc1f9806300c212bc8388c8f1946080c25b8c5b08c2331c1b988711952023c15a828301e201545de8e81031e01ac73e811b07b6003c1338e8a896f0fcc838844b096e21c465444b781ce00d40318ca300aa0ad404f44af80be41c45e0423b849a304c23f84d507e6018402f83f9175e140c64283b3047615fc2b5423b80be2efc1d9823b00c22ebc101844b07e6015425784b701ee15ae6f78bb0896f1a4c25b44af895e15aa5dfc089011e2e6c2308bbe8ad7017c11d8061175e080c02a856b0d7d321660983f900be2f1c5e24c139826019466183f30959304e65084d48d331a643384bfb80ca018432486430a511f7e330852889ab1acc032805f09aa13ec5db8cad07f232ba26ac3f30fbe093426a83f300be0fe45db8de717ca03dc2bf805f1bce2f940308bcd0a06080c0128017077a112c3df847f17f515ae3ae856a97f7017c0308bcd00c62fcc02a853b1132063c75b8641183619ec60644d580ca363402f806509aa30425dec0f105060ad43b38e6b0d3a000c03a4bb9846e39da5d9c2bb1cc921c606c80c905d11cae61b8451175516ae0e790668a2f198c83b44d587e601941fc851687ff34ac1fc8d2c849b0934609889909aa16ac44883cf0ca621fc33587a50e8a1cac1fc83f707fe321429684f510e11cae26a824d07e6036c064805f176616ac2ddc3f30be516ae26a8c130f8a09341f980db01920194031806100be015401280170e562ee45de838d1d5213ec2dd8c17179a14cc6f3853b078213fc3328be5031e16ac26288970bd2305425784730c821a146064bbd9826093426a872b07e6036c064805f177a303c1fa8d4c977b0c2c1264bb98e560fcc06d80c900be2ece5d98c2b07ea131461e4bb387e6017c7548c188e570fcc06d80c907f21cac65984c51b2d1cae1f9872b09f61aa2395c3f907e6036c0648065098a307c1ffc1b317650bb61c6806500c61e943d5876b0e5635b41ff85e90c9e188c1768897112a1e74252858b10c60ecc44644d5849a2ee45de83f300ca017c29d81b31822422426a4bbd977a0934609815117652ef65de824c978f0fcc2fa4bbd80ca017c1858c109773093427d83f300ca3aa428bc6a91b2109361f98065004a005c28b86b3197e2eec661824d0bcf16c41df424d8a2e019402f8bbd18262ecc609851700ca017c5de86b3197e22641fd8bbb0bce14b41d9887f049a22322f3c06519862eec1f986a8849b195433587a50f461dac3a6824d0b49145e1f980db0192145c1fc85e70a2e0fcc8388bb897870a0c4064bb987e60fdc1fc8c9497671f64039880c8a2f304c02f8bc31b46145c44c87c5031e13fc0318bb300c22ebc5db83f300aa41c45e084730a5a37bc5d881f501ee190475b8bb88a2f13fc287851700be0fcc44c86b3178242342398ec91c2a2fec3e28bc71121385606b80c900be03dc70a4ec980c2017c5d780d7019207d470ac23117612f1e02f823b00c62ecc0308baf00aa3adc70a8bc705da16fa6d1c3f31b4614e211dc05f00c62ecc06c80c9056a0ba45da4239847608e43484bb997722f1a70ace811cfa0f6c008837706ea3a2c18c8e149d6f16e41618e811cfa0f6c008837706ea3a2c18c83131c2b19ac34887a29b47017c5db8da303722ec25dcc6851771368e030805f175e07d40318bb31786304c1f980db01ae019402a87c510fe15f444c8533079e140428383cb09b6224427e865f20e22f0484680f70cd61e943b58d6d0c9e17a417686850f3a2ee411d82c1062a3baa6b6c38d0b0e16ac2d2888c98270fcc06d80c900be127c6098d6d098a2f026b6c30b093e304c1f980db0192017c6a6c4c5182933f63ad861e8e5b19c43f045bb80c6017c5f98ea917e916de33883ff023b1cb43d6411b856a015435b86bd20d61a3472485bb0b6e046c08e826b0d2205743d1866b0fc1326e06d80c9098a32346964c1399360c2c6094cc58e621baa660c5890b4932f61608ec899670fcc06d80c91d5232f41fb8cb2997b01948388dae996713146d44ca187e63aa264dc49f07e6036c0648c9b0bcf131466445e38bce190c2f14c9b893e0fcc06d80c900ca326c2628cbe9937127c1f983f720e232562568cb8991b035c06490989827127c1f980db0192304c2628cae9827127c60981af190b0fcc032853b09f631f68388c1e98270fcc0308c13031e41d41fb853b09f630b667481951a45304e24f8c2d18261f8470a8670985b0fcc29984fb01b603241f98065093e30a62628c1f9b1a0fdc6c34c13893e0fcc29684d507ee1acc6c387df8d52365a359c3f320e11aa601280171d6d135606d80c900ca13146c6449f893e0194267805f182242241f980651b2212b62d885f4893f133c0328061093e30b467e449f8fbe12b425184cf09aa30a460f81b9031e127c06d80d700ca304c5dd8cc1198615f429e86a90022000c08c8c950a9e32f421387330e6e1a843598c7d013a315a354c065193607d40318ca100aa009400b80230d52315c6428c7d00da16c412c8f491f5e1f8a642c53d03ea018c0328ca100aa1a7436486d71e96))) (q (q (ReplayFast.packedGroup 6 0x17c01083fd17d62f8c5ce907901f20f2c10181fb17da2f642a781ef03b10f2e01d805f00c62f8415a811307e601541e58e4b17750ff61ff846108960fcc11d83c9031e046c089811700c6017c02a81f507fa2eac5cf8ba101ee12dc15a85bb04490ff60fa83c9031e046c089811700c6017c02a803b01d20ff437286ab096e0f2c5fc82b5180d08ee22e823a8ad714a4299450583ea03d473543ff8d660ffa1e5c6cb07961ada1ffc05f079221c408b856b063206e434c836707fe1204239847f187e1b8c61043ff80be0f2443881170ad60c640dc869906ce141415a80f503ea063c08d83ff07ea12dc60e822503ea044c02f80550dce16ec736808d01161e7c5fe8bdb0f0b0c3c7d943ff83721a6428282b501ea07d40c783f300be0154613803f07fe1f1c17087bc87ff044c735876709fe1b041ff46e38d0a30ea2ddc6e70dc639b43b383cb879605aa282c06300be16ec5fa43c98d660f221ffc811026d0f2608b83f907ee046c18c81b9031e0fcc03183ff0f0a0f246a984ad1a8d0f2602a8ba307f20f246bc82ad0a092e8e0fa80ef02263a7414182b50d3a1a843648e5d0f1e0f3c1e58f6a879307d407783f707f2044c02a83c910e2359c74e8283056a1a7435087bd1d021b241e5878e879303bc1f983f9006e044c02a8025002e2eec2d886c10d8e21c41df86c90d46118403a8e9d1ae6023c1e4478587e60fdc1fc80370226018c3c28c7f18da321c5dd86c70d4621c474e8c748f0b0fe41fb811307e6018c5d18d530f0a351a5d1c08901de00dc0898055174601d477e83c983ea03bc01b81130f3e1e3c130825d07920f2c72b4ba3806e044c75143ff87e60fdc1fc811300ca0ffc5d18d308f0b039c01b8025002e16c45dd83bf0d8a112c35687849747018c689803717761b1c43886a31d3a34723dfc4eb0c9d0c6618c811b02664242199c18f17ed0c6608b811b07e6018402f801700462e9c5e681130d6630541fa8473211e303c18c82030a060ccc60087bf007630d45d147bf80be2e9c1f9811b0d66305408b83f5181e2f043658e4b211e1aa402f8061177e2f32267c025002e179a199c05f00c22f340318bf3004a005c15a80f91cd61f0c3df844b07790c665d3805f022e1acc60a83f5181e423c0318bf300ca018460b84cf063220dc19986850d06306c19c85b90c9617a444843199132017c60b8061179a018c5f98065062a0c64606866b0f4a1a14341876b183616e44488d6d0bd12f065d3805f022e1acc60a83f5181e423c08d8061179a044c0318bf300ca3d2c606811d182e133c44c86850d06306c2dc88910bd2192c6b683390ede20dc3d583190cd52e9e08b83f907e601943598c1f095a365a32cc45d097d0476101850302d5045e08e8bc100ca0fcc08d806119d6064c8388d8d01e6018c69e8055022e363c101847510e2357432c82b51d3a2e9c34e4117978201941f9811700c233ac8388d8d00c634f42ae849f11322f0c5e7834f062a0ccc41b4bcf8436402c1b54bc3823a01945e083f320e236342ae849f00c62f0c69e4bbb97761aa25e0cc8d022d099e0dc82671bdd2ec61878340863736941fd8dae822f019408b831b10e2346a18dc11b022e0474032806119a6044c0998bd500c63a1c68841178236047401b83f300ca018c03081970d6621c45d880bf03ea07dc66e8cfb19c60fec25b8e9d050633cc67f869d0d3e397472586a909da04dc007811704d60c6c44c4bb1823a046c0cb83f300ca018c0308bc11a9633ec6b58bb11d392f0608e811b032e03bc01b83f300ca018c03083fb096e089437386a10d8a2f3c74e8cdd1a8a2f046a74bcf80ca01846b28d6f19c62f063548bbf82262eee27681368cb3019403186591a792ec60898197006e1a7434f86c91c961e3c09b84ff102313b4299474f8caa14243a78810975f12dc3fa47df896e1f62349ce9f1d39141606c80c905c9047602f806500c22f4408d8c11023a32345f481f5022606440b58e6d0dce0fcc8388c2f01ee089425bc57f093d0ff601d830781d2027208ec3f301b60324262805f00ca30bc08d8c11060e01845e881b917d20ff42bf850509fe04cc1f98533113204741c68693112e129443184fd0c8a192426d85f501b6019403180251c3611242f986230bd10ff6032805f09fe046c09983f301b6035c618849f0afa14cc44c84db0caa13f41c6811d8cd604741fe430789fe2f7a133c539049b136427e411b81b603241f984c5060e046c032805f049a304460783f51829093608d8307096e09342ae83f300ca01840d982668d33019402f8be717d60fd45f4469380ca017c6198c2b07ea30f22ddc3f517f115ae60183f5180d14de030805f179e0fd45e944b780be2eec5e043078d6612dc1fd830700ca36341858cbe89ab0c543c642678a76099c29c44b7860e046c12680651b0a32d435980651b4206cc0308cf317ee0ffc2bf81950fb112be3d58670860f0c1c1fc83f702360fcc03084af193606548388cf6895f0fcc0328c7c860f0fe408d83f301b603240328c2907e6046c1fb83f9060e06cc257430787e6046c1fb83f901b603242628cb902360fdc1fc80db01920fcc12684b70a0613146d4855d0faa16ec03280610cca14a427c83070d321f8225bc0db019201842628cf6860f06cc29b87d3060e2fec33284f30992193a257d0711971) (ReplayFast.packedGroup 6 0xbec1ab86631b1e0cf2754c2fb18d20d5c3318ea3868a2efc3274e9f8c9a0d5c11f83449d0f157c3af8dc09613129c2518b089cdf07847064e65837e1522710c21b03d1387617d8357068d385617d8357068937fe32f84be9bdf00cc18084be9bcf06142944dd1829a14e26d1c6671b43166c3274d8f87fa0d126b9c34b068e0b441514d6d8cca193a6b3c9030a5a2dc26a6c4db00a6013c27e4d4b89a628ca6a3cd3d1fa935161ca903f1a7b408c3b84b6989962da2696c5031cd534ae0df828b069534761cb8f9c9a27315c2818c5c99e333c43b84d118b12194c3364d038cce0ce267dc5510c9d33de02580b299e70e1c82a40af809602ba678c74909e933ae1c485a099bf13a40ea855499bb0e5c08b4cd58cca177a669c381091a110a661c387025e37dc2244cb58cc2193a659c6650bd132b6224848508d9219e43385829953005c42f4ca381be0612650c02d005e0a9c07084489937041c0414c9598da19c2647c02d0e1132161d48888897712ec0714c8189c600ca63fc38d18fb126c4444c75844e038a634c35718d131b63d287ad0e8a1d947c44c698cc61a1a61fc65f0b1e17a261dc7490ee130de32f85e8986b194c7bd903298630ea48154c2f866e30a6107812703b1308682b8448813f017404f4c1f80660c0c60ec4e50c9d306e27281811f29131e2c284c70ce1305e1ca8e12982701647374c0d858e0ba23f5c0170fd5214600b8850980f19547ba4c0188323002601c245059e0a9a600c4070bc52ff620485e90bd92fe6103822e83830adc0e04bf580a63d225f6c2171e8d2fae0fe8f3497d307f47994be781e641ba5f0c2031bfd0d4e15e83528d2b03cc34a431b89360c6a5efc1ff20b92f762408ff097b704347f24bd985963faa5eac03b013503b60768f2097a70af414647b788f21eda3d9c2bf0f651ec602e87b08f53065c3d447a1806a1e82408c247102114de0298536884f11c421343c9836e0f225e7c2cd1bb92f2616b8fc68dfb041437e45e78426179a09bc5c3026d2f1e0a5903c978701048254bc184263d3a5dfc6031c412eee1678dd0975f111422184db06f613f25d5c5b90d152e9e0e785569747073c2aa864d06952e8624985151ecd2e7e2538580973b08f413c487f85f60cd2431c63b0bfd1c8e3918001001a3d62408c31d04f91fd611e827c8fbf1d9c00683d28fb318e47e686708f8f193419c47c39c9e01da3cfc2f5068d1cb61b783d68dcf124416986050c5d1a2e7b2868a8dcb08dc82846e38ae23ea2359c3971fa90c6e1fc831a8d63199c2c785de8d57041417446a986960aa4706469996b60e5c59d43cb990230ac01a83ca8d2740bc31a45e7825e1ac22ddc0fb1ea916de48d8925072e247229bc2a90b62141e11f8258899f136c2aa44bf8c9e0dfc25bc59b0065127e1bc8f0a884f0dc4226842687ff171c83043fd848a38721e5c0e71f8601d21e4c1031e550c662ce84350c110c1e084823085db00dc0788074826f190c3248e3b02370b2413d41178ca61624823866a811316e476e401780c2017c0448319022e005c08d8c8d1791046e1f980db019213141fc8061191a335200bc0610112045c08d83f300c60bb401b83f9032e005c225813720e2337c6348871060e1a4c6724137802e0fcc06d80c9098a065c07783f900c2018c02a813719be11844388d0119ca023c23c82b51d3a1a743b381f703f233c433e8d02802f0fcc1fc806101b603240128017097e04dc2f38d0485db046c044806100be0bb410d813307e6036c06481ef175e13145e942ed80be022403081170d6604dc5e984b707920bb43fa43c9a1160fcc26742ed80be022403086b317a612dc0558820844b07cc72b413780c214dc1fb83f919ed022609b808902360fcc29c853b0266093209bc08902360e3409b822503221f842db8089023608940c881f502260fcc01b85390a7613fc276816b0d96392c09d42258236022409b83c9044a0bb4263872c8793323418c43bd899a13ba176c5850fb108961f980db0192017c0c983bc826f022408d813703221f7a09bc1170632022409b8225076632341fc8bc720f1089608b831907f2323400b83f3004a0efc2d89078826f0fcc29d4089822e046c18c83c907fe022409b81b9031e044c17684ff0a5a0f2c0fa80f7096e05ac73686e704490f2e1f986a920f10bb608b811b06320f24044813707960bb424f84ab0a062212176c3ff07e60c640dc83c9022e41e429984f710fe22641e785070a0219ac448865f05d90f2e08d811706320f24044813707e612dc43f85070a660f2c08b811b06320f241ff8089026e12dc44c849b071a218c70d8fdb11190ef62628bea826f1acc09b423b8a7a15f209bc1b900be2fac09b8871180d04de0fa805f186e11e4047806317f2063c089805501ea0ad42828e670a060c5461d867d184102261ff83c9063206e40c7811b0226045c09983f301b60324031805f004a005c11d8089077a1104276852d07fa2fe45f581f510e2301c09b82b501ea2eac05781e90a9e30ec23f85030f850ff608b83fd10c62184281849e87fb128c1e5c4a5112d04de01d853d02262fac0fa81370d821b2436b811d038630ec2a78bdc811321c41ff846107e608ec1e483190372017c1e5808917562e7425b87c487970ffc23083f304760f2418c81b9031e045c08d813301ae)) (q (ReplayFast.packedGroup 6 0xa2c52688630eda28a2232c2f513e6371c3d2875303ca29342328a410cc238340df8fd70aba298c39d89f31b8e1ebc38b834f132a0b8440c857f06d51db6185823f0546096406680a9046207ba39dcf811efe1a1a29fc17b095f008c532446585ea231c74d417b895e11940bd873b1f12198452d8a4b099a1db44f883571c3a38540df828b0a7d1db6232817b0cae363a29fcd2b204112be0bd8a3688cb297c0bdc73b02f614fc2328f89095e2a3452844af8f3e06fc7c0823f05460b4c7b7855d1fae1d543b68f750c76169a232c35706b20d6c17a8e9f1f122a3452889f5104e133432b8dc71eea1e9470687550ed640dc7ce85951f5a06fc7b88545143a0e345168a670846157425d846489331dbc257446587ca119431584989187401c338453f9f1214fc3cf8f81037e29545368f7f1ede15747eb8a270ea914fe5378f8914aa13345368d45143e14fc29788c88a7f0d5c0c7822113360bd417082e706820c347378d1882f728fc39d8f890cc227ac1ab817b1c3a38540df828b147628d446182210a7e19c2546ca8d0ce114fe3d287ad0efe34ac3b28f730a7e160a695c7530efe15142fe855d0c261a1a4f5ca3b203e27aa546cdcf20191cee39d8d2b0a6a2f1c5468d8f8cd61e943b5900d14b535d63b5900c9a571cec52f4a25837207ba39dc1e505ea14d45e38e0d037e34ac39d82f51c1a06fc6e387a50ed635d44cb8a249aeb40345284d2b9e561d543b6900d14d91cee4f7899713d9115639d8454986b0bec6c7887e8d270b84349900c94d734ac2a44a59815207ba519c76d0ec528ae2c4879c8bfb162c2fe4a278eda4032512d00d14892886817863893ef163432d86150b7b09942de4465838e024c25d8fd301461192410c48f0af9207e2488cf3089112ee25c84ba8f07073c809475786fe0efa3a3c7470ede3f5234dc58b0b4e3a6c3a887688b2b0e5c1de8c3b0b510ee61cb8d46876f0b5c3574023804607960e782f51c19008e0118a510046296c0f2802314d90796011882700461a6c17a8e9f076e16547068251037e3cec4cb904b1489008e1dc80230eae079451a475780460ee451b41e580461a6c1dc82f51d3e0edc0f2887d0b2a3fc45b08e0d04a216c40df8f3b20962d1c7b2875f1d3630c424d875716b6118c3c184232065079640d82f51d3e16547068251037e3cec82589971465008e34d80231496207c5298a551fe216c44c88819093612ac2318a15084630c461a8a4e80471a6c011882114ba297c7f882f51c1a16c40df89f71325008e34d82f51d3e0edc0f28ff11c1a008c012882b037e3c844cb8017103a205c7bd8fa683cb133434d82f51442008c41585171ae606fc00b8c95132e205c0f2881d0a5e288e1a0830c94431a6c17a8e9f076e165470682f5037e072c5108a6f1ba6266c82582e11e5629243ab875f0d2e12ac31a8a1f0c2a30c45344a21839606fc17a89970b62374c8258a47131e27de40c867109361e9423187531ff5265e32a8f768d371a6c52d869b077228dc34d8a4b0d36289c2128fa50d36297417a82571d3e0b9c41089930b2a0b848058a17132e30d452c49978cbe17ac3278d75070e111a463c1bf1c19218e26688628d373e9434d8a6b145a129c40c89968d373e94463869b144a129c40c89908d37231c7d283b90d3628841dc84a7131a206617087d88d37231c7d2869b13160bd474f82571032165417086710f4a1eac3a986970c6a18547068a2b037e411c74d8a228d370bd470681bf1f861a6c3aa48c794a60ee451e8a2f1f4a10944fb8ff9118d27de17a8bc720ba27da7fcc2f51d3e095c414859504423fe482a8a46a0bb383432b81bf1eea1d547e150559baa32d27d2ca5f14aa3e9453650518f3216027d2c3b9147e29bc17a8a31094e266c70682e1037e3f0c7d28756a097138c65a4e3d884638f27e6cfcd0c71411e3328dd50c9d408e2718dd2888b123c222500b8ce21f643d287ab0e8a1bdc1de83fb05114026271864e9ff7108c7b84ff185ea38340e582571d3e16542d983a31ba53fae72587208f331d943cc4637894e18da7c1c1b91f053f96247844299ab163c66a4dcd85ae09e20bdc17b1d6d218e2128dcd0eaa1d5c7ba878310c533561f28cd4904b195c41283bc9faf13342a24fc783d207b407e80b09f8713346e64fb78b1e3eda2cac5950b263cea7c4c5711fad3dee3258595068a3cec33e8bfa876f007c05483b719592de65bc84cd16a13dae0488097018e035480447d1802e1f427b2cb0516c22d2c5a384ab0ebd3d5678383449e433d5479d4e9f812600a46b94e1b821638da1dcce1b07720e941d982f502aa0c3477582511e42323479d4e29829a38a47fd81ec8ebf3a6c2af875e9c370bd40aa830d09fa3bac26e84df09b6094412b8e0d006637dc74f8341198603246468531098a07bc70d80b09ba3374427e4f5581b20a8a7a7cec9068e3d2610581e886930d1c1a480951e0d3d1e049809506913cee7838033039635ca79ace1d0396387475b81c7030d3cce067857c9e57295474d8a489e433bac0f781e91ff6072c06480329e0f0c0418180329dd7024c79d4edd846207aa651ce03088a328c2944ec983d207b407e8230995b32b42354e9f85f60d5c3318e1d068a071c76482a31d3e092a764c35705f60d1475b80e105a631a428c857c951b195432b8a8c9d6f) (ReplayFast.packedGroup 6 0x36da637c28318dd43361418f58a19709fc13d83271c75432612582a09e8708441a18f42a18f1b1409f50c58496387a861c5c30c9d25ce00d8972a0bb084c0eb4e43842e062a5dace4320ba2ed2641c4770902320a4b9c02f077d106e083841a926f24dc487826512e5430612282cf04f142fe5ce8045019a396a85ec2c905d142ee764820903d13f5e0938fd6a173040c11850b7891a0e041f850b5801a004c73b50b389061882858c4370ab142be08f8188a15b0b5c13f50ab842a062a854c55f0b05429e23884b4a14b350c01981430619428e0aa8e2e9fcb19242aa855907123f92850c48f0881427e218846aa13b10fc2a9509b80a63dda7a9c5711ea5425614e82950045420610381d69db703e476d4ebd80ae3af2803c5cf1e491b36083805f04321b327bcc47906e60f4a77dc2031df5390e0cb81951911347e68f8d1b0a06333a6bec5910c1535c607880789acb165c7c24d5d8c8e19140e78f7911252fbe419882f0a5e1f3226bc11309ae142a44cc0f30b09225e1fb8da8912b1984032806109c215c42944891832606445f7480d81e203bc1b546198c322032446d0070cd5215e0d98340908f140c5f348378ed63eb23e2c2e119cd186630c8613112e424c44c461980c6019430c8c3f111a226444a8847106d186644c88971122194c33587ab0d2e1bdc00b88570192036417482e10f8a0a1400b82e11afa0194030805f00aa098c8408d5d180a338c6b88419191a104c30c8d6b1a36359407981f5032a00e472150818b7218d26bec06500c635f46b785b91a71225644b82e10192036417485a300c60c3c80f8895212a42042f68d38a12b01940318597186d211e28b8846a12719c41708fcea123176c651508f867e0c321a9c1fd06a53dce0c88f72a11b02ac2354bdb88122f6a5eac0e917a93f7e0188fde82bb01640ae456780b2159a320c05b0c81399e02c8e669cf716e47f98e7b04dd3dce0fa8f72a1170fec01c80769eb31bbc3518075000a09b25f3c19517ce0fe46fe878f0022000c7ac4fef81163fba844c0451c5938460288e1102b13f367e6866a934320644d0508782163a3a842c2cd1fd1420e0238084a0ff182c5dd85e89dbb024c0488edca0f3024404b846aa0ef1e047988462a0e30bf46bd502f9e0e00cc0a081cb09ca40ba837c0fb0161419e2c983a50b65070607581c0a0bb065c0c88bca8bb3176432741479e0e051a82ac4db09be1c220a3cdc5028e00ca823c2070e11410e01981cb069140be0ba8130a01319a48044da384ae368a7dcc1ef03d605148174c8b85e63ee25dbcc8b17ca41fc5db499589b2265281cc3a509ba13f260ec665183940be0498032991f323c1504edd818e034476e4f77812e3dda719c14b1c65408e10c8346a027072c0a281eca017052c1184ffb828a07340f64a45839a29127fcc4e120853fc616382cd0c153f5e10781869ca703747294fa7847e0a927d2c2f506193dfe107812703093dee10887089eef0dec0194f73822605aa7b8c2d1054d3d962fc82929e9f0e1c2204f3b86720cd410a81869d533aa46bd90229e6b0b5413d4f2b89260faa790c1c503d208240984eb78a063fba754c2f320853a7e21984629cdf13a40e68b691fca15625b4c5530aaa110c0e68df682f705ec5b48b4a9c7307242aa4147828e072c09881e9034a3d3a6d1cdd31a86368a6e7c66705fa193a6d8cd430c9d368e0a2830c9b3f0de46a14d8f8672360e095864e988336c46208db89af719a460e4d4b828a00ca6a1c2f705f200ca17ec2fd1a850c7e18f864e9a8b147c289864e9a870bfc0194d419a6a140c66c4c239ac6308c1418d429a6730142818bca9a57339c2818d6e99470b5c13d4bbd80b62ef2526ca4d1d9131d62518584844f072411381e8986b30646b082831a812fa633484e505fe193a5b3cd7b1b3e0d9c6994ad79a5230646778d831ac213546a04a8b83de07b4113870894cf19a471c4a65815611a2391c05d0e45298e0c18f9494c3132c56b4a5b894e35da091c123024a193a52bc0cf01be08c2528c22918e9293610681e8935b2b8c81689ac949708dc5f44a4589d21552520c2cd05d128fe2558b0915ed28ee33285e09473162c81c4817802e205a51bc1cf0ab128d61bc83ec8bf7162c2fd4a2d899a132c5b3476f872e1dba3a3c7470779209e1ad81c7068d1dbe1ca8afc895f13346a5417b899a134c5a34023904e008c0bd8a5683cb14a41f2853a82f70bd40bd81e50ede2f1c79a41e583ca05ec2578827004605541868e0d037e28b45268997148128b62968340895f12bc413c2f5104d11162228ca29453199432784b78b3212da513cda3006527ae0e78346904f209c52d8a8d13d528761d084fc93e7136427e852b13e3014c1df803104b127ae4138a5e932b199425f48c78932169a3b7c52d0edd209e0bd88271c1a06fc4ca8997118e2f1c2968a45203e27b24cac8271c1a073c4638bc714a214b47ee86550cae2a2a463c76f10c7055451145479faa10943b487510a8d209e536858b02aa38340e781bf061a008c2d387690ea2295474d8a490a5a13641a084fd0cd2014c781476f9d6e3cd426c85191d511db60c783408e77138c2cc8d6c8a7f0e5c67886b288cb138c7dc417b82f611940118a5688cb14fc0bd80231472008c530846506ae198c70e8e15178e30d40df81cf038e)))) (q (q (q (ReplayFast.packedGroup 6 0x45cc75280f101e645b46274ea5858a022c0f880df0d7e1ed438784ff0a06187c62b85b51d4945ee240848308ee11f462b8c5d18b6316420388d89ca339446275175832a312402c80cb01ba45d4078917985d2313a8bbc50307b145d61058c53058a083462e8483040e311c04581f101ba031435f870b0e1e317c8b9861f0b6a09fc800830f06a70d4c626517381be032c06e8ddd189e18c462d9171883213128b7c30f1c7d45b67948c5aa2d7003462683db0b6a40028b4cc5f173603bc62980dd047a2e7482f8ff518ae199c2e48c61058a120408c8c4704261a1a35ccea1188d046608c808b03e2037435c5167861e09e21aace9506aa3f8a8b2c5cf18bd458e24a83f0a2c308540c6511fa23e31328afc2b7058a313c630810d09163b2a8aec33f1d29406e0c7816903ea06e4624418984f200b40c44ee182123b8267ec5b519fa316c1678c4d0592313c16b8c6100b20ac407080cd1fee44ec3ad8e7d0c4217e462f8c590b9e315c1ec83db07e60dbc22ec45d098133f61678c4d011a0b2462782d718c2016415880f908ee18c480d433b98c218c423b80f90b6a0ac407084ff07ca0cec62280590402456c62582cf189a33f47fb515b8402016418a907d1d023a2c376800f04e141f6004800b20f9456616a911718950cee1f3833aa2af023411b906b05061aec5cd515585620b241658c4b18a608dc18a905b84e21b3c82d515398c21204241847d18ae317462c88bd0ae2380a8a8cdfb18bd0cbe0fa81f7188a0cbc629514f8a0645363428c5c9b0704a46c1514b831e06548a4c1851889451e27f85032251370e88e8dc3228b172462f51438a4a31728a0d13318b5103e2078c5ea27f003c13645c58b8a317a89ec05f020a038a89dc08d057a3a02768c2b50576313c7688c4ca2733f2c89bc47308e211dc62b8c5918c21e1c85b51359e1644ce2048c5ea26306947534fbb86fe3eea897cc51064a3112896c6310df9011e1fa8c55008e0fcc895d115010944a60c68c448d9b11fc3668c5ca24f082c183512586de3152891c0f300f10f261e48c5e9bd30fe41fa8b9b1bd23152397d117189608f407c875b0902017439785b520023fd462682d51fee314c1008c4504fa44861928c508e5f0fe4397417782ee0cda88fd0c1223b0c846284bb9811a2ee288dc30f0a9b313420ecfb3188d0cae02981f103f207dc0fa81f318ba314c6228c47091214640308093024e15f464886830a9a0cac6fa841ca1b709bc7348e5d0002436a6f1cde318bd44661418c5f1736445c6f18c5aa22f317c8898b9b0b8b1714628511583763142889c0f905860a0c1fc8baa8d9b11e42398c5918b6025c366445d88ba3152888c54f1c05393615a805b0e092fd6000800b1c991e1e2e38c5e8e5f11cc88887870e5e39f439f83d51db60db41b7844b17ea3152888c2b90c6211cc30f4bf597ea317a887cc8318a144368008c4ca217085477bcef71de706ac6284c8383e2320c6248eed0346049c0c58c4703fe3a3628c8c5c990707cc62381ab1efd1bf63428c60883b0dfc019441798be3bcc1f9841718aa103c20e8c57190616e41b78e8d0df93bce0829109010d1bf620b8c55020a0234161805b0b721ecc240836f061e01fc6248c510dfa069c629808707e610741ea8ef318b544260d38c50a20f16e41b7848107b517160dd8e048b7f17142df5105880a0ffa881c0a103dd429e717804f02b1146e28d85110c9d149e293864e998f3f4465c4451a14e331c2288c5aa14f114c2268c588e8303cc3a090a6a20306540b650ff892a42442ed803107e11a6634c8b8ea1d7023487550fd80a60f0a853c44d214d05c60b8813083a7074c3cf4c6f869608441a24bad98f231bc5d6490f915a08844874ca599562f141418ca483af04b40eb50fb87f20fd461550f98376021a87bc047010543d626c8d6ca1e7052c77550f1894e1612877c3b320f143b60488095055d43ae15e8e668c23025c04a8610a1d3191c32585dea04f11e481350e79ed60ea483c50d189f60f02779c72921a13b5604a80931de51ec63d88ed517bd239e32f859711cd41763c08f3108d1368632f8da09eab00bc273855920ba154a1a4c34905323d521a4c03303aa0d22872c3a1086611aa871c095012e3c4a870cfa5009e196a86fc54f1bd54376009826ca1b71a7403a50d981e6422a659c23f213528ee333833c91f328ec65983e50be922f62cb860a8cb70a6c14f82588b7b196c2de47db8b2e18ee311860a89331f6c47b88bd11f62a3447c82e10fb623dc2da84990b52169c31d866b0f561bdc34b8289050a18d431c80f321160b0c23b869d0e5e18822a5c3870a96112286ac12300653c163b585a69d273e743fd48e78c46177a00ec01d1e0902ce2fa8da88093012405948d98a2a37ca3edc8bd11f623e43ed858f0cbe19c43d586f70d2e0b84142863504b63a4a3edc8d90c321f6c2f590d511ce435e26e84df1ba54356276853a91b3163c32f864f05ea2362838d0710065421624b9084974f10dc5d350238426408a869c65f0c4617825e8c05700b201745e8506f80ae03c415980c4a0cb19542af8e16a07f0dc4214906507310106020906e9f47012c7d14fd99fb240fa80cc4d3203133ee67d834a9a1302340458d08975712045d550d183ee03dc35f50cf85a60a9a6dbc48707dd35466a88dad0b72) (ReplayFast.packedGroup 6 0x9c1588269227a2e6c1608c5300422f646248ed118b60aec62682c318c2030c05c802f005a0a9c301836105fe35ec34287590c4631740959163188a211c62b426998960b0c63082bb189a0ad462782b1005a189c1344ed185863184038848b1da11d6634086030c9d15b63ac856c9fdb12443008feca17b0814641832318a5416e2258dd8848f416c12382490a35416e0188f6586a60fb2756c4091e153a862f68c5e9d1f0b0c28185b920b5393e23b848108fa316c62b8c59012e1e5a6b8cc49189e2f3e6288321026f0d9c62940118402016407b8195179e04dc34e86a10e3e1b24880816909fe00240088af718c243fc62b84730f1644ec2da910c826f03dc8458c5506fe01dc1f983f918ae317c09b85cf0a360fb25e7c20100b203dc0008007000605a43698e6d1ffa1ca42da878b18ae176c6308af788ee0b1474048bb98a607dc624810918a6080462281f7189201c40d182308f870a0c6b8471d831e08c235cc0f70936316422884710965190616c86aa8ab70b3474742bf834a3a2210cc5f90c41083615f8f6483e342f46254189a2ca312a0bcc68518a5021e72486e480e343e40bc83f3223a316c07b808718ae01c462580df07f6315462f8f251ece2e842da85c709fe147462e8c61188a447c0c482c322b63fbc6298211188d05e688e8c5b01ee021c62b8071189605e423b847508e2318462e8c59042e0864109820d070231146298c4718920c540f88b9b032a3a846fe8c5f0d4644148458c5483e3447462d817908e2316423a8c5d010e315c20688d882f305e45cd9115228a05e60bc8c49223a316c07b8071189607c404580010012311c1078211188a314c0ca87c31e9507c662f808718ae07c463085c7081617ca0f8d11d18b603dc0438c5700e2312c02d81f101be06241618e810d42422c03b8c5500060de420283e909fe39ac131c51d188905e688e8c5b01ee05e40388c4b03e20f24104820704162e6c6228c471f7e314c04582c1062a1ad473382830312313c5e78c6081ef03cc07b88ba82f316d40438c5704c62e6c2078178895b08fc134c2a9054505e61e48c49010e315c88e8c5b00e2312c06f80cb07d60fbc3c0801f06f20e0c27f8c5908ce02040478fd1031e05e4622864118a6084410c8c470ab631742a08af684c716d40438c57223a316c0388c4b00b607c406f8263095a0fac3c0836d06f2316462a808f1fa200e4740871d0732317c2d185f484c701c462582c104d2098c6298ead1c9e1ae23dacc550e173c9462f44ad810e315c1a9c40b18bd021e88e8c5b00e2312c02d81f108e61ed46228215041e085c1048c53188e317462482c1011615fc07b8e81018a1d9c73e870b0e7e021c5cd83f9096612b48b48c6122da16d462f841318aa00e42288ebd0dce09941a9516d87aa0dbc62f841318a945a688e8c5b010e2e6c1fc80711896016c3da8c450412312407b8473041e311c04581f1042a314c1608e810d4239f40c485b900ee001c1ea44ad80e2312c3da8c45042a314c16081f1041e311c045911d18b6082462480f700b6021c5cd83f908e63a0473e916907aa0dbc62f84ad18a945a62da85f318bd449601c8c54810f1ed462290dd0352021a3dad11d18b611cc0388c4b03e21ed462480f7224a140c62e82190426314c6238fbf05820c540458e67031e06548a2cb9b21ba021e0658086a24b447462d87b5189211cc07b8be721f32e6c0658c5f083e43e462847b5a23a316c239807118960f24103820d04162e6c6238c5d18a603cc28187b4a23f11fc62b848308f6318462c838107fd447662f80df019645c2848c4070989393e727807a9d5b082c10a8c49032a311272fc24b054d39462cb86050bc1243607a80f1117731241e48b9a8d73082c10a821118921ae46224071a12217140384355a23a314a08cc5cf04f501c672f8c61188a2e6c0c483551892082c629820d18ba081c62380711d5a318424182c5023203c472840719892082c103807101be037406b80d1048e09141a688bb14a224321aac35518c2397e11e8eac86ab2e6c0ca80ef03e245ec8b78e5f0002000c73382b9057e45a462783551899397e0ca807122de03bc0f88e5f00ea00247ff4e5f8312015c03881f101de45bc72f8e63188e0b141088c52a213442472d407180e23114848c0dd18a20c945ce407181ba38fc18785c5173601c40c4819500e631846248207041a08f47fa8fbf18ba42442da8c571df6140c23f86d30e520f6286ec41f18bd05b62408c6080e303747fa8c5f1736015c0f880dd0b6a17242e785cd18c2315c2408071188a0854107820918a6311c62482c5011603bc7ad86b718aa39e40b68279218208d45e98c4c82db035c0688275065a05f47dd407198be172463085cf18ae12045cd8e3f00e2317410c820d22d23122038cc570a0631842da81f1061e05b4369872922ee0f6c038800d0022399c16282bf223e314a756c0dd1d4b451413d418983123a94624418998be063c06e8195188a31447568c4b064a09fc0c482790b9a144c71d4ead81be063c8bd8c5f032a31148b68c5701de07c402b821518a60b141078c4701163a043768e7d1d5a437427f853907e6104c89283d4a1bb2f741ed807321b945b6205851d0a713ab62da85b91d5a315a752d17b18be015c06e8209040e08341058c45188e317462991751896)) (q (ReplayFast.packedGroup 6 0xbc038842718ae16e4734830f1ded109e29283f107d216d4188c3f30d6909a607082d1189a08dc044826918ad031604080e1019a049c623812b025202e40178021004e02dc0ff81f303fa31746248c531bda0f245ec82d518c22e6c6278c4b050609a462b8bab22260fcc2628c5a8103049c623812b025200bc040831118ae03140ff8c5d04d314942b640c5804e0084038808101c603146248fcb084e31847708c4f0c6211dc30080e504d2312c0938c4701163932062c31118ae150462c842718c209a401780c5090611dc38085dd18ba316c2cb85251d5a434a062c127188e07cc33f854118b2109c6308027004201c404080e301ca09a4625805b011602e4088802f018a1af436e875b0bb119fe1888c570a8231642da851d216d0c462a08c59084e31843008027004201c404080e301ca0c4462982691896016c0938c47011604ac05c802f0b72120434a8c4903e61af433f875b0dde17dc3104541884e31843008027004201c404080e301ca0c4462982691896016c0938c47011602e4088847d0a82315c2dc8695189207cc062867f0dba2f7c62e469581ca0f247e58de917562e6a2a0c081025604a401785410adb0fc432f864f0b82317a2a0c42718c211f4013802100e2020407180e504d2312c02d8127188e022c09480b909fe382462e81ff0a8215b4062467f811639a4187910a8653316423d83288c0302040958129005e317c3008c57081637ea300c027004201c404080e301ca0c4462982691896016c0938c47011602e4088802f084e31842dc91190902313c89e8bd9021a2e6c6248c5b03e6031435e86950dba1d6c62c85d9838614f431085f70891109e0178127025204ac0408027004201c407182691896317c2df842701ca0c44629805b188e022c05c81110d02193c3428c5d03fe031436e8bdf18b218043774329818a1b745ef4081810201c407b8c5b06522e6c07782bf857e3122194c0f702e7378c62d40818622314c0408c510646320a040c46f019e09a4625805b024e311c04580b90036031435e8e810dba392473e832918c205cc246848518ae316c2dc80810026022488c9178810311bc06783d50f160fcc5cd81a9010105ce0938c47011602e423782691896016c06286dd065231847408e7d019e0c446298111003631645ef8c5d0926122462b8c5b0b720dcc75f83d517360fcc885817301010ca6088867e8623049c623811106220ca436e85d90cff125c248875d18b91766188812b0252030c01783110dc20c5c0938c4704d2312c02d81290256109c1a78111005a17642b48beb1899176602d85f70cfe193c30185d88dc30c4418b8127188e09a4625802f025204ac21383290dba044462e86e10ebb2f7c62c46e1988e1b84377c55508911b8602d85f70c0a17665258c4c884f109c62e847f08f6315c62c8527a2c63fb4293442786ea315c213847918b10dd6292916286530c4418b8127188e07f41348c4b00b6022c0958129017200bc062837518ba0ca4239847118ae31642928f3f216d0ca6017812902560c440938c4703fa022c05c82691896016c18b80c5004e0084038846f01c60dd462e86ef069e00b462d86e9020e313c5cd82830652315c23c8c59084e16d45d98c4d0c0a15a2213c62f06ef180433f864e86eb11d423f8c5706533cfc8a09060862f0084013807101ca03dc071848b18b50c460938c4703fa0d3c1348c4b025202e40888021004e00b40388c610622039407b80e318b6121c244848518ae317462c85b90a820c5c3c4873521661edc2fb856918990c5e07b8c5b091231742428c590a821b740e1431198c2049c62381fd04d2312c02d808b01721b8438086bd1d02392473e832909fe05d428e8c570b72441c5ee83db18aa0fcc009837706ea39dc13883170622420c3488b9b0f4601cc33589048653049c623808b017207f41348c4b00b61c0435f87370d7a1d6c017832918ba17642dc8c5718be42dc1f68ead18b2101462d8541084e31522ecc0b9216617dc2ec43298e0200bc7938c5718a20ca40d58e42865309a462585b900b6049c623808b017207f435e8e49069e04ac094801b005a0c3c19486e51cd2193c626911920d2313c2c8865b1fc51c0609481270906120423e8c5d18ae316470490b68dc3197c37045d9824e311c0fe834f04d2312c02d8129005a15a462682370bb22f4a370cc61024e311c0fe834f04d2312c02d808b025604a405c8111005e00b432785970ad2313411b85d9052617e462c85dd018a1b740e1853d1be21a1a2eec129024e00bc010802700e211bc24184770902110c62e8c5b18ae12ec7048f0a8bb3022c05c81110e0239e436e86b70386120423e853d18ae380c62c4569868e0a9a134d12104d110b62ea85dd0c9d10ae2e18c5e86ab00b413d42c5805e00b45e485db0c020bfc6bd916284d300b413c40b981720ac40168279017209a463082c506a9011e1fc8047173509a605c82b1005a3a9205fc5d30bb102e6017801b0042009c62582c1056a0aec6298c4f189a02e47838343017e1aa2061c5bf18bd02fe62582c118a60b0c630914d18960aec62682c318c2181462c85f70582314c05c8343188e0ad4627802704d200845ec8c491da2316c06180bf022215fc2a08bdf0dc21cdc3ae842d085615a41b98fd10eb313fc7b38c568173312c15a8c4f00e2) (ReplayFast.packedGroup 6 0xb14188835505aa06246294355858a0d52188c0bb18ae0084013802d00e2120423f847318c2317462d82d7210e1ba46b88280858b0b1407b890d18b6313c1648f28858b317c2e48c610176315c240826980de311404581fb022202e402c8e58831301bc622808b03f6044405c80590d6e1b6478d40c5825a04bc21640bb83122e6c16285b5018a0c3c0378c45017200bc010802704d2312c18a8c53017602dc10181f503f6057c62e8c49188e124c096812f1f662f646268c4f046e0a0c1368e5d0d3a15b403d40bb80de3114062826918960c546298189173602ec16285b5061e016405c802f003600840138071081e0c44627879718b60d8407b865f1e0e317c2e085c70c9e31840978c4701161af43ad86210bee1aa2188c2c5083a17442eb84950172243405d85b503122e6c1418bb9189a01bc62280c5062a314c207830f005e006c0108027005a01c41b08fb3183e311c1f4808b0621107605c890d01760b142da818917360a0c5dc8c4d00de3114062831518a6103c1878c5f096a3934045841c896b0b142e585c118c20314187802f00360084013802d00e218c462d8ead183e0d82207c2cb05a2313c626890d05062ee2134d16505890626207801b225502ee05d85c5173502ee23782c5018a0c3c0378c45005e006c0108027005a01c40c480bb032a45ec6248c611792175c2e88c4b062a314c16c80e306c2307c89c4189858a03140378c4518be173c2e38c4b18c20c54141847718a6313c7ab8c5a817709a405d80c108de0b142da806f188a02e4088802f00f60fcc1f484ff02d637f47ac818884d311bc062806f188a12d462d847108ee11d462c8c6118ba09a46258527862a05e225ac02f08de0444060806f188a1a74364816b09fe44cc1f4448398a63f04626442780de3114010802700e23c640868c531d960c546254417807203dc3a084b518b2112c82942c5805e0b141a983ea858b0314187806f188a02e4088846f092612342438c5d18b2316c101808f01ee314416283758eda39aa162c48718b603dc0378c4500b211bc2498c5d040602e42468c59011e1d9c34e80c5005e13fc0b183ed0806103462a908b173503160378c450172044401780c508de124c246848718ba316462d8203011e03dc74584ff1eca03142498c5d00de31142378203090e316c07b81110172123462c808f1d1613fc733818f07c614e2062c01b06a60b1462d80c519362e6a062c0c5189e0b1462d802f06a60fa427284ff07d601bc622811100e2145462e820302de37f41ba83cd831e06547448c4886eb24342da806f188a02e48668c4b085a176c0968c61188e120c7f740c5858a316c017835307d60fa4010802700e20314086855b1d9a454a162c02f06a60fa4162834d8a2a3172162c0f7005e0d4c1f585b507d2139427f806f188a02e4088820308ea3a2c045907d188e312c096842c84d301bc016847708ea318462e8bc9058a0bfc888854b026101e6134807886530a0c3e18269800a09aa062c06f188a016405c8111005e09a416482cb058e312c6298c4d040202340628e8101ee316c89983e907d613fc2da904f057f1b3c372426980de311405c8111005e0084013807101c644f40728109173631240ca81f502d2399c6fe808b00021a8c6238077025a04bc2b6418b859200b48b340c59cda1bb40b78ee90dc9030e745830f04f9020636f8703046e2f4a037c0b9022200bc09381290256311c0458081018a01bc63082cd05ae313c625890d00b6030c0c58c5706ea31742938328831702040378c6105ae312c1698c4d046e049c62382d918a60314088818b03861b7c3818bd28317006c04080cd00de318416b8c4b059a313c13482d3189a062c6288237017209b415f8b9b00b624340628127188e022c29e834d0d3e1adc23c8473079a316462d87c31bae44921a6c08100de318416c82d318a6313416b8c4b046e39e45e942bf834e396a134c28322122e6a0c5c08100de318416b8c4b00b6049c62382d3189a08dc1668c4f121a0314070808b0172044401786eb0dda39e436c8e810526070c23c85f704d1030e0378c61025604a4061406f818a02040938c47011604ac09480b90316313c16382c9189a312c213806f082e2e6c62f82bf1bf2315a15fcc4b00b601c424086b701ee03bc15f8c5a80df109c37580810316313c1648c4b00b6049c62382cb058e313411b8129069a031404580b90e021adc2ec8c570b72022420b8c51173603bc0378c49034623722ecc0810316313c09382cb0252184c070802f07e238247b74427824e311c040818b189e0b1c62682c9189608dc06280e1017204440178e790db20a4c0e185f70bf209a629e844918b1062e0c58c4b005a04a40958c5f18a20c9413e85cd2185062e04080cd0036062c14191191736315c3cd8c5e83172434040826918ba120c0c58b9b02e6315c066840f0d7505ce88b81728317031402d8127188e022c05c8e811cfa1af47248071084e315c2dc80891cd2004c002830f07b6398c27f818f0315109e0628127188e022c05c808101c204ac094802f084e15b61f99150884f1ad475e85b500721ed2134c02f04d211dc2408c5b18ae149489a426980b624340628081024e311c045812b025202e401786bd1c9209a4629842717360f242a0c3671891109e0628127188e022c05c808101c2))) (q (q (ReplayFast.packedGroup 6 0x311402c81110036097c346806906222e6a198c06f188a02e40888e67031e016474086ed1cfa030c62580bb18ae39a4138801318be0f5403983179c0a2e6a162c18b0186312c05a8c5d0102311c05d8c5700de311402c80b9022200842dc82bf1d02399c7348e7d0dda063c88c8271189e004c77283d518b60fe47038b9a857f02ec62b80c3189616e430980b518ba0204623802f011a023c22b8c4d18b2123c2a784490c0e30da0c5c0c3189602d462e8081188e02ec62b802f01c2062c046808f189a3164169854f0892318430385b9186e115a0c5c18b189e03340618c4b00de311402c80b90222006c7408e670dda063c15f8c6105a6313472282831cb62e6a15fc0bb18ae02e42dc911904dd062e0618c4b0176315c0378c4500b202e416682c718c231342dc808d1c8e1b92061c18b018602d462e82cf189a0b5c630808d01720b24627890d00de311402c82d518a6080435f8737050203840388ef919f9030e05a8c5d03160b3c62682d718c2023405c82c9189e24340378c4500b20b5462982010d7e1cdc14080e1022200b40388ef901850a060408c470176315c29e854f0f6e3162134c20102f1062e0408c47025e00bc00d8021004e00b413c827b0856373a0c4c48f21bd046e010802700e2039407b80e30912316a05ac02d016a312c08d82d522ce02d4625811b05aa01bc62282030176315c2818081188e04bc09680b9022200b477d86d30e520624745808d011e00346268c5907b60d0c2da8c030502181c198864e831300b40c5411b816a312c0168c53023606244868c4f0592062e16285b504f5062662981890176315c088806f188a046c77d86d30e5239b405a8c4b0406140c0408c47025a016405c802d1d1644ec0068c4d07b60b3c2da82810cc60cda0c4c0bb18ae04440378c4502363bec36987291cda02d462582030a06016405c81891d1644ec8b541898102311c097890d189e0b2486585b50589046e05a8c4b0316313c486830f00de311410180bb18ae140c016827d19fa09e205ac06f188a046c18a80b518a5046e08d8c4f0176315c0c48c610b720afc0378c450406140c05c8111058a41f474540b5816a312408d8c4f0176315c0c48c610b720afc0408c4700de311405c8111061e31447d98c4d011a09a407786ab173509a6101850306e902d608d8c4f0176315c0c48c610b720afc0378c450406140c0408c47017201c4134808d016a41f4626915b061e314c1a1836084d3046c62780bb18ae062463085b904d20afe05d8c5700de311408882c7059631346298315057e3bea134c06f188a09a407b82c518b60c547ab8c5284d302ec62b811b189e01bc62282030a0602e408880711cd6063c18341898236313c0378c45040602ec62b85030102311c05c811100e20b3418b81731cd63a2c0c4818f061e0c546248c5302120d840e5822a82e70204623802f005a02340478c4d02e631620c4c11b189e0b3418b806f188a080c05d8c570a0602e40888e6b1d16065418a8b9b0c82314a08dc06f188a080c05d8c570a0602e4088801b121a046c5cd83c9189209a463081891cd60d560c78311a1ba02120c4c02d011a023c6268c59031218148674269921a01bc62282030176315c28180b9047716e488c8088831302046238343026d046e486806f188a080c05d8c570a06020462380b9005e00b414180890b72318408d808d011e313462c82d302e7124430282a703aa112208dc06f188a02e41018c510176315c28181111cd63a2c0c78bb081133db485a83da810302040448c610236312c0378c4503f6022c05d8c5701720444010802700e20b3418b817301c644f4084810d1736312462d819508e63adc733852718b905ce0448c6100de31140fd808b0176315c02c80b908de124424b848b0d7e316462e8c5b0e520dcc281804707a502060378c450236312c040831518a6022433d8c608103313c040811b189602ec62b806f188a0084013807102e6314c0c4846f08e61b340718fcb17361e346244189989e05cc629890d011231840378c4503f6022c05d8c57017204448a78e8a82e70204486811b189609a405d8c5700de3114010802700e211bc23980e318b6041c7e58b9b09aa3122040c90d0112318408d8c4b00de31140fd80bb18ae044401780e105b20b4c6298c4d010206240e184790a7a316431484488113046c625806f188a07ec05d8c57017216e424080890476313c486817306222e6c18a840f18a508ee04480e10176315c08d8c4b0b7201bc62281fb022201c416382cb189a314c11b9155062a3a3c27f87b318ba1bac36c823b0385022605d8c570236312c2dc806f188a0444010802700e2022407280f701c6316c244848518ba1ec462c40898176315c240811b189616e40378c4503f6022c02c80b90d7a1afc724872906220d54627911902e602245cd8013000a0f6c0b18e6286ab01bc622811b189602ec62b848103f602e404580590d7e1ca435e875b0d6e1b642dc8111005e18840e185f70a7a1aac5cd82e91e52033c62d84491d7e3162188c0bb18ae12040378c4503f602e404580590d7e1ca435e8e490236312c2dc81111cce39a413891190026313c1ea83f300e6377c5cd42c58176315c0378c4502220084013807101ca03dc0718c5b0912121462e8be118b1046e01682c50622243408d8c4e8623) (ReplayFast.packedGroup 6 0x3dc62582c9010d03de1348c5b189e07c40328071041a03dc23b847118c23164166809701c503de62780f71482318207bcc4f03120afc62682bb04d2316c07b85c51736015c163808d1d021bb4372830f041a31440f88065004201c410c8c59012e038c1658c53062a40146224219989e062415f8c4d057609a462d80f70b8a2e6c02b82c7011a1afc3878218858f314462788bb05960ba2106c2bf189a08dc15d85c5173631441348c5b01ee313c0f8805708de124c246849518ba3164630820d058b42f41018c44841b023435e870304190afe6068c4e84d309a462742bd84aa17d213fc4110cb107c60f8826998be09a48b841f184d207c413f8c4c85030c3c8878c4483e30a0462c8c5718b607c40c485c517363afc3908e79046e29041068c608503315c62d84730b8a2e6c1fc80f704d2062402b802100e2025c7658c4b04fe31341748a4118a20b2c6308c53117644ec73e86ed07b21ecc27f830f062a44a213fc07110e23b32134c0e105d1098e1fc9122848f126c1fd84510e820dc489186150d3a1c6421441898312312c2da8c5f148231842dc8c5706a61e041238c5b17b610042354247981a091a12fd14b1891091e07b8c5f148231840c48c4b0b72315c2da83530f02316423e808f058617145cd8c4d046e062c62a837907da3cac62e820d0e064164131418b8bf2126c23e803907f6114481f85a30bdd06262da8ffc82f3063c0c240c39c7609ea05bc51d18ad01e623983f51d85011e62b8c4b056a017407b846f019e0084038911718c2124424b8c5918ba023c1b98047016e1af43b38e811c921a7473e8c5f07a6451c18780791e822e6a05bc02100e207e41018c49188a0f2405b8b9b1ef21c9c3948e490d4e01ec03c818f018505ce0fc8c48803303dc16a82cf05ae314c6268c610402023457b401198a22f3c62782c9057a02340b3832f01de0c3c0318071064a00446228c5b0032304c8758fbf01263b943cb8d1280330434164807108de393c765801918c1059e0ca912e826f2fb462e411b98a20046187832506420c9c18e8c450022314a061c30f030902ee14182b5121a015c2da8bf50ece11dc62f85c718c102e60d58187030a144c28f831e810302ec0838b9b0172313c62f8c510186046c6258283056a243409b85b50b8e315c20c85f501021a2c1fb85b118a90206010808118ba00a47978c44826f3aac62f411b819a17246b8827e817702ec62f40c3821602ee245917081730b3479440b7804201c427f80b5834a061a043c5cf048e09ea040c47f18ae102488f406f821a156a014cc49173600a40378871189d00a600c807101020b343744019804200a400c802b012e316462f847918ae171c204906280df018c0378c4a810331246278685026d01be26a8178804300bc05d8c570102311c096812f004211bc240847f08f2318462e8c590a9e0ddc22440218102311c0378c4501720444010802700e202d462e8167010e02dc6308173092e038c0618c5b1f963b940838c49189e2e6c0ca85048187030c0c48c48818702ec62b8de9016e318405a8c5d01860f245cd806f188a02e402c8167010e046c0b982691e01030e05b8c610186312c05a8c5d0042009c0c48c49079242145cd8283189d062604380b718c205cc05a8c5d0236059c05d8c5700de311405c8111003607d45f38e6b06aa2e6a05bc0b518ba021c08d81670102311c05d8c5700de311405c8111003600840138071016e313c7728c5b031231240fa8be7173644f4082848f1cb631640c7808f1cd5062604380b71bba313a05bc0bb18ae030c62585b9016a3174043811b02ce01bc62280b90042009c88c808903ea31241e48f611736444c62d408782ce030c62580bb18ae01bc62280b90312021c0c58c610b72456c62982cb05a2313c626911922b22ecc62d86f30e523fcc8838c591bae3152043c0e102ce030c62580b518ba02ec62b806f188a044405b80f7121a316c6278427059a0b1c0b78c61189a1b442dc80868317059c0618c4b00de311405c811105b20b4c6298c4d04020c5476c418982ce030c62580b518ba0204623806f188a02e4088854f18b2023c0c4818b18c20b6462982011d89062e0c48081188e02d462e854f18b214f40b380c3189602ec62b806f188a02e42dc915b1d9e314c2fc82d1189906260708167016a31740378c45022202dc07b890d18b6313c21382cd058e05bc6308c4d0d961cc414041678186312c05a8c5d0176315c03884ff02ce03dc486811b18b6313c0708427059a0b1c2be8c61189a16e43728cc50501059e05d8c5700de311427f80c3189602d462e8081188e04440108027031607d410081671892314c1e48685173606246308c590b720dcc12f8f6118b6444c3c58c4f0e4a3fa46fe8a572036314212fc0cd01c237ac0e68bf88317030c62580bb18ae062c629825f05960b4416c8c4f189a318404682370b724464835425f84be05cc15f8c6084bf01bc62280c31896097c187818b18a602ec62b80b518ba0204623805901721adc73c82c5062209747d9828d18990c460618c4b0102311c05c8bb91f663132162c5b90df9097e0c58c53016a317416286fc831702ec62b806f188a030c62580590172044418a818b058a31840b98e810d6e399c35086ed031e0cc41e783d118be097c03c831684bf063c0618c4b00de)) (q (ReplayFast.packedGroup 6 0x1a74047800b0b6a397462c8781216e09ac246830f1f82314c18a8c450a5e0612060c15f189a02540408c5b008e006462b806501ee004462582b50b8a2e6c141890d00ae01c41bc80c11d02023c62c848d1f82038c62982d302f216d419d8bf507e637ca0bcc01918ae023c62c848d0e1503060af8c4d012a020462d801918ae019407b8071018205e41f58fc101c60fa462982d3067505e607b801118960ad448685c51736015c023801918ae123462c808f0506020462d849518c218c4382415f8102316c023801918ae03dc0088c4b056a17145cd8283121a015c0468bb91fee3a042da875b0d4202ec62a837901821e048308c5918c217e4318861c818317145cd80f70022312c141808118b61a8405d8c550032100c62b40bb80720fec89140818102006462b848700ca17145cd80f70022312c141890d00e203040bc823b1f82313413385b50802315401c80bb0e661a84376807502be391205dc0c10032315c24382670b6a0fac1b680bb18b23184038806502f208ec7e08c4d0bf2011c214844b0981099e05d8c5918c2006462b848700e20194060817904763f0462685f90022312c11b80f7056a17145cd828317661bac73c829282f302ec62c808f0032315c243804700ca03dc0088c4b056a17145cd8283121a01c41338bb902f2120a133c0f70022312c15a890d0176316404785c51736015c023801918ae0a0c06080710b6a10046db8c550072147473183cd188905e602380f70022312c15a85c517360a0c4868057004201c473b8e69000a0c3c18a8e6302f2311211dcc53040a07dc62e8eef1891030600c82668177006462b80bb002216d460080110032315c07b80c118a60e04243804718960ad44868df31c0213fc8ad8c450a4a1a1a060c01918ae0e04243804700ca03dc0088c4b121a01c47e08c4d18be102475687810b6a455c28e88d9188a080c62e40bba2661e02023c46f0032315c0238c5d08ea424462d4047a2f6318400c8c571742145462a804718b6101c3c38fe6808f17145cd80390182006462b80f70022312c141847107f6448c62c869d017642da00cc02100e200640608047047613fc0b0cef3030d0066010807104d200641878161188a06340c28519034a05cc62e416184d201c40fa8c49213231420afc30f004201c40c7815f22910066134801918b617145cd80f7121a004462582b50506062c0408c610d160fdc62a8c5f04e6021c73d8c59090a09fa043c18f004201c427f8161010d09ce0088c4b0032316c0c585c5173603dc14182b504de397434e86f30e5209a4486868b07ee31541f9802100e201d4003832b07b6312427f80b5188a080c7778c5c84d30044625801918b6062c07b82b50b8a2e6c141890d004201c4023823b09fe06340c3830f031e436a0c5c5b9031508ee11d847908fe31641348c5c8477006462d80f70022312c15a890d0476062a134c01918b612242e28b9b04d20fcc1fb845c84d3006462d80f70022312c15a85c517360a0c4868bab0315011e00c8c5b008e062e0408c60808f17145cd80f70022312c622801918b60ad4141890d1756120411d83f30a06378462e4019878e03dc0088c4b056a17145cd8283121a01c4889804707f211cc6308019189a025416980e300c231140c587bd0433015c3b38e811d7a3c0434e86ed000a01ec0b1826a8317080410c8c528033004462585c5173603dc141911318c20f1c023801918a60b640c58219188a3c8c0498c4703fe453210cc2032299062e0088c4b046e023423985c517360fe407b82b50506243402b802100e21d9c7408f010d3a1bb427f807b04d6063c0b18086803300446258237011a11cc2e28b9b07f203dc15a8283121a015c010807100321d9c7408f010d3a1bb427f807b04d6063c18a8087830e311200cc4730b8a2e6c1fc80f70022312c15a8283121a00840388201188a006413586f31cba1a743e1807b000e063c0c384ff1e6d00661008280802303dc2e28b9b010e0ac416b8c610432316c23b86310032315c39780110b6a187a008cc5f002217ca00cc0110432316c04382cf189a0b5c63080e10b8a2e6c62f90070b9e31543c0818b18b10046043823d01a6018c0108c5f18a2102c62b801104d21734106401198aa17145cd8c5118be021c1678c4d05aa314c10c8c5b00e20dbc00c87f50022426462440198b8a2e6c02b802100e216d42e1878b017239f400c8c448433086420c8c5e84cf44cc62b421998be086462b85cf1da63cc41c287f520122044628421984ce08642d885f084d3018c0108c51047a1fd4193820c84cf08643fa85c51736021c1678c4d05aa314c0088c4904ce314210cc08705ae31841678c4d011a0b5462982b101c2034c03180f70b9a170c139826918b209fc62a836f043109a66308c4d011a0dcc10cc5b5090224342e28b9b00ae00840388c51041a31541fb83d51cfa02e47408201188908361828fba810f018c07b890d0b8a2e6c02b8071010e316c7388c59011e083462b847906e6317c0408c5118c23fd47308b9d064a0c7419382b90b6a170c6298c450c9e08047408e7d07aa0f6c1f983f709fe425c62a420d810e316c0318071090e038c0158c5f0b9e102479841f1834a06120c4c2c518a1021e62f80f70b8a2e6c0438c5708e63fd42da85c918c20ae4318872f0c3d03de6278c5f03e2) (ReplayFast.packedGroup 6 0xe410181f518ba31247e580470d3a1a9c72e874300d6315c88986fc80d700440068c4503ea31247e5820318ba07ec62380070002033c06480c70b8a2e6c0108f6300d601ec62a912d082d01ee0298379006608d46fa826d0a4616d477a406b8022003462281f518923f2c1018c5d0b8a2e6c1fd8ba118a9011e008800d188a07d46248fcb0406317407285c51736422c03d8c551bd22e8462b40398026313c003800d188a004407280cf0b8a2e6c02b87671d02398c5de869d0dda001427f807b04da0fcc1e785b507de315a00cc00d188a004407285c51736023404580bd189a311c3c286f08027001c000800d188a004407285c51736042462481f50de20c3c009808d01161532009c00d188a00440848c4903ea043462d80e5019e17145cd80570ece398c34e8003007201ec7358c5507f21d62003c001001a311400880e5019e17145cd80570506313c62f8c51021a042462d8c49032a07d400c87671d021a7473e908b0026315400380031cce39ac13284ff0f16315c1bc8f08803300346228011021231240fa85c517360654046808b22360062009c01101ca033c06480c70b8a2e6c010908b00ee31541fc85b100a6315c75c8f251ece0de4296834105fa2652000c00d188a004407280cf0b8a2e6c02b8c5304020004627810d0212316c624819501ee312c18a804718bd000600985c51736000414180b7047a312a000c01101ca17145cd8057001a3114629820100023a043768e6d0ece1a7400980cf0112315407b8c4b062a32f473483290182024c2da806b001e098c8278c5709fe3bd208cc0cd04f103de0098011019a2e72044c5c5173600e404440018026314c0068c45002203340648021011a023c000800b189a316411f909b18aa02dc044869d1cba03045ce8c4a81830c5413540b7802203342e28b9b050609e46254089802203942e28b9b004201c405d80751f96097a009cc5300220324010801318960224046808f189a316412280b72136315205bc08900120004187800d188a080400880e50b8a2e6c05b8c4f021a042462d8c4907f606547ff8076816f02240458c47011e31640468c4d002202dc7e58540816f030438f8c5f048a00440669001023202da060c5c517360fec00880cf0e7e317c8008c510b92170c333831d18c2193c76d855108963d3a044c00d188a080400880e5019a17145cd80571d0239f4049808918aa317c82f8ff5016f315c2da80788127004462d8fcb021a31241b38c4e8113004406480c70042314418e8327010308f47dd4013861e00346228c530402004407280cf0b8a2e6c02b8013197a0a0c62f8c4f021a316c023c0190ece3a04733869d0dda000c007908b00ee09c462a83f90b6a3c9462b40198022043462d800d188a03942e28b9b011a002462681690a6e37f462a86a32115004e187800d188a314c100801101ca033c2e28b9b032a31247e58109189e0a0c009801918aa3d9c62b83f9043200040058f2d0f85006601c80bb07f63af434e800b1cba09aa009c00d04b619a4179833c801b004407285c51736015c0108071003213fc006810d0212316c62480470e3e024c009914b02ce314462583230a3a314c62b81f705820fe43ef40138112312c0408093008e00440068109189203942e28b9b00ae31441918c5303ee0b043b3808d00263132049c011001a043462d801908e611d48a18c56802717145cd8c5118be0044006810d18b6039429b8c5521161a9c3a1801281134484040c0890102312a044c019016e011c38f8011001a0424624810d18b6006427f80e50b8a2e6c01083f908e62f747bc83d918c231642da86e7189a0aec39181f9026d020674a800c808f1cfc62f8c510027004400681091892043462d801901ca033c06480c70b8a2e6c01080710a3a144c28f85190172315c6fa8c5d0b5a0fe4239820d0afe12cc62a844b0d723a841c485970885003600c80b7189e020462582b50b8a2e6c141801909fe011c34e871f1cba0034044818b04da004c1eb4089803213fc023869d0e3e0034627808118960ad42e28b9b00220a0c72e802118b6043c23983d3002609ac1878eed18a10036023869d189e020462582b5003213fc2e28b9b07f2316c0c58519001a3172023c02100e2011c7798184808f313c0408c4b003213fc1878e8d056a17145cd8283002211fc02381f918923f2c6f482630652001c79b86f2808f004407285c51736015c044818b18b60fe40234081804201c477991210309011e780800104c5003623f871f002203942e28b9b00ae0f641ed83f9001a3f2c0b987668033008403881608023006462b80c10022124c0c48c5c802303040388047188a07d4624871d0032315c2e28b9b01ee004462582830182011c622820118a607ec623809300ca080c62e8ded18c2020462d8631056a24340bc86a50e0e0b8a023c15f0102316c023801918ae019407b801118960ad42e28b9b05060084038818d030e0c3c0c781790d3a3974722826b04de313400285b5012a42dc77a80e318b23154169824718c105e60af808118b6006462b85c5173603dc0088c4b0506243405d807b18aa0fcc1bc83e882bf030400c8c5702be3114101834c82bf006405b40c18102316c023801918ae019407b801118960ad42e28b9b05062434010807102be31340608c5500720fec05d8ebd17ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c0c7806c80af38bc7d287e900c232bc6858115011600dc02b830d05f2090409a86c1016a039407380f118f6357c02582ad000a3f8c0198d3f1aaa0db434440b5995e00dc6858115026a1b1c351830d05f201dc007813b1b0e0fdc6c6851d016a07a209dc24100a609642d88d96820730546578ced017a044c361400f87e6094c0078c1503520212007c017061a094c7178fa50fd2350c1b682f907e6040c127800f09da09546578037027e36341fb8d871eee0eec6c9844b14ca3d4409d8d0a83e3349c10481f0827732bc08a8bed027504fe01b80171a860db417c851d057e3ed41c0818d1b0e342c6c982170722045409dcd9504de04d43638734820732bc0c7821302763052036c1970205003e1f98caf00da3054007818f0277065c05e8103830a0824693400f87e601b460a8037027e0fcc0368c15006e1b1436386ad0d46003c039cc7b01ce026a007c3f300da305415582ad1aaa357c00782ec80db2f0c042810318f6063c6938bd50076431c356400f802e01b403982831b2e34fc72082c504fa36046cc85cf1b1a0fdc2408d871eee364c2fc800f03fa08141008d0b1b2a33b428c8c90801f03c402b82b3081e0a3c363800f027506261cb8cf1031111be0558cac8207040c35d445d88da1214610445792260b844c344558c9619240c08130889f2bbc08b8aea885718947ae409381260b541e94429826212da213cc9d1122335a20dc41b08d910764b984fc879b0f344ba41dda07614647a88fa8825b04b40ee44178abe01ee253807a882310cc7aa440f811a41ba1fac02d07e907060fe81c082c319940b04409855638aa05ac2090169101e2cb90d283bf083c0ef440180563f7a1ffcbfd0be90fee02f908885ff0bfc6c743f5803639ba1f7c14d14490fa62a88cc287b70de41c184fc87b337cc24f8468816f153c05b43d7809e38b2026c04d06f611841df43d58686032c0668f7b191e048488143d38c8a1f1a1e8c3a908c50f3611088b487930e5c74943c78b0238f42a1436986d2131a1dac69d0aca1d9a16fc2df0c3618d21d8c589004230ec0c4438582c6059a1bbc6631c3a0bec1ab8c2e86eb3f3c335437384ca353a1b8c4db1a9a3c0a1aac33f214a053c7174353886e183c30686490cf2154a1a6c5731c710cee3118f5c8663198c79d432f8b2e166c153428f811a0a3a195c05121a1030e19b833905aa030a194cd0f19b606545f9432785c2358218fc2f31d510c661328a42862f119401943118ae2138445442e58f261de42de42e3891211a2163c41909790b162e490ac857f01946cf42a5984e113c612428198ca33d213fcf3907d109ce0a98145096d09c61108aaa84df11ec7e4426d809e012c0f6426b811e409a134c2371e3a2f4a092c1251901099e2d98f1f0b2632b2131c2f31916289a12fc12103b1091e27484e71ba5091651f8b09165108ee01882a1054a0b4c18c4235805a006c12c4213808a0212106c4a70c6507e61c48446831719ac1708e9883130e5c2d24179876a13f20b9c5970bd24304305416d85e63e4c1298181006505a6179833f1f21059e33881990daa1eb20b0c59907ce177a0afc2f3067e299a09bc3e51c61046e0398c1881ef15ec53140c194de297c2538a30817b33b46578193182902de10988208127191432683368113328c305408781ba09ea040c2210b0501ee2128455203101d6031808080e3072c1a582ab03cd01ae14f83b11e3d011e3228155007313f4014c38d0b510086265839709dd006600d81451f8d004e14d860e802310dc307400d8066371450e400b8192386c085909b08d1001e231846b020202b2002c2c905c9000e04880a920850006000800318960ad415d8c4f189a0aa41734003800631240008011018e17145cd8071000e314c15b915f189e316c08d8e94800700040088109189e0adc62982b3189a0ae463082b51b86312a000c0110002004c62b800500063f2c89b8475069900160108c4f0b8a2e6c14180051895000e00085c500420044087800b18b231240098c57001a31145cd80051896000c34e86c91cba44cc6f9878109fe16d489f878e8017003462285c508fa11ec005400398920014625800d188a17145cd8195004200440878c4f003200040098c5701ca01d4044913300063154200849f0b6a13fc8668dfd0f1d00160028000804300040098c5700220334038810d1c9e316c630847118b20e0462f840b07fd0066000830f000a312c00c847518ba004c62b8515226d00660068c45002217145cd8c5b1f960434624878d189d004e0068c4500221714239848108fe316c7e5800b98c200a462e4005847a0044066827b18be417c2e4816d18ad00060028c4b0002001e7308c50800b001c0068c45002203242e28b9b0042004c0ca8c491f96002c34e80bb18aa001437986ed1c921ca400c808d011e31346598c58803317145cd8011001a31140ca8c491f9602ec62a80e500ae3a0482c808718ba2e8462b83f91dfe098a002c0070022003462285c51736004c0ca8c491f96002c34e80bb18aa014c0028c51031e2ec413540058b8a2e6c05d8c55002203240638021046a0014019826306f2315a005c0010b8a2e6c0068c45000e004407280571cba002c3b382030cfa3172005c08d0116002c6268c470f0a09aa009c013189e001c000800d188a00442e28b9b0032) (ReplayFast.packedGroup 6 0x64687483df1a8505ae02e84811cfd0506075809e827f08f40818015081a06c40dd830d05e63734874412d8cce04661798e748207005403ec07d1e8103ee32a8fdc81eb025c07e835481d7193c056c4e909ce00ca00ac015217e0cb404e80451cb603347fa80c7047a017c186811f062e02b200ac015008a396c0638415047a017c18580eb01e3371427e40eb882a3bc40228e5b020e017c70390bf018e03340678ff5002a398418e8e0501d608f405e803d08ce03c44e080fb025e03d207dc6670c9e3edc2c388c7137502f611e80c50cce03f405e80fb186203fe1578ede81fb0e1c64540fb8066110c09785970c9d03c607590bf002a381418e80451cb603347fa8107018e3bc47038415047a017c233803d0a6a1194019812f17d23edc2c387c51682231c59b40c587be031401940eba17e005418e80451cb603347fa80c7047a017c07580bf1b8a03c407ac03308ca14d2078c0451cb603347fa80eb018e08f402f90bf002a0c7405f8dc5061603a45f4853481d7017c0228e5b018e03347fa90bf002a0c7418580e91c0a199c77140e98c9210a204fc57d0d0d00f66328281013e319a00ac03d217e0bcc85f80451cb603347fa8667018e017c19b8015096e04841864015808a396c85f80cd1fea199c06580c71d8e08f402f864f061a04bc6e2801502b2139c1ea8e150e1100f685f80451cb603347fa80c7047a017c01e82f3017e371418681250a6900f607490bf008a396c0668ff50cce1054717803d0b3238142ef409f88a6340201ed0bf008a396c0668ff50cce041c07280cf018e3bc47038ec7047a00542e1859719f234146738c6b19ae33346838cff01d600f40f984770572027a075c44b18ca110c67a845318cd03a685f80451cb603347fa8667018e08f402f85d507be0bf400a830c817b41b41fe856907d2397c1a48448816b09ec066903d1cb502b60ce811f1ce6061a04ec1a7064a42fa046cdcb0c9d020e11b82bb052501fe6bb85031ad501ce0ea806d89d204c202ccdab1aae17e46d340578f021832021c1190105005602f804321a9003e0a081e6800b32bc02b8fa5000a3d44685811501160184717830d0fd2090417c800f1abe3a147f18e9518f6355469f803b046e016c02c801506da00cc0298d8706de3634729851d0319005608a808b0d1e005436d86c71e3604d46c0818f042a061202cc03b05f201841298d4306da1a3c356809b17aa039c69381a11829003e18682f9000a3e9471787e900ae3d446858061195e003c6c08215030a01641298e411a8634fc1b6807f00da03c407a8073182901fe02b8caf007600dc01f8c7b182a361c07f80af0736020a036c05b031e0454045806d18f60aac6aa8237002a1b1c09a407380fe349a036c1151d690166717830d05f200140078d81042a06140c78caf00ae3e947a88d0b022a01cc63d803b01d63ad2007c30d05f238bc65780571f4a00147a88d0b022a022c15b81fd001e01cc63d803b01d607046aa8bbb1fc234fc06e82d300b606146cc818f026a1b0436286d70ece3da435681c30902364c04e853d20b63632007c30d1c5e015c7d28005195e003c7a88d0b00b2305403f83671a4d016617c87a903e1001602b8fa5195e33b402c811300da001404880fd015a357c717830d009601cc057864b04820be4155812d1aaa342c04682b303f603ec60a80bd006e03c405a82691a7e018c3fa82790b6a0b5c6cc860b01d21a7c36586b700ee05ac240847d07e613fc6c68df31b2503a673c86d90522070c2fc853d1b26380c84d8d8d1b0e12047ad40b5856636047208d3f046e3a7434e86fb051902b600280571d0900166578c7b007601b46768113000a357c07580ac800b01b402b8fa5000a0c3417c90811a1638bc67682a91d2a03a46aa8d3f020609a46c04005995e31ec01d806d19da044c7d280b51abe04240028d3f01d2040c6c08efd1e95040e10582cb06c20bcc331833881d3063c70380bc816b31ec03680eb195e00ec6768113015b026c35686c5026a063c76380bc80e7015c02580ff015901b66578ced1a4e064402b8e2f00e631ec7428d5f01f630540de8037115a04fc141806d1b0101ce0c88113007603a475a405780e607bc07d830d05f209040398d271c5e3e946578c15006e065c05a8d8103ee040c09f8ced00ae1fa40f7804b01fe350c04881df17da3654648851d1b1a11fc27f8d27182a03bc657819703923d3484d84391b0e038c1fb82b10e4504fe08981350d820d9c3648d5f1e963a5469f4103995e305401b8061002e040a05ac07303de3e947178e411a7e01cc6938caf182a065c01b830d0122012c07f813f1abe3a7434f8e4b026a044c08a8ced1a1601840ef8c911a863d4c21981a5016101ce05a8072834b38bc72082ab0156095418682f90482192c323864d1f4a012c7bd867b0cfa182c5b48d970bea17b41ef85e8827f0b2c74b40ff81fa349c07f8d5f019603347d28e2f06ce0d846c04103982a01cc08180ef1a4d04b60eb812d01ae10446a140fb81f63d046cb413b87363a7a05ac1b71d8d01ce60a80731c5e015c0d28f7e80e732bc60a80371c5e3e9467680bd022601cc09a8d0b0d821b1c36486d70d4602d469f870d1d3a36047e28d5e816b390478d8d8080e732bc01b8113026a1b1435681e300e501b67208d3e80af0c3417c8e2f195e)) (q (ReplayFast.packedGroup 6 0x384c01f838d0f5a1d943d1874d0f561a5c26584ff0cae063c00b80db01ae1eec3ff8871035e106403f88671c2e135c2848223043e0dbc0da857d037a2e7c3fe8e190fdd06f631a86150c2e04fa0dac06300be01546048d3704723ef486c407f80ca01842ae8d1f0afe01fc67241af8c320194030805f0842126c6958580833b1f8c17087fe82d722ac17088148253063c012861902d6067427f8531036620e4418866f0caa132c0d787a50f461d143a68e13007e06d4094850b09ae087c78741b58c32157c41a87e720f620b20d7c19d1f561d243d6866f107106760c7801717dd05ae6468025804a06740b587d3035e05540e141af833a1f2c012c16b004a1fc4030805f036a06bc7d28842804b14c401241a78a6221f20b5c16b033a1f840d3814b1f4a212a0d3c80102d718640b58025034e06f429787f302963e9442241bd837a069c0ce80d701920194031806100be1ee411887cd19a234946878be50cae371c18a88670f5e11fc1018717177a0daa0dec1a7033a009410d81bd0a5e1f346e387a50e8a070409981c39f4a1f3a0e0c19d202a22543eb41bd80c2017c3ea87f3036b052c0de41a789da018402f84ff0cde132c3d2874509e204cc0d3821b037a14d20d3c4cb0cde1e943a284f11c2600fc09987ad0eca13fc276819d01ae0324030805f025216140d390d90d3e14d472581bd045e03b409a8113022a318c0f18cca825304a443341a780ca018402f8bcd0a0630420cec025033a0ccc0d381c1036a05ac41841b58f82018402f907500c60ca41f98dc70f5a1ebc3b28717039211fc0e188950c3221bc110856119a22f942c2831501e606d41b541c99b8e1eb43b280810c3107060d38333193204cc0e086190e7a02020e1c18f0a6907060c7819d0a6a15740d38333193204cc03080650cc214a426488c2834f0ccc64c813300c2017c83a8063065206740c7802507e621f418486190a6a08846688be5034e157423f820317f632d43e4806300c213241e984f110721d2c18a871706d620340dac2b5050608620d3cc99026602043b08745202a225444541a590ea206c688825510e506760c780d7019208c40128c990a5605540308619044233440ce816b0fcd06760b187f2804b00941c6819d034a06843f541a5834a069c3e8814b0fd5069e0c7853a833b035c064819d046106860aa902509f9067606b80c90342005c4178ca90cae067410d80d7019201940308619045e219c2ae8e910c9a191c2b5419d843600941c68ca9002e069c417852d1b8e1864429819d0f5a136c3b290a910a9069e012838d00c601841e9852d033b035c064819c804b05ac01241a1978e08ba012c017004a2164654882f0cae19ac3d68765034e086c0da81af034214b430c88532152215426d84fd07662134878885c834332a400b882f0cae19ac3d28745034221420dacbf7034f018402f81a5034e214427d8151181e30b43e841a7834a04cc6548017105e195c33587a50e8a0ef427988550996225442941a580c2017c0da4025804a168c0d2832b034d06d60de8bb70fa1069e00b8fa5107506960d28851002e035c064806100be303c0d388530a5a1f441188c2c834f32a400b882f0cae018c69d806119d20c546bf866b0f460c4c0328d850a0614046c48691022e1a1434185870bd2216a0d2cca9002e20bc32b84ed1952005c33587a50e8a06861de8855112a14ca0cecdd1045d0646099901482d7198c839415b8cb63e020a0c06300c20d041798a3a825b19ec7c241298caa195c41941078aea133a05ac0b5187a225c6d740ff8c96191c32685e5076e43a2062c0531e8902f6304860f05a6432205ac31b21f630ca04ec09d154e129c558409d894612ac561407d9faa019e1e285fa80873c7c32d4015808a0054109823d008606c481e4015808a105403381b1217e396c0668ff5083e0c24185840d1c0e199c00a815b066e40ac76f8ef1055e239c1ab8c0280cf08f403387f5008a02d2033c07d047a105404e816b020e0c14730801502b6011412d806700be03fc7a38f81068e0b3c86080c50cce04b472d8ef1019e02f409486b10bbe161c2cc904302820644343419797222df45aa8fc3166d06462ae8671118e1eac3d686f70eca0a1c487858313a5050686086670bbe166411e90430936119c4ae8987094e25da094c5d3017e040c6e2853481ff01f40a0807d047a05ac1828e61002a056c022805f04ee04b472d8ef1018e04a4081858f065e03fa094c01502b601f4730812d025106364cd816f85c229ba0b5d15d1c0d0586170890a828306ec85f413f86de05aa083c107037601f2083c129008a396c08380c7217e0c3c03e823d082a027418281b50b6a00541f9805f09fe0f9408184b71a6204440fa816f0da61ca409f8cb90e5a32fa09fc0451cb6041c85f830f1de23d7c6434129808a396c063823d082a017c0788534813b01f47308045047a017c2e685c30b920c1404e903d1cb6031c06580cf01d6027c081d00920e1027603e823d008a0c142e485c30b9a398402f8279217e38fc06980e10a5e050203ec30d00fa0bcc85f407d80fa08f4022805f061a0bcc13c80d305ae064200ac23d008a017c00a8103027e067404e8197061a3e9409482f304f21fa485280dd05ae05840c64197833a065a09fc015047a04fc3fa8f350cc604620cbd03d0fe9) (ReplayFast.packedGroup 6 0xb5c61a89a48657017c19e421184223d2218fc64d144503c611a81d88013002407840eb801203aa056c009015903a600480e88207002408140f5801203d218ec00907ad0c6e00490d680d7002403542478012091a0b6c00902d904960048124862f002425b4313801228a2139c00904e50bf60048db084c7002413140038012000a176c0091f750ae6004909a80df0024037400d8012003215bc00906910ad60048f8a8567002460f42a580124292149c00920850a46004902e851f002452841478012051a143c0091eed0a060048fb884f300246d1427180120c7a137c0091a8509a600484ba84b700246ff4241801237ba11cc009097d08ce0048400845f00247e942198012376a10ac0091ba5082e0048dd481c700240714033801200ca104c0091b8908160048dc883871ddc2de41698efe1dda059c0b303862bfc58286710f4a1dac509900d160603646888b00825b167482540b3825a25540968533038602cc0b4892e816704b432b81c301662464102820b04290816096895082d30d5c0b4853a816704b44a884bd077602cc0d3894c825b04b47b58533040a070c7c48661041208ba102c219025a3dac29981c31f121984102822f80460bd41298f15211a415c237420580123e2417a8205142e2854266822f13d2385470e829f03963254054811f020508be0048f89142a133417a88270cae20946e38f75192a0e343d287550ec6028c3b583c70aba3eb450d862306761f6c7b784311f8108660968f6b0a66070c7c4866114320bd412980ab040a3c5422e846a825b0eec25e82190166070c0d3812d151a2bea096c1a7109e284417a825305363e347c081cb0259087e08f8f8484332c4c5888201961a080457c4217a152301c3b142158cd61e946ba895284170bd414d8f8d1f020d4c6378dcb0cee193c2c3866c8413287c102c0ab04a60a6c8098f81025b047c0964201894e20644db41fd844243c20fdcdf30bd1077633081dc83ef174429441f1864642aa0e4c4cb0caa02ac636866a81672bf458b8141161e129c05941c3955a2ac45598aa903860724538893f15562f1c46b82710ce21e943d68f9d0eca27ec0ebc38d18fa16120e4caa90cae19ac3d28aab1f3a24fc1c689fb1112126c1b487d883872ab45598aa9034e2a9a0e0c0ab211a07b42118e64837b165c83f407d884a01f20dac4cb1a8d06be26683b8834f347481041a59bb20cea0cec301053e0d120b5c30302ea01ca008c8a9174e192421b80111e86155a0b2c5f31f3d0506582876f162504a600480ad213a00ca08fc0090b3d03663118d6481af094c03f40c98f320832007c1cb001d01fe0048ba311260a640564065a08e07ba031c00902a6352a030c11f030d017e6c1818680ab0a945d240258c263542004c05501ae0094030805f195222ac17085eb114a00241a0866700ca018c03f87110e2a1dac34b86350c2617a42c385a680ff0154012806100be22ac170800902820d3c0b2812906d50186012800900be05041a786710f5e1c5c0b5836b00aa0b8401280090682145c424405f81ae17b402f82551045017e06b8055004a17b406c80c905d20594030805f033a0b8412a830b176a01fc1b587130f4e38d4415407f804a0184004834105e6018c03f419d84aa20a20b5c12902c9035e06c80c905d2059402a800901ae0324031805f0c3208c41108d2082cb009400483410a2e1f3a09ac1550a6904a6110861880ff0d3c331833c80ab009400483410a2e201200bc65300fd0026012833f002e002402a885e81df0b846df407f8c2a0dd202ac009002e21744178657031e0364064806500c6017c02a8859100e17d417482e11ade34e46058fcd08e609940798f5b1fb501560048255102d0026004805504aa14c440d40558012069c29881290cae0024032806310e6202c43d82e1034a0dd433686130b0e30da004c12900aa195c004819d004a371c3d28619029601fc41482551142347443580db83723eba03fc2e1100609544078fdb1a3a0da41c68c7d101101560b58009833a009406d80d9019206bc004814b102a0ba4409866f0f5a06e43b2861910063ebc40484c300fe2e7a004c1af033a04a406c80c905d2063c012801700c6018402f814b0012099466c8bf1193e059401b81350d8e06e435186191a1a088c03b400981b2032417484cb0cba063c012801700aa06d46e381b90f4a1e8c3d687af0c321d143a687650e2e3eac277803f01de09840de81c10012088c44c4009801201da0e0c351043e0daa0dec03f0cba0194030805f180a2f2c69981651c2e04d47f5807880131a7434f8e4b026a002426b85630ecd03be032806300c2017c69a8bf11a8234340778f5b08e6385a0dac14b004a063c0dc80d901920ba400b806500c2017c0da8bcb1912333c671803701de01dc673869d0832104c38f8ce500f233820dac61901b20324174801700ca017c0b281b51a36329c6028223006e1b0a0dac6191156036406482e909fe036c06b85031056212c7d7907b10da130c2be8a5a835f06bc2978886835f067409480250cae14bc0d981b91b8e186444287a50f561dac34b81af11063f3424d84a710c206d47d68880836b321440e41af80ca018c0d788810bd630c42f188610c2618da0d7cd1d10c23ebc40e419d833a14bc3f9419d833a200409482331b8e1e943a286191f56))) (q (q (ReplayFast.packedGroup 6 0x223c57084cf85ea094c1398534898f2c642538b4c8333195c33587ad0eca1b543d2874511462e1c57581991f49130655a84a7159512fe56983c9158512ee1a08155073a084c10185f5183233bc0c98cb0850f0a1c25bc02313110a1e32b866b0f5a1d947ee89dd13a608848788585137626bc24d80ab04a6404c4448a65049e0a1a25ac9a90792269a259ce4121823e0224fc889050e2992062c155018a068224bc65713fe0f244fe4495805e0c7a249c023141512467118cb483af075c574448d96f6069c593448b9b8e1eb43b2897d12b243c44b844899666005c59b44879f9a005c2538b82833304cc0cc40658af60192181c2f501ae19f44f541c18c9a07020b8c30302e1087e76a821e801b055400643618c860d8206bd02901ad0bae80e82ea873b40741ce43f5805e0fd2221c593088509ae26e8a1c8017028c005405d80ba09aa035c09500d501c618180708637438c18d42b79e8e0ada242c8b3044225c20ebcae515a2237c0d38f9d0442075c5604385969e2a1c4758221070906d62d1891f0b6e06d448e43c3871619142f2405186fe01441e143138cbe0c4a1dbc2530ead00a601481a0874f0e9c29c4313862e0eda17bd00309c20c4a01cc30b0071090676a824083830bdc1aa817904dd029e1c681c080ff41ec7cb821b014e160c2ae807e84e70d04186824f04e506664808b55033240547c48b7c865b008c50641998442160c0cc855d02c6035c5a1901516c509ce139832c8907008c50343838cbe03aa09bc1371b9a3352175c155063613f2156c2ad05d5081601883830409120632b899e88ff2f04327447d92be3eac4b2447b945a13ba0e3c79f1f02071c84a80e288f30aa47c0446584323e920bfc30309ca05fc0e88130875f194c2324073860601ca1cec15503420c341d7839d04dd11d61a684e1148a379a239c06304de0c32238ce950bc504de332813688cb195432b8a90815f0404057417183a205c222ec0ff04b5114e272821487af16bc1eb4443874616ca0bbc35f02ed10e66be8f13085b189c22042fb8cc60d5c70a900105f5048e09181588857012c02781ee88530a3c0f74411876616ca207c1211c19100628e842087d7108406783f087d3033407084c28113400404443d789ee193a1eac0af055d0f4e10a859304e10f1e018801f04b10f1626c8528869b13841a643b78412193a1c3c3df09d610b2119c01f04650e067eb879e86ab055c1aa436780c607ba1b0c6490baa14a21aac14900650bee17d83471fae0cf21a4c3570b5501b60e6806c84c702b4131433798360c5a17fc2ff1e750cce10c903c865b04946b6431f89c60c4a16cc12102b10b5e21a8006843f0bd41298f8d0396087a166c43f0c1107ee0fd8f5c857f0cfc15f42b18ed21df42fe40b389b20c4a002c2cd000a02cc4aa86710f4a1dac15887ed1232054412985a9049e0e3400442b1800a255416682b1016614e426c82f5196a161c46342d58cbe0c5c32742cd800a254215fc1511c5d0ac6002893e842304c40bc8032840313f426f84dd04a6093c01941dd8ae20772083c65f0c461a1a032c57901c5015602a872b089a114c5d4404780ca07b2002c0050562011c50c85f5143e02cc0a68e25004634440dc81ef00963b7c2038a1a808f0ac40028107162e02cc0238b10820f02cc00282b1029a041c006c0ab03da072c7758253049e0032083c0b3000a0ac40a68107016614b41008afd161e2c2c58384a71d0e1d7c21281bf1f1e2c52100c0b30402011e33887a50ed6011a083c1cf0f06041c7c78bae808f053477582f504a6011c108824f041108061008b128563001415f80b31432287c33887a50ed60bd402388c70b0e0ac432742cb82aa3e9215fc0050166407417a815504a6218c127866306ae0a4c1bf8008800b02cc80e80b302aa001415f864d0bce0c347c18a4c857f2acc55680b302aa13f41c686710f4a1dac2d440f981562a2a026c62f0d0d00160598155000a01343318bc705e61a1c07c82b189b214e20f4cfd7217503e627e8df50a720dfc1768c1b1e7e4182026c0b3000a03e40aa81e90c8e0c341f784090166055432284fd009a190c30782d683d302cc00280f902aa07a426d84df09ba2a2c0258033049e27ea0f4c0b3000a03e40aa84fd042207a418280c483d302cc00280f90422055427e85f505621abc0f442b18d0e033487b8305059907a6059800501f217d4108815509fa1a1c29681e90c4e0b5a0f4c28f03d2440c64882e921ee0c1456b421182aa13f4186837f1bea014c1f7825901560efa07cc15501f213f429c86611ede080c29483db20c23cfc02982be84073dfc85d40f982aa0c7a002c0b3000a0554108866306ba2f1c1798e2f1d920c8c82a8df509fa193c29c82ed06fe014c2948235077e3ebc055905d224e0cbc8184005816617d40aa821106c2033407082b105b20b5416882cb098a0cb433b80050c9a41547c1830c800b14b40c78155042213f47b385e3000a03e417b82f900a6055400682871c523e1c38440f982aa13f4327837f046a37d4029811f0b4100160aa9031055e029c1df804d005e0dfc7c39161060a3dec0028cef1b3635846588d911a1211d407c8203022634b2196c0b302aa08441b080e1019a3b2411890551efe07bc27e804d0a72198429483db07d610ac16bcaad15662a3455742cd859a) (ReplayFast.packedGroup 6 0xe4422d822303fe13d210ec21d0792253a0ffc4ef0076026c2688eb28133095401480770a5a371c3d287530e8a195c0c78fdd048a02644328abd05ea094c127873b052102660ff811501323e245ba89cd04822df2122c52d03fe371c3d287530e8a195c0c78303022a02647c4852f16ea27345be824510310c0e4dd8b3705c2122204cc09904c3066c57041ff93862d542638818822b133480a83bd1f8610942a1803f022a07fc75841678a5a00a20aec52f0009026625f8aea80ef0264014815d00ee095448b80290132057403b825505ea3b5432b866b0f561dec3d287531246247c12b82511c1a242c0df8e9b124206d449389f7125501de0c786571fba257c33587ab0ef61bdc3d2874508fa25c44be89110ff225943fb816705c227dc0c58e13099612ac25084b10512098401f8f5b00ee0ed43a74301932e370483281bf0846126c1a582ab08cd09ce3d48288836b163c1c1415d805209cc04c815d036a0b2e01186570cd61eac3bd8989140a0cb440c89f70956282461889fa84e700a404c815d036a072632b866b0f4a35d424141b58296195c33587ad0eca1e943a987451fba06d412a8acd15c2072456c41b58156094c7cc901304aa093c24f849b1f5e086c2c28b4d16d62dd426580a71c2505760ae81b504aa097648d89231216090449541b5836a008c4fe8989140a0cb4120c4a7103106d612a815d8132057412081b5124909060118497090505760ae8657203e25644b8819b12f908767ec8a3912ad05760ae86571fba2b8455e819b15d507061e48aba832f03a432f83e30c5617a20aeced505ea094c014824f0322195c7ee814b013205740df81ed08120d2a0aec66b0f4a1d4c0ae819702ce129c58f8e9b164906461fa80ad146e35740758389006505765a68b2d1f862dd204cc0290cae19ac3d28753032202640a88255122e1f9448f892305ea38340df8c911d362484039815c8133054412a86570cd61e9439c901d03320bac0118f8303720e341d283b3042a07340f7809913fa11642128a02832300a40e085310cae2a344b88951032225f20e0c0290cae3f7410e848301b740740a8826b0382036c748421d8052195c2988fdd0906001410e8aeb157a2b842528166843b40740a8820105960bd41f783b703af102433b83448337129c0b341918956059e1b48fcc82bb40e410a413f84d2118a062c301053202ee1a58c6f04bd0216221821480fb02ac64a407983820c32034c39700f900a603c802913ea01e40148a7900f200a449d8079005219c43d2874506823e941658133150e40541818a96805301e401488c5068201e401488b511be1f7432b866b0f4a1d1416588eb1f4a094c12a824f026611cc47f90151a3a23cc47181cf09ce10cc2ac4029805201a403c892880d300a403c8949068201e40148fa50266095425986570cd61ebc38b87ad0daa0f3411680bb02ce066c6878283062a0daa014c02900f2124a014c25500f2195c33587a50ed60d040148069015603144ed8b91010a2ba2062c34100f204fc3d687650f4a1dac7ce838d20f2075c17a8fa5049e04cc03180c50b4d04fe05589c515a22d74042c25320262064127849b093d01a61a080790cae19ac3d2876b00521ebc38b87ab0dee02144ed889d11362cd45a9889f17222ba417088191f4a0874254849d049e04cc031818b051222341b6825d04c201a42688e56810b01e432b866b0f4a1dac1a080851a3a2b047d281330b4e18fc446408580f2195c33587a5026e1ebc38b87a30e9a1eac37b876b068221dc43c8ad116ba2c6c17a8fa504a60b8440c824f00c608746df8375050a0a24254849d094a16a42d3836d16b2097413080690c7e09cc0ae813f0a1a2d12014c0850052276a09bc9c51a3a26f2062c7a50e8a01e42c3863f09e20e148258b4481030664062407980f2020445c834111a619c43d5869705c218d4309801711a2206454688cf06a2233425588ca810301e40408915010201e408dc02313cd020612a808100f2035e54689388103095403c8080810b0e7412980050bea021408d4081868212ec33887ad0eca1e943a28a8d150a2a64040855d14ee035c7d28191152901e609b824100f222ba120c137048201e41a082e7045a242c1708d190442248a1a8c5eb20560c9c2018470850f163c87a4241826e24ac03cc25500f108761a8821d06d504de12080790cae19ac3d5877b04aa0cb414389f7026e14d2143c07904aa12da09bc023141214ec2f58251026d090603c83410333068480e83a504f101e632b866b0f4a1dac0cc8079201a22ca03cc341033202ec116901f090a34a42fa85ed083e1064205841307e616d45f28d271a4a348c034807906de1c8438d83990896122a05dc22d121e34a42fa85ed083e1064209840b0b6a2f946938d231a4a02ec76b80788333195c33587ab0ef61e943b58341050e121c267901f1202120c47b88e9033220644fb84ab0156126c47e800518da11a4444865f11b613241bd83ab20260902267d00d117d121e0aa8fa5201a236a143c4bb0a76195c33587a50ed60a1c8068482850f12ec14386570cd60d0480f81991dba121c40c849b11120e6c1d5824f08e5121e05587ad0eca2d545c38c6d010213342ae8b7d01ae2baa0ccc6570cd61eac3bd834103320b8440c89f7090e219459984cf1579121e32b8487094e)) (q (ReplayFast.packedGroup 6 0x120e17c804704de3f1c23ec0b101961c22229c19508a511ee5068a0b0c2a2822239c709008e402c0f54435a1e63b7211dc59d047610d20dbc041036e07ba1e1c599078511c624189ff141614fc4fe44679256249448d846708e212946d4439188e20e445ab41ff8c1e07fc304439187220e5459c447187260e5458e42739b7a09ca233c9251236069c48e4163954a058c5b94451834e2502137c2f504de08ec228445b87420b5a22ccf7f1d820d1a229c8f511da240c2ca88e488a3192c21a826e889b11ec51e4435886a183a222c445167d10f621e856e88972d045ca8b9900fa2d82223c39716c10d861b08300832b3064694819519dd11165af8b9700fa2e4a213c4cb07710fde2898338879b12f403343bb849e094c23943b59e2e0c0a1d9c4d9029237d40c890ef04b101e603c80b4875717d407f4399833e14a21b7c36f0169019e1dd80668713419c10a438585860aec6ad438389b23aba1c0c445005e111a1b7c4fb1c210db650d826513d1045608a89e286d3055c059435188c20abc3038ca08653324c213431f996a412c22943038b2e0c0660e831f00650b962288cc7196d0b2e25e8066858b118c3c080b484ff09fc25184ab137d09fe4eb84a51371068680e8079034106760ce802284e72c5c57e84a7161d09764488bd68237230408d89a2848b37cc7f38c70844743041628d7c829b0534002413784de04da10ec507039108366f985c718e107c60f8838083ff0b4c15041c98c16183404b811e8323013c6fa864f063a164c12c416191d623fc479859511c50566017801f02b1035625e80d5010901660c8805907ee0582033c0b5000900de79c8df704fd00d6033900c800300dc01a8000832330e45ff85f9188506264e583cf13c105866d98dad0bf2356203cc4fb074201e206ac0c701aa13120a6cc191b2e0fe46c8413786aa0c3208dc163139504564e0842513a103ee828863881af0c340278de4814f0994194407f85ca083203ec589031101de7a986e3086607340194021874e3e6a00bc017004224ec014c017014e095400b8021153600a403b8a930a5a2a1c03f8a81153a029c338807d0f4a18fc7824077802e008454d86550cd601fc540802913ea02ac06d8077150d01fe00b802115462a6c25389a08043005c0108255014d008601080170052029c03f86710f4a1dac06b900d1531035e33887a50ed603ec06b814b00fa07fc31e8fdd152a3e6453b40fba01a2a12053c11b122901fe01480210a5a036c03f40218042005c05382551229029e00b8255023500860108017014e24c449c81a71265029e01080290a5a01fe00b893501f624e2010c017023600a400b818f0042094c127809905ea3b540c8807e813329d453b81a714e501fe33887a50ed61d143a9807f1aea29fa03fd00d150a045454a40218052005c0a5901d0a5a08041c686710f4a1dac7ea8a8f153229fc54f86550335005e01080171252008400b84928043095401080171292005c03f8021013225ec4b0897505ea094c76a86570cd61e943a98f9d071a093c688866d1302161c32f80eb12da0c044b3904b0565026617a802904a63b5400b807f004205442968e2504d6093c10480330356084403981bf12ea259c4cb896c80ff095400b80210cae19ac3d2802900fe1dac4ad897b12c20e5c2d4407f8cae19ac3d2876b12b609544bd85a9072614c44a94021802e195c014866b0296008412a80db1f5e086c3d687650f4a1dac04c807f014e2ba4572858518fe3e72053c2551f5e086c05581ed1dd6094c0e582f5049e127c019849b063e16145c28fad171502667d7821b015607b43d687650132029c7cc8adb00ee2b92053c25501561e943a9876b026e07fc26680a702c104de5bb807716c902665a28b4f2152026203fc52d00fd026656881cf1691008612a8017013200a4010852d16362cd432b866b0f4a40dc2978afa813300a4010852d002e195c33587a50ed602645c28b4f072e058204cc0210052005c32b814d0a5a195c33587a50ed601fe5a98ad10a5a21e417a8253049e3eb4148849516b1008612a8099002e008459086570cd61e943a28b2f1f562cd460b886909da1eb43b287ab0dee2cf409b82e1158204cc03f848d132e09cc10b40218132195c33587a50e8a005c010814d8792066c5c8402196da00845c2409984aa195c33587ad0eca1e943a9876b002e00a404c8879169e2c6c5a28b530296053403f8ad0829b2d246e09065089a16a204cc657002e00a40a6901d04020e3404c8fdb16690266014814d203a08041c686570cd61e943b58017013205862d48b84813300a40a68201071a005c32b866b0f4a1dac0cd85a9172101de2658c6c802f072404c80770446195c4958161002e3f344938923186212ac48c41c9813201dc11182ca80ef088c0148077039214b448e821d124907260e4822384aa088c03b802904ba08744be8971048a244212ec22300ee00a429686570cd61e943b5900d12bd088e04c80770cae00a47ee822315d62b844d78245903212ac0ae422381563b5480982f504a6093c330803305da415c846421d8cae3f640ae41ff899a01f204cc09904ba0264011865702cf27f4502819b1419026612a809900ee00a40b381ff0cae3f744ac41ff8cae371c3d687650f4a1d1439c876b031e14bc10e8971043a257c4a884a318ea) (ReplayFast.packedGroup 6 0x66601f802d05fa00a40ae814b0a5a407429f8201071a2bd45798ac515ce2b7c20b8adc830b27944e089d913a2272c20b89e282cf0664175830507ad0576016811715ea26d45768af105c23eb43b986f91b7e29f208bc255007f283c016c2fd0052052c00b803f1dd6045c016865f0b2e188c2a784070bd2182c11f815d0a3e17d41ff82a1080a22220aec59718620c7c106411782963bac17c80f904dd04164e98d1113a900b617e8029007e052c77581051f5e03e4016801b005e06e4152410585fa00a400b803f022e17b40a58eeb04de08d418680470152102408f860f0846117c23081050a5e06ec1628004822f0bf4014814b007e3bac00b82550b2209bc26b831f084604164c48a05141a0ebc33587a50ea6062c2798dc1140102764c78dc1132100fe00b803f0133197c2cb86230a9e06942f4403f80520bf4082809d0a42026432b866b0f4a1eac3a28697007e045c25a82e11f9a130481b815c807f195c29083cf10320b842608375099a11dc44684ef007e045c0e083c90942134c2a5838f09622afc41f8841132e085c17882ef05be089208bc2611579027629683af203a052c0b38201071a19ac3d2876b089e045c1708fcd030a14c404e418595c633045704117935e045c4d8410584aa262450289fd04822832014c10505fa00a41a081a1035e061476e8535141e02ac1dd802f078a1cea0c2c2fd034206bc32f810500520d040c28edd0a76081410183bb141d080e1f285990406138c1c084130715081656a8af3158a2bb40bd83b884071664102864f01fe0f7c1bc81411b1506be1a0808102aa0e7480e819910c60eec1ed83aa83430bf40828029068206bc76e81a10a6a198450780ab077600bc023830920ae0dfc84641a1868206820d7c341030a0bf408280290bda3b740a681af15d905360408155073a0eec1ed84bd042605320c2c2fd020a00a412a8a0e820b1544330834105fa04142cb86230a9e147c2f4861107ce09e2082c2fd04060dec2f68edd06822bd447089b505c2358417383bb005e16747f882e90196042408281850329080e1a082fd0fea1544254837b0bda080c21a848305ce30d47788f0d0835080e1a087f506f617b42a082fd0aa20dec254820306821fd42f68819013226b4253902d157d12a61a082fd0aa2080c1bd81a7086a12a4241c0ab077600bc09683c58612011a0d3c9a71352069c4d7437b85fa154433083410b22438c105825504f2193c00f83090905080e3308341010205541c1901d10c60eec10183db06f6192c1e286790c11154617e853506820e7429c454195de26cc8168a7a8a432b0c57581a715a505a6212816885fb0bf44a5451f8b2e188c2a788f885fb147c2a08661002e165c311854f0bd223e46be82fd04aa144486242fd87ce188c30885970cc2041c290825705f9153e31190c11179153600b892c8a8315044a5450b8a162d1a111c17b17022d2c1dc8b2a841b188c1068223187d152e56381a7156d150628f80170a7f197c2cb86230c164304293c527080d120632a84808a7b102c2f445379afa31c42f590c11ca1149e2f4840b041b08342fa4069938227444ef89e300d2271a0b4d03302d227da292cadd15e62bb456a8427158901fe5c98b9517122e3c550807f1671099613289828387162c41b81c28a4710dc85885570c9219e4453451f8a3e252a266c4cd14c1147e48b8255128a34444a344d38cd61e9426984cd07921e742c48abe89a72b3c2698ac68a37094c127813689a7134c51545179382277c4e3853f13c5143600b8a0e8a170e5c591450993f229a452f807f14610ec64e389c113c2277c1d889ca8a0b14c44f88f9a879f269c4d789a913620ec44d5437395e229f456e83cf06e509ce25e82730a070b846bc45018a6217ca10ec235043913d647289091182241446a88fb00ff18542c6807e89e727bc1328a4e885b047c21640c9819243c2251d039078d0d6e5a883971661074e1ad81d28043136c01090171b420d52217c4a3080d08be17a82530a7213c41ad83590cfa08bc2178f8689e33b547c082b703a60a541348e9e84df1934323864b05f209bc05e80a9086e011a0bbc66302ed13a64b18fab12d10e467758571025105061c88140888f111c5a044d78c1e18243148fe0885b0724216860e88eb334c23a41af958a2bcc56f81af15a9107626c852b08391246272849089ab16947ea8589172d01f65788ac500fa2b52268cb89171a2d445bc83b8899f190c3398608874b0e9470844cb9ef6179c34342a18542387c06e80e10c52027a241ceeb0905131e1508e1f177e0374070809e897f15dc71c443b8876189c30444bb84ba22c20c9cbb5192e2f8c0c98cce874b0e941aa448986fe1efa1eec3dd09110b360e48095023e0b3401941ff823e00cc67981fe895312a43298a08895319ac3d2876b095112de7fc8ceb1ea501de80180768953281c7d68a08894b0ddc70e81d5214d128e5dd87da89432b241e48ab883bb14ac0ee449d940e27fc0d389fc892f249c48d892519ba24720e3c00b038d125647b88ef132e23c222dced502ae116c1aa40118cfa0042249c22112ed12366b9825f091703741518c6e88a319ac172c7a5124a20dc493403d85ca01540c9803c8653250c228894482c7058c484425d865209745e244898b42146a243d029015a155223ec47d008d)))) (q (q (q (ReplayFast.packedGroup 6 0x184c01a41659daa080417a82550cbe14c41db407b96e22dfc5c4855f00f5041600e801f01f2036400b82f504aa3e941a0810502f626144bf8223201a162c3b487510efa058c53585fe806b26144bf8223006a058e212895c82370ac4806411585ea3b5477390fd06fa08e2082c2550a6217d203dcb3916e22e545bf807b171103e600f801d0966029c047823f0092101c07c85f480930bd40248d7281f3197c311840b02e5029e00e84b30cbe0bd42c782510c9e029c31184070a6e0832014cb3f15062cec0e18b38803f0074014825504a6007c082801701f20ec403b807f072e2572082c2f504aa0a6c7c6815b18de0d640ec867b005e183422080cf05d20f52034c9e300d2279430a89e0804b0454034802513c103be8b1860c803f007401482550bda007c077801701f214c4002891300fe0e4c4ae40ff84e6261a07cc017030a01fc26a8769130a1dd44c3893d13ee260a077c25305ea095414d8f8d02b631bc1ac81d9005e03e435582e91e5203ba07cc02f055e0f542dd80af01df033c1f88531000a25cc05a4049891603c2014c01f003a00a4024892c80ef2d2c07c8b1c80930bd405d90c10092054409982e700ee0c2c07781b1186903be173818f0be60fcc1d7866b0f561bdc49582e118e61e841444077875e1fec3a2898f1f562632014c0770052153203bc0771259023e17a834b18de03c203bc3af08a101ae05a8421000900a600e808f00d624b42c885b3071a0ebc03b867b18e2108c014408f80d616442d9801d05ea0c6c1d6864f048a1944496890b0cd61eac37b84bd05ce24ac170818b0a0635bc14483f906d901de67b879f037e30a403b82e7125619ac3d586f70f4a1d4c170818b0086339c6558c791ac60a24279808f095e044c160831501ce159c2a240778cd61e943a2898f1c262632035c01d05ea17b42d6825100d6193c03b80a78916372c70640778bda01dc33d8c71084624b4014c3af0cd600a404ec3af0cd61eac37b8915124e03bc4954077803a0bd42f685ad00d6193c3cf8bc10d0e184c496890b212624aa035c01d003e140433b879f0a9a06fc32884cf084624b433587a50ea600a44958043831613cc257854880531e943a9809d1325007e00e83411f4a42bc17a80bb003e095414d82a90bda005c6b08cef02360b840b1401f803a0d0417a8fa5017608fc0278507091a164400f81230636193a00fc01d06823e9417a80bb009e141c11f848d003e00a403581210cee0d1a014c01d06820bd47d280bb047e013c283848d003e42bc3fa841f045a242c48a88af014e249a00fc23f009e3b542f983a50085007617e80ff029600a400f8571148a00747a9904d09c219846fa807705722964054822908da14bc26240ff803a00a417e801f1ea610cc188900306820eec286401f85fa0074014801f01563fec21a85511c66093c129849f015a00cc219908d0aa60e6c6f0401f803e1432033cdf51e79007e00e82fd005210dc11d83530a46133c21a81cd003e0d040a5826f047e0854204802d85da40d200fc43506a60414283840900a640d200ec2fd0052007c00e866109c23d4c2b886e300ce00b408e8cd30a5214bc0d58e91057a03fa08ec7db1f66041a016c067003a00a400f85711ea61384296866104aa17b40168cd30a5214bc0d483cc80cf00a400e857109c21984033850d0fb643140834067803a00a417e801f0ae23d4c270852d0cc2052c0168cd30a5214bc0db81ab097a17cc0338e910c960592016c02905fa00742b88a45003e1384330814b1dd6089c21e8df5072210ac114828f01021a1c168860b0c9606e4748401d803a047401680170a4900b617e8029003e00b40b4814b1dd604e20b4c14b1dd600bc0e68f83077504e612782530251047612a802c803b0bf4014801f005a052c775853109b6095410085f512e60074029803307b604a400b845d0bea001425e827d06e6045e13f81891b5d02f66828cc91aa636bc08981390d821b2408e8f4b1b7219f46ce402d805a1432018c26d1f8d00b6018802d05fa007c29980bd0cbe165c311842f0a9e14f205ec53305ce052c2f683cf0fea0f1c87e80bd1e8a011461a40bd837206ec0f7842b1f460fac058403185fa00a4018801e8033073400c40818c52189c07140318b22052c77581051f06073405e8214805b0bf4014801f0296141417e802901023e0c0e6814b1dd605a42808388803f00a417e802d003e045c018414d849e094c18280ea806300c417e81af0a6900c617e81a10bda10d41a0814d0a69007e17e80291dba0d041dd8031005e007c094c1290cf20b320d0c255005b00a417e802d034215c41a68117020e3ec43ed41a1805200b40d085350cbe0dc20d0c2fd005a197c0ccc1670a6905a632f8623067614dc6f981bc82bb13d4483403f917e00fc10d825c822f19847a9857108e900b650782fd06821fd40408029086a005c17381050bda14d433084e11ea615c421f8a4507f630d401641058b2209e405ec43f09ce133c05e40f995122d845ad816916bd036e537850914d9026602582ac807f277408290f1137500b64ce89af0cae12d2014c2fd0052052c016815d0cbe045c04c803f0156036c07c81ed005e0be4097864f0b2e11bc1c68ad515e62b7c3a38aec8133057408b802d033226d404c8af505c22bcc5628ae715aa2bb42538a210d65) (ReplayFast.packedGroup 6 0x196c08f800c802735341b88673043900361a2860f03921a0467d40078012007417a8ed504aa095c0068e0d03aa085400984330746001a009c255001a002400e82f51daa095c12881b5002e036c4cd400f828614d2006c01d04ae09440048ed505ea091c2c8864f025219d466f40098012007417a8041049e094c4138ed5001e02ac0069013093e004c84a82690a65004e1a2903106b23ca2007c00900b6002400e82f5001e0104009824f04a612cc4138ed51f4a0d0404685330052197c038834b068a072c1ac8033062e0f7c2f4862b051e440c0714071a12a102403b807103960a3c0d1819680ef197c019831707be17a431584288053005c0bd806900ee01fc04e8699072e111c59f86150051027669e84d4811b3e9412782f51daa0804298897305da075c1f74013849e007412982f51daa3e3410f815b03961a04019811f19e6004a020c00900b600747d283410012008c00784b31daa0b9c05b8041008629640548053213e0a3a021c02304b2087433d819c808300747d2834105ea0024007823500460f1c259804109d6029c02181b9085600741e382351daa10b2021c3410a0e102402281b903ce0d0c021809d0119029e2cb8623080e37e461b409d85ce17b4690836518450236240808c80833e941e382351daa0274283811f1f8e029c0f780411f4602c406785310bea18ec1f8800513e202d2053c1e307dd02760dc842a80930c9c225400f803a0bd4004825504a212cc4138ed505ce003c0118591009202dc04e85f30822029a05bc359053a0b6a053c59104ae3b542f98085088616cc80982931f4219ec638409d875209a42318e370862038a045c9d701f2273c4e481bf1c42085a007c009001e016e0aa814b0a69003e00e82f50012095425980230092003c1a28d7d08723c4c3408cf28093164432f86230a6e07ea007c255001e010e4cd816f14be292452a80c10abe03ec537400f8012007412a8fa506823b54128825700920ebc04682e7003a0ebc33587ab0dee1e943a28255004616440c782571daa14cc00785b3071a0e7c149834f089a062c170881900b60a240798042801f3e9484a82550046063c17a82570966209c0d581b903761064205800f17a202c406780e50afa010c1b283631a3e343418c89ec80870ebc33587a50ea61d140218a53148e2974517844d1c4e4192021c3af0cd61ebc38b87a50ea6062c84982e110320b0c279861306d611dc2578c710846010c2a1808b03e615fc72a408d931626640cd8992801f164417a88271daa003c08782150876038a024c4a3028d007e0a1814f0065002600e82f5001202ec860801f1daa023404e865f009203640628295022a013c20485350286086418b82ed1e7233cc1e185e9016e17d204ec08d003a0bd400480bb2182007c2f680490536005c18584090552244c61a809d036214d204ec151074e106a024c08d003a0bd400480bb013a08fc024409d803a215c870408d803a002400f825505ea02ec11f848d08b60c2c0278ed50a6a0a941d182d68013002400e84b31f4a0d0400f82f5013a036412a8017011a0d2c0df80d9130a25fc4bb89690d3625ba046c0d904aa063c17a8ed505160aac15480a7011902de33d881f068e11ac23482ed03a209a2046c17b01b2197c4898457006a02dc33e8963130a02344bf897712d2261c4b786f50abe03ec1448c7701da351a05bc3470d0e02dc81182e30af900d63098034814f14c410083d90bea178c48989850c2625fc3498986813b197c00e84b305ea029c0478235078e08fc02485970c46193c0fd853109d500d64c2811b12fd002600e8fa505ea027412a8009006a03bc1a5834518de07646e5802f0cee019a077c0170bda0d0415582a9031e115c63c853303760fcc3d08c0a817b02343c882e10c6a18544c1408d8ed640344bf4035803e027412a8009002e00742f68253049e3e941a082f51daa14c4135820907da019c33a81ab037219dc7c082a908ae25a46958b668013007400f809d04aa17b4129824f1f4a0d0417a8ed505363e340ad8c6f011a06fc1ac85870b3a03bc01a80091226058c1c681650dea02f405284610102183205ec2af05ba0a14132893c8013007476a801f1f4a12cc04e8255049e094c14d815b05ea31bc7c681bf18520d6404685870b3a00d407785ed0682063c27685310012001433d867d071a06ec3068dd708c2310415782dd020a059437a8285130e02f4255893682cb1dac3a985a517122dc474d8b7e820b27444e5855f13b100d607785ed06820ebc33587a50ed61d4c01a8105071a058e299826903761082077d0b701dd04161d7866b0f4a1d143b585a5127204140b282e102c505965b78e1316a9058e3d586f71b7e25e2082c9c3077a273201ac0090cf60e3430685a5084600d204ec09d1259023663781050119027604e890a820b0d14340860a81f3273c4e4899713ad00d64b8896b1b82259200fc105009e007400f80f9018a045417a865f04aa02ec86080d9002e3b540b1814304320c5c79c80350bd1058e00e810501f2007c0628535022b0bd476a825302920c4a082c01d003e03e406c801705ea0954129824f09663e941a0865f1daa04140b281150a6626144bf81691c060f7c1f1803302e6178432481710afa088c0b18da71b6a0d6c2af850a82e73cfc097867b068d05a600b85e3006b)) (q (ReplayFast.packedGroup 6 0x75400b401d80f62e4a00bc22d04ba22dc009c8c709290036003800105e608fc12a8663001a3dc41538c03219e1a1c06e80e1067a15f47a8805f030e3f940178e23004214d2006c007047e094c04a800d0023082429a400d812a001c00082f304a6198c327811f047e0a5c197827b04aa17b4088853500020bcc331864f0b0e001c1548255081213b411684fd1e1a00346528bad1a4200ec5ea800f9e2204f2006c9b5118e2442003c0010cc60bcc00382fb06ae38747eb833d07fa00262cb847f020d001e7d38bbb0002198c17980070c9208fc7f08e1f01ba0caa003cbbb0cc64314327824b067a131c3038f510ab1000600e8ed505ea001c33080091f1200340a5852d1d2212cc007834b068a072c1ac801104a6095412782ed05221cec271812d20ae3ce400b908d0cc214bc0dc81ab037600142f881410a5202d40128d491aae33e465d8c2b1a5e369c6d280650d0a04340808bad070a08dc089800101ce07d402e4011803a3b5417a8007001200347488023001e0d140dc80110c9219ec30540118696072c330864f0856047a007c0070012003400e82f51d2212cc29686611daa08fc007825304aa0a6c15482ab0522005c39d905706fe42340c7852f037605042f88d491ad230ac14183ca801f002400e8007001a0bd4748814b1daa008c014840914490036003801d00123e2433082f51daa003c099814502aa1164006834b068207840098255049e0eec176873b025a415c84685ed002e01a42298e070021004e00e800905ea003c0a98145000e198476a81910416010a006c00d0012007476a80070cc2003c14c82f500c6055482b837f211a412c2c9873b053604cc00b82a90a2e004600b83410bda0122004c0070cc2007417a8ed500120044270857100260d2c0ea801f006a06cc1cc8f3908c900d6129824f0069007e17a8ed506823dfc7d285291e720c72009c01d000e1984008857109c2002417a8ed50532004c129803507323ce400f40358ae2138433082f51daa3e940b580331e7206ac294401385320a6c17a8ed506823e9412a84590a523ce41aa81e500cd004600e82f5000e1984004801118de0d2c6e580bb1f4a0d040ec802f00360d141ac86af04aa30a427f8013002e14bc2fa80050a5a0f044bf8963072a35246ab8cf9197608dc15d828d0dfe39b47b981b91a5d004e00e801105ea02ec7d283410696002463781d9005e006c0038dcb04aa0d141ac8c291daa03640dd85ed0a5a14bc33080050782004c29480b500ca040479482ae802300240038661003a0bd476a8299002200d4129801f024a3ce41cc902304be010201ac01d00220bd422c800905320a6c00386611daa0d0400b825504a60aa40928035022a079416c80418cfa0d1a01ac5ed08ae3582008c00f0012007414d801704a60bd412a829921820a2c0038ed500221cec18080330c9205d429781310bea0d0c0208515006a178a020c6490cc207dc3434011803a0bd400482550536005c1298299000e3b5424880331226412c2c3897f0b4e1dcc37c8983127a115c6df400f803a0d047d240098a9a007417a8009068a0d641a5800f000e198476a812d002213840ea83110d5e193c053811f0b22353487e83fb0bda14bc1888005097a02d4009d06100ad004617a8ed50052023a004c0111c16004400486852182001c00e82f51daa00a4009859711f100a62c8831e8027007400480070cc20bd4287864f0b22004a004c0111c164304003801d05ea3b5414f80090b2e188c181825711f1002600e8ed505ea001c0048649063e004e49682e50ce1002600e80070cc2002400781b30a5e17cc0d58ed505ea0044296812d053e0d0c32781310a5216441768f31000a41dc2334011800e198400e82f5002213842b88ea30d0d004600e879f000e198417a801120462f04078864f0b221532008c01d0f3e003c003866105ea1a1c1698bbf1d463df400384e5003a0bd482586611daa0a7c08e860505660c7c02282ed009617b4235852f0a220b2a007c0070cc2007417a8ed5001a0d2c1a08fa5009e02ec09082d909b60642006c0070cc200741a0800985ea3b547d2804f047e0494283864f032216442074007803a0bd4004800713d6073c707826d0cfa121a003c009003a0bd476a8013049e094c056800705aa00bc66f867d056d001e0098009001e0034014801d000e14cc76a8253049e02b40e982f500220d6433b82690276019a008c2b7073613c2007c01d00823e940998007001a00a476a801304a6002412780ad05ea004400782d48023005c008807f088a40343b8874909d101061a0830b003a3b5400982530012093c05682f500820b540ea81ab02610106003800d0052005c0088017130a02f44c340298026094c1278009003a3b5401480410a3638941d090e5014a08ba020ced506820c2c13581ab00e600ca014c013049e003400b8007003a00a47d28e25022a08b42f68d2909260572014c0130012007476a8253049e02b40068017000e0bd41a0830b0a62080400285f5097a25cc15c82ed04b628d408b8f870d0611e407f4013801a1532008c9e31382277c4e38427139500360038009003a0bd40088f8d03aa094c00640118012007476a80130022148c7c081d5053e04a4029804b2069004e49680070012007400984b3092e197c2cb86230a4d003600e82f51daa) (ReplayFast.packedGroup 6 0x4247fa803f001f32945d6803b001e026a015c0050002001c331802b06e21274507402b800200140038029846a009e0188047009611f2003cbc70cc60bcc12b825504a2164400380890c9e0514095833d025e0d7c76440258672144c79d401595ce07f4562400980fa2bb2002c0010cc6001419f80091daa0d5c70e8fa506ee385443f81d5047a053c13190008013000400282f3005600240af873b04ee245c8088332801300ac00080050012245c81e824f04a6050c02f8262801300041798663000a002481e8151028600ac013802504ee093c07a833b054e00dc1298029002a0cfc0bb853308420124807826880930004002802b0012009c012827705e6198c1278253207a05440a18029002a14cc07a833b054e00dc2108f29015e0aba01bd00f00e900a61c38036804b0004012903c804f00140008009207a054412a802b049e03d40a182f3067e05dc33185f5005209dc2e1864f0912009c09f8052804b0cfc179819f1a05002600082f3000a00ac3318029009200940a88143029e002476f4049805200040158005057e40f40a78edf0bd614ca01ccfb71e0500262c780090b6500ae0008005067e198c17980290f2a04640cf830c80530004002833f0cc60bcc19c819f004b0004179908f0009007e15a80ea801316bc2444007a1c607fa002c00500023b5470e800705e60024090801f06d20c2c252401f9c2a38741ab866305e6400419e8c291ff215c463482d30c061b9c2b7862e801300040028ed5000e08b470e8e1506ae198c179823f003e0cf480082cf002a1cec00482a3095a095412982ab05660adc01983610b8605fc2ae8065021e126c012853b04d2097424c81610b021d843b1876b0f4e40343388902804b00040028ed5000e08b470a82f30cc638741ab801f067a4004004823f059e0a8c15584ad002a094c1b08065021e126c39d82b30aba170c3248255061a13fc12e84990b021d843b1876b0f4e00e43388d66803f385470e83570cc60bcc614812709c215c46348ea304a63d4c17b86e6800b007c00082f3000e001413a891704a60ed460180250616005433180290246035c2e1822d032a22c2014c27504ee0bcc39d900f06a900960008005003e09d400382f3122e38bc192825300520d842b880248053007c00082f3000e001413a891704a60ed46018277201d009613a8361020603a42bd81da803f001400082f3003e009418580d71a05009648b8253000a001c00082f3004a0f940148ff90ae2400c19b4029800e00140008917049e094c179873b00be01a2012c53b003f001c0028917049e0004179873b003e017c1aa401f8002001c1798005122e0954129824f0e7608b402f831300d206047cd852b0bea420c25d40178002198c179828709b2007c781400d8b2e188c47c4005800e00040068005047a3fd43ca80d3122e005c185815902d9005e0068ff501a608f4003800105e61e546518f6f0ae2198c06e81db002e17b4066822b002a009200bc2f307a609c40c08ebb08a900160069001000e000433182f3208a077426c8249002209ec79a8f6f01a6033406e82c903b6005400b825507aa17b429580051bc2146416284fb06fe084200bc001000e0bcc822824909b2005c76f801f82ae015a00bc001000e0bcc822859306aa0122006c00d000e000433182f3061e005c027830b049e095419a83390bda0d740c080d7208a00a47b885a119d600ac79c837f0a564104002805b00f23ca433d8c3500b2007a02dd041000a12f41b74029a022047a00bc00d000e000433182f3009e0c2c19c8513030214746a280d71e0606442d6852b076620f482080d506dd003648b8001049e095403885ed045a38bc00683231ee200a425d400d80e2016c48b800105e6093c003853b04aa0f7424885ed1c5e198c19e85190a26060c05c8f6f00ce00342c3802b06fe00a4210806f002e1e943b585a7045a1214690891080e3016c29d800105e6245c12a85ed045a093c1298e2f000e04b4038835d06464044019806909ca15c47ca840d097501a60198069020501c6331833d0a3206047b780330c52404202ecb39007a240a02dc00700020bcc82281dd00b601a4000800705e6411412186630a5601741268f6b05d901a633184550302076c1af833c80bf031c06982e921d9017612a84d90a560edc27e405b800e136400082f3208a090c024825900af05e44f94049800e136400082f3208a16bc27e40078002198c00380491daa0bcc17d823306ae38747eb833d04ea0d5429a40538652252a024c535000e0004179814902ae245c02482330616093c198813704ee4042024c0070292000433182f309f20c2c19880c31fea0374030400d8cc60bcc12590011ee2433c3438ea70679001e00080071c2a0032013c027005613aa006c00d0c920004331853509ba13dc26f891704a6093c1008df70122025c06380d108d6130c72d805f128200f445840438c920bcc17f809304f501061af817d067900d6331818704d20d7419e40299de2381c1574025861a0c9425d402181963cca006c001001a0bcc331864f0b0e252c4638944803f08b44878d151a2e39147418082802f19c44a54011817e328a006c5350a720eb427e4007800e094c11f8095002200041798007001a0d5c3318e2f03e20cf400a8e1d037e0bec1298255012a193c16a85870b86))) (q (q (ReplayFast.packedGroup 6 0xf4c00b801109c23d4c2b8834d05ee36841fd82b903ca296419182310d0e042c00f40118cc6011c022804b06be060c009400f800200145e38663001e004429a400f800a00045e38135000200145e3866305e607a40078235008e0114025835f00273b7c19e400f800a00045e38663033100260008005178e3b740078009000a004c0a28155003600040028009001e004c5e381348027000400380050cc638bc0a68253062e165c1fa400f800200145e38edd001e001c002801300020024179873b06160eea009c00f000200145e382f3000e0024129824f0602198c009873b006613940c081e50af211540e2830304aa43f429d8515002a00642108ef11d8e0a0200cce892206130a00ac55d03f2161c33185c31c0a0b1c19e835d00ca028400e8019002a0884470401d8032005402e8af30b0628cc8064019918e2af401e88da802705540b38253083a02ca007c001000a2f1c007901d0a69003e0008005178e14d4004824f04a609540008007000a2f1c33182f321460554100831304120e341bf83bf0c9e3c8420a85870b2e3b242018413037e3f5c00785e306421a1c2ae80210462097400988e5120e23d42a3801c801f002412a800700020bcc3318253049e08243278597000a0554100837f077e104c2c3841506263c84088838d09da2f1c309862b0c5a02fc07180e50142440c10d8307001e061404588c7157a03244e94009800200145e38663001200640088535003700140038001178e198c17982f709c23fe47a9857102a641247b781e5064638ba008c16706e100260048001000a2f1c76e400980220024006c001000e198c179801b09ca00e2004c001000e0bcc008873b0cc60014004802502a6018c16a82750992009c006802a804f0bcc39d8214804b009c002401f8b7e3cfc03540118002198c0028049001305540b38028800f00040028bc70cc60bcc00380091daa0d5c70e8e1505f6072c80083d3066a0cf484a84090616004200ac4d1166100460f78a57226218bc6344009800200145e3866305e6002400a81450022093c76e806305da33cc84640118002198c0088005002a054c781830b05e605145e38edf004900560028009000e00045e38015049e02ac7d781ed040e08c40668109054e40c200ac001000a00440038bc70cc60bcc1e3823500ce005429a84e1008a037406f835f0af6013200ac2350cc60dc4023804b1dbe005406e80df006d005682a8ec8802300140048001178e439c00881450059004600480050002095487382510cc6059c0038bc705e6007c017801500763b240978127039a193c2d685af04ce028c0f18031009e00d419e8ff5002203847b784490aba118c24d86710f5a1d942c08a04806b0d7433e80e318360f8429d401581ba3fd400a401f800a0004717800921ce09441798257000e2f1c331808507a6085415a801f0be633cc32783d1097200d47fa83211946037404f40358972198c01a80dd006f0d7c317833d099642ea015ca0b13fa27fc1dc8a06802b198c0204009800200145e3802b002a198c1798043049e0c2c0038edd0012018c27384b7018612fc0304009800a00540aa8043049e00ac000866305e601441858153026617b45e38edd00c600dc79c86490186077c29a80f700a63bc404c853b001210841f48ff5186a069a029c14508e607ac08581ad00d5010e0158005002a0554099800708e10056021824f04a600040158007000a2f1c76e805307ea388c00a803680a700140008bc71dba010c12782530cc60bcc01982ed19e608040298f530a69014e0028001178e3b74021824f05e6198c176820104a600cc79c80370c9214d407b80458e123b22021c0010cc600ac1798007078e019c3248235000a2f1c0138ff906e214d2015c001000a2f1c01581451dba00b6185825104aa198c17983d303220cc4043802c80630b9c0c68193119100ae002800104aa001c128866305e6095c018802b025e193c2d6804301623e8c06680cf0c5e0cb44fe8a0508f6129c6dd404383de086c19689fd140a11ec064402d80c2010a015c0271dd6007a003c001000a2f1c33182f3000e3b541ab8e1d104e385417d829f0396400409682ed07a60cf41498063070617b4204804503de08c429d810b0801001e003805f000e093c002802b02a605540a2811f006d001e0008005000e00ac0aa866305e60c2c0a982591dbe013c1218d45067100ae0008005000e2f1c33182f300563b7401f83530a4608fc20481cd005900fe5e3866305e600fc7d780ab008e07b40e2812f0462193c70d810902160d44532403f9dba198c11a80470146012c76f821d0cf6020419e820f217500ae0008005178e0bcc015805f007e04e40e690bb00d9013e000800500932f1c29a403f80020014003802b002a093c12985ed178e0bcc76e80370c92161c2ce811f21fa3c84764803b007e077c470825d14ae08c40f1810b088200f4562403f83be17b433888c70f5a1d9401f8abd11b6097429d83f314ae08c40f1810b088203340848055007a3fd43d08bac80773bc485c81ee806f00040028bc705e6040c29a4015849e094c00085ed000a2f1c33182f309da40741008209071a0edc17684150c9e14ac0888f210b0e3b240df81df006e2bd40b28761002a238201bc1bf178e19c43d287ad0ed61d942d2849504ba08c40f180cd01ca) (ReplayFast.packedGroup 2 0x1400480070002198c006800b028a0bcc127806305da03f4846400b8012001400680ab00022f1c33182551f5e07b412782070462033400581091ff604bc818803f1cbd00360028001000e198c179800f0e760034008815300c60b5413a830b07ed0046007800d000e0004179873b000a00245e386631c5e)) (q (ReplayFast.packedGroup 1 0x3b5470e8e150396000c1298299062e0c4c1808534800738740e5834906ae3b54011819d0676041c07e848f2142000c0e38366801300040028bc71dba) (ReplayFast.packedGroup 0 0x105e600145e380070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29960 : (runProg 6 (evenMask 217) (s29960,get4 s29960 0) p29960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h52 h54 h64 h82 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s29960 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4114 u14 14) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R (R Z5226 u22 22) u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1845,(R Z6829 u28 28),Z1845,Z1845⟩,Z2757⟩,⟨⟨Z189,Z4598,Z189,Z189⟩,⟨Z969,Z5460,Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z7014 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z364 71),(R Z4891 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5667,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z7278,Z2204,Z2204⟩,Z3522⟩,⟨⟨Z535,(R Z5047 u14 14),Z535,Z535⟩,⟨(R u65 Z1698 65),(R Z5833 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7736 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4226 u22 22) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z777 32),(R Z5258 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1867,Z6851,Z1867,Z1867⟩,(R Z2851 u63 63)⟩,⟨⟨Z287,(R Z4682 u120 120),Z287,Z287⟩,⟨Z1070,(R Z5497 u124 124),Z1070,Z1070⟩,⟨Z2038,Z7100,Z2038,Z2038⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R (R Z4929 u14 14) u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5721,Z1372,Z1372⟩,⟨Z2226,(R Z7442 u52 52),Z2226,Z2226⟩,Z3644⟩,⟨⟨Z577,(R Z5098 u84 84),Z577,Z577⟩,⟨Z1743,Z6720,Z1743,Z1743⟩,⟨Z2556,Z7798,Z2556,Z2556⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4379 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5279 u22 22),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1919,(R Z6881 u52 52),Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z315 7),(R (R Z4766 u84 84) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5538 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),Z7155,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3412⟩,⟨⟨Z467,(R (R Z4968 u14 14) u29 29),Z467,Z467⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5750 u120 120) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2310,(R (R Z7595 u28 28) u52 52),Z2310,Z2310⟩,Z3691⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5146 u84 84) u124 124),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1762,Z6743,Z1762,Z1762⟩,Z2642,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4518,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z922,(R Z5299 u22 22),Z922,Z922⟩,⟨Z1957,Z6900,Z1957,Z1957⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z332 71),(R (R Z4824 u29 29) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1200 32),(R (R Z5566 u29 29) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),Z7240,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3449⟩,⟨⟨Z500,(R Z5017 u14 14),Z500,Z500⟩,⟨(R Z1600 u96 96),(R (R Z5786 u120 120) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2405,(R (R Z7695 u28 28) u52 52),Z2405,Z2405⟩,Z3759⟩,⟨⟨Z679,(R (R Z5185 u84 84) u124 124),Z679,Z679⟩,⟨Z1796,Z6780,Z1796,Z1796⟩,Z2661,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),(R (R Z5230 u22 22) u29 29),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1850,Z6836,Z1850,Z1850⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4638 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5471 u124 124),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z7042,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3317⟩,⟨⟨(R u71 Z368 71),(R (R Z4901 u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5684 u120 120),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2210 u44 44),(R Z7341 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3579⟩,⟨⟨Z543,(R (R (R Z5059 u22 22) u29 29) u84 84),Z543,Z543⟩,⟨(R u65 Z1704 65),(R (R Z5841 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z7745 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4242 u22 22) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,(R Z5262 u22 22),Z795,Z795⟩,⟨Z1894,Z6860,Z1894,Z1894⟩,(R u127 Z2866 127)⟩,⟨⟨Z291,(R Z4699 u120 120),Z291,Z291⟩,⟨(R u82 Z1103 82),(R Z5522 u29 29),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2046,Z7123,Z2046,Z2046⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R (R Z4933 u14 14) u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5729 u120 120),Z1377,Z1377⟩,⟨Z2241,(R (R Z7451 u28 28) u52 52),Z2241,Z2241⟩,Z3651⟩,⟨⟨(R u108 Z581 108),(R (R Z5105 u29 29) u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z7810 u52 52),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4410 u29 29) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R (R Z5283 u22 22) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z6886,Z1923,Z1923⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4782 u22 22) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5543 u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7165 u52 52),Z2083,Z2083⟩,Z3422⟩,⟨⟨(R u90 Z476 90),(R (R Z4975 u14 14) u29 29),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5764,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7610 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z629,(R (R Z5162 u84 84) u120 120),Z629,Z629⟩,⟨Z1767,Z6749,Z1767,Z1767⟩,Z2646,(R Z3967 u124 124)⟩⟩,⟨⟨⟨Z155,Z4540,Z155,Z155⟩,⟨Z935,(R (R Z5305 u22 22) u124 124),Z935,Z935⟩,⟨(R (R Z1974 u110 110) u118 118),Z6912,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z336 7),Z4862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5573 u29 29),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R Z7249 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨Z514,(R (R Z5027 u14 14) u124 124),Z514,Z514⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5794 u124 124),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2423,(R Z7710 u52 52),Z2423,Z2423⟩,Z3775⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5210 u22 22),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1813,Z6786,Z1813,Z1813⟩,Z2665,(R (R Z4068 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4171 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z5247 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1856,(R Z6841 u28 28),Z1856,Z1856⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4654 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5476,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u71 Z2019 71),Z7050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3323⟩,⟨⟨Z387,(R (R Z4915 u14 14) u84 84),Z387,Z387⟩,⟨Z1352,(R Z5695 u120 120),Z1352,Z1352⟩,⟨(R u108 Z2217 108),Z7416,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3615⟩,⟨⟨Z547,(R (R Z5065 u22 22) u84 84),Z547,Z547⟩,⟨Z1723,(R Z5857 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2538 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4330,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5266 u22 22) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1900,Z6866,Z1900,Z1900⟩,Z2888⟩,⟨⟨Z296,(R (R Z4737 u14 14) u29 29),Z296,Z296⟩,⟨Z1129,(R (R Z5529 u29 29) u120 120),Z1129,Z1129⟩,⟨Z2050,(R (R Z7135 u28 28) u52 52),Z2050,Z2050⟩,Z3378⟩,⟨⟨Z436,(R Z4955 u14 14),Z436,Z436⟩,⟨Z1385,(R (R Z5736 u112 112) u124 124),Z1385,Z1385⟩,⟨(R u108 Z2283 108),(R Z7481 u52 52),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3663⟩,⟨⟨(R u108 Z587 108),(R (R Z5110 u29 29) u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1754,Z6733,Z1754,Z1754⟩,⟨(R u82 Z2602 82),(R Z7830 u52 52),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5288 u22 22),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1931,(R Z6891 u28 28),Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u71 Z324 71),Z4808,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5547 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z7192 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3428⟩,⟨⟨(R u90 Z482 90),(R Z4996 u14 14),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u32 Z1559 32),(R (R Z5772 u112 112) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2339,(R Z7621 u52 52),Z2339,Z2339⟩,Z3733⟩,⟨⟨Z637,(R (R Z5170 u84 84) u124 124),Z637,Z637⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,Z2651,Z4002⟩⟩,⟨⟨⟨Z160,(R Z4562 u112 112),Z160,Z160⟩,⟨Z943,(R Z5419 u29 29),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6980 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),(R (R Z5579 u29 29) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7260,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z520,(R (R Z5036 u14 14) u112 112),Z520,Z520⟩,⟨(R u1 Z1666 1),(R Z5805 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2439 127),Z7717,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3782⟩,⟨⟨Z705,(R (R Z5215 u22 22) u112 112),Z705,Z705⟩,⟨Z1817,Z6807,Z1817,Z1817⟩,(R (R Z2716 u84 84) u124 124),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),(R Z5252 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1861 108),(R (R Z6846 u28 28) u52 52),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2831⟩,⟨⟨Z247,(R (R Z4666 u112 112) u124 124),Z247,Z247⟩,⟨Z1054,(R Z5488 u112 112),Z1054,Z1054⟩,⟨Z2024,(R Z7072 u28 28),Z2024,Z2024⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R (R Z4925 u14 14) u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,Z5711,Z1361,Z1361⟩,⟨(R u108 Z2222 108),(R Z7434 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3620⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5070 u22 22) u84 84) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1735,(R (R Z5866 u120 120) u124 124),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z7762 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4362 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R Z5271 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1908,(R Z6872 u52 52),Z1908,Z1908⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4753 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5534 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z7147,Z2057,Z2057⟩,Z3385⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R Z4960 u14 14),(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨Z1391,(R Z5741 u124 124),Z1391,Z1391⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),(R Z7586 u52 52),(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩,Z3672⟩,⟨⟨(R u108 Z591 108),(R (R Z5141 u84 84) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1758,Z6739,Z1758,Z1758⟩,⟨Z2632,(R Z7846 u52 52),Z2632,Z2632⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4490,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5293 u22 22) u112 112),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6895,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4819 u29 29) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5553 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z7216,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨Z488,(R Z5006 u14 14),Z488,Z488⟩,⟨(R u127 Z1594 127),Z5779,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7671 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3754⟩,⟨⟨Z647,(R (R (R Z5176 u84 84) u112 112) u124 124),Z647,Z647⟩,⟨Z1790,Z6764,Z1790,Z1790⟩,Z2657,(R Z4022 u112 112)⟩⟩,⟨⟨⟨Z164,Z4576,Z164,Z164⟩,⟨(R Z964 u84 84),(R Z5427 u29 29),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6990 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z4886 u112 112) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5657,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2166 108),(R Z7270 u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3515⟩,⟨⟨Z526,(R Z5042 u14 14),Z526,Z526⟩,⟨(R u65 Z1689 65),(R (R Z5821 u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2444 127),(R Z7725 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3787⟩,⟨⟨(R u7 Z714 7),(R (R Z5220 u22 22) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,Z6813,Z1825,Z1825⟩,Z2735,(R Z4099 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4122 u22 22) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R (R Z5227 u22 22) u29 29),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1846 108),Z6831,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2758⟩,⟨⟨(R Z190 u84 84),Z4602,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R Z5462 u124 124),Z976,Z976⟩,⟨(R u7 Z1997 7),Z7017,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z365 71),(R Z4892 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z5668,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7284,Z2207,Z2207⟩,Z3524⟩,⟨⟨Z538,(R (R Z5049 u14 14) u124 124),Z538,Z538⟩,⟨(R u65 Z1700 65),(R Z5838 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7739 u28 28) u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4234 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z778 32),(R Z5259 u22 22),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1871,(R Z6854 u52 52),Z1871,Z1871⟩,(R u127 Z2862 127)⟩,⟨⟨Z288,(R Z4684 u120 120),Z288,Z288⟩,⟨Z1072,(R Z5503 u120 120),Z1072,Z1072⟩,⟨Z2041,Z7102,Z2041,Z2041⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4930 u14 14) u22 22) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5723 u124 124),Z1373,Z1373⟩,⟨Z2232,(R Z7445 u28 28),Z2232,Z2232⟩,Z3645⟩,⟨⟨Z578,(R (R Z5100 u84 84) u124 124),Z578,Z578⟩,⟨Z1744,(R Z6721 u28 28),Z1744,Z1744⟩,⟨Z2560,Z7800,Z2560,Z2560⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4382 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5280 u22 22),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1920,(R Z6883 u52 52),Z1920,Z1920⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z316 7),(R Z4774 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5539 u29 29) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7156 u52 52),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3413⟩,⟨⟨(R u90 Z469 90),(R (R Z4969 u14 14) u29 29),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1487,Z5755,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7603 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R Z625 u29 29),(R Z5151 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1763,Z6745,Z1763,Z1763⟩,Z2643,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4526 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,(R (R Z5300 u22 22) u120 120),Z924,Z924⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6907 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z333 71),Z4855,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u22 22),(R (R Z5567 u29 29) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2123 121),Z7241,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨Z503,(R (R Z5019 u14 14) u124 124),Z503,Z503⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5790,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2406,(R Z7703 u52 52),Z2406,Z2406⟩,Z3760⟩,⟨⟨Z680,(R (R Z5188 u84 84) u124 124),Z680,Z680⟩,⟨Z1797,Z6782,Z1797,Z1797⟩,Z2662,(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4150 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),(R (R Z5231 u22 22) u29 29),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1852 108),(R Z6837 u52 52),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4642 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5473,Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z7043 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3318⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5685 u124 124),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2212 u44 44),(R Z7357 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3610⟩,⟨⟨Z544,(R (R Z5062 u22 22) u84 84),Z544,Z544⟩,⟨Z1706,(R Z5843 u112 112),Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4246 u22 22) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z805 u96 96),(R Z5263 u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1895,(R Z6861 u52 52),Z1895,Z1895⟩,(R u127 Z2868 127)⟩,⟨⟨Z293,(R (R Z4722 u120 120) u124 124),Z293,Z293⟩,⟨(R u82 Z1108 82),(R (R Z5525 u29 29) u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2047,(R Z7126 u52 52),Z2047,Z2047⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4934 u14 14) u22 22) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R Z5730 u124 124),Z1379,Z1379⟩,⟨(R u108 Z2270 108),Z7461,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3656⟩,⟨⟨(R u108 Z582 108),(R (R Z5106 u29 29) u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1751,Z6726,Z1751,Z1751⟩,⟨Z2589,(R Z7817 u52 52),Z2589,Z2589⟩,Z3862⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4414 u29 29) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u65 Z854 65),(R (R Z5285 u22 22) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z320 71),Z4801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5544 u29 29) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z7178 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R u90 Z478 90),(R (R (R Z4977 u14 14) u29 29) u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5766 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,Z7613,Z2332,Z2332⟩,Z3715⟩,⟨⟨Z631,(R (R Z5163 u84 84) u124 124),Z631,Z631⟩,⟨Z1770,Z6753,Z1770,Z1770⟩,Z2647,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z156,(R Z4542 u120 120),Z156,Z156⟩,⟨Z938,(R (R Z5307 u22 22) u120 120),Z938,Z938⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6915 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5574 u29 29) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2131,(R Z7250 u28 28),Z2131,Z2131⟩,Z3500⟩,⟨⟨Z515,(R Z5030 u14 14),Z515,Z515⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5796 u112 112),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2426 u63 63),Z7713,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3776⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5212 u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1814,Z6788,Z1814,Z1814⟩,Z2695,(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4178 u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z5248 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1858 108),(R Z6842 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),Z5477,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),(R Z7051 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4919 u14 14) u84 84) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5696 u124 124),Z1355,Z1355⟩,⟨(R u108 Z2219 108),Z7418,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3616⟩,⟨⟨Z548,(R (R (R Z5066 u22 22) u84 84) u112 112),Z548,Z548⟩,⟨Z1724,(R Z5858 u124 124),Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z7754 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5268 u22 22),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1902,(R Z6867 u52 52),Z1902,Z1902⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z298,(R Z4745 u14 14),Z298,Z298⟩,⟨(R u7 Z1132 7),(R (R Z5530 u29 29) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z7138,Z2052,Z2052⟩,Z3380⟩,⟨⟨Z440,(R Z4956 u14 14),Z440,Z440⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),(R Z7486 u52 52),(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩,Z3665⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5112 u29 29) u84 84) u120 120),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1755,Z6735,Z1755,Z1755⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7832 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4478,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5289 u22 22) u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1937,Z6892,Z1937,Z1937⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),(R Z4810 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5548 u29 29) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z7195,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R u90 Z483 90),(R Z4998 u14 14),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5775,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7625 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3735⟩,⟨⟨Z641,(R (R Z5172 u84 84) u112 112),Z641,Z641⟩,⟨Z1787,Z6759,Z1787,Z1787⟩,Z2652,Z4010⟩⟩,⟨⟨⟨Z161,Z4566,Z161,Z161⟩,⟨Z956,(R Z5420 u29 29),Z956,Z956⟩,⟨(R u7 Z1984 7),(R Z6982 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z341 7),Z4879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5582 u29 29) u124 124),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7265,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z522,(R (R Z5037 u14 14) u112 112),Z522,Z522⟩,⟨(R u1 Z1672 1),(R (R Z5814 u120 120) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z7718,Z2440,Z2440⟩,Z3783⟩,⟨⟨(R u7 Z707 7),(R Z5216 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z6808 u28 28),Z1818,Z1818⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4214 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R Z5253 u22 22),Z758,Z758⟩,⟨(R u108 Z1862 108),(R Z6847 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2832⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4677,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1058,(R Z5490 u112 112),Z1058,Z1058⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,Z3339⟩,⟨⟨(R u1 Z401 1),(R (R Z4926 u14 14) u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1364 u28 28),Z5713,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2223 108),Z7437,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3633⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5071 u22 22) u84 84) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1739,Z6713,Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R Z5273 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1909,Z6875,Z1909,Z1909⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4754 u29 29) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5535 u29 29) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z7150 u52 52),Z2069,Z2069⟩,Z3386⟩,⟨⟨(R Z464 u26 26),(R Z4962 u14 14),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1392,(R Z5745 u124 124),Z1392,Z1392⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),(R Z7589 u28 28),(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩,Z3675⟩,⟨⟨(R u108 Z592 108),(R Z5142 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1759,Z6740,Z1759,Z1759⟩,⟨Z2633,(R Z7848 u52 52),Z2633,Z2633⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R (R Z5294 u22 22) u112 112),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),Z6896,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),(R Z4820 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R Z5555 u29 29),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z7217 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨Z493,(R Z5008 u14 14),Z493,Z493⟩,⟨(R u127 Z1595 127),(R Z5781 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2347 u125 125),(R Z7687 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3756⟩,⟨⟨Z649,(R Z5179 u84 84),Z649,Z649⟩,⟨Z1791,Z6771,Z1791,Z1791⟩,Z2658,(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z166,(R Z4578 u120 120),Z166,Z166⟩,⟨(R Z966 u84 84),(R (R Z5428 u29 29) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6996 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4887 u112 112) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5659,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2177 108),Z7273,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3517⟩,⟨⟨Z529,(R Z5043 u14 14),Z529,Z529⟩,⟨(R u65 Z1692 65),Z5824,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2446 127),(R Z7730 u52 52),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3789⟩,⟨⟨(R u7 Z716 7),(R (R Z5223 u22 22) u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z6816 u52 52),Z1831,Z1831⟩,(R (R Z2740 u54 54) u61 61),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4134 u29 29) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R (R (R Z5228 u22 22) u29 29) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1847,Z6832,Z1847,Z1847⟩,Z2761⟩,⟨⟨(R Z191 u84 84),(R Z4610 u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5467,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z7019,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z366 71),(R Z4896 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5670 u124 124),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2208,(R Z7285 u52 52),Z2208,Z2208⟩,Z3545⟩,⟨⟨Z540,(R (R Z5052 u14 14) u124 124),Z540,Z540⟩,⟨(R u65 Z1701 65),(R Z5839 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7741 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4235 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z780 u14 14),(R Z5260 u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1879,Z6857,Z1879,Z1879⟩,Z2864⟩,⟨⟨Z289,(R Z4686 u124 124),Z289,Z289⟩,⟨Z1074,(R (R Z5506 u120 120) u124 124),Z1074,Z1074⟩,⟨Z2042,(R Z7105 u52 52),Z2042,Z2042⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R Z4931 u14 14) u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5726,Z1375,Z1375⟩,⟨Z2233,(R Z7446 u28 28),Z2233,Z2233⟩,Z3647⟩,⟨⟨(R u108 Z579 108),(R (R Z5103 u29 29) u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1746,Z6723,Z1746,Z1746⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7801 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4386 u29 29),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u65 Z849 65),(R Z5281 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z6884,Z1921,Z1921⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),(R Z4780 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5540 u29 29) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7157,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3415⟩,⟨⟨(R u90 Z472 90),(R (R Z4973 u14 14) u29 29),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5757,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7605,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708⟩,⟨⟨Z626,(R Z5153 u84 84),Z626,Z626⟩,⟨Z1764,(R Z6746 u52 52),Z1764,Z1764⟩,Z2644,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4532,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,(R (R Z5301 u22 22) u124 124),Z926,Z926⟩,⟨(R Z1972 u110 110),Z6909,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3058 121)⟩,⟨⟨Z334,(R Z4857 u124 124),Z334,Z334⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5568 u29 29) u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2125 121),Z7243,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3470⟩,⟨⟨Z509,(R Z5023 u14 14),Z509,Z509⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5792,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2408,Z7705,Z2408,Z2408⟩,Z3762⟩,⟨⟨Z683,(R (R (R Z5190 u84 84) u120 120) u124 124),Z683,Z683⟩,⟨Z1799,(R Z6783 u28 28),Z1799,Z1799⟩,Z2663,(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4162 u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5232 u22 22) u29 29) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 Z1853 108),(R Z6839 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4650 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5474 u112 112),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u71 Z2016 71),Z7046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5687 u112 112),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2213 u44 44),Z7412,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3611⟩,⟨⟨Z545,(R (R Z5063 u22 22) u84 84),Z545,Z545⟩,⟨Z1712,(R (R Z5848 u112 112) u124 124),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z7749 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4314 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5264 u22 22),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1897,Z6863,Z1897,Z1897⟩,(R u127 Z2869 127)⟩,⟨⟨Z294,(R (R Z4733 u14 14) u84 84),Z294,Z294⟩,⟨(R u82 Z1114 82),(R Z5526 u29 29),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2048,(R Z7130 u28 28),Z2048,Z2048⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4935 u14 14) u22 22) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5732 u112 112),Z1381,Z1381⟩,⟨(R u108 Z2272 108),Z7463,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3658⟩,⟨⟨Z583,(R (R (R Z5108 u29 29) u84 84) u112 112),Z583,Z583⟩,⟨Z1752,(R Z6729 u52 52),Z1752,Z1752⟩,⟨(R u82 Z2590 82),(R Z7821 u52 52),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z5286 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6889,Z1925,Z1925⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R Z4806 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5545 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z7186 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z479,(R Z4991 u14 14),Z479,Z479⟩,⟨(R Z1499 u125 125),(R Z5768 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z7615,Z2334,Z2334⟩,Z3716⟩,⟨⟨Z632,(R Z5166 u84 84),Z632,Z632⟩,⟨Z1771,(R Z6754 u28 28),Z1771,Z1771⟩,Z2648,Z3990⟩⟩,⟨⟨⟨Z157,(R Z4546 u124 124),Z157,Z157⟩,⟨Z940,(R (R Z5308 u22 22) u124 124),Z940,Z940⟩,⟨(R (R Z1976 u110 110) u118 118),Z6966,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4866 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5575 u29 29) u124 124),Z1235,Z1235⟩,⟨Z2136,(R Z7252 u28 28),Z2136,Z2136⟩,Z3501⟩,⟨⟨Z518,(R Z5032 u14 14),Z518,Z518⟩,⟨Z1659,(R Z5798 u112 112),Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z7715,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3778⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5213 u22 22),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1815,Z6790,Z1815,Z1815⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4182 u84 84) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z5250 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z1859 108),(R Z6843 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4658 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5482,Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z7061,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨(R u1 Z392 1),(R (R Z4922 u14 14) u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5703 u124 124),Z1358,Z1358⟩,⟨(R u108 Z2220 108),(R Z7421 u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3617⟩,⟨⟨Z551,(R (R Z5067 u22 22) u84 84),Z551,Z551⟩,⟨Z1726,(R (R Z5860 u120 120) u124 124),Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R Z7760 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R Z5269 u22 22),Z811,Z811⟩,⟨Z1903,Z6868,Z1903,Z1903⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z302 7),(R Z4747 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5532 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z7145,Z2053,Z2053⟩,Z3382⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4957 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1389,Z5739,Z1389,Z1389⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z7581,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,Z3666⟩,⟨⟨Z589,(R (R (R Z5113 u29 29) u84 84) u124 124),Z589,Z589⟩,⟨Z1756,Z6737,Z1756,Z1756⟩,⟨Z2613,(R Z7840 u52 52),Z2613,Z2613⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z5290 u22 22) u124 124),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6893,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z326 71),(R Z4811 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5549 u29 29) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z7197,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3437⟩,⟨⟨(R u90 Z485 90),(R (R Z5000 u14 14) u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1591,(R Z5776 u120 120),Z1591,Z1591⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7647 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3737⟩,⟨⟨Z644,(R (R Z5173 u84 84) u112 112),Z644,Z644⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,Z2655,Z4014⟩⟩,⟨⟨⟨Z162,Z4570,Z162,Z162⟩,⟨Z958,(R Z5421 u29 29),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6987,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u7 Z342 7),(R Z4881 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7266,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3509⟩,⟨⟨Z523,(R (R Z5038 u14 14) u112 112),Z523,Z523⟩,⟨(R u1 Z1674 1),(R Z5817 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2441 127),(R Z7721 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3784⟩,⟨⟨(R u7 Z710 7),(R Z5218 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6810,Z1819,Z1819⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4094 u14 14) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4218 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z764 32),(R Z5254 u22 22),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1863,Z6848,Z1863,Z1863⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z269 u14 14),Z4679,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1064,Z5495,Z1064,Z1064⟩,⟨Z2033,(R Z7080 u52 52),Z2033,Z2033⟩,Z3351⟩,⟨⟨(R u1 Z402 1),(R (R Z4927 u14 14) u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,(R Z5715 u124 124),Z1369,Z1369⟩,⟨(R u108 Z2224 108),Z7439,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3635⟩,⟨⟨Z574,(R (R Z5088 u29 29) u84 84),Z574,Z574⟩,⟨Z1740,Z6716,Z1740,Z1740⟩,⟨(R u121 Z2550 121),(R Z7789 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4376 u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5274 u22 22) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1911,(R Z6876 u52 52),Z1911,Z1911⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4761 u84 84) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5536 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7152,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3388⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4964 u14 14) u124 124),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1393,(R Z5747 u120 120),Z1393,Z1393⟩,⟨Z2295,(R Z7590 u28 28),Z2295,Z2295⟩,Z3677⟩,⟨⟨Z593,(R Z5144 u84 84),Z593,Z593⟩,⟨Z1760,Z6741,Z1760,Z1760⟩,(R Z2635 u52 52),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4502 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,(R (R (R Z5295 u22 22) u112 112) u120 120),Z919,Z919⟩,⟨Z1951,Z6898,Z1951,Z1951⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z330 71),(R Z4821 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5557 u29 29) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z7220,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨Z496,(R (R Z5010 u14 14) u124 124),Z496,Z496⟩,⟨(R u127 Z1597 127),(R Z5783 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,(R Z7690 u28 28),Z2401,Z2401⟩,Z3757⟩,⟨⟨Z650,(R (R Z5180 u84 84) u120 120),Z650,Z650⟩,⟨Z1793,Z6774,Z1793,Z1793⟩,Z2659,Z4036⟩⟩,⟨⟨⟨Z185,(R Z4582 u124 124),Z185,Z185⟩,⟨(R Z967 u84 84),(R (R Z5429 u29 29) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z7009,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z362 71),Z4889,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5661 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7275,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3519⟩,⟨⟨Z531,(R (R Z5044 u14 14) u120 120),Z531,Z531⟩,⟨(R u65 Z1694 65),(R Z5825 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u112 112),(R Z7732 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3801⟩,⟨⟨(R u7 Z719 7),(R (R Z5224 u22 22) u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6821,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R (R Z2741 u54 54) u61 61),(R Z4106 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4142 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R (R Z5229 u22 22) u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1849 108),Z6834,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2764⟩,⟨⟨(R Z192 u84 84),(R Z4614 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5469,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z7029 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z367 71),(R Z4899 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1317 90),(R Z5678 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2209,(R Z7292 u52 52),Z2209,Z2209⟩,Z3550⟩,⟨⟨Z541,(R (R (R Z5054 u14 14) u120 120) u124 124),Z541,Z541⟩,⟨(R u65 Z1703 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z7743 u28 28),Z2507,Z2507⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4238 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R (R Z5261 u22 22) u112 112),Z785,Z785⟩,⟨Z1893,Z6858,Z1893,Z1893⟩,(R u127 Z2865 127)⟩,⟨⟨Z290,(R Z4698 u120 120),Z290,Z290⟩,⟨Z1075,(R Z5521 u29 29),Z1075,Z1075⟩,⟨Z2044,Z7121,Z2044,Z2044⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R (R Z4932 u14 14) u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5728,Z1376,Z1376⟩,⟨Z2235,(R Z7448 u28 28),Z2235,Z2235⟩,Z3649⟩,⟨⟨Z580,(R (R Z5104 u29 29) u84 84),Z580,Z580⟩,⟨Z1749,Z6724,Z1749,Z1749⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z7806 u52 52),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4394 u29 29) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R (R Z5282 u22 22) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,Z6885,Z1922,Z1922⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4781 u22 22) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5542 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7158,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3417⟩,⟨⟨Z473,(R (R Z4974 u14 14) u29 29),Z473,Z473⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5759 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7607,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3712⟩,⟨⟨Z628,(R (R Z5155 u84 84) u124 124),Z628,Z628⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,Z2645,(R Z3963 u120 120)⟩⟩,⟨⟨⟨Z141,Z4535,Z141,Z141⟩,⟨Z932,(R Z5303 u22 22),Z932,Z932⟩,⟨(R Z1973 u118 118),Z6911,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z335 7),(R Z4861 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z5570 u29 29) u112 112) u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7246 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨Z512,(R Z5025 u14 14),Z512,Z512⟩,⟨(R u32 Z1614 32),(R Z5793 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2412,Z7707,Z2412,Z2412⟩,Z3763⟩,⟨⟨(R Z699 u94 94),(R (R Z5208 u22 22) u29 29),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1805,Z6785,Z1805,Z1805⟩,Z2664,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4166 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5233 u22 22) u29 29) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1854,(R Z6840 u28 28),Z1854,Z1854⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4652 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u22 22),Z5475,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2018 71),Z7048,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨Z386,(R (R (R Z4914 u14 14) u84 84) u112 112),Z386,Z386⟩,⟨Z1341,(R (R Z5691 u112 112) u124 124),Z1341,Z1341⟩,⟨(R u108 Z2216 108),(R Z7413 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3613⟩,⟨⟨Z546,(R (R Z5064 u22 22) u84 84),Z546,Z546⟩,⟨Z1720,(R Z5855 u124 124),Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R Z7751 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5265 u22 22) u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1899,Z6864,Z1899,Z1899⟩,(R Z2874 u120 120)⟩,⟨⟨Z295,(R (R Z4734 u14 14) u22 22),Z295,Z295⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5528 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2049,(R Z7132 u28 28),Z2049,Z2049⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R Z4954 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5734 u112 112),Z1384,Z1384⟩,⟨(R u108 Z2277 108),(R Z7466 u52 52),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3661⟩,⟨⟨(R u108 Z585 108),(R (R Z5109 u29 29) u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1753,Z6731,Z1753,Z1753⟩,⟨(R u82 Z2596 82),(R Z7825 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4472,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5287 u22 22),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1928,Z6890,Z1928,Z1928⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z322 71),Z4807,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5546 u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z7191,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3427⟩,⟨⟨(R u90 Z480 90),(R Z4992 u14 14),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1553,(R Z5770 u112 112),Z1553,Z1553⟩,⟨Z2336,(R Z7616 u52 52),Z2336,Z2336⟩,Z3722⟩,⟨⟨Z635,(R (R Z5169 u84 84) u120 120),Z635,Z635⟩,⟨Z1773,Z6756,Z1773,Z1773⟩,Z2649,(R Z3994 u29 29)⟩⟩,⟨⟨⟨Z158,Z4558,Z158,Z158⟩,⟨Z942,(R (R (R Z5310 u22 22) u120 120) u124 124),Z942,Z942⟩,⟨Z1977,(R Z6969 u52 52),Z1977,Z1977⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4870,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R (R Z5578 u29 29) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7255 u28 28) u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z519,(R (R Z5034 u14 14) u124 124),Z519,Z519⟩,⟨(R u1 Z1663 1),(R Z5804 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R Z7716 u52 52),Z2438,Z2438⟩,Z3780⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5214 u22 22),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1816,(R Z6791 u52 52),Z1816,Z1816⟩,(R (R Z2715 u84 84) u120 120),(R Z4078 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4206 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R (R Z5251 u22 22) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,(R Z6845 u28 28),Z1860,Z1860⟩,Z2829⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z5484,Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z7071,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1359,(R (R Z5705 u120 120) u124 124),Z1359,Z1359⟩,⟨(R u108 Z2221 108),(R Z7432 u52 52),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3619⟩,⟨⟨Z557,(R (R Z5069 u22 22) u84 84),Z557,Z557⟩,⟨Z1729,(R Z5864 u124 124),Z1729,Z1729⟩,⟨(R u121 Z2544 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4342 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z5270 u22 22) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z6869,Z1905,Z1905⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4749 u14 14) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5533 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z7146,Z2054,Z2054⟩,Z3384⟩,⟨⟨(R Z462 u14 14),(R (R Z4959 u14 14) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,(R Z5740 u120 120),Z1390,Z1390⟩,⟨(R (R u108 Z2292 108) u124 124),Z7585,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3670⟩,⟨⟨(R u108 Z590 108),(R Z5132 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1757,(R Z6738 u28 28),Z1757,Z1757⟩,⟨Z2629,(R Z7842 u52 52),Z2629,Z2629⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5292 u22 22) u112 112),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6894,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z327 71),(R Z4814 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5551 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z7200 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3441⟩,⟨⟨(R u90 Z486 90),(R Z5002 u14 14),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u127 Z1592 127),(R Z5777 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7665 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3738⟩,⟨⟨Z646,(R (R (R Z5175 u84 84) u112 112) u120 120),Z646,Z646⟩,⟨Z1789,(R Z6762 u52 52),Z1789,Z1789⟩,Z2656,Z4018⟩⟩,⟨⟨⟨Z163,Z4575,Z163,Z163⟩,⟨Z961,(R Z5425 u29 29),Z961,Z961⟩,⟨(R u7 Z1987 7),Z6989,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z343 7),(R Z4883 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5655,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2164 108),Z7267,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3512⟩,⟨⟨Z525,(R (R (R Z5040 u14 14) u112 112) u124 124),Z525,Z525⟩,⟨(R u1 Z1675 1),(R Z5819 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2443 127),Z7724,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3786⟩,⟨⟨(R u7 Z713 7),(R (R Z5219 u22 22) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z6811,Z1822,Z1822⟩,Z2719,(R Z4097 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4222 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z768 32),(R (R Z5256 u22 22) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u108 Z1864 108),Z6849,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z270 u22 22),Z4680,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1067,(R Z5496 u120 120),Z1067,Z1067⟩,⟨Z2035,Z7096,Z2035,Z2035⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R (R Z4928 u14 14) u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5719,Z1370,Z1370⟩,⟨(R u108 Z2225 108),Z7441,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3642⟩,⟨⟨(R u108 Z576 108),(R Z5093 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1741,Z6718,Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R Z7794 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4377 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5275 u22 22) u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1914,Z6877,Z1914,Z1914⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z314 7),(R Z4762 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5537 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u112 112),Z7153,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3390⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4967 u14 14) u29 29),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1423 90),(R Z5748 u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2306,(R Z7592 u28 28),Z2306,Z2306⟩,Z3689⟩,⟨⟨Z599,(R (R Z5145 u84 84) u120 120),Z599,Z599⟩,⟨Z1761,Z6742,Z1761,Z1761⟩,Z2640,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,(R (R (R Z5296 u22 22) u112 112) u124 124),Z921,Z921⟩,⟨Z1954,(R Z6899 u52 52),Z1954,Z1954⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z331 71),(R Z4822 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1191 32),(R (R Z5564 u29 29) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2119 121),Z7222,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z499,(R Z5015 u14 14),Z499,Z499⟩,⟨(R u127 Z1598 127),(R Z5784 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2402,(R Z7692 u28 28),Z2402,Z2402⟩,Z3758⟩,⟨⟨Z651,(R (R Z5181 u84 84) u124 124),Z651,Z651⟩,⟨Z1794,(R Z6777 u52 52),Z1794,Z1794⟩,Z2660,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4594 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z968 u84 84),Z5458,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z7011,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z363 71),Z4890,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5666,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z7276 u52 52),Z2189,Z2189⟩,Z3521⟩,⟨⟨Z532,(R (R Z5045 u14 14) u124 124),Z532,Z532⟩,⟨(R u65 Z1695 65),(R Z5826 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z7733 u28 28),Z2463,Z2463⟩,Z3803⟩,⟨⟨(R u7 Z720 7),(R (R Z5225 u22 22) u29 29),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6827 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4110 u14 14) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29960 ok29960)
