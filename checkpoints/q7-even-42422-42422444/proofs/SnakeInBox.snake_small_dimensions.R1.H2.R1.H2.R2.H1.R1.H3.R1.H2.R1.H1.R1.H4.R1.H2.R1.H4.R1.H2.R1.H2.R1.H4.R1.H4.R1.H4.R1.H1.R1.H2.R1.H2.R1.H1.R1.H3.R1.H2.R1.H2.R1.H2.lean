import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24905 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15034138792) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1071984267414585406) (lf 15235080355) (lf 15235080355)) (lf 112713566560397) (lf 3244301)) (node (node (lf 1155085) (lf 15034122422) (lf 1155085) (lf 1155085)) (lf 90068884478223274941366282) (lf 122060220809414) (lf 3408231)) (node (node (lf 14161191059) (lf 6493884492663606050824) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 128108474425509) (lf 102266796302394)) (node (node (lf 8043618172539944263818) (lf 7305793440084505690132) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 15235342531) (lf 132507192058031) (lf 116560716038202))) (node (node (node (lf 1335435) (lf 123159665016876) (lf 1335435) (lf 1335435)) (lf 99517145063557) (lf 7449862223) (lf 3277083)) (node (node (lf 647185) (lf 8634058113476532584506) (lf 647185) (lf 647185)) (lf 26941055082509) (lf 1826911) (lf 3219847)) (node (node (lf 99516071190661) (lf 1044949471886704648) (lf 99516071190661) (lf 99516071190661)) (lf 104465887019158) (lf 131407277777063) (lf 1053967666459263076)) (node (node (lf 10805813389) (lf 7305631313796454940698) (lf 10805813389) (lf 10805813389)) (lf 8412670172895966150788) (lf 1974385) (lf 1144034162321113178))) (node (node (node (lf 10000375941) (lf 1035930180957028410) (lf 10000375941) (lf 10000375941)) (lf 10847144907794593103878) (lf 132505178595533) (lf 3162411)) (node (node (lf 1695903) (lf 125359359688804) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 140202699612319) (lf 12080840843)) (node (node (lf 87421443301523) (lf 6051207673089068548108) (lf 87421443301523) (lf 87421443301523)) (lf 1482909) (lf 1080992019110461608) (lf 139649252262014)) (node (node (lf 12819112095) (lf 6494019616045590200356) (lf 12819112095) (lf 12819112095)) (lf 5436399625) (lf 1859795) (lf 116559776645164))) (node (node (node (lf 92918464454789) (lf 128657223221354) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 14698602707) (lf 3342663)) (node (node (lf 11879456909) (lf 128657894588522) (lf 11879456909) (lf 11879456909)) (lf 132503030849709) (lf 7181492323) (lf 117659288035372)) (node (node (lf 88520954912905) (lf 7305703363693911605260) (lf 88520954912905) (lf 88520954912905)) (lf 1144019320927797406) (lf 129207784521898) (lf 125356406407268)) (node (node (lf 123705863905425) (lf 8781541985277836836906) (lf 123705863905425) (lf 123705863905425)) (lf 129207314784459) (lf 17114710238) (lf 15033876648)))) (node (node (node (node (lf 548875) (lf 1035947772337766490) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1044949475913236548) (lf 1351717) (lf 1351717)) (lf 112713499443340) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 131955623903344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 129204227498147) (lf 999917328870719638) (lf 3457387)) (node (node (lf 12013756563) (lf 6272631650169745866760) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 127558718603428) (lf 119858982346842)) (node (node (lf 18143888236565) (lf 6272631657866327261206) (lf 18143888236565) (lf 18143888236565)) (lf 6778626117) (lf 131407411994831) (lf 1080966175351767098))) (node (node (node (lf 1597603) (lf 14228570292) (lf 1597603) (lf 1597603)) (lf 125906229436549) (lf 16040730831) (lf 3522845)) (node (node (lf 1187979) (lf 117661972922444) (lf 1187979) (lf 1187979)) (lf 11611234469) (lf 12913288357382577569822) (lf 3441021)) (node (node (lf 117110136348821) (lf 6051198665889813790732) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 127008828350631) (lf 100066028355612)) (node (node (lf 2214846491) (lf 7305703371390492999706) (lf 2214846491) (lf 2214846491)) (lf 12027736546106338197510) (lf 202317723467824) (lf 131956428963952))) (node (node (node (lf 13221666949) (lf 14363033780) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 132505178579089) (lf 3178801)) (node (node (lf 1140957193) (lf 139653010849918) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 9371954918371161129118) (lf 14362542219)) (node (node (lf 118208171548823) (lf 7010456379322219577356) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 1925227) (lf 116559776514092)) (node (node (lf 14966579355) (lf 1044931881579446308) (lf 14966579355) (lf 14966579355)) (lf 565257) (lf 1040507) (lf 1080958479844114476))) (node (node (node (lf 756683911430455428) (lf 1053962171652587610) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121808009) (lf 14698569875) (lf 3490125)) (node (node (lf 14026940553) (lf 1144042962574884970) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 15369789603) (lf 12215287943)) (node (node (lf 84122707067016) (lf 1044939576550342668) (lf 84122707067016) (lf 84122707067016)) (lf 401441) (lf 69826572574827) (lf 139650057568382)) (node (node (lf 1008894837821472912) (lf 1044939578966261808) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8634004080183119200394) (lf 140203706269886) (lf 139650191917182)))) (node (node (node (node (lf 1106053) (lf 116560447766572) (lf 1106053) (lf 1106053)) (node (lf 1315106069726666756) (lf 1044949476047454278) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 5436465223) (lf 3162391)) (node (node (lf 112711552835717) (lf 1035953270835429476) (lf 112711552835717) (lf 112711552835717)) (lf 8633859947400709554314) (lf 122610245066955) (lf 3375473)) (node (node (lf 1243008891726479364) (lf 7305766411889671651336) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12148170901) (lf 61029808136231) (lf 981886982677020730)) (node (node (lf 1279039888305635348) (lf 1044931880639922198) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 125908377247941) (lf 140203773452495) (lf 15034122392))) (node (node (node (lf 4630585349) (lf 125356540854372) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 14966972615) (lf 3195173)) (node (node (lf 1695889) (lf 9371981929517390020684) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 123710025162959) (lf 3359103)) (node (node (lf 7822230220957885309074) (lf 7010429357724455305228) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325099) (lf 1044962122311188646) (lf 12215189656)) (node (node (lf 2080595991) (lf 7453376403172240179226) (lf 2080595991) (lf 2080595991)) (lf 1035941177349128326) (lf 132506789224625) (lf 837761900137103388))) (node (node (node (lf 188423) (lf 126458065748070) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 1080978823360118928) (lf 3277119)) (node (node (lf 2214731785) (lf 1080990368634110054) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 15101313232) (lf 131951597019248)) (node (node (lf 118209782210711) (lf 7010483400919983849484) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866551) (lf 13355992207350703931434) (lf 1144008873553674284)) (node (node (lf 1318945) (lf 7674701309857208188966) (lf 1318945) (lf 1318945)) (lf 99740291179273090748661770) (lf 3113082) (lf 14228553896))) (node (node (node (lf 106507) (lf 139653010587774) (lf 106507) (lf 106507)) (lf 792726454291169416) (lf 14295908500) (lf 3277151)) (node (node (lf 7674638256168252833928) (lf 666609718919331852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 15772442819) (lf 14362771591)) (node (node (lf 50031738724379) (lf 7010456383720266088468) (lf 50031738724379) (lf 50031738724379)) (lf 5033730115) (lf 110620845065368920025317422) (lf 14362787992)) (node (node (lf 2885984291) (lf 7305793463174249873470) (lf 2885984291) (lf 2885984291)) (lf 1679437) (lf 3482023) (lf 116561924128844)))) (node (node (node (node (lf 1597573) (lf 117661972660268) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 6375989323) (lf 3293463)) (node (node (lf 7527046286980976582794) (lf 117661972774970) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1417261) (lf 122060489244826) (lf 3482023)) (node (node (lf 117108525670547) (lf 7674728314962298044424) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841239) (lf 131407277777123) (lf 139652204945534)) (node (node (lf 10537361557) (lf 7674728322658879438870) (lf 10537361557) (lf 10537361557)) (lf 1026937276964839618) (lf 8855513644349823500462) (lf 139652205052030))) (node (node (node (lf 9463472261) (lf 139650192015486) (lf 9463472261) (lf 9463472261)) (lf 1324083581831888902) (lf 1712209) (lf 3227943)) (node (node (lf 1302663) (lf 128657223483498) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 140202833862815) (lf 85772108652572)) (node (node (lf 1237015) (lf 7674512144379207122956) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 128108608659625) (lf 14362673304)) (node (node (lf 6375596055) (lf 1044939577892519968) (lf 6375596055) (lf 6375596055)) (lf 5436399685) (lf 132507124760752) (lf 117659825045532))) (node (node (node (lf 1237127) (lf 119861130199130) (lf 1237127) (lf 1237127)) (lf 8486322024707362447494) (lf 14430150867) (lf 3211591)) (node (node (lf 5436088337) (lf 1144046260975550576) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 15101198496) (lf 94569275416620)) (node (node (lf 7896026205551422750854) (lf 7010501415318493364236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 860289795624386718) (lf 129207851638955) (lf 14228553880)) (node (node (lf 123705863954585) (lf 1044931881982099498) (lf 123705863954585) (lf 123705863954585)) (lf 120410416455883) (lf 1720444884832075838) (lf 128654941421674))) (node (node (node (lf 1155211) (lf 1053944579600760890) (lf 1155211) (lf 1155211)) (lf 1044931881915941000) (lf 122609976631495) (lf 3391845)) (node (node (lf 1812127763) (lf 5682227753418909384712) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 195719848542276) (lf 125356406300772)) (node (node (lf 120407060603027) (lf 7231844334202947633172) (lf 120407060603027) (lf 120407060603027)) (lf 14161584323) (lf 140203907735787) (lf 126456052252774)) (node (node (lf 12013838499) (lf 7674737351848366751806) (lf 12013838499) (lf 12013838499)) (lf 1495239061920104516) (lf 3260681) (lf 125358554021988))))) (node (node (node (node (node (lf 286725) (lf 125358688239716) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 7674737355146901635140) (lf 12013887651) (lf 12013887651)) (lf 114912724033677) (lf 3162383)) (node (node (lf 42334217805837) (lf 125358554136676) (lf 42334217805837) (lf 42334217805837)) (lf 90068884532267569981440010) (lf 122060220809366) (lf 3359083)) (node (node (lf 10403111059) (lf 5682263782215928414216) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 125909316706469) (lf 14228570251)) (node (node (lf 8043618171440365453450) (lf 5903651740395191353366) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14161633475) (lf 140203907735759) (lf 981886983549435962))) (node (node (node (lf 1597579) (lf 1035945573582946348) (lf 1597579) (lf 1597579)) (lf 125906229469349) (lf 14027448523) (lf 3326235)) (node (node (lf 385055) (lf 9371927876426256826426) (lf 385055) (lf 385055)) (lf 1351106279510458404) (lf 1576312102422429726) (lf 3375485)) (node (node (lf 117108257235077) (lf 5534689831825006821388) (lf 117108257235077) (lf 117108257235077)) (lf 100617260679318) (lf 128108608413863) (lf 1080989264223535204)) (node (node (lf 10537312397) (lf 1044923084815204378) (lf 10537312397) (lf 10537312397)) (lf 1026937276964839556) (lf 62129856716849) (lf 125359359197284))) (node (node (node (lf 11074117765) (lf 1144016572014116922) (lf 11074117765) (lf 11074117765)) (lf 96218610196643) (lf 132506252353743) (lf 3195179)) (node (node (lf 1695919) (lf 126458871316582) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 140202699579599) (lf 12215058567)) (node (node (lf 100615582834835) (lf 6272568601973985820684) (lf 100615582834835) (lf 100615582834835)) (lf 1417373) (lf 128108541542568) (lf 98967590469676)) (node (node (lf 14966595743) (lf 7010528450110397169700) (lf 14966595743) (lf 14966595743)) (lf 581641) (lf 1859763) (lf 123156846411820))) (node (node (node (lf 92919001325701) (lf 131955758104688) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824393) (lf 14430134467) (lf 3195211)) (node (node (lf 14026940557) (lf 1080990368768327782) (lf 14026940557) (lf 14026940557)) (lf 132503030849705) (lf 15504023779) (lf 1026915282369413164)) (node (node (lf 720660063086346376) (lf 7674638245168773726220) (lf 720660063086346376) (lf 720660063086346376)) (lf 516145) (lf 1071985919098699946) (lf 126455918035046)) (node (node (lf 725166411895472272) (lf 7674755355251759988778) (lf 725166411895472272) (lf 725166411895472272)) (lf 129207314800843) (lf 17114710206) (lf 125356540756068)))) (node (node (node (node (lf 286739) (lf 125359359328356) (lf 286739) (lf 286739)) (node (lf 1315106069726666786) (lf 8781587035567761784900) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 114362968211596) (lf 3293455)) (node (node (lf 112709673787525) (lf 139652205297790) (lf 112709673787525) (lf 112709673787525)) (lf 129204361715875) (lf 1794139) (lf 3285391)) (node (node (lf 14161240211) (lf 6493992579054663139336) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 125909249589412) (lf 15033876615)) (node (node (lf 18143888236557) (lf 6493992586751244533782) (lf 18143888236557) (lf 18143888236557)) (lf 117111747289283) (lf 131407411994799) (lf 116561923997772))) (node (node (node (lf 7158066364012550996100) (lf 14362788020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 6641602578041397330052) (lf 13893198023) (lf 3178785)) (node (node (lf 1187975) (lf 123159531061324) (lf 1187975) (lf 1187975)) (lf 11879686309) (lf 123710025195735) (lf 3473789)) (node (node (lf 117110136283269) (lf 6124985642184786214924) (lf 117110136283269) (lf 117110136283269)) (lf 34638576050203) (lf 131407143297191) (lf 116558702772252)) (node (node (lf 2214846487) (lf 1044931880908357658) (lf 2214846487) (lf 2214846487)) (lf 118211393151171) (lf 132507192074449) (lf 1035953268822163556))) (node (node (node (lf 13221798021) (lf 119860995981402) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 132506252353681) (lf 3359035)) (node (node (lf 2214731789) (lf 1080989269122482276) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 9371954918370892693662) (lf 119856969113690)) (node (node (lf 118209782161559) (lf 7231817308207136849932) (lf 118209782161559) (lf 118209782161559)) (lf 11732696719070832476190) (lf 61030076604459) (lf 117659288141868)) (node (node (lf 12819095703) (lf 7231979450987862016036) (lf 12819095703) (lf 12819095703)) (lf 663561) (lf 1007723) (lf 1144008874627416108))) (node (node (node (lf 756688309476966532) (lf 1144034164200161370) (lf 756688309476966532) (lf 756688309476966532)) (lf 128104984289445) (lf 8043744303020015894674) (lf 3342673)) (node (node (lf 11879587985) (lf 1144046261109768304) (lf 11879587985) (lf 11879587985)) (lf 132503030800529) (lf 15772475619) (lf 12215287947)) (node (node (lf 87971199107208) (lf 7305793435686459179020) (lf 87971199107208) (lf 87971199107208)) (lf 175926021586976) (lf 69826572574823) (lf 102266796441658)) (node (node (lf 1008894837687255184) (lf 7305793455477668479024) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8634058124478226456714) (lf 3187075) (lf 116560716169274)))) (node (node (node (node (lf 1138821) (lf 954865387127128108) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 8781587036667273412678) (lf 95119098552483) (lf 95119098552483)) (lf 6376005711) (lf 3211543)) (node (node (lf 6346382602072256233604) (lf 1144039661892517988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8633913991695816810634) (lf 122610245066907) (lf 3408241)) (node (node (lf 86321931657363) (lf 7674701293364533772296) (lf 86321931657363) (lf 86321931657363)) (lf 12148056213) (lf 1612349146651181094) (lf 1026922978950807610)) (node (node (lf 1279039888305586188) (lf 8781442895090918227990) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 117111747289221) (lf 140203773452463) (lf 125358553890916))) (node (node (node (lf 1409392645) (lf 126456052482150) (lf 1409392645) (lf 1409392645)) (lf 8412526040113556504708) (lf 16040714439) (lf 3227941)) (node (node (lf 1302667) (lf 15034138836) (lf 1302667) (lf 1302667)) (lf 3288719399) (lf 140202833862871) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 7231790286609372577804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015911276699) (lf 1071984270166769830) (lf 102265856917562)) (node (node (lf 4228112411) (lf 7305703374689027883040) (lf 4228112411) (lf 4228112411)) (lf 1035945575395639430) (lf 132507124957392) (lf 117659019739164))) (node (node (node (lf 319495) (lf 128657089003626) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 1080987069898670224) (lf 3350935)) (node (node (lf 3288473609) (lf 1144040763417411686) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 15101313184) (lf 139648178413694)) (node (node (lf 6715326495144419672198) (lf 7231844329804901122060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551866543) (lf 131407411962059) (lf 12215287960)) (node (node (lf 1297054836638056464) (lf 1044939578295173158) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 99740291233317385855918090) (lf 2089087) (lf 14362771624))) (node (node (node (lf 221195) (lf 116560716283962) (lf 221195) (lf 221195)) (lf 1044931881915957412) (lf 117112082825364) (lf 3318163)) (node (node (lf 1204243) (lf 855760903269236748) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 15772442787) (lf 14362771595)) (node (node (lf 50031738740763) (lf 7231817312605183361044) (lf 50031738740763) (lf 50031738740763)) (lf 5033746499) (lf 110621361578709332299202606) (lf 119858982486106)) (node (node (lf 2886000675) (lf 7674728344649111994430) (lf 2886000675) (lf 2886000675)) (lf 44535388921925) (lf 3178761) (lf 117661435756620)))) (node (node (node (node (lf 1204359) (lf 123159530799148) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 7449731147) (lf 3326231)) (node (node (lf 7527046286980775231620) (lf 1144030866067931194) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 26941055131685) (lf 122060489179290) (lf 3252619)) (node (node (lf 117110136283283) (lf 1044942874816839688) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 128108608643271) (lf 15034138763)) (node (node (lf 10537361549) (lf 7674737329858134196246) (lf 10537361549) (lf 10537361549)) (lf 954875284410613892) (lf 9372026984762365821102) (lf 15034138776))) (node (node (node (lf 10000343173) (lf 117660227895354) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 7583965261) (lf 3260711)) (node (node (lf 1433735) (lf 131955758366832) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 140202699612375) (lf 11275534471)) (node (node (lf 1252017190627065862) (lf 8191020978444014092300) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1532077) (lf 132506789404841) (lf 15033761944)) (node (node (lf 6375858207) (lf 7305793446681575456800) (lf 6375858207) (lf 6375858207)) (lf 581701) (lf 132506722107568) (lf 116560447635484))) (node (node (node (lf 1368199) (lf 15034138804) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 14698586323) (lf 3227975)) (node (node (lf 5436219409) (lf 1144034166481862746) (lf 5436219409) (lf 5436219409)) (lf 7583703085) (lf 1859683) (lf 12080971915)) (node (node (lf 88520954929301) (lf 1044925282898968588) (lf 88520954929301) (lf 88520954929301)) (lf 1144019321196298414) (lf 130857656139978) (lf 14362771608)) (node (node (lf 88521223381137) (lf 7231979454286396899370) (lf 88521223381137) (lf 88521223381137)) (lf 129206509478091) (lf 1720444884831944766) (lf 139650057699454))) (node (node (node (lf 1269899) (lf 116561924243532) (lf 1269899) (lf 1269899)) (lf 1400875) (lf 122609976631447) (lf 3424613)) (node (node (lf 10134659219) (lf 5903588682303826657288) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 195719848542244) (lf 126455917928550)) (node (node (lf 120409073868947) (lf 7305631310497920057364) (lf 120409073868947) (lf 120409073868947)) (lf 15235326147) (lf 132507192090831) (lf 128655075508330)) (node (node (lf 15235063971) (lf 1044943977952362558) (lf 15235063971) (lf 15235063971)) (lf 1495237412451287052) (lf 3293449) (lf 128657088905322))))) (node (node (node (node (node (lf 155659) (lf 126458199867494) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1044943978355015748) (lf 15235113123) (lf 15235113123)) (lf 114362968260804) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 126458065764454) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 129204361732267) (lf 118211594469526) (lf 3391851)) (node (node (lf 12013723795) (lf 5903624711100845686792) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 128108474179749) (lf 14362787975)) (node (node (lf 8043618172539877081226) (lf 7010456384819777716246) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15235375299) (lf 140203907735727) (lf 123157785804858))) (node (node (node (lf 1335443) (lf 102266796671034) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 14027448519) (lf 3375389)) (node (node (lf 647215) (lf 8855491099955487916090) (lf 647215) (lf 647215)) (lf 97318390292645) (lf 12913288357382577569822) (lf 3391869)) (node (node (lf 117110136316053) (lf 5682263784414951669772) (lf 117110136316053) (lf 117110136316053)) (lf 104465886920854) (lf 131407143526599) (lf 92369446961180)) (node (node (lf 720662262378037388) (lf 6493992588950267789338) (lf 720662262378037388) (lf 720662262378037388)) (lf 1630279) (lf 202317723713616) (lf 126458870825062))) (node (node (node (lf 13221601413) (lf 116561924227148) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 132506252353741) (lf 3309867)) (node (node (lf 7600842271574581133446) (lf 128657894572138) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 11879702699) (lf 140202699579551) (lf 12215058571)) (node (node (lf 118207768879251) (lf 6493929530858903093260) (lf 118207768879251) (lf 118207768879251)) (lf 102266662387868) (lf 131957033582760) (lf 100067102097452)) (node (node (lf 10671579287) (lf 1044928583044513828) (lf 10671579287) (lf 10671579287)) (lf 663621) (lf 1728691) (lf 1026915284315570220))) (node (node (node (lf 92919001391241) (lf 139652339499134) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289447) (lf 14430134419) (lf 3244363)) (node (node (lf 10805715081) (lf 1144040763551629414) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 15772459235) (lf 1035922481624170540)) (node (node (lf 720660063086346376) (lf 1044931879968833548) (lf 720660063086346376) (lf 720660063086346376)) (lf 516129) (lf 1957999) (lf 128654941290602)) (node (node (lf 1008894837821505688) (lf 7231979457584931782704) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 129207314768067) (lf 17114579134) (lf 128655075639402)))) (node (node (node (node (lf 548883) (lf 1144042959487877226) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 1071984267817238596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1695823) (lf 3326223)) (node (node (lf 112710479126669) (lf 15034138806) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022243) (lf 52232909840411) (lf 3309935)) (node (node (lf 7748434236364146507923) (lf 6494019600652427411464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 127558718357668) (lf 128655075401834)) (node (node (lf 15944730714125) (lf 6494019608349008805910) (lf 15944730714125) (lf 15944730714125)) (lf 125907840311491) (lf 140203773485263) (lf 123158993764428))) (node (node (node (lf 872488965) (lf 119858982715482) (lf 872488965) (lf 872488965)) (lf 8412526040113757855906) (lf 14966972619) (lf 3211553)) (node (node (lf 1302673) (lf 1053958874728317004) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 123710025195727) (lf 3506557)) (node (node (lf 6641530511650192507012) (lf 6272559594774731063308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11585104751532957909034) (lf 1071984270166999238) (lf 94569275523116)) (node (node (lf 4228128799) (lf 7231979445490303877146) (lf 4228128799) (lf 4228128799)) (lf 127008023044291) (lf 132507192074417) (lf 1080989265095950436))) (node (node (node (lf 7231862348606289805445) (lf 15034122420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 1080987069898670284) (lf 3391803)) (node (node (lf 3288473613) (lf 1144039663905783908) (lf 3288473613) (lf 3288473613)) (lf 11745452199) (lf 9371950412022486253726) (lf 15033630859)) (node (node (lf 118208171532435) (lf 7305604284502109274124) (lf 118208171532435) (lf 118208171532435)) (lf 105015911309487) (lf 13355992209000575549514) (lf 981879286968041516)) (node (node (lf 14966579351) (lf 1044931881713664038) (lf 14966579351) (lf 14966579351)) (lf 1663051) (lf 1007707) (lf 12215287976))) (node (node (node (lf 756688309946753158) (lf 126458871054438) (lf 756688309946753158) (lf 756688309946753158)) (lf 128104447385737) (lf 117112149942421) (lf 3359067)) (node (node (lf 14027071633) (lf 9371999951612480929882) (lf 14027071633) (lf 14027071633)) (lf 797232803100295312) (lf 15504007363) (lf 102266662117434)) (node (node (lf 87971199090824) (lf 7674737324360576057356) (lf 87971199090824) (lf 87971199090824)) (lf 1597507) (lf 69826438324327) (lf 112162401091660)) (node (node (lf 1335331) (lf 7674737344151785357360) (lf 1335331) (lf 1335331)) (lf 8634058123378647646346) (lf 3252619) (lf 117660227797050)))) (node (node (node (node (lf 1204357) (lf 8412553061706957799468) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 8781587038866296668234) (lf 99517145063587) (lf 99517145063587)) (lf 7449747535) (lf 3227927)) (node (node (lf 7526974222789667537028) (lf 954875283671449658) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8633913990596238000266) (lf 122610245001371) (lf 3441009)) (node (node (lf 99516071190675) (lf 1044939576281907208) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 1612345298024710182) (lf 14363033739)) (node (node (lf 88521223397525) (lf 1044939577221431318) (lf 88521223397525) (lf 88521223397525)) (lf 125907840311429) (lf 9372026984762366017742) (lf 128657088774250))) (node (node (node (lf 2483134469) (lf 128655075737706) (lf 2483134469) (lf 2483134469)) (lf 8412526040113757855876) (lf 16040845519) (lf 3162407)) (node (node (lf 1433739) (lf 125358688600164) (lf 1433739) (lf 1433739)) (lf 4228259887) (lf 123710025162911) (lf 3408255)) (node (node (lf 7822230220957683957892) (lf 7305577262904345001996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015911211163) (lf 1071983720075411622) (lf 112161461567564)) (node (node (lf 6375596059) (lf 7231979448788838760480) (lf 6375596059) (lf 6375596059)) (lf 1035945575865442438) (lf 132507124957360) (lf 100067639001116))) (node (node (node (lf 581639) (lf 131955623886960) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 1080987069898653840) (lf 3522881)) (node (node (lf 5435957257) (lf 1080992567657365610) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 123709957996704) (lf 100066028216348)) (node (node (lf 7895918115861830975622) (lf 7305631306099873546252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551833775) (lf 131407411962027) (lf 102266662223930)) (node (node (lf 88521357631641) (lf 7010555475006696325162) (lf 88521357631641) (lf 88521357631641)) (lf 99740291233317385788735498) (lf 69826438225983) (lf 15033860264))) (node (node (node (lf 352267) (lf 117660227911738) (lf 352267) (lf 352267)) (lf 1044928033423917192) (lf 117112082825364) (lf 3342687)) (node (node (lf 1543675923) (lf 127557308473424) (lf 1543675923) (lf 1543675923)) (lf 1080961229026295952) (lf 8634112179769926238370) (lf 15033860231)) (node (node (lf 85232590957989897410068490) (lf 7305604288900155785236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13356277955) (lf 110621361574202983892762670) (lf 15033876632)) (node (node (lf 11208532131) (lf 1044942878440718398) (lf 11208532131) (lf 11208532131)) (lf 44535388921869) (lf 3211529) (lf 14363033768)))) (node (node (node (node (lf 1597575) (lf 1035944474071318572) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 6375989319) (lf 3195163)) (node (node (lf 253969) (lf 123159665131578) (lf 253969) (lf 253969)) (lf 26941055131661) (lf 120410617757850) (lf 3449251)) (node (node (lf 99516339658901) (lf 7674737322161552801800) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 128108608643239) (lf 131955757768816)) (node (node (lf 88521223348365) (lf 7010483408616565243930) (lf 88521223348365) (lf 88521223348365)) (lf 1026932878448541828) (lf 9372026984762097385646) (lf 125358688108644))) (node (node (node (lf 11074084997) (lf 981886985428484154) (lf 11074084997) (lf 11074084997)) (lf 1324114368157466630) (lf 12396716465226540220432) (lf 3309863)) (node (node (lf 1695879) (lf 139652339761278) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 122610245099679) (lf 94568201674796)) (node (node (lf 152833659912198) (lf 1044916486805815308) (lf 152833659912198) (lf 152833659912198)) (lf 1532061) (lf 132506789388457) (lf 125355601100900)) (node (node (lf 10805829787) (lf 7674728328156437577760) (lf 10805829787) (lf 10805829787)) (lf 4765294601) (lf 811059) (lf 9371783744745506291740))) (node (node (node (lf 1630343) (lf 125358688338020) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 14295916739) (lf 3260743)) (node (node (lf 9731940489) (lf 125359359705188) (lf 9731940489) (lf 9731940489)) (lf 11216124826914795126800) (lf 6913040483) (lf 14362673291)) (node (node (lf 84122774184073) (lf 1044928581433901068) (lf 84122774184073) (lf 84122774184073)) (lf 1144019321196298398) (lf 130857656139946) (lf 119858848268378)) (node (node (lf 123705863938201) (lf 7674701312056231444522) (lf 123705863938201) (lf 123705863938201)) (lf 120410282221763) (lf 14093884496544365527102) (lf 14228570280))) (node (node (node (lf 1400971) (lf 14363033782) (lf 1400971) (lf 1400971)) (lf 58827831877675) (lf 118211661586583) (lf 3457381)) (node (node (lf 10403094675) (lf 6051162634893771505672) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 195719848296484) (lf 128654941151338)) (node (node (lf 6862900449933387776138) (lf 8781397857995132813332) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13624729795) (lf 132507192090799) (lf 131953610391664)) (node (node (lf 11476983971) (lf 1044949475510583358) (lf 11476983971) (lf 11476983971)) (lf 114912724082885) (lf 3178765) (lf 139652205183102))))) (node (node (node (node (node (lf 286731) (lf 128657223123050) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 8781541999571487998020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114362968260748) (lf 3244303)) (node (node (lf 81000833945388945089052676) (lf 128657089020010) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 102815948431523) (lf 122060220711062) (lf 3441003)) (node (node (lf 14161207443) (lf 5903651732698609958920) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 127558718603460) (lf 14362787979)) (node (node (lf 1286173) (lf 7010483406417541988374) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 140203773485287) (lf 1035930179077980218))) (node (node (node (lf 1597587) (lf 112162401321036) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 14966989007) (lf 3490077)) (node (node (lf 81605370723245044590002182) (lf 9371999934020294885434) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 97318390292621) (lf 1576329145188204574) (lf 3416479)) (node (node (lf 117108525670533) (lf 5903624713299868942348) (lf 117108525670533) (lf 117108525670533)) (lf 855784546461073558) (lf 131407143526567) (lf 98966516727836)) (node (node (lf 1302559) (lf 7305676349792728727578) (lf 1302559) (lf 1302559)) (lf 6912860231) (lf 202317723713584) (lf 128657894080618))) (node (node (node (lf 11074183301) (lf 117661435854924) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 123709085556881) (lf 3522861)) (node (node (lf 1187857) (lf 131956429455472) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 8265145767599913156766) (lf 102264783069242)) (node (node (lf 100615985504407) (lf 6272586616372495335436) (lf 100615985504407) (lf 100615985504407)) (lf 1564735) (lf 131957033566376) (lf 837764098891923500)) (node (node (lf 12819095707) (lf 7010555471708161441828) (lf 12819095707) (lf 12819095707)) (lf 5436383241) (lf 15168323762) (lf 1035922483570327596))) (node (node (node (lf 684626317392527492) (lf 123159933517914) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447402121) (lf 14698569923) (lf 3342667)) (node (node (lf 11879456905) (lf 1080992567791583338) (lf 11879456905) (lf 11879456905)) (lf 132503030833321) (lf 15369789635) (lf 1053936880133685292)) (node (node (lf 87971199107220) (lf 7231979437793722482700) (lf 87971199107220) (lf 87971199107220)) (lf 4228259873) (lf 62129856929895) (lf 131953476173936)) (node (node (lf 1008894837821505680) (lf 7305766433879904206896) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8043708269824413548682) (lf 140203706269886) (lf 131953610522736)))) (node (node (node (node (lf 548899) (lf 117659825176620) (lf 548899) (lf 548899)) (node (lf 1315106069256880132) (lf 7674755370644922777670) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 5436465227) (lf 3227925)) (node (node (lf 112711552868493) (lf 139652339515518) (lf 112711552868493) (lf 112711552868493)) (lf 6862972516324592599178) (lf 12765696389844703002650) (lf 3342703)) (node (node (lf 1220629) (lf 7231979435594699227144) (lf 1220629) (lf 1220629)) (lf 12148170917) (lf 1892455) (lf 139650191646846)) (node (node (lf 18143888187405) (lf 8781415873493153955862) (lf 18143888187405) (lf 18143888187405)) (lf 125908377182403) (lf 140203773485231) (lf 14363033752))) (node (node (node (lf 2483101701) (lf 15033876660) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 16040714443) (lf 3178789)) (node (node (lf 1433745) (lf 1144030867275890764) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 140202833862875) (lf 3539325)) (node (node (lf 7822122132367603810436) (lf 6493920523659648335884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11585104751532957909018) (lf 1071984270166999206) (lf 12080971928)) (node (node (lf 6375612447) (lf 1044939577489866778) (lf 6375612447) (lf 6375612447)) (lf 963883583311200390) (lf 132507191877809) (lf 1053968766843306086))) (node (node (node (lf 73735) (lf 125358554120292) (lf 73735) (lf 73735)) (lf 100617059360931) (lf 1008921229322190992) (lf 3522875)) (node (node (lf 5435957261) (lf 1053968770869837926) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 123710025113761) (lf 125354527252580)) (node (node (lf 118209782145171) (lf 7453178237092054122508) (lf 118209782145171) (lf 118209782145171)) (lf 105015911309471) (lf 13355992209000575549482) (lf 123156846280748)) (node (node (lf 14966841503) (lf 7231979452087373643814) (lf 14966841503) (lf 14966841503)) (lf 58829979623499) (lf 1007675) (lf 102266662355002))) (node (node (node (lf 1138699) (lf 128657894309994) (lf 1138699) (lf 1138699)) (lf 128104984289417) (lf 14295908548) (lf 3391835)) (node (node (lf 14027202705) (lf 9371981942711529554020) (lf 14027202705) (lf 14027202705)) (lf 1080961229026328744) (lf 15504007331) (lf 14228553867)) (node (node (lf 1269787) (lf 8781541968785162420236) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 69826438324303) (lf 14228570264)) (node (node (lf 2617548835) (lf 8781541988576371720240) (lf 2617548835) (lf 2617548835)) (lf 8634058124478159274122) (lf 3318163) (lf 981886984623177786)))) (node (node (node (node (lf 1335429) (lf 9371783753541599313964) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 5302214727) (lf 3277079)) (node (node (lf 7527046280383705464964) (lf 9371864826031473524794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8633913991695749628042) (lf 122060489244874) (lf 3457393)) (node (node (lf 117108257235091) (lf 7305793433487435923464) (lf 117108257235091) (lf 117108257235091)) (lf 105015642841255) (lf 1612349146650951718) (lf 126458065412198)) (node (node (lf 10805813403) (lf 7305793441184017317910) (lf 10805813403) (lf 10805813403)) (lf 125908377182341) (lf 9372026984762366017710) (lf 131955623657584))) (node (node (node (lf 4630618117) (lf 131953610621040) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 8781650092566125297862) (lf 3211559)) (node (node (lf 1695883) (lf 126458200227942) (lf 1695883) (lf 1695883)) (lf 7449485359) (lf 140202833862863) (lf 3473791)) (node (node (lf 7822230220957885309060) (lf 7453151215494289850380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855786745484361882) (lf 132506789404901) (lf 14228455576)) (node (node (lf 4228112407) (lf 7305766425083811184672) (lf 4228112407) (lf 4228112407)) (lf 8486466157489704943750) (lf 1085498367650955440) (lf 116560313417756))) (node (node (node (lf 1122439) (lf 139652205281406) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 1728595) (lf 3547567)) (node (node (lf 3288604689) (lf 1144042962440667242) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 123709957996704) (lf 1026906486276390940)) (node (node (lf 7896026205551489900678) (lf 6493992581253686394892) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200551833759) (lf 131407411765419) (lf 112162266873932)) (node (node (lf 123705863954589) (lf 7305703380186586021930) (lf 123705863954589) (lf 123705863954589)) (lf 113813212455107) (lf 1720444884832075870) (lf 125356406538340))) (node (node (node (lf 614411) (lf 1026922981836488762) (lf 614411) (lf 614411)) (lf 1044931881915957384) (lf 14295793812) (lf 3514795)) (node (node (lf 1812111379) (lf 5460866824533992112136) (lf 1812111379) (lf 1812111379)) (lf 1080961228892078224) (lf 1876069) (lf 15033860235)) (node (node (lf 120407194837147) (lf 7010483405318030360596) (lf 120407194837147) (lf 120407194837147)) (lf 13624713411) (lf 132507192090855) (lf 125356540624996)) (node (node (lf 11476967587) (lf 8781532989073698357310) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 3227913) (lf 119860995883098)))) (node (node (node (node (lf 1204363) (lf 1144030865128407084) (lf 1204363) (lf 1204363)) (lf 125905692598437) (lf 7449731143) (lf 3244315)) (node (node (lf 385041) (lf 1080981570796257338) (lf 385041) (lf 385041)) (lf 24741897609229) (lf 999919527894007962) (lf 3187075)) (node (node (lf 117108525703317) (lf 1044943974328483848) (lf 117108525703317) (lf 117108525703317)) (lf 104465887019174) (lf 131407277777095) (lf 1026940571136852058)) (node (node (lf 10805813397) (lf 7231844337501482516506) (lf 10805813397) (lf 10805813397)) (lf 1026937276495052932) (lf 9372022478413690945710) (lf 128657222991978))) (node (node (node (lf 13221568645) (lf 123157786034234) (lf 13221568645) (lf 13221568645)) (lf 1324114368627269638) (lf 123709085573325) (lf 3326247)) (node (node (lf 1433759) (lf 1053962173800071258) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 140202699612367) (lf 12080840839)) (node (node (lf 152834129715206) (lf 8781316788803793485836) (lf 152834129715206) (lf 152834129715206)) (lf 1482925) (lf 131957033582820) (lf 128654135984234)) (node (node (lf 10805829783) (lf 7674737335355692335136) (lf 10805829783) (lf 10805829783)) (lf 663623) (lf 679987) (lf 837764099965665324))) (node (node (node (lf 1188959098322862084) (lf 126458199965798) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 92919941079177) (lf 14295916691) (lf 3293511)) (node (node (lf 10805715085) (lf 126458871332966) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 7181475939) (lf 100067101990956)) (node (node (lf 88520954929289) (lf 7010555458514021908492) (lf 88520954929289) (lf 88520954929289)) (lf 1144019321196232862) (lf 130857655943338) (lf 15033860248)) (node (node (lf 123705863938193) (lf 1044939578563608618) (lf 123705863938193) (lf 123705863938193)) (lf 129206375243971) (lf 140203773386943) (lf 14362788008))) (node (node (node (lf 1663115) (lf 119860995997786) (lf 1663115) (lf 1663115)) (lf 90067113590792198824411146) (lf 122609976533143) (lf 3539301)) (node (node (lf 12013707411) (lf 6272523563778688778248) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 128108474425541) (lf 128654941184106)) (node (node (lf 8043492070650799079562) (lf 7231979442191768993812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14161600707) (lf 140203907735783) (lf 139650191786110)) (node (node (lf 12013854883) (lf 8781587032269226901566) (lf 12013854883) (lf 12013854883)) (lf 114912724082829) (lf 3195149) (lf 119861130100826))))))
set_option maxRecDepth 524288 in
private def p24905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175a196c5cf0659123e2e6848e865f173c19745d98b9217622eec5c90bb919ee34e867a8cef1a9c35246338d3618ca307c69b0c1d195e34f8aa28cab195c32a464f8cae193a323c6570c8d18a632b86288cd319dc33446278cee189a344c6990d1119f634c867c8d071acc34146538ca61a3a33ac6530ce919ae329866a8ce719cc34646718d1619c2318c6a10c61174635785d08d5b1ab42e846a58d4a1742351c6a30ba11aae35585d08d531aa42e84aa180a62a8255bc0f900a22ada56dc05b15b529e603e8a7894f701f453d4a6f80fa29ba515c05d145529260768a4887cf01fc1f3409b80f2026a04bc079012d095602d825487d301fc1f443ed80fe0fb212dc05b04b5095e02d825684b3016c12c429780fa0a5a147c07d051d0a4603e8290852701f41494a2380fa288a14ac07d05290ec602e83b082a701640a9415780b2055a0acc05902b101b602b806c812b01e404a409380f2024a04cc0790131055602c815482ff01ec0bf417d80f605f20c1c07b03050ece02e83b2876b01741da43af80ba0eba52ac37d14a92c9e0748a42942f016c50b4b2585ae2b4a556c1bf00b2056c5564b2389e200aa590c0df03c52c7e02c81bf02be054a033c05902be03940334ae38366014c5714b1d8036009c1d843b780ba0eda58dc1c309992c6626484cb162f118424e4aaf8af2179a513c0ed08a1199e32986668c07035c03b8a27155e180a58ac0f502752c4e01383a0962301ec0e48b0480d3015c0344a45807a2912587c1bf01892c360ae84849617050c0864b0983ea08ba302c6050505289603e8a248c1300fc517424180a60902053c609014d289e2078a26960f10940624b0581de2c0e21380c495972b2c0444b0184de01a257fc075154d196630e865895fb0dcc5784ab99572029a550c2b915412bee0778af695f31964331c6a10cc52bde03e82c501890fae03f83ea85d30ba40624af58baa12a21f7c07f07dd2bce21384cc8c1b18340534af18a960f52551c603014d08ee551823a958316c417a4aab809e00bc02f463d81a20acc2fd4573815a02fc2ea85730b420bd22fdc04f0bf619cc31e82390016000c55545fb809e17ec30c8ac095732ae411f46518d161942178c5b105e11916339864495df072c18f46618ca61982565cacb014d2bb616585b295d703841764ae983ea08aa573c0ad05d92b962fb860095c703e409d427f865609fa570c2c906bd2b7e03a827e95bb1ad4326c6a70c992b6e16382548cdf1a9c337460b8c16029a56cc249063d2b5e126831e95ab072c1914a9f81be2a7a569c42901892b2601d806a8c8703745644605814e181432146418d3e1902568c1f30a22090231cc69b0c7117de34d85f6954f01445534a2781b6029a325c6b30c9517fe35085fe8d63176c2e88a270d612b0e03a805303e62b0c1408637159f1a843214ab9957218e2566c05315852b2e301869f0bf92b2603c80390125181e30380a68cb71a6c32d4ac789921202562c63d0ce6197a561c1f3047529961b983a88c2b00ec53245ed80a2034c2f5c0a70c06181c2f585ed0be61854560c05f000204ea521c03d14852afe03f842301892aee55d80a6954f2a9c0534abd8d36185255dc61515731a6c3034aa78c12298409d4a9f80f2067454f46118d3e1842310c68b0c4118d65538634956f06c409d4ab580ae019a559c69f0c691876350861c9563029c30e86058d421812557c5eb0c56074a0c0c07b03012ab607d81528c2f185c345863a955704ec02f8aa98c222a9e34f85f2846b01f411a4a5380fe294a2f7c5ef0c792a9616983228d0b1ad43538684954718f405385ef0c1508d61678292845b08b400b8234954307cc11c4a9f8082024a035c05700d52a7602d82d303ea095a34bc5a70be317c434b4a9b803200a41154a35807e28d20c2c07b03092a6621884cc86bb10c4268435b86ba02fc1ad4a9781820d7a54ac57f0bc52a4e0ff82010b8d2a460a58322832305c40c84a8f87c2101a546c0ed03cd2a2e0e7835f0186132a544c1f9005504a60948470950f1164542c11f08e1176e2e485da950711242dc4a818212171a336c6b30cd929fe07582ec94fb009401384f494f70b3c1474a79859a0a4253bc391080929d61f0840494e717242eb85a508ab1ac43598690889b1134058845494e30054013839a94df07dc154828e94db11fc23c810c947b0df451e4a6b80fe10ac1be83ee94d303ec09646498c6a1a7c3244a67877e247a532c05701ca05840334a638cba2986345861694bf0ec452ec51b0b8d296e05b80bd0055296627e8a578ba219ec34e86a883f307e40fd85c694ab017421583ae94a710b41f74a5181ca06fc0af81e2949f16cc2dd82cb149b10d40624a4b820211aa21ec5c1090507ae207843c83cb07ac05681e49493133c2138452948f02fc0f34a4580ae039c13480689487015c1368068948303ac1794a3f8596167251ec07f08560f9a51dc2230a1928b603f8377145928e62128a3780ba0dd41d84a3580ae03a40344a338386133c21384c89463015c21283b0945f015c0748066945b0ff421183e6945710941d74a298452086c0154a278d661a8a512c2d10525288e0fe828e8cf31a9c33c4a218b8a09341914a1f8b8a07140e38320943b1acc3584a1b88ba117c0154a1985b616a250bc1fd059a096a151c2db0545) (q (ReplayFast.packedGroup 6 0x2c405785df0b3d31ce2008c7186ee0f9a249c493030931be549825498db12340ba4c6b80a206e43054c6988c6319e1c285c698cb056c0aa4c6380920e72630c1b70275317e07684d298bb10bc2a9838507d131062598a6516be2edc4b88c4109a22ab418c8459090211bc2928a3898b70fac2034c5982aa0c9a62bc05b04ae008406247458e8a020c3944c558afe1782629c4590b8d314626f84f8989f118424b8687091131361c484f8989707045f34c4987c210225e4c5090a0e012c5e443a38ad2137c1d1854c988f00ac50d84710232045c0f14b13802a2c4a622c04501352d2e03f807d16951a5633d8694988710ec2d24c4188b212cc2414c3f943a176261ec43d0ac130ee2bb85b492bf0a7c14d895e938f256414e89c6987301fc03c8445080d30de26f84fa986b01fc03d84af093530ce03f807b1865154626f827d079e1542619c45b093930c6016804e8a3314642e34c2f887230b635585f10b491a5e34b86aa98431aac33e84f892ef138c2e3495180fe01f45ab4949929230844bb818d12a130a6059801f02b230a45db8702929325244ce4c298166007c61481529857114c2034c298e0604943754c2780fe01ec58b4c2580fe01e42034c238be21aaa4b8c4b309a525264b8818f129130860c4818b1261307e16681fd04ad307616381f504ba095a60dc045012d30663fc83890fe1305e0a5845908de120c2428431146d30562e4856d182719dc35a85d89823080c10285c6981f07d41308256981b2f341a1809495f3105c1b983a915f20f52605c41b06e614441d44c0981f22a9a603c9b5031626b2602cbd307dd300e0e3833502f930060758bff838203125fec0eb17f7070c0624bf988660ed25fbc5b1084a11425fac2c5054a2fce0fb828e97e3009c5ee8a1b025d2fbe23183810b8d2fb602c8bec8253116409443f587ea0fcc4994bed80ba121a5f5c4330bc12fa607680df127125f615982b712f9253e1e7894e95cb14ac12d408595ca02125f3c07d059e03125f2c55d14d52f8e07a80f912492f86025802a97bf12cc1ad4bdd89da171a0f8c2b103e20a6c1404bdb818602c412b8bd9802e01a25ebc1c502060562343c42b0d0d2aee0d58abb027d0bde0e38335059e0d62177c2f7015e0bba5eac4dd09f52f4e2308498826f03f40be4131826e00540984bd18ad217625e7c45b08dd1a1e1be83b0874713e433d868687330e6400c83a28b531aac2f885a8979b038c04b4bcb808a10045e4c37707352f1e22d8470978b116c23a4bc388b60e4423a4bc184460c525dfc14b09112ef617d8bac88e711642394bbb8d561a242a84bb98b821424283804b06f20e6a5dbc45908e12ed617d831497670f8424e4bb18722142a5d7c44509b12eb60a58320975713942ad4ba987c2125a313c6270d592e9e0a58482974b13a40154ba3859e0d7a5d0c4e909ce00aa5cfc45b092d0ba617082e8973b161406241df83be075c0624b9b85ae16625ccc53d172f13942844b95884e112c0624b93885e166232fc0530cbe196c2f78607000e09025c8c07901be03125c7c04501290d2e195834a87d70fac1f7837708152d4e0768b52971b035406480d312c52e2e0e180ed16052e26028869b14c604ea5c3c6110bf92e16275855a97070b2c2d784290b312e060e2810302f90bc613582f096ff0bb417985ad04e92df608482fd02f92d9e073803f16cd04760fc8047023a0c342e381f90056139c1194b7b88c212ac24b4b7982da054a067c0fd037a06540be4037819e00dc1fb808896ef05f40c0810b092d2c8e2798b228a4b14942e34b7589ea171a5b9c2c905e52dc625984d086ff0e041bf85c68c0b01d415d832b0c092dbe551839a96db10941d84b6b88b211ba5b4ca4f09a12d9e137806896cb160c2f04b6388660ec2560c0ef15812d8621883b696bf12cc2f24b5d839a054a5adc58d0bc12d661a182ec96af15e42af4b55857207cc03a80530c0e18e411c4b0f80b22c3a5a9c4cf03cd2d460e78358969f0b240e78b04949b073c5264b4d8b3a166c5a5c4eb0ac12d260738ab4968f15ec0624b4581f60562592c1cb00b22c925a1c50f076118b60e980870bfe18b25a0c03d00d12cfe551839e966710d45994b3788622cda59ec375075d293616b8a4c967310c459c460f89ca1582088c0850222183c3004b3b8c2e08fa59cc47f07692cde1ba8b30966b10c41d74b338bbe2c52598c47f075d2cbe212844e965b0dd41cd4b2b80520e72594c1f9045d2c5616b859c9603177c2664afd83f208ca57ac433146d2bc61ad8ad186b20b5c2f041a18342024a565c617156d037606e806895870dd41ce4ab981c6100c04b4aa386f60de42e34a67809e2aa455b4a658966178252fc03d156915ce21085728d6701c4565423b80a608ea358c05315711abe02e8a5e8d4f00ec55a427f80ea09fa352c07715e11a8603b8afc8d3f108457a469d80aa2b4234dc41914c91a662e486b08d1f06ac58a468d80ba2c0231ec1ab0c791a2e15c8ac280bf0f2c533404f809e017a2a8c5cb0aa1153e2e5854e8a9b172c2a6423980a608e2044c07101110a0603a828082eb01cc0ba408580e202121e8c07707a10ea602a83a8847b014c11e423f80a608fa09ec051027904fe028813e8277014409d43d380ee0f4a043c071010d0a0e03a828287ab01dc1ea45d78b92) (ReplayFast.packedGroup 6 0x29ca1ebc40707d60f5c5294b5d890a2d7424044df89be31326d4c4430999369e1ba83b29b4b09dc52f82729b4712cc62a466d8cda1a8a6d0c0b109990d4e1a985858b0a178a21fc447087e03126cfc5c7198313b46604d9d871611d22dfc04b073a00a4117448f8b7e123a2a7c5690a9d30fe10a82210055191e2318bdc8547191c1514c378afe31542da8b4f0b651ade26185e08a9f19dc3518d290d261a0c2d3829b0a9d1a4661f86908d0b153c34285dc8cff1adc2a7c4df0a9d191e61b86470cfd366e014846a9b330dfc1db43f988760fe26cbc0c1089d36562318a289b27118c2e34d9185b61a5a336c66d091d363e16d85a69b1b10b41f44d8b8b9619da2ebc6a3143a175a6c4c14b064d361e00b8029073523b62e588ec9b0b14f4112850c917f17342e588be9b0713a410b850a9b032ab42414d7f884e0f642024c2b80f201fc05480b7185510de0468bcb080610dc06248698b9a172c4344d7d97ae058a6bdc0b1098d0c2e184830b0055347e68f84089af30ddc1f44d778ad2175a6bac24d09c614e42974d7389d2138c63d4d718a6214bc21983ae91db17242e688ec9adf01040494d6d872211ba6b5c2e304e135a6127834d0649359e034816a9acb13bc2e34d63808203840494d5f8b82357a652c11f194935861818c529abf094429a4c6388b6318a6aec53d0a19356e27482170a11356627185370a0d318e2378bc706ee318a6abc4231aab10bc2db4d5388b6012c023847489c315b435b84e09aa30c0c19b436b83a20daa66ec24d19b9353e06f80929a572bb46954d4d802e2b6a6a5c2eb0b752e962868509072a2e92576caed0b75352629e85ba9a8f02fc0f14d4588c22e9a6a1c4450b65350617582e3018934fe22284d09a7b34f43544c678706319a2a6c6ab0d1213821c2c02900320e12270c4e10ada1532610c4df0b96308269ec67b189934ee21780c487f7020c356866907f50e161c283770a16141c29e822a9a730e6c2854d3781c6025269ac38509e934ce27185370a1133ce2118cf29a63082452c4d2f86062f72696c37d08560fa2695c42f0b3d34a62e584df09f7295c27d4d2785ae16e2686c0af01623432692c5b905ce150a691c53f04e5348603f8a1b08de11c41bb81190055347e1f784230815033e06784d2874f03341d34d1d87de03040a94d1b838e0d7a68cc463005507560ea80c49a2f0e141f74d1586a217a2689c43909a9344627185349a1f10bc1688d0d852e00a41f74d0b8b821202684c1c5020605fa683cc6907dd341631381929a0713746104d018ad6175a46acd0111a90d3e1a783209a0315ac4674cff8ad215b44684cfd9496171a67dc02b061633e623285c699ef11940a7848899eb012c1cf4cf3885e16e25a2cb4502d533c62b388d2913f0d2444f4cef875e14d235bc6890d6e1762676c395044f089c2854ceb8ad6176255dc051157533a60fe82cd052d339e05780ad052e00940be4bbb8b96137c5dd4b7985a2166a4e3c1cd16f118160d986048c5b032c316495f92be271a672c413094d2e260dc8b8886970aec1a54ce381d21a9a650c035194132761e18c9c98db06d46364bf781de2fda600c2c918010bc607782f084ff0aec13f46a588361a92350c4170d411a7e0dd869e8d3b0af434e469b80aa1a6a574c25f15d10a9e07082a6810f00cc0434c65837e3192572c2d515c930360718c0c96a7070c5a9468f80a21a3a346c0e70d19124e0e48492996714746594cad859e32b206ec03901b9288e1668a2299c314ec1d84cdf873a11ba66ec303063d068606f81a08c6b08fc31a804e99b717141914ae9807a2ba25a2c157168a05b266cc42f05a2155c2cc4cd783de08e2264c435039e177c2644cd588c212ec2404cd389762f4a668c0470269326e271852c80bf326c02f892099370f0c64d4a9988fe0c8a458c38911610216016808488f311e454c46958d2a169a249c10b0925333e30b813e999b07bc15f8238999700ec07d815d025d33260fb822e998f116c24c4cc5839204da661c5c715463306277802a997f147c5b14cbd83ba077c258815494f307f453c4cbb857e1ac2042c0c9010a013a65cc0d1009d32de2f0835e996b13c41ef855a96b303ac5ac81e28b2f07d412d45958b2a030c2cb4cb38b82099454982c704ad0a9e1538cb1808a024a657c03f156931fe2888c7e841b1804319820c8c5b00cc3164c8183de3202656c33114dd32ae0d580d7154d298e53183a8995311ac2e34ca7837204ea043c18f0196021a316c18f0c5932962838ca38b8211d2650c2a10111327e19e817e8bd7034c15985ea993b0f245024acd83e608ea48fc2b915991ace48f83bb1235003600683a8874f0acc0f782a10d6602241d386010c72090264dc3cb142132662718508992f17042424c958a8e1514649c4e30a15268615f85fa92ab249c0d58922929b00241d44907920e26840c68954920f063c0c4894c920b0f842ad49038692176a47dc1b1181123e647c890511ee062c48148f991f223ec0c6890691f3063c0c488f8991b02f405c805d00b2132c64684c89923017402c8c8f88b21212646c4610909322e12086170275322602e805b0afe14ca643c4e30a6132161188c83867e08ba640c2b304750a4614b833b052131fe160824098fb00fc0354c7b94b60ec263cc4eb0ac531de2918c0e98eb))) (q (q (ReplayFast.packedGroup 6 0x1ba47168d5b023a381417582e304d2025c7128d7d016e0304623411d803a066c29e8753023e14242e084708227066c00e8e2d0a7a356c272850902260cf46ef8daf1a41044e00e819b022630cc29e84e50a0e0e3c7168d5b0dd2370a089c53d09ca142419e8bf4803b066c29e8d5b1772044c6ac8d33165a29c400e82250736008c19e830d1985044e0cd853d03b6213419e8bc9022636bc08e81450b6a35546fc8565094222e42e585d710ad047629e833d1b5e2f2408e833d0a7a0bac171809715aa29c47148b68828b0cf429e8bb91ab60b8c0a28ad5032e29c469c849c828b0cf429e8d5b05d60b8c04b8ad502ee29c469c8e16823b16dc2da85bb1bae110c2cf8de3017e092419282771b4a050c0af815d1b69044e0cd853d109a0cf45e481db03be2ee4374875303ba1dac2db85b50b76110c2cf80b5017e066426984cd028a044c08e414582ce06940a2818483330cf45e4838503ba2ee45bd849d17ae06640b3476b833614f442687530dd2076c0ef82e304d207743b58c2902d5077e286850909ce0e6a0edc19b0a7a356c00882251b0a011401f804904ea09e4163825b03b60cf40ef41db833614f46ad82251b0a00fc13c8275058e096c175850909ca170c0248045002a2ee419e81db1c4622ca718c0a9157138b61cb8d849afb35f40d24ad58a1a141c12e8ad4817b0e5c1c7819b016e02f46e88e2d017a0e3c1cb80b71b8538962cf8e249c5f170c1904e2d89d2085c715c245040d2f3655a82748b6f025c5e685b69b7b09241af4d5783ba05b265ec4a109a52da609981de803b004400e839a83bf38a417182eb0a7a355c0eb835f197a14242e18b6f00262da40ef4cbd83ae29c4112825d07360c94011837502aa32f46de4e2985c60bac538853d1b5e38a41cd802309ce1dac134850882ef069403d8177034938a60ee8013007e01240b181a5028e05dc0c24b6988862da26abc4d909a62c440d2476b83ba13640b584d3039a2e52256c3490ed505de0bb80c5088612b426a4bc989ca2f246ab4b2d8a7a34cc271824d0a6208945964e27839e0d7a711c14b0642387e6db816283b7388c2cf8c5d1c3e125c0ed4e239c4a388c0ed4e25889e16ca711ce1f0b66125c211844e9c4313a410c850895ab170c56a41db8182076c6da4133809204ca70fcdcf0b6610d42cf4df589d237d26f4c3031521066e1a08de903361f5419e872f1c3b047c0ee84d3034a124c2384e1b845638660fa8a909c2f01240cc839b06f21272705c57d1c1216e26fec57d0ab937e62558df7032e134a6fbc4ab17a513861e784e0914f173c2e588a6914717342e788a29be30e3c22e847499e715dc2ae4bf59be22fd46794d8d944614ba6abcddf1bed0fb6285804907d916de6eb85b69a7301fc6fe43ed9bf234e21c2c3ed070a36346aacbb9092e355c70543ed870a0fb41f784411aa938561a4832e9c2737447064e11815202d41764e0f8a1a0ff42d94dad82f236b2706c4610b8d382e1c283e89bdf030c6f74e09858a0b2c2ae4e07858a0a3a6cbc0ad1b2d381655c8dd70b692b9e05f8ae69c0710dc700c2c905d937be05882ec99e7377c6f7857b19e62eaa6ffc44f0b7137f61bb802a9bf70ddc67983e69bf30ddc2854df7975613945e58df5802e00a469c4df381860a3a6f8c4e50aba15842bd8def870a0f9a140c54b0501068e1c183e6833737a40cd81a29bdb0c8c18f81cb02a9068e0d184769bd7374c6caccf91b2937a61a087d09b4302b46d04de782962a441908de585a6095a6f1c2d70b3d378621883b09bbf13945d5856103ee2f2a6e9c2fb0b8d31ce1958732958f02fc06183b1158d2bae6c6849c83370cf40cd4ab98b76374c2da419b833614dc1a18ab915d52bb66e885c695d716ec5768aea83370d040cd4c1b86ea31ea58cc3751ba9066e0cd82990faa01140d0819b05322ae426c49c7938e058a54bc3230bbb041c2e34437815e02b41af419b86862ae454b80e105da0b2c2d98343008a2a5c070809708020bb416382c50596030c05f80bb071a0e4455c807909fe14141a0819b034210dc26a87cd1ba2081c0158cf90bb910de2008b190f9a10dc4594a9786862ae454b85ba979715842be828e952f0d0c55c804500f213fc54b8bcb06ee100460d80ab015a02c406f834118e61f346e88c5309b2116c265819b0931375617f830100552a5e28284ff068637545d8804501ba068c0d0816d0e9110de03c80451b5e37442e384650056081c1278437090e0c8454b83b0886f01e423e8151086d37461828dd09b5f016c05d8dae9bab37541a18ab9183637766eb85b89573011455c4ddb839a05aa2eec5dd099937660a281629baf02bc058859e9bab13fc1a18bab0ac215f460f828f04060d046e487cc9ba710a42274dd1860e00aa6e7c427089d373616a82568bd7014c2f54dcb85aa096a6e4c323063e0b3c0e5835e9b8f050c1924dc588ca0c1c2e34dc3943600ac08c84709b83052c5d3848708c60ec26dfc14b064936f62408dbb8b8a0c7a43ac34910e936e655a8270865b0d2419645dd88d212720f4c349065a2b742ee40ff81fe04042e341db816203040f441d583b607526dbc1c106bd2b5618f8ad506bd36d60c281a49b6707a40d2460583e618126d8c34919d536be02c80b906be0c926d6c469093136ae0a8848894e7119c1f443eb8ad2) (ReplayFast.packedGroup 6 0x378c2da48ff920e25d247ec8ff121623f414d890092170a7414f890a9d2f02d40598358921301f403d83511aa11a6e03f807d0ac1074e0c581d28cb31a6c32c8c6c91ff23fc48482a1121939c62758e7099470e446518bb09d2b009c2338e3b893a38ec24b43a38816101c1c383cd07453a4e03e807f0c1d089e1cb82269d2313a410c8bb09d1f12ec2f04e8d8a6a29542ad4e8b83820c82744cde30b713a1e2018b8e9d0b096c1384e8383b212d42694e8189862d9273ec44b1cf939fe171824904ed05e60bc85b29cfb078426c4e7b89d6157273cc4eb1cef161c2ae4e67839e131a5ddc53517760c5c2e34c6f84fa0a8a5ddc2d318dd1e9e1ab81548f0b0e0c24883ee87e70fcc3d3875f0f0a1dd247ac0ff00551e1627582fb0b8e161c5c285e30bc20d5c7338491098e314c3c845b7863e0c8c0e58a9718a605521f9c75f07e60cfc3a743f391ea1e8c2e585b70f5239dc1c386770ebe1a4c19c878504fa2eec1e68a1908720fcc202878c9cef23d461087a29ceb0d4466e4e7388b611c4736c49d198a125a735ce6b1cd939c62c3852c9657005c5954e6f8082026a2dbc6f50d9a16dc29d873a91eb23d473784e30a0e0e443c848f58dea1b3452787a91cde1e3421d844d1ce217c447a86aa9ce31bd43668a4f0f1a1ea421d85a50aca1cec6ba87749cdf14e439d4e6d88de1e421c2c3850055293e2bf8537149e16ca0bcc43502f139ae3cd84590f2139a626285e49ccf10d42168b849ccb161c2974e639ba2330a730c4610345397e22c8e5d8296121272dc459174d39665db8e57809211ba72ac14b02d1394e175825719e713ac6794e51888a1012727c5771709393603e82d10b05392e15f823e98bf097c0fa831d05a609524cfc5950b3210d42f2495385a20a5a4a5c425076923ae1268272913f317c268418f913e23aa0c4c18f031a06244a9418f9296063c4cf4975926a25ec0c58974979b24cc1dd8934841b00d4150820d17993926011839c9c8f03fc0964e458b160a2c2ae4e4398220a3a720c37b073938fe6088a7a930b06b44c24e3d815a03042284d79884635e271cc0151c7138ee0e4817c82af07340ab4e39804e0e7271bc03d0a0e08c271ac0d903a538ce0fe82cd04a929a601d8a689c6310ac1be83b69c530024007823a9aff138c6bf4575884215d2712c4af0931388e0a5816a9c3315fc2964e178a6237445484e0f809608ca298c4ed075a14c2702c2fb1c32379a6fcc2231ab628ec284831506f6012408a802a9bbf10b41f34dc38b8a120a34ac56b0d2a2f526dac4eb0a5d36ce50d846e9b5b102c22983db081136162728d7f8a7214226bec3e5092d355633b86809a43012c69c4d0f837a05f2685c07d00f20ab436c4b878a4628da581c0e900ae073c581468f80fa0b34062420585260a3c102855a810f021c5c3868e96f3155c5bc43ff81c6108c1ff809500320f9a652c4e50ab932862bc85b498cb15e42ae40ab817202ac02c805703ce05aa623c3cd0ab51c2e09a81688deb1bd43858bf580b6016417d832297e3328c285434b83660d2a5ebc5571a1d2f360668ca09147172445148a78b92229a5e4c0fb18c92ee60148bf0874f01541d34573858615ca5bfc2cb16fd2e7631d85f9009e000c1204b6980e623ea56ac03d15112b1e25984d495170124538812e8b27164c2f14a4f98aa15fc54a8537169e16d22dbcc371529166e024839a8b0703b456941db8a7a14220ebc5cf0ced066e2c18b9c82f30b2c5fe414d895e135205ec8b90956231204bc0af0162166a046c55d144614d200ec341067a02f40cd853d003a02342228c390b760bac26884d903ae293a046c19b003a025c29e8d5b067a02341c8811d0a0e170423a8119026602f4015413380f201fc204408d867a02f40ed819b003a0cf404b853d1ab604cc6ac85070b82170c2738179011a05341ec802b1b5a35fc26581cd0ea62a2c19043d980f601fc24e414d984e325c015814f0ea5023600e81331ab2066c29e850709ce13940ed80971a3e02344598d5b0a0e139c2728d1f00f200ac0bc85c10a1a2b1c6858b69192e294c2cb8da5029a2c1420241798d0e2db4202413383b6066c00e80970a7a356c1c681330b6e170427284e30a06175c56a8dad02f2378424e83d916d2132c05f859f1c1d2da60a78c9695ab17040998ad51165175e2eb80af05c62cb655a827895ab2b1c2eb876b829e12146f084828baf096c5e682eb04e516de0cd853d1ab6007404b81db071a04cc00f87531ba233e445944e1849a053c19143859ba233e2099c02b026601ec03c80a9016636ca0edc01d033614f44268391194906660a1832282ef052c5d381458b8a0c8204bc3951b0900761a1819b0a7a356c00e8e2d023a0cf405e80971866370a04bc19b012e14f46ad801d1c5a047419e80bd03321d4c3b48177028a138c0894145867a14f40a2875506921d943b1875d09c21d5a0ccce1d00f2370a0bbc33d033614f46ad801d1c5a047405e8a870d82370a0a2c4e517ea142204bc19b0a7a007419e80bd1ab638b408e80971a66138c0a287530226314c3608dd0828b0cf405e811f150e044c6e18c291c6209a40b44113849a35c205ecdaf0dd1025e0cd853d003a044c6ad833d052a025c70282eb05c62b5405e8e24823b139c1c78506812f00740cd853d0ea62a1c08f8df10226)) (q (ReplayFast.packedGroup 6 0x2a9a58fc433076d2b7e0e58158959703ac5874a63878224d2518c05b0636171c5518107143611aa4bec93d04ca24ba370c2d508661662239c2671dcd0fd60368ec286df09bc560423f85a603a40368927035628d40348933002e0dbc12b850f14c604fa0afc06d1dc5036e06d8a3080db24f4036893507ea08fc498406d81ca01b449582671dce036e00c806880db036c498847301b624c40728eab00da01a4499815f0032248c65f81b7127e0f147758938847f11cc11f43f592fa24fc370892b07ea290e2148ed88dc30394370800d00d11b86006801705a6095c49e85230a4224d44be893e8cd72cec09f40db81b60fd22d1c687126d11ce1378363125d0fd60728a43125207bc02b81c1189624b415c83f504de24bc156829b047218dc31d8acf14c22b7c1948473126a25f449f82d7018a01ec0098e970dc2249455a814b19cd11ce02b80e5189624b4521892907ea09bc49782b903de070411c8637159e07c42a48c8b127e152c49b868706fa29ac29c8473007e2f1c1cf447394aa29ac23086870a1e24fc11b8b1f12462b2c4928c8109050fd602b80e5189624b452189291d5601a40098019180224bc156829b179a0ebc23987c081b7036c49582670a462f6a06dc42b084a24e4218840d00ae03940e08c8b127e036c0f5c92f16ce3bb206dc2c101ca290c49481ef126e01dc49d893901b6168c63583f5047218fc33581ea98d724a40f780e5195e057c49182390bde31aa645c2d7197e10cc01180c48c9306dc02880070c0e2a9c31c800b0481001e002800719150b762d180db055e0b4c167892b125a3b3c494891f0c920b72778c2af058e24ac777c1f315972b2c12040bd927e107c210841b126a24ec49b8e7b14d62edc25584bb119215bc05e4e53879623da719c31d02b2177608285dc99ef0f0449c4c758212171c013802500f60b4c02d852704b638cc5b1893519ee29345998c751ca624bc1b48edf9dbe249a719c1c7062e0b4c0fe8335052e15547068cf903093436290893c99cf2adc4914603866a124c02e81cf08622f9c0638603125e039c47b8ce70bf624aa673ca2305ca38cc60f8317150314a42e34603866a124c21881cf17ce180c49b84951a1a06142ac8a808c073bbc19a84930862073c3018be69807152414b460380a20cd403e8603030e300c67382f7002a009c2758aec9ddf01443438de1126e009c60181870c053bb61e289329dd70b04667893d1dd32c9c66b89289dcf148c5ed83b09dcb015c07380c49d970d944984b3d8a0a3b5231ac33b12a50c6603a82bb0c0d028618c88f7081a052c0508939082224d459e83c71265028618c88f701420294206814b0c6a2bee1e189348c6b2cf44a583af1266143c1bf8031063618d44954ac585660ae44978afb12590c660a5815f1d9624e4771893106323b9449a841f158a0b5c49f4ee586fe28aa765c14b0822103c20a8935126e24fc7658e309dc70d944934be195462f82770c1cd02a93b7e1df8be897b32f64058802907623b76291893c9d8b3b144934cad83ea097c12b4ac5883a32b449d4001800224ac5628b03878623da562c3bf12720eec4998a35001b099c49e40018566003466b893f0c762acc53085f3156e04f409f8925000202740db81b900f6013c498893b077e23dc16b8b03127125f62b2897d12463b6c497800d1256099c11fc0e51d562b12006c2b7083e144411f863b0c7e2984330800d02793b6e5b38ac5877624ca4bec93f01ca057c6578933077e24e4593892900da09bc133892f125625f47608ac519ad3b661df89389daf0ad44984ed583ea3212769c3c111ed0b7614d82dc9a9b098c6a680688f0b10b43c24ed1828e0c82566c07515993b3e49e83c111ee290c0728ec29af30ff46bc4ecd85361a2a656c417082224dc49c807f1605320624a8a6a84770acc11d8c8103e624a4656892c9d97147c49e4ec986c624c2763c5fb124528be12f8b0882a7072c7638153002a0efc1e18939145e23da763c3c311ee057c49383bb126624f45b38ec586d224ba761c369124d2c7e072815f14be01b455a8013002a006458f847308fe24ec23e8bb51d8a1e4453287690baa24c418c8ec29d8b24cc21283c512713b0e02e8c010d5e3692760c51106de107c1d444a788fe24ec21085d50376129a75cca351929262e062819b16ca109c2dc494585d616ec07482789143172c450487790ee14ac16a84330d0e0ec4014838104b615841ab859e90ef14ac3438eb88b2f0d2443b42598b2e0962256c4ad0efd145626e85149283250414f829b128925064a0829d1315165e2cb82789d7f370c1904ebd9ba20c8275dc15109053ae675c852b17f122862e685cf11413ae629582d5086639a42cf85610b86080412d815106413ade0d5813e9d6b00641d84eb3896e2d92758c04b07413abe02081349d5b012409a4eab807e01a2754c377073d36d62bb8db49d4f07642694ea5821205f2751ce090afa16d2750c39f06ee101a0cfc19f18f3138c2bf8c790a59067e271857f18aa067c2964e9f844635fa74ec0b30152079a70cc5c11c313a6e34d85c107b135661c881328e2317342e78710966f0554190419f816602a46ac8d330b6a2cdc522816b02d2067c0f34e998b82158263cc0b7004615fc53283ae92eb01fc03e8c789217170c2964907816e01f403d8d511212) (ReplayFast.packedGroup 6 0x23dc12f800112510f36533802f1252303c49e42bb85820afc15780250aca0adc49782bb170a0df6657825685770adc49782c31262036416082bf055e009400282bb04b609541328e7106c10aee16082bd125a156415b892f058624c42b280d9126a0afc04f82af004a0c1c18e85c7124611a40858925057614b41be8edb11ed0df61de8933145a33da15dc257183a098c49488f7005e299a06cc2c1057e0aec49b837d127e0b0c06c893086fb009c0128ae50a56154c18384a481b3007c157801b000a0aec49b842b018a0b0415f8027002a009415e82b701b224b4497855918020df412a82e5051e33ec19c8e3302c61d4a1bec2bb126e10ac16082bd125a1564013830718950aee16082bf079a0df418382bb12620c742b9893f056e24bc2ad8cb3127915ce013852b163e119463a810c85770c1c16082bf004e0b0c15d893f125a14ac2aa84a599f22c7a251c01b003e03a4583437d879a0b0415f82af004a096c5728b8485830afc160893f057a24b467482c309450b061608429086608fa160c2bf055e006c00f8025000a03141608297125a0ac44978d0d0b320bac12b42c1803e0abc00d8005018a0afc0138015004a0c2c160836f04b6166412b859f05d60d4476b892e86df149c2e342c1804e007c00d801506160ca415f82af01e600940028469021611941f78925126e0b04287852b126a0cc432c8b0112750cc619d8a79066d0b0612d859f06a20a446a842bf92560afc15c8931125a0cc449582b3125e001400f82af06fa3b9447b82bf1262006c1b78939057224b4160893f004e009414b855506b22e8c1838cf90b0e2c7c531437d92560afc49882af000a0df41af82b9125a0afc251c33112610df6160893f085e24dc21a893b057224b415f8931014a028c15780f3004a174c2c6829706520cd4492848d18da188c33a84a486df0b0449f800508522b12152c42f0aa63012140c029002e0ec405883cb11ee099c03441ef860a357c6b2415f925607bc49a8c7f0c7e18e4330815e847f24e411ec3bf1269057e20f82c10a22014c76083a91266002401f823d02be24ea11ec06d124e06bc30380c701ae01a4497826f127907fe1378b270b623ae20e4c2cb15a5071613782630a6506fe15e828082bf24f405c893507ea3b6c49740b9817224f400c868d047d02e66f080b901f33b7449540d9800a0abc15b815e817337840368927017224e406c893d0a3e24fc16080f882bf3b9449740f99bc2143c21883af08fe248c0d580f9126203545668b69125a180c49240d9817224e420a80d881f3333c72540b988620ebc23f80b901b3057c49f40d38bde247a05cc06d124e248c0d58eea800b06fc47b806d124e001449d81cf1d9500160df88f700da249c00280f9124500160028939082606fc47b806d124e03540698935017224ac0e281c712620afc06c850f0d0e24dc03b8aba838b02e449581bf11ee0714159892f148a24a40f78925000a24e420980d3126a069c55b86190c3617bc33a823d0a1e1a1c49b848d09450716492807317c6001449c841301aa2cea0dfc005079624e20afccbf1279036605c892b000a24e406a82bf0c91035606a80d903fd034e0028ed881a324e41e080d0800b001449e40d182be23da002c0d111ee01b449380b91256034c49782b301ae0012069c0bf06dd00160e4893b05e206fc0398005124a071449182a501a507260e481cd124507260e48925039e24c405c892b15c60a9630b82a485e310741788934854b02e449580d11dd223da0dfc0d111ee2c9c49480b91256014c0d3860b0bde02e466b892a81a7069c09d40d181a624c40e581c7124624940688a61156d034649e80d31262073c49d81c70382249c06881bf126a0bc44928073017224ac02981a70bf22aac49482a5014d0bc62108419127e0df449b42a5817224ac05f82b905660bc20dfc0d31262071c49280730382249c06881cf1276072c4918be3127a02e449581a7017e107465385eb11f6298449782b90bf224b455582a51251034e0698923037e3b8a1bec37d197d034e05c892b057e069c0698573124e03442fd40d38c3217bc05c892b127a069c05f89a1199a2a84069892905e324b449782a5854a0bc2554c0c1015a114a4bec0d701a607fe493806d11ed02e605c81ff04c224f20ffc0b9125207fc4be47b1926628e449a4573837e06f42b941ff83fe23dc01780d3009e17cc3088ec90396071c2b9cc8b124508fe0368ec483ff003405cc0b9037e249c07cc1cb1d9502e605c893d01f224fc49181ff047e24d20ffc0bf17b2075629182568173248c0d380bf11ee02e4068813f14c217e402783c3005e24f449a8c77125103e663980ad002e01a449188f7017207440b28aa88173249c0e08931038624ec0de8925017e02e412b8c730a1e24fc55b84210586186407c867301a615ca05cc927038224c40de8925018202fc05c80b311e207fc0fe892d066e0cac39981d51a0a1ec211fc41f015a3aac49983b9127208fc0af893098e702fc6868256955323dc0d381f5125200bc63989310382072c0e3892712462f8c068804f155204ea639c1fd125a07fc1a38ce7124e06f4492833718e5339e1a38eca8cbb19c432e45738ae624ba5e6cbcd124d32be132893c99172adc4924c6b86ce24c2625ccf9075d2f361b3892e81f303e40398b3b834e)))) (q (q (ReplayFast.packedGroup 6 0x18dc0078055125e0b1c49582c5125a08ec34e89348477003c0618b1c82a7040c492800f00aa24bc1648931058a24b419582c7125607cc05380c3000203cc0138acf0c3a0a0c0ba85490a96035e24583ef126d0156007805512560b4c764405592fa015449d8421014e040c49280730002035c49a85110d61035e00780c3020e041401380d18d5e24f202ac02700aa105420f8939056a24d202ac05312fa029c0078103124a01cc08381050002009c30585ef00aa24c40538103124a01cc00780c3004e2cc415f405581860b3c49681f318fe015449a40a7801e030c0818925020e041401381b5035224ec493806d11ee2bec02ac47f127a29741db400f8206249401380d702a624d400781b5166224ea007c01f0036001406b80c501a2249c5f480a7127e2b2c4978415018e003c49880551256040c4928073052208ea068c0a7127e034411f42b588fe28aa148c153126a035c0138b42847f040c49281a901ae054c49a8027168601544958103124a01cc000801f0036001406b80c5018e1ac20afc5590b8d054e053893f003e006c00280d7018a031c02a892b020624940008511083e054a053c01f0036001406b80c5018e003c49880551256014c081892500e6041c0828001004e029c1488549079a24dc11f84a50b8e15541b0892d029e07cc55086370c722b3c3318607050605cc0af423f820a041c14883cd126e143c292823f12690a4605380d7001e24c408381050696378a11fc01f0036001406b80c5018e01544958103124a000420b815382a606a476f415380e61ac2053c01f0036001406b80c5018e003c49880551256014c081892500e6041c0828001004e174c2ef85c7127606d40a989370832123405386710951057e2a484eb07aa2c7c1b9893482a7154c2ba40d780aa24ac06b8153125a1034081892502be24d4218893b036a2d520afced901ae054c496840d0162003c49880551256040c4928001003e10945928427126a24fc49d8511036a2b3206bc0550206041c06a80d9127210942138423126a127c581892501aa24e42118937084e24ec2468425127e01b449380d7125e057c0ff853282bf01b449380d7125e24ac06a8939084a24d4288880904d2057c4944153820624940a981b5127610c4213823e82a7054c2158423047d054e081892500e6000420680551256014c05386210c1a199c14880b1001e24c40798015004a24dc15a8297065231b449d8431084e24d449c83c111ee054c0a18ab4856b24dc49f840d00e60004029860d0cce182c339854917560ad4246893b0862109c49a89390a220dcc2b8843b07a10ad62068027002a0f541e9837107e20e744994291881a03cc0128433086a10bc49a893b126e123463683730569003e02a892b00a6040c4928073000203cc01281b3001e03641608621052210342198435085e183449a893b126e199c2468c6d06e60cac15d83d48523003c083810505220d2e28c893c8523009c00780d90206249402a892b020a041c00f801b000a031425282c10ca200942b982910b3e24b42e9834a8ae7014c2a485c70aaa15ca2bac49907dd15ce302892c894b129449d841d083224d449b82a5963e0a942e344a5881e24d42088939094a105c49b44a5894a112462e85c6881f11fc58f42c1801e0364081892503660154495805300e6041c0828001004e029c160893b0ae610442078935126e11fc2928e308ae7009c0828107001e040c49281b300e6000402a892b00a60364053801f0036001420680c5058224ec49c8be9160a2f32252c599079b154c2e342c1883a24d42928b6281b3006c00f8005018e035406284291271003e081892500aa24ac00d801f000a24fc00780c701aa031449c8425084e108c49a893b126e123406c42bb8a920a4449640d99816197434f400f927e040c49281b300aa24ac02980730002036415d860b014e181c2f786710cb60b041e689350a220ea40078240879b040c49281b3004e11fc49d85d519ca2db449c42c18206249403980010366015449580530576182c33985ef004e0b0449d83cd0a220ecc49a43cd8baa01544958001004a15d42a48291123e24b2160c0551256040c492807303660aec0138b61057f24d42888cba857704140818421083e106c49d8935126e29b471840d98a1e24fc0818925036601544958107020a000401285c709d60a444968acd01a3041408180270842105420f893b127224d45368a2a80ab001406c8143063a24c402a824d06c60d944978b59124d015606c831d1262053c0818925020e006c00f800500aa031c06a80c51272108c2148427126e127c49f893b0bd212342ea88da80ab0aec49a80d9063a24c40688103124a036418e8931057624d4012825700aa24fc00d801f000a160c771405580aa06cc03980010036007c002841f014e19c415f8939058203145f480ef1d890b0649c8423084e24dc49d848d0d3d0afe0068ed28577040c49280d9063a24c408281070b8e050c0a780270a522c7c71883b7127e24dc218893b093e17a424685d50f410ad61ea8329180507161d2806d038a3b1206cc107020a009412d85c7013f147449e4001855e0aec49f8025057e0004686825a80030aec49f82bf1a1a0c1c15d893f01b224d416082bf013e0abc0128257195e24bc15882b5125a24c42aa831d0b8e248c0858925079a) (q (ReplayFast.packedGroup 6 0x36a036c93d00da249c069893906d207fc49740d387ea07aa053c93d04ca0a040ea409f924606dc763409d87860f243d8407589ca142a02ac51f146e32fc29f83810a15014e029893d125e0da4493806d11ee0f241e18933126a0dd465f4053927a014c0ff851f15f623da029c93d00a6015c02c81690d7609ac3618bb50d7d014e2d58b83000a0024749853e801f0b2453f400d830a2492004c0ef0391001e00080210026008c03f8937127a105c49a851f18f500060138055126a014c492810902160004206841f083a105c49f893b126e12541e683ee8003014c492800f12460004079801b003e0014003893b00ea002449f80f9086a0314006893917d22c444938cab125d003602a823c8013015449a800d12561444003893b00ea002400789230002006c00f80d10356027c4934075801a24ac02a8935001e248c0008075013a029c49f85110c9224c416482cf125e24b416e891f127218fc3308c0b1d8224dc5168932813b00344958055126a003c49180f3013a25f449782cb058a04ec49f892d0c32144406940a7801e248c00080f305ae0b44498892d036e2bfa03ac0071276014c492800f124600040798495126e01dc03a80a7127e0b5c49881b7154d029e03a8053124a001c49d8495126e122c006892b00aa24d40078923000214443248af91262152c167892c80eb001c49d800f124603cc04e897d125e0b2c162813b127e24b4309866300e9027e5c58ed880eb014c4928055126a122c24a86a1126d003600682c7125e25f4007892305a624c40db82cd125a01d406b400d814e23dc02989250216009c00a801b003e0094006825504ae027c57640a7814e015453140a7800e24ec004800f1246006c00f800512722e2c2138927018a06ac07488f7000e24ec029892500aa24d40078923000203cc5538077077a24dc49984951459002600d801f000a031c06a80c5084e24e2003c00712560024169800f124606e402989250216042400080f3014e2a9c03a8077125a24dc19a815f19d1029e012897d020a029c4974009800e24ac012800912fa24bc1638105014f143c1be40099262015449a80f3001e248c653861b0cc22af4003892b0372014c492810900a200040128aa70632002449683a9059a143c190825a800f03ac4978055126a036449f8511014e003c49181b9000203cc0828007154d029e007892301e60b1449680a7194d0366075892f001e248c0dc800101e60b2c06c8aa701f3014c4928027004a01d403b892d01f224da075c00f124606e400080f312fa03ac47b806d124e04f449f8aa7004a01d403b892d126e040c0a9c55712a504f64be800f124606e402a893500021444068410380a6249419a8c6a81d725f407540f9885e155c14b817b07dd03ae0078923000206e42fd40d18cbe38a41d4405380a603e449f80d11256003c49181b10002007c00282cb01b203ac77285fb11ed03ae07c893f00aa290c49a4053925e014c4be80d1125603ac02a8935001e248c00d801f000a103420880c5127203a45f488f70c7a249a029c97d01f224fc068892b001e248c0d88055126a00040798027000a030c16b82d1126224b4195805301d605d420e8417091624ec49b83ef0b1e1334232848481f3040c497897d01f1040e0818055126a03444958511001e248c1628ef11259040e02a893501a224ac288810501f1034601280d1020625f449782c706f9040e039800f124606c4000815300aa24d400d801f000a107c20e8411127e24ec49c82d50b062c1476240d182de015449a800f0036007c012800502060b4c09e80d104aa0c1c086846908ca03ac206841f083a031449f893b038b177c6d0415381e62a9a068c16f02060b4c09e800f124606c40398055126a01440008d0d127e03440e2841f04c223dc32b89290be62aaa09ec50f020b015449a800f124603cc00d801f000a031c06a80c51272109c211893b171224da081c00f004a24f4081897d125e099456d83070641040e49e8521127e03e602a8935083e03ae007892300e606c406bc0f300022a9a068c90b0a5a170408640b9884a24e202ac055086224ec0078923081a06e4212893901aa03cc000842b126e01dc5534055801e248c0008027002a00141d8850f017224e402a88f700da128c074892700d206ac125866b1255015602a892f12fa009c1d8850f000203445308b9d01f1015605c8939004e0ec41d7801b003e001402a80ef03922bdc05e40b981ae24ec05c8e5281af035401383b10a1e0ebc232800f1246000407981b908262a9c0398007124a24ac0848a8081a3003c49180f302790156007892301e6009c02a82c705920b144958931125a0ec42878c61014f185c48f4055801e248c00080f3004e006c00f8005018a031c075892703562a9c03989250212042c06840538c3e18e40f98238801f0004079802702060414083892500e6003c0538055127e0b2c16b82d105aa24bc498892d125625f4195805302a6035c49a840f12760a9449b8c6d08322ac206bc00f00aa24fc16a892b05a224b4550800f00aa24fc16a892b00a6040c49282d712620b44496832b03e60b2c497897d014e030c039800101e6009c31b8639159e1874303828302ea105c2a480d682a7015449f8107020a0d2a02ac00f00aa24bc16282c7125a24ac0a986370476143c48f423b82a6) (ReplayFast.packedGroup 6 0x31e21eec3dd1d2915c62b88a94852f0c7414b46038a561b822fdc0e71a9917e601e8a2e800f03bc00345f782ba29a22f7c4eb1cc917ae2778e448bab0b246db41bd885e2de20cec05b0d1d02560ce8094832b06540de45a388b239622d0c0e31d0d16460118bb88b070bec6ca457580ae2b522b9c307152d153e2e4854e8ae3322461b455989ce35ca2a5c3051ac9074e0238a888197032c0e9452d858e2ff2292c12d026201245e7451b808a0ddc200839c8997132c1e183bf07762462265c4cb07920f1448e44cb94060f2c48b4127824e046466044bf824a2eda254c4bb19aa34b45cf44a7897e2d92247c48f10dd12961288206891f1d944298861106a1f64252848f0dfa1bfc2588459039e397c51b846e86630c7c1908d090661129624784b310c1128e0b8866c893f04ec1ce448f8eca214c2458860891b10a4018448b9cb60df65db845906f9108626e8d3c883b01140d0441982e20d2416e441788b6354c5944413913e114426844118982126c0e385e885ef031425f858d0936125c5bb85c11a2a17a417b8562881f161c5c2440d863e1e9c19143f58c6a0ab21eac3e11cda11a40978049008231221e9c5610ab60b442ce43d18d2216920bcc1790b750206040894112850f3622d8c33176e12ac6fb8b7b1cb203f45f68d790906135c5568b8109020c0c661868686fb36042694371890a03ec5ae4361851a081a06bc32106460b4c06b434f85a6096a1a5c2fb1bd50cd625d8d448657052c54d81851ba2386a194c4bb08c22ea218ccb230ac10bc625b85910bc10b762ed86b50c9a19bc247832e827b10b409e42cd80ba2c62040c08112822624150898c858b0dfc1d742c1802e009409742bf85a62d4215dc0af1a8d0ad601280291b0e2e941cf42b380922cfa152c045167d0a6e56885e4852f072c16983588523108c1f3428382023462140c4b109ae1094243427f824a11c42e2845d08be30fc18a42419ba2397c22c8a81152108fe313819082ff03f40bf423d808234da0dec0fd037a05fa04ac0df0082025211dc37f0765073e1268a911b7e052c6f485c50b86120c24284370862073c1d680c515da0b24031818504e108e6014828f052a0b4465a41ff87c22d5a04fc4f3013d07ce0128015045d07ae01e806a839315e42f141bb828e0c0c1a741b98afa2d1a0dac39308e906be17d8121062906b622c8bb71cbe11bc0918117075a398a0cbc2fb175a0ce4741835e830b011c01e816882eb0ce41af417385f62a420b7c2fb09c637ac699415f867210da09ec37707dd04ee01380190259042e03f805b05aa34ea082c07f085a2fea006c00d12ca256c14d895c820713ac272853e81f32eac720855a81d73acc73e80c481b714f46fc40d988b235b205ec5670b49029e624838b014300ac279828d013f0f842b0409d880a01de204806d81c6024a029c5c3063d013e10f8d7e80630b5c5ff400d801a276414f89c8801b0a8414e89c4800f0b2c2d782f2800b16542ce842f0ac10006000800501de040a002c06d11ee0f2c49c892f000203b476140018206014c06d893500da23dc053897d001a143c51c89330062000433285f7009d000606d8935084a003428783b106da252c04f8937127e001402e807701422f9c496854b000e000435283d109160fc4597809d127606bc0da8927124a065c0bf409d88fe133c4aa400d813e24dc49f80db126a1094002805d00ee02845f3892d0a96036449581f3000e029c1598001123e18dc31f8acf0cc6194c14185710652168422883f107a6122c0b9800c80ef027c49b8077017a01b447b850f013902f600380a701b224ac159897d0d6102864988425000a06dc0dd81ad124624ec4938b3908fe29242678a950995027e06d89350d0e143c49f809f1262036c49a8a55000e029c4be80d912560acc324892300da23dc5ce8671094d027e06d8935084a017403688f7000a2f9c34380eb079224ca003c0db126a001c04f893f0836168a04fc00501b624d402e8007127e106c49b840d014e036449582b312fa01b447b80a1013e24c45f380bd14a9001e07c893b014e036449582b312fa01b447b80a1013e24c406d893500ba001c52640f9814e036449582b312fa01b447b80a1013e24c406d893500ba00142098421083224e449f893705ae2afa050c0db126a000400280a101f20552050c0db126a000400280a102b203e623f893b0826108449c8053127d036606c82d312620d8c05340eb81f233cc6bc40d981d6036449c805b000a10940628023127a148c5b640a7814e040e06c8938814f24bc075805d014e24f403688f7000a23c421c80530b6210945fb893f15ee24b415e8103125607cc082826b048224a431f8ab3005e194c2f98cb9124e292449d82f1079224cc1fe89370a9616a42b84105800a24f40758425020624ac02e8af7125a07cc2d88053127e029c17a82ef05920a64498891f0c6e18ec5678671037e09fc49b89250d0e24fc28d8e7b17ca3204245869f1275040e13282c70a46315a07cc3fd08a103ae49a80db80da2c0a053c06d11ee029c49580db126a144449f805319ed036e49e850f01b224e45fb8a390d0e102206cc06d1ca502e602e80c500460ec2053c93d04ca0b1c0538ac11271029e287893d04ca00141638c57047a0b1c05380b881af2a4c12b40d580d22f6c75a40d381d2))) (q (q (ReplayFast.packedGroup 6 0x52c51080bb002601a40b440bb8b8a1492008c011017601bc0698da303aa112c222844306860cfc098823d02ee3a0c0f485c508ca04d466880130cbe0314129832683d3075419f8343002204c4741833b06ba2e9a008c01101760d2403780d31b46075422584450a1e0f641a1833b08b2168c5db8b6b192205dc647861d0c762b0c25a8cc5009e138c69985370d1a01a431f82ab055202d42b7835f057224544dc89950c7a274a05dc06f01a6368c0ea844506860cfc05d85a3176e2dac0f4839d1586397c09d41e9867e013c3ed40bb80de034c6d1806f03aa112c22183430e3202ec26981e906cb0aec0f18b0f0bb507a65f680d30e320cfc0e787da817707541a1833f067612d426780bb0d1d075603780d3067e0cec26884d916e212d41708daf03aa052c6df848b0a4614ac2d941d58d821cbc29d817881a7034c0ea833f0686052c0a8868f0c4d075606981778022052c0a883430c4e128433140d381a607a464740d387b20cfc1a1817701a6004439581710eb905de0378343067e0cec74181d500b605dc2218dc106bb2d4c31241779d0601bc26884d9096207841ae836502ee0b542dc41d59d0601bc1a1833b0baa0d740ea84b316a617b6170832486bb01bc1a18487090a12cc5a9835c8bab0cec19f83431d0625c405d40d38676034c24384b50966122e24281450ce60d7a1b2c2e7058e315a1aec33b028a0b861af82c91a4d034e06981e9833a28dc5b540d385c21364069833b0686075425a84b309420d740f18437064e0be40f4435d85c2034c03781d5096612d419d835d0b720d94212c2d706bd0d960698dbe86bb136419d84b30baa36fa170c33b0686075425a84a100ba0cfc2678a3916d62db45f782f90c4a07a600886590cca240a069c06f03aa0cfc0bb82e104920b542dc84cf01a6388c397417780de075425984b5033a0cec1af81e902ee13620f4c44b01710756268848308c62db20cec42506b905de037801106860cfc5af8145064238bc2418a9305f2128425a84b116a6095c17385b901721a1c2b28dd703c2158413d81e90d1d01be0ce817716d6122c72f837509620ec40ce8177091612c472f8b6b06ea2edc08b8c911882168c22c833b1d06052c008854b005634e403e806f00f202a405a8b4b169a0d7c1b281d5099e36fc2b7c24d146a388a0eac375067e13642038161073a0c9402781d505ea1f6c3ec83491402265448a89e9056e15bc0d885ec86cb05dc22c819d0296397c7418c4106762edc08b8b6b06ea32442d1854b005602d41af8d39091602a403c83d9068606041b28407073a0c9402781d505ea26bc1b189aa86cb397c2588b6b099e0d945c38dbe86cb268c1b289ae82ef0674741814b02ee12cc2f28a6516e225c41aa889f17da2e9c243843d1c9a2afc2b0860319b50ae64e689ab1322276415c8eee82ef05dc19f834307b2004434e84a10f6e0d2416e884a82ef0cec0ce8e83174e052c335835f02ed1a7619f8856817702ec312465f86762b8432f46258d3a007c1838524833b0d0c19f819d0c4a1a3e25987688cb3196425987988cb30d0c312419d80220cfc1a183d9033a1284312c4d30c4e05442edc1c11d7d06761a4872705ba1d720c8c3490322189450e85da8073009c00c81348037170c2e0814f021900461a1833f06761bb43aa8e830296196401c80110036015c385403986760cfc3aa868f06861bb47418659029614942e283071b86121425084b30962031434e819d02d200e400c8069049236fc1a3869910851a760a581671c4600ec09a468f83c213640748e228a4b2eb454882d306be14945324659829611642d18bb718822dac64881170d1e330432c468f9b8a314c096868f1ba11a466f08c968d1f0dd472f468d9a66138c1c780ff03a519d62c58b8485bb05c416e40bb8296016c02e80bb090a0d7c2e28d888ce71214335c14505a6336a01cc14b067614b40c280391bc2094c19285d50cbd14b605a8dd10cd5067619d8daf06860cfc0ce85d506be2e8c1698a91060e3abc66882ac833b052c1a1833f1c5e36fc6e2819d026a3abc66880130a5a0ab2338cbdf15e119be109821d005519b65388eac8cd72a9475e4667816a0d7a064c0c9186118ee519861c8c4f227c0f184d28c3b1164241452596e212344b843d986760f641a18634897b12ac230848288ff184c5db43d986760d0c326861d1192187419d83430c9a0cfc3b4833b067e0d0c3138b1708c2126430e864d191a20e4292847f178e1184237804906ee0f646e88e13097a193408b8cc10c7518762e484610c4e1264250833b0686193419f861c8c4f0cec1a1864d067e189c25086670b92187633b86b50c39199e19d83430c9a0cfc438466595ba3852331c3490d31197e5d182ac8c4f11841a1833b0c4d19764e9868b13bd196e17485b48cb3170c31d4653888a16ea31ac4ab0c6919462558d3e8c9b118425d862719a5192654083228a4b2f1c2308e5f090a03ec292463f86860cfc1138e468c770c8c1908dbd01ad18e65db8c910c0d18de5c782ac8c6b11845e986279702120a311ca1704b60b546524621843e357230fcc5d092d187641f890310e118666fb84ab1a1e135230bc0e904e1184e6fb84ab019d18362bc8e8e8987130c5f541098212060a303c117024600aa065c1a901951236076848c833f14dc0cf46058a6e) (ReplayFast.packedGroup 6 0xba454182f6883715e41f081ff040a0b3c0e441a580ae030c05880c1034910562bc81be881f2ddc24d43f78b860bfc0e48a7b18c90ea62c083a90125037e2228d3f09b20f5c06f81a10b020ea600c8a52811b13ac0464373868e36fa1b6c24d0bdd068e1678205034638fa0c3cb57030e31921b3c0251b350b0e7388a3d081d068e0d1849116b50af61c583930141029e02b80a70726312215bc6931b1d0ac602b80f71afa00aa14cc4af0b82125c2a981be8143015c1ce8bb302f6028212fc5c704ab015c591423180ae12bc61a848d037d08ae0f0814c837f12bc2f041ab80ae085461f84f108d106961f182f68323163c2f1418789e2377a09fc38b08dd04e607d815481eb17740aa40f38ace363a06ac5990bc101762e2847480b712ac6274059981a069202bc05b17ea016402b86c302d6074437a805b00b2015c0b481dd021e1c145f684a1095612cc19c86d50e121c3c0c8870080b71ba437a86bf0de2016402d8cdb00ba37a45df84b31b5d032e27585870a6902962ad856105a2390a051c0e51d5611da043c4e903ea1422039c3571cd101c62158e6114a9002e02b803d03ea097c0348255015202bc0588cad00160354294807106ea37441c283ae80e300f4028c5071909002e02b803d03ea097c12a8069015207ac0578cad0016149c290823f00a2197c0388231045601cc551866480e737441838167023a0d0c66840718636052c2348a3080a303a4054805705f60e142e38a1b006f1364459400b807a097c03480af195a03a411f863f01462cf409f800b077e00dc1dd89bc806f143c06380371d6e186c3308051083e253455d40518776282a01bc3bb1331002e12f803d00d203a40058a13047e26fc52289ed015e32b431f851d006e106c50780a506ce27e201bc03d04be01a40578cad0c7e04fc074800b133608fc4df80dd12da01c405180c71575002e01e825f00d202bc656863f01ba2cf400583c512d5002e01e825f00d202bc656863f027e2cf400583c5132d002e01e825f00d202bc656863f167a08fc00583c51375002e522800b06d21962005c25f01ba00f403480c7014602bc656863f167a021c0d5813900a201c420a8aa700e6195c30580f3001617f431586451c6a061c01b83c5130100de01e825f148a01a40578cad0c7e2cf406582b1053200dc1b489ea819700f412f81f500d202bc6568057015218fc59e80cb1b663342065c25f007a01a40578cad00ae07d412a863f0a3a291411f80dd05f6198c34f80a5134e032c4d8829d037d021e0d5807101ea021c553841507ed028e52280a30d420aa415840a583ea00f412f8255047e07ac62f83170d3a059a051c25f007a01a40578cad0c7e02942fc80a305632ba419c8a228147329405140a5807a097c03480af195a18fc154825f007a01a40578cad1cf6028e12f803d00d202bc656851d03ea095428780e9016202a452280570146029409f898f0562264a09fc25f007a01a40578cad0a3a07d412a80e9016202b4054823f03d6015c62f831b029611a42e3865b1436135c45940a5948a0b0c15e82b7131a317c4ea40a3814a028c09f861b0cc20ea41b68373077e374423483ef142a0af44f146a18d4227bc15e89d68d430ac415b89e08d3f1a445dd407380e6302234ec07f0b8e0e0c1a74491892210b40d143f7940e0fdc4b7469180f6287c234817e8d1f02cc0ba4485890a325c2e283848d1b286c23a43859b260e12332c34f02cd198e17d832088d3171c07bc46908ce00aa019c0cd006603da32fc03d0462138c71b465b8bc61332065c9b31352032c4b0463f83ea326c31f4659877e27ba31fcb09067e08c20e1c4d90386134231ec4e50cea0f4a31dc46d149512362f284d3091a1342312ccd11d5a142a225c06503c203c20dbc44b0b7106ce122827081a3144420f80d0836313cc144855c835306a40d881ab036e26720d4c625035206cc4c34625930a260a310ca170ab90cde64f83368c3b288c11a831e88e711a408640d584ce11cc291802901aa02bc12b4333838e0ccc752460389e213cc30345db8d2210f212ac069015e09521a7c057007623d20c6c31d069d04462e4842081ef03dc0c681108bab11142dd840701c216062038cb1080915c626e8c4c8adf0a242798e2a8a4b12bc2f244cf80ca09c2245c289040d0fd6162853487b335b42e08bb086cb15e42f040d385ce087c29e8b9901a616d21aec5cd0b9e20f2069c343043e14f43108d491c42034a15cc53b187509061ba84c3076102ae22c8bb71cbe181c1ba846e8023004419f875f00220cfc1a180ab0dee0cfc1208011105d09061208011067e2132120c459176e048c72f8e5b086211bc1ba824107610aae29d857083830704734423f81ca2d020f4c1090302071c5d641d59ba200ac2798c528263004c72440d38b420fd2008c33f00220cec1a183d9104a02ec41c834901a6128441682dd0f69034e05d88a309a60744069810f176e20a2069c82d047e1ed205dc4b30bca25c4037c1c10535004619d806f01a6368c6d7806f01a607542258443002202ec0bb813102962e9c267816682630cfc09880c50b02196c29d872e82ef12d475d40bb80de034c6d181d50896110c1ec8343017604c40bb84b506ca134a0bbc5c10c4e031423c82530b0214d2098c33f0d8102ee03781d50022034c225833b1d06)) (q (ReplayFast.packedGroup 6 0xa8e19c827f114a1b8439141c18382041c3cb41c183820bec126831f0646072c08385b709de0a8c0aa801f107d0a8e17d824d064616dc276814f0da226620e0c77d020f041c0e082a3084b0bec126831f0646072c2128339176a2b840ae8270884b1c14126819905f60c7c2d486b10646072c305837f067210922d4c0b50d1d109621285348547070408382a287e70eb429a42cd984e118435742a386720bec126831f0646072c570843706be02d406182d705460b3402c831307e50b3617d824d0646053c323860a85472ed435382708383070438387710383041c0e084bf06720a8c44188731022221c1a4867e854712fc44541c18ede11645db85a308de046c1b886c5059a1aba09eca6b027a1222083c1c105f6093418f83510f620a8c1788107113a206445c8231117e22d416d8c21078a16a244ec24d024a09fc4cb847100f201fc23b8059026215946178406820f07043d882fb049a0c8c20680fb020e0fce238878e85471ec40e082fb049a0c7c1a883f3116623844108125113a237413e8bb504120a8a3d8c1c105f6093418f83571522267425987b0933b070412682fb15220fca4ccc60b133107060e0899d0e0f1c1c13f887c933717146ce899a933b1dc40e0c3390176070425f888083830ce44ce879116be19c40e081c71bee22845328565185a10e4563499d98820fca4cdc2ff0e4e06d4315499988b2314c6b2831509da1c9a0a6c4af029a01be03785e490f3173c2e58878932f229c06788a0850f091c1438206901b1724406499596be2e6c53248ef8ad223ba4c9c4c50bc1096612c8276929f020c0b8894e932320cc41a882d0a9a209a24bc46117a6125c5c08d2d090d1d163a2876c84670614119498f88be0bda199c4af066617924c6c38f05fe1c9a1bec4b506f918e622c813f0c71262e26c8af309a522962e785cb114926260578dce930f02bc1258da4930b07d412b49838b0a0bd4075461f8b8212bc30f81be930302c4179497d859609da4b8c3571da125ae4b5850692df3294307858d07cd25b607f812e92d7138c64383751ae1259637685e305aa0c9a4aec14b090d256e232876a8b0b0d542c24861871e21824aac2e908dd254e22f894a929b0dd4242494b844a085c015494185d21f6249fc16d146a136249ec15d19b524ee27384e90e4d20362e5880c9273066417b486189c60e5c4304937886a134249ac45902ed24ce0ec81629263389c190492f89ca3712496cc1f1b9a1572495c14f01ad24a66cb8a8c924b170c4924927871a141a2fec50d071a17f211fc169047e059a492c3230642021c6f245db89ce176a491c449088203120f3c0b10182079a48fca7d01fd0bd61ab82f4808b0cf4022454d879e15322eacd43088a34ac2ea491d94fa371248cc029003208ba48bccc7085a23d2485cbc9064923ee279855c91ef08142af48f588b639b2478c2e90b8d236e2bb85b290df116c2e3486185d2197a429c1470649212e1aa80c4908707cc235431b8b8a0c6c24445918032164241fc5c109da11c4393c12b0e4d20f6404847108de0e2c303480988ba0ba4303839308ed1f6e27787da824f170409384708fb7170427687d98c0e11c2152c405054a101a3dbc52b090d1ec61a086268ecb168c3b247a79cae11c23d0cd3f02f22eba3b2c39d16d51d762bf8c550e1f14bc29984ed1669060e22d870e81fb03f40c1403183c200c23aac4b30d7d1c9e08d802a83330c1c0cc470f9aa62bf2385c5731bd91c26122821504e91c1611081ae88c7118c357467f8ad209f433f4701824a2f1a37fc5890b16031237ecc110529061e2bc818703911bd621882c486a712e41a946f192120d4e1a980ea897312e475341a3839217840c3c1a3030d1bb64cf85e28dd311dc1c38a588dab1b545da46e1824a11c423b85c5070e34c418a46d584420854361c2e908e11afe24685e0819f116c5e38e25095e033a346c1251769124e2c384928b2706d401542e585be0b940624493996a0ebc7384403815e291a1fac0b10182078a17ac4b90bc90ab617a82ac823f0d542c940e184ea2d2413940598b8217141fa40459c3a2a1408f81dd08ee136426980450806124c02c409981c2026202bc0570d19121602b84848d23015c348446980ae11a207bc05701ed123602b848c870b015c1c2460380ae180a055c0570155075602b81d483a7015c0e9466f80ae19ba303c0570c0d14b602b852c8657015c195412780ae049a0bcc05702f11aee02b8d408633015c18c427f80ae09fa0d6c057035905be02b816e81b7015c06d410580ae041215ac05705690a0e02b82828d63015c66046af80ae367a0e7c057039d1a9602b8e1681d7015c07541b980ae06e2350c057157d1a7e02b8be08d3b015c690400980ae0022018c0570061199602b8ebc8cc3015c4c5465f80ae2bb232cc0571741195e02b8cfa8c8b015c527419b80ae066a31fc0571a71160e02b85828697015c1a5462b80ae375221fc057087d186e02b8dd08c17015c61f430b80ae0c2a2fec057174917e602b8cc28bbb015c57b459180ae1642294c05717f9149e02b8b9089af015c5ca442b80ae293220fc057169d104602b8b0485ef015c51440c580ae0312015c05700550ba602b8a1a84d709ac2dc428586a22d7a0ffc4af1c4a29cc24d41a580ae15e44a883e103fe069420d8411050a) (ReplayFast.packedGroup 6 0x260403a838f130221fc5cb844d06b6244c55a82670b3a1dfc4fc89d113fe14443d24913889a0d6c3bf89f90786244a4c0c44d06b614fc3bf89fc92fb0c443f2888092f70ce44398125095925e61bf8a5b1b3123864ed89cb053e259a46bc2cb1b9609ca46ac59d0596238416a82708423338c26c420b91ae33fc46a40038416000c10843b993f60ee44fe4973844601d21efc4f1047308e41ef489187a6030c45f459d815e02c42ce45558b2a09542aa80b5112124fe27888f885970b2c179425984b20b544be42598b3a260412c488f84da062a43ac875111d2456265826d112d23ce074859691af236467888d6916301940f0816a84ef001c13b4897912e28241df8a04912f0f141dd8a10911724544fe83c113f502164878967180e02123c6c78d04f115c63548d290cf615c2439c88b069221ca163c279058e09d240bc6a90cf629645ea88b08f7b17242e788f30f7a225c0418816927701d431f80a484d709ac2d9493584da019455c4927817e02b447049218b821a6c174491f93be27a414e896887730ee44fa491b899a134a48bc9490e51233e2b08675051d0bf617e862b0472233a47bc3b116c61a1c06188f691ff14ec67984eb0aee363247ccbcb0ab523be05f80ad05e5239605f80ad051e33cc2ae825b16fe09c2470c2f31d09237605f80c1051e0bcc2ae827904e214842ce4563944609c21dac3b51be6158a1f2c3e511e91ade2c686b6919f170c1ef862a8a671bfc29948bf851e1db2455c3e51c75224e34d8384912313c43838a5b0b390f7e1ef85609113159c4774887871222aa3b2cb6b15461d92408cb6b06ea1d923d4cb4b0311109e6158254878f09e42918270877b109c228418b83161ea41de83c713f1062e4f9890f078227c20c4c4eb1109000647f88f9077a06240008811031625ca442ccf908c600aa43fc68716c62eaa41acc7107a520464bc83bd12f51f962758c528f631ec41e483c512411ec648d83cb141106562a2850882ff06540bf8e3d09b11ea648883b912251e3629082708eff1ea421d878c8ac729542b1477780ea18fc307456397f2158a3b7ccc90e0d1db6002855c8a3f295428f8baa8e1b0b4414747078aba157c03f82548e0701244b646df80920e7a359c027003204ba344c3af0995165e64e86b28a9b15a42b388e4897b10c41d783dd098d12760a584bc892f196430d8c5281c7328c6ac83911be2347c02180571d22024c05880e307de29da217cbaf088a125c0e18b2087d30bd461c858501d507fe17a849d095e06fc207842f07d207fc013817c893b0d44292422b85ea0bc408f843f0456031224bc44507ae34fa1fdc45b0eda0ddc24e43cf97ba1ac432f4127824e358208ec11d079e1c342a687e504fe221a1e7c11d10690f3608e8341106904762e583cd067e19dc34983cf023a0fec08387dc87f7222440880f311090f3e2a68497023a0f3438180db0fb90f36414811d892e153408e84bf024a11c42e28bc10fbd04762a684970ede01142e5882b01b231045b58387079a362c34987cd0f6a209c41c882d0eee26441e78837009e0fec36f811c8a9f2a7c049844709b1125e3bf876f117e125c3f1810711221ec44498c150672165a24bc76f0a9a22fc3bf87070682125c3d8833f07522044445854f1111125e3bf83390682172c35586890ede22fc3838497002221ec43988110aa221fa3ddc7bb10e621fc44581711c2922fe383887c8f630ce405d477f90521c1e3b7854d0efe028e25f81250e0e028a3bfc83118420e1c5b5882a8ef735646518bb1022e048c32c476f91021534276882e80bb017418a44ab9ab204943b743a9975e11143288d3f03c20ea41eb449789560ce424b47798d7616e2199c3330b8d1dde2b48c428ee7088c06d8d5d0026008c61c839a823b14f46ad8e2d023a2502051c4770ee6028c49f477388e205b40b4845f03b2056206dc0db0446170c0ed476f87221e843ae898f08e91db622d8aeb198d15363bd876f0b961ddc3b880d90eda1ec43a98731020e1de43ba8b6b18820f343bf854d0ee51dde3bb877116d60e1c61048ad89c6314a452cc950a1922761c7862a8ae3233c2b888ac912b247c09748798eaa02dc4ca42c7858e096a41fc2231ab91ec61a087528f432ec46ac893b19451d1e19c87468bb7138c2ed42418482369a15ac02105690df649a837c8c8b1114205463b86f218ea0cfc19f0c89181630286448efb139c493475d88ba3672219c5cf0945015621980548b0717042c143a7806a0e9a387c3f118310ad600b82b4814f30cc05346e185f6379a368c43b14310fce2e183f30c551abe47a83e9018204dc48b4107867e041a16fc2df04e50cce2e283331c491a9e551867f80920e82212c3890f150a8e228805e820f3a7c08341298b8e2a8c236859a820f04a417d824d020e14ec1518a910eba1092151c2fb049a0c7c19181cb05460ce429d835f15c2261a151c24d0a7615fc62a853315321c3a094c3390252041c29d867f0d4e0a8c2228c390f410a8e43c86ab0cfa220c151887a8d4f049413f8013004630e4347c39d08ed19fe440812909db12fc446447f8b8a117c22e860b062904a6094876e85470e24628888683830e2444a412986721dd4083877108b204a45db847f06e20eb406f8764820f041c0e084ed05f6093454882a3117513b608381c11112))))) (q (q (q (ReplayFast.packedGroup 6 0x15c19f833906ee0e6c1fe805509ca04f4002855d03fa0a2c1388a4109b100160de80050486081a09ec4e50c46244c45f40af8206002419f83390a7e0e64057831507be1b7a081c009027a040c29f869b02a70e5c1c7862b062a050623685c6827b002402b833f015e0c540958125011a03841638259142e23ea02ec11d00ba002419f833912e614fc09e88f700520ed2057c33f0672170c17f88bf015e382446b862104e504f61ad8873021327d41dd89fa80bb047402e8125023604ac004833f12e614fc0708a170e0e167455a82588013002408e409b8f1e0ddc6bc86191a3a04f2046c125010b185410840558c2a1362004c05706720d6c19f8341169613ac33a82d500120c4c10a8221061e118c0c48a5510e601541f8823907b6182c1cf8563088e01b43c7808d010a259c4bf809b04da14cc0d381d90c5a26d204dc33910e60d6c04cc9f10786243a046c24b001603140a08932810b0ce41ad867505aa00241878215169608840c4833f08c629541a0887309d60c4c02a8239073e158c03685490a1e021413682690a5e054c48f865c810b0ce41ad867505aa00241878215169608840c4833f08c62954439806187920eec488405590e629541ad83990ac6108c2288a2701d205b43c740098cea0b5419c805709d62d2c1ad833f0682021418a85c505fe0c04052800905fa0f6c1f0810900aa018c439818b145a01840ec81e10dfe03141e3808c80c3271c26a405587c213ac1ad887300aa0184511855d15ca148404c8a2d007e222a04cc4eb14461574290835b13e9018643984eb06b6018428d803f04e23824520891680c321cc2758b4b0a92143c1ad818b139e190c345828f05a2026202ac87309d62d2c1ad83870316190c0308055144615745728b5d0f1d01564398b4b06b6026402a878e813313ac2ae828f05762524395405585961bfc13984b500aa1202004c339067e13ac04283150b8a029417f867505aa015c5a585490a1e0d6c1a08399048e21cc00482cd139e026c04c870d1d190b3619c8873059900262758b4b144615742c48ae50a420ee471e8451001203a43c642cd87320ce419f84eb0b8a02941ad82cd069e22d2166c34106723a0c5be8df7114628f41a78535077e232c2b28c2e848f0e642758b4b0a920d6c21288730f1e026c511855d0a4227d204dc30105fe143c4e7809b0032026414780af0186114430c83e68133272c4ed868b1d9a02644f2409b939e0bfc287809b07e6054c34540858cea0b5419c805709d62d2c1ad833f068221cc04283f104721b7c1668115024200ac2f58247130209c43218ccb0c2a3124205840901fa10fc0d48e8314aa0da41dd89cb12ce273c1d389e486d326dc1b489e6859b13ac21382cd0496288c4c083fe859b109c48987a8810b19d416a80850e8a21f4188834106720d6c19f867510e6048404d87bd022a0b3444186ab0ba219f432784f90b7a1eea345c8e10d16276a3a2c67511060d3e1c4887a810b19d416a8399067e0d0419c8873062213ac1ad82c10d6610943c780850b8e288c2b0855d0b123982042c4eb169622142e3834f0082118413880fd1c12381c52088e10109109621287928ceb088c6c242d596960b5428cc47f08e1118e275867517e6158216ac341067e015c188831312fa0ce45a5827f0256118c2f5824705aa0d6c28c887f0e890b560958b4b04fe13ac3d4846d05aa2e1448283db07fa134458d84d88e8b026c595874512cd21fe19c897d10e9146602b8b4b04fe0c4c0958339067e0c44231824701c217ac4be8341070e1ea41c388750a311ea64c0842704e11466275835b08de116c746858900aa104c1df8e3d0999118e2758b4b05d20b542ae8a23051e381c0578db885ab0dbc28c80e080af047402b82d5061e08841118215067e0d0419c84630f522cfc1048873076a0d6c2b1806d1b5a312405788a3117e136c27d88c08f530b543d2c21504420c4c3bfc92108e1118e1878221042a1ea44598c2b089b088410a83130d85015e08e833f05aa088c2268221042a0c4c19c835b00ae118c2888873076a1e922b1c88f07710ed647b877f09e20ed2288c92108e9118e1ce8e390c7e13c4448405784460c3c110821506260ce45a587a909d622cc02b8e390c7e158433a8a6e85ab0b5408e44038816102455480e90d410b5616a831505fe170c2888c2b067e0d0419c82fd08c6100c46a88bf0aba38242b1440386820cfc2888c2b05aa0c5417e846313360ce42e182ff0805118e321803f00c236b2201c79102da100c1478a4107ff1e342ae418b87c20f6c026808b07fe23740c580c5078f38241e344278c86338c20542d59102118c28881250f4204ac08d853f01c2285c08e84270e0e0b543b6446390fe35fc188851118560cfc1a0897d0566261c3c881150242118c166802b1a3e091c3218d6304e1261e6bf82b30f2204843d485eb048e2604138864300ca102c2048aa90d4126066b182f301de102a4bec3110fca04721dfc97d13e60efc4f8497d87760f144fc455584aa155403e870692f72e5c29c80750c4624ec45f803f1227382413845118a220c542e284711101144608e851110ff22cc092879a8a23113419c835b067e25ec4be85110efe1e94272807500920e6c6c3837711211e9629f839907711dfe34388f707020eac1e9451192fa25ec19c81250256) (q (ReplayFast.packedGroup 6 0xce41a082db05420a640f4808505f60f0c10a8221112613c42e082d502ee060408183c700350b6e1a0829903d202141e182090c6a231c3a788c30f460b6c34a879887870a8414c81e9010a2ed41a082c10786228c16a83d30b8205dc31384a10cee1ad41ef88d312061e1a1efc6770d6a1e644818d010f110f4e6e988bf0cd602fc1e5c47b0c4d0f1e080876a85ab228c463874f05aa230a1e1c2a1176a0a640f480850c26231c3a788c307860b566c8856b0f31021645e8781103222ec45b8db10ad602120f4c1e906260f2a0f4c3cb042a08241e382a10e0a0d0414c81e90772040c0eb88bf017e030c26684d10872228c33b86b50d260f7c46588cd05aa0f4a1efc6a90cf62f5446883d38cee1a4c50c882287970a843828299176a045408183cb117e091429f827504e6019405741d79192226446381d706921ad467588de879709247048d22878f0a8414c83c706261c141a083b902061a6c1e4c21501ee22ac30543c785420a6438282fb176a0454081869b077d0f0e2e485cf11350efe23482451b92081a14cc29905420d043c783b58f220d6e17a84b30c4d0ade118835a85330a843828299076a085418982b68777002c1308596856f082417d83b906d201f403f87110e0e15842b284db09f619dc46582b70dc50ee60a18199001605a21dac70506820bec5da8115076a2ef40b9814b048a288c1b4870700fe177c61e43b5876a09541b485c70052292a1dac07d00fe02a405a87110e0e1584179856509b60ec411b87171aaa144a1d8c323074f332c138436984aa00ac633855b0ac2163c14742998e0a0d0414c835b8c9a22ca1a7c24d020e13ac2e385b7024a2d2c23f431185aa1eb2187c09d09ea00ac2e3846d02650c0612282ff8a7e038204ec38b18ce027217ec64d10de23d420682451a690b7612a85c70b6e091417440d19866034216acdb10ad6363c40a42cd8dfe1572163c4eb1d190a6614c82ae83d31c1417d817303d2091444985550b82045458542bb8416363c409881d1b62207a157c52505ea12bc0df83551726103a14cc2fb05ea12bc0df8c350532103c2348cd9042a38aa150c339000a047415082bb18820abc3b842bb854221f405d8004855f09fc092807d00fe3a6423842a1910213b43ba426f8b9a173c3c141a38af218340d142698af2068a12dc79104b3318c73942119bae06da0d4c4230ab5067622c813f0e4e2eda0c4c4870f1d034612a886e819b13941038776810b11546c740618d0e2bd42ad403388a20422002c085000a067410887730065015e222840b1d521602019c19d10fa062419c8341067e0014042819d042221cc1ad8e8304b20e640308065006604740d383b90886015c2da81b91852325c34d405785c617742d786a10abd00ce1a0833906b60cfc002808504223a0c12c819d10e60624030806304da099c137811d0c860e641ad81a7077e16ac06683150b8a2df42408b5300ae259c4e589e5135a25fc1508032819b0e641ad83bf0c8604540ae8615026e1c1c24381a900fa135c157805712ce273c4f289f113ee0334068405786b6015a12cc3a91872111426c8d3f0497078425881b90ef101861cc8060848f0c542e285c305fe0c0411c869b014a00ac1ed806311ca1aec1388a171bfa096a108c19d110106f629e81de80c3018408e81a78d0e23dc014893e833b0214002819d034e30e413f41a7810a04941a081a718523a740b341a784fe02120cec005010a04940d3813d0262146209ec12508ed026e5228934810b06f40028085034e04f40ce833f06820844222809b0c8600fc750409b800a02140d3813d0422111461c8339067e06240de819d06822ebc15d83f5083a101c1bb839f002e0054110825b062a09c42e285c30d76239404d42118f2206f604286c50a31069e11181db0b860c5209ec19d031200140de813d034e0e646c38223058d069e0ce80050312069c09881bd027a2cac1638e39061e1a7a0d3c2231c5a069a0dec19d010a001429e81310a320e620cec005107e06f40c4800506720d6c19f83410f2212b40ce84451ca21a1c1df419d895a1e440ce864306b608444b487490e56020c3c542118c860d6c136826f084a259c4e589e505421d220cec4ad06b60184343819d076200a449f811c837b11dc042c341010a00140c483130092069c0c58775011a00140c48313010a01240d3877506220cfc1a0833900920d6c25681bd00422cac22284d90a9e34fc084840705760fd429484a10b721ca46eb8557013e084447e895f07962772108c7470ea20b743a641bd82360124551839d187200aa0d3c53d1ab6175a0c5c6b30dbd02160d3808506720d040c586b303120d6c4398339067e047447b8060834f1e440c5c11d031602140c48b6b06720d6c19f887508de018422e88f683172dac3cd418986720cfc00288ff023904f601f86091a962ad2084c1c303c61362081c4f30aa902be70482f2813304ac4aa4009948209c2002c11d015e00141878221044608540048339067e0ed459f810280c3018404c410386b621cc29f8108815f04743d2800480bb376c5a2405787760da2002c05d000a047202ac3971139001619f8339015e139400283150b8a0bfc180897a800b02bc272800900ae0cfc19c80051756183c1e9859d0596288c214843504e2185426a400580920c4405781030012) (ReplayFast.packedGroup 6 0x1c14092811501c2068c0108029048a13cc0ba8291030e156a0bac1b70ab606042bd8174836f377c0c041a3811a0ce400d800105f62ed41a08705024a045407080f90e0e15ec0d180b30d3616a42668e2f0302332c003c5ab000e09e20d1c0f90056319c18c41878b56001c139418189a222ca0bacda1099a10ac42940f9944629ec70383a70649038674d8255077d035668d8e270931023600d800105f60ce42c2857912a207242f08357011a0854110826b06d2107c26b89231c72328413081991cd5023600d895100020ce417d8bb50682023406a812b02360b7206ac1c906ae15e42f089510b0a0b041478b57085a031435d81b70f2102365da81c912a215e42c2833905f61c1409281150e0e0da45118e3f040a00a4548808d08d5000619c811d003600142bc80d504d6088410a80f912a2038400082e90626178c23a8e3f145a2d5a0abc37708dd000600d811d01f2035407080050af209ac110895102ae0d0465a844502ea112403681e50c160e7c0d38a5f132611941b8818100021ca20abc00503461e3a070c313000a106c20a860d07ee15e4135822112a20d041b283c902ae11cc24a8b571312081206ac0f90036001408e89510af20ce41fb83150682061c095811b0e0e0954511855b03ae03541ed80e1048e1aec17585b10212264c3cd40d5944615e412382e31c0e00a406a42478b72338c13841d78af22544095811b04aa156c383833907ca0d941f1872709820a2c35d80c50c2e16e20c3c11d0af21e3c2f189930346178415f83591ad6062c21340f98036001408e89510af2061c43e8339024a11fc1fb8341062a0884135847503ae05d451680f883af08844a8841b1c720f220c3c01b000a04744a885791d0218344c985e106721aec0c38ca10b720d0465a8b5303ae09b430583131bb1075e00285790bc6264c1ac82cf18ca1704740860d0bc2061c65a89510d76328467082bf04e22c3412341758af2111422081c91cce1782081c4c7155d03566ef83e70bce030465b408d92a20d941f184c10d76133c062401b85420bec00d834f0542006c06a8175011a116423883130205072e01184f518a5040e22c8471023604ac17d8c5308de040c1bd830109e9023606a86c900361134046419d816616a434d81551c5d0236150801b068203545da83390256046c0ce81750a7e1e6c17f808d049209e447782f31b42189a0cec45b179e38ec180863e82eb0354150801b05f605d46208c5309b6075c1048215044209bc0ce81cb09520ce445084fb0f4509be62086cc83af006c15082fb02ea314c26d8459188203541a08bb5067204ac08d864d08de0e1c36682dd035613e43d141ab9142295a0bac2a105f6035400d81750356085411081d70b8e1b2417441d794fa13d41bd8381077637b20d5c17501aa0a8400d834105f60a645da833902360bf46f6826f0dda09141ab8099015202dc2cc85e1098e042421c871d184628642d286e70ace1b9204cc11b025600ac551809882eb0354150801b06820bec0ba8209042a08840e5801f1bda25e41dd83870d9e24240d5826f14b1072e17d82dd05d2071608d8470835730cc5e383e50e4d05d606a82a100360bec5da812b02361b2416e40d58542006c1a082fb0e0a0ce40928315178e082410a84bf08ee11c41c383790b82117c23f8a5b0c7e01f405987110ac203542d484cd063e002c0b68e9d09a210e40ba87210e4622246164175978e1c4452c40d5816a11c42e0807d0ac216645e3871108ae178425080d50e261b5c251871e81ab2f1c38886e880370a8417d801b049a0c8c083831f039613ac2e380d50e1611f429a85870b1605d206ac107049a13ac2b982fb063e0d1c19181cb06821c1454880d50b52063c30581ab06fe22cc45e88bb0a6a15942c486ff038a00c468983d0831f0bec18f8bb506722b841d840d589d609342c3853506fe0ebc17888b280370ce41a0801b01aa229c0c781d704120c4446686770d261ad415d4311914e34a427d84dd0f5d0b561ee84f51c190aee18887aa83af0a8406a818f03ae006c17d8bb505821acc27a85c71c1a0b540f484b508f611e4339893083d3189c26981511d15075e19c8084831f0ce4150870501aa0bec0c78bbd02e6052c16d85a9048a12141bf802a831f006c06a82bb031e08240f4418f8542006c06a83410576075c4538705176a22e445e818f0a9e22ec2b48c2f0745063e45e88b90a7e16540c78399078615a41e28a0c8577229c46586770d261ad415d418f914e19dc35a88e311b2239c2b6818f0bb10f0e453820b18590ee645a81e99a5222e206ac33901aa0a8400d82fb03d2005c00a8019068213d42e382b708d621e43c841e986820354150801b05f6225418a82090f2221e43c088b9116a206463788ba81ab0ce415082db06820bec14c801b0c3a07a406a8021004601e405480b709ea0bcc2e3846b02e6265474e8e2304ce002c19ac00d103503560f482a106820bec14c801b066a08541228bb515220c8c18f83b102b6072c17980ef0162136426380d4866b0a8416d870505f60a640158aa306fe0ee41dd8a9106460c7c45981cb06690ee615082fb05b61c14015837f1546006c14c8bb50dda0d5c19a88b30506397219ac6bf096e031429f80650b2d0b6e17d811507720c5214cc35515b107a6150834100360abc19a88b28037))) (q (q (ReplayFast.packedGroup 6 0x25cc7498153000d005620980c10c4d001e0008223023a25cc0028d8714e2001c18a80490eee18fc147858f1755001e08e8001044625cc6c3862314e22e642728e93000a1714052893b06ee012401f892704e2056414d8e09148210440b18ddf029a1e42000c01b000214ec083857712ea0aac002824d1b69000619c808d00020bec00d8007002a015c03b8021039501de25f834105f6022c095811b00ee338c07c802b0c1609140ba870880ef022c08d812b00ee0d0417d80e101f300a407c40e185f600ac122831f01c20c8a045c75d02ad01de1a082fb0b0a3a04039864d123a341c06286bb1246101c202864301160e2c015860b0365015e1a08015000e0234000805701320bec0d38bb502ae06741108c69154601da0d3c6b30582062c16a83c71a3e0104097419d85f6055c63482a482af2ed448e860a8133004c0d14057802a02340008173048a092402b8157176a045401d405780020bec0468007002a05cc12282d50e0a006c74080731a0e2cfc0d182491246101200ac01b000e02340008057068206742228c39002a2ebc0e1827f0132078a0cec79b024a1c6c36a4015987209fc1a082fb05ea3acc00a86bb048a194c07c8261176903e6095811b061d015e00d8007011a00044598445175e060407c81dd03c21c14049805683030d0411880de82eb16c413840f785ea066a04cc2eb0421001e00082fb000e1d9404c40e182a20b8204cc001000e038404686c90f3a026410a822105d211bc1c38c210f3d02660008007176a046c07082fb013237b2070c705024a11c422e868e8133000412282fb176a1b2404c40078002038404680f7114e001c10481570ae21e4a0abc215177a05cc0a58249001636dc0b1891d007503e640c88b70f0222e445e88b509a20d242b6827d09421a1207bc34101ee0004070801b000e0bec07c8791096607a207cce81013605cc005825d02960c4c0b189290b7503de1a0800101c20bec003826115220ed2070c007041202341dc4015881a29f43854007800e00045da82fb0682023400a891d031e0914124803b0d6613d46e9879103d2389c23d832080770bec3828bbd029616a47138385050600ac1c08488802b023400388a7116a22a421088b6800f00045da8341011a006c2c280071d0201cc01d8945018a004c44a8015013712cc6e0403b802a299425985ab09a1005646288c1110e3082003c00105f62ed43538341011a006c0708007058222543598015007613d42e3846b094e0edc2cb40078036000417d808d176a0d0407080070646057413a400780022ed408a870505f60d04046801b01c225143538585048a25e400382f503fe3acc04d80c4800f251455c8263000d03863c7823b0732038419183b102ba16c426540e184760e642c2824504ce001c17a81ff01d6026e01184f519f9001e26580071252178c18e816a811b0ce407b80e1011a006c000809b01f20c4c5db40f982ea098412e824904420bec10a88930b8216ec0d384810346248c0e68c96813703dc04d80e104420854046800102ae24840e2819d030d03de19c80e1042a088407c80f7003503e6000808d01c203e40ab81758442085417d889306460c7c278814f0b52182a0abc09b0f1d03e619c80e102ae006c110821501ef0c4c288839d1c7205d204dc0e10442085404d81250efd026e04d800101c2006c19c8221042a03dc07c410d8b52014a07cc1a30332061a07bc22104920974130800b062616ec0d18923028e05a204dc001011a03dc0708221042a006c04d8339024a14441ce8e390c7e24fa07bc2fb177a05cc0a5818104920454232810d0672346a04dc08d00020d040708221042a006c17d833901f215f42bd8157036e069c07b81c101360c8c0a38a511235070626585ab04ed03de1a08221042a3a6c07b80d51b8e0f220dbcb13074205d634e893e82af0ce4070801b04c2002c0d383990b2d03e600080e10442006c07c815703321c1a0abc01b00020384110833901f20d040468215041209ec03e8a7b064a050c1e488a3116a22f435184fb14b2192c2de832d038103e612e82610b690386046801b00020bec5da834101c205d40ab80f90256046c04e81d500fa01e403f80a90e0e101c55a800681f30bec1a08339176a0b040c780f9036e096c160820500fe154c1c287030082102a0dbc2490aba157c0db84490d42069c0a88c96840b101c2028041167d05d60008bb505f6055c0ba812b08b2314c2788cde82eb00040ab80e105f60d0419c8bb5011a006c16086b301f2063c0ba82050472091c12dcce3000d091e2bd85c104921acc33f82c101f2091c1908ccb02a2053c09780130372251467084ca848f0b8471388771b5508e62af8291036d08166e988f90aba15ec730418f85f60d041918aef031d05d6230824901aa0c845c08df704b5055e0008bb502ea046c095808d01c2067412a82fb02ae09142db415780022ed40ba811b02560234070819d04aa006c19c89210056055c47c41d78b8203547178b811dc212620dbc5b904ca16ca0bac78f01c300045da82fb06820ce4046801b0e0a049408a80e1030205d40d18255030e08e41228207036e111445941b7836e2f5c1cf8404836f16e46b18b3f0815068e011839f0265061e12a82390055060638282fb177a05cc2d4824504aa0e120bac08d0672006c00082fb176a) (ReplayFast.packedGroup 6 0x4117803d03e610340a68297005d053617d85c70646192428e8596815b02b426382ed016e19820a4c14d029222ca0a9c9851bd905360a0800305f6171c1188471025e07e419f8001123208bc75884f5007a09a408440ad815a35ea0a4c141000611d45da800103f2012c641414180060bec2e3897700060bec09785010a06050411d8596828300040f5412f976a000a085c33f0672000c17d8a23002a042c2e0870a821738fc0c88e4282131514083c59716da1ec2001c339000503c62d580f10335040e08a8121005502ee0fc8b7480df163c2c680c48007036c0378003152a315426280ba800704740378001000607242bc82c9059e32942a18ca081770d64167810280df0cfc00087e100021f9c00080db0176173c259806f14ca159461784d481771f9c05d8a650aca041c2e687ee820f36443df410399e6047202acc3309c6015443740fd8002151a077c7fb01de1fc2071cbc301c503e62a2850c81df1fac2a887f681c31ffc3d988070fe6253c3f640c78002031a06ec0dd034205b206dc0010fbd03565a98178819b150c2bc8ca10b6637bc57380ef1c02040a064c1f30edd031e2df8bc4818337c448c408b862a022c2e340bb96be37dc0e38670815f30d40df822b0b0e07fa052c45b178e30cc6b28726812b28746d84093887e101a046c1390645022e26d820909f5022600d850a810310fc1eb4077872a142a02bc8bf018620d2020c245049222fa001c5790006072201dc231116500de3578c6711e900be1908ee10bc9006604a823d09b1005651282350bc5001e00c80170b1e163414783e70ac1000619f8000800b00ac14180fb0905000e5a885e08003000474f80010446000c17d8bb506720d0400280070f420054017850b02661704273802d031e092406a8321170203ec32c81af03ae37dc3c8402f802a000411180070f4200140018339176a01241c6802f006e00d438a80da806f04540a581730a5a091401d4035914e22e445e88bb0ad2364440c402f8002001c11180150f4200141a0802f0a7a17543c8402f8002088c0018bb5000e1e840248341025e03ec00a8339005e13fc717843716e62cb2017c0010446000c5da80070f4201241a0812f0202374a00ac0010446001c3d0800500060bec1a08bb50532005441f850b1b0604cc4c086ed09ce0ec40c6802f0e0a0454015402f8bb61e3a016cd1f008201b404984050162345a00ac0030002088c00387a10482005401681db01b6170472e8714805b00041118003176a0014003833905f6187400a8115071a012414c87a1068200b401784ff0cb201e405482f3001a2062017c5c708d60abc6158e2b005500b61118bb5022a05cc122802b14b626546154015871a088c5da80490f420d04381812f005a088c3d0878e800f00040018223176a001c00a883f1476142c6c184e7005e1c1409281150056063c2ac8a5b0152099c22884ca805f000411180030672001400a850b107e001c17d83410012229c3c787910f2a07a435184a1143a1e646bb8796802b00041118003176a0bec00a812500922dba00ac0010446000c5da8341151600041118003176a01240028339000e0bec1a0838f02361abc00a84e909fe19642ac8a5b015202cc2d48ab500be0c84227815503d2128436586b90d8e1064369401583b6314c3cd80151b420ef408440078002088c0018bb505f60d0414c8007107e28ec2858d8309ce00bc3828125022a196452d855901520bcc22883b104ce132a017c0050002088c0018007176a0bec14c883f0dda142c1a080090f1e176c18e83b105e629040778ac70f2100b62e0876a801317042374007800600041118bb505f601245518007024a0e6a003c00305f600045518223176a01241cd8aa30092046c23685c7048213a427f865914b602a455a805f089e310436440058002088c0018bb505f60d0419c8e9312e613945cc80050f420e3402485c712da03fc0c3824515220ec4103846b015e0a9c0778a8e800b0bec1118bb512e61394094400386720d04000811d1d2625cc003838d072a18ac11187a109ca01845cb800500ae2f0408a8187006e0ca42e386b701fa02ec001806502ba099c24380cd098a0a2c0624003823a0ca41ca8e93030e07b41f884e500c22e5c2a484f70012285c1218265194a183c1fe840100062ab40a480f10215000e243816b09920414063802f000600d401688fd103500d64ac836312ad000e001862f0c66190430081f100ee0a7c01a808880ef258c48083c112c100be01789c106c6270a017c0030c5e18c430885f5005e0834064890c805f251c55b894280132e640668271051623bc004847b053500b65c6802d019217cc2fa86110bfe0224040829d156e2692001c20f000600bc47e4037823a00044b98007072a3a4c02b838d0c562f0408a818704461e842728b99000a01dc2ae855b142e0a2c1fe803715be2ab40ae805d0bcd00de0048161006d01de08e84e500ee0f8400d40778b1a163c5cc8e930c1e285c03b80ad00ca056400440778b02031425c8452801300240b54057800204747498973000e0e341ca862b04461e8427287030629001e19c800680372a8c654400780020474272822312e63a4c0028341000e006c02b898d0281015e02484e51d26361c53882831275006e18a85c50c9a029435b8c70800f0004111811d09ca)) (q (ReplayFast.packedGroup 6 0xcc17d8199014a006c48c846b1aca1a7c2ba82f1058a165a00dc4e30036141a052c08d006600a400080a50042004c64284e312d502960008003002a0bec01980c1005202340cc8d710b8213bc34f8474811b00cc014800305f6000404680a50042004c07a89771909029600085470052000c17d8015063e0664046803305ee0dfc68888b30bbe1232046c001006602340108013190a141423b408d8002000c00a8033018224e42a3404b91e6225a019c003002a012c5da4029800600540008029097e05cc3708e05183e00845da833f05de00cc2a08755066a021e3218a9f1c4500ce2a2808680530004019802900020234019800305f600545da8125067e027411880a507ba020415981090c86100a052c003002a00cc04e823100020cfc177808d176a150460f8e6f001a208204ecbb5024a000404e82970bc637341b38a92813b0bec000866301ae0d9c6f2408d8066000c17d801512e200040468a9d0436261411486631b9a02d406181430bd20bdc32c865b08ce171a046c003002a00cc0008bb5035e04540288194810302d4127810280a3080432c80b504ad00ce00a80330097049401dc0010fe900ce019803b00020054001833f176a014448c854100660664235806b007a012c08340518066000c00a82fb176a066410d822900a21c5432c846880a3000c17d801503322ed410d822912f200cc000801b0a8a2ed4114821b0002014432c8133006f02dc05480690545006e281801a8067000c19f8bb505f60004019886f082e140c5e2403380062ed40ac8003002a000417d8971063e0d545da833f006600dc021805f841211dc1c381ab09fa202a021cc85004211dc2df86bf01ba020201bc01500062ed40198001190a008419f82fb063e25c4064806f0bbe227c40040338002000c00a82fb176a0cfc06081991272086c11484ab015202dc4bc84510a8a01a402f402983ea2a746e685e2802b00540148790802b0054620802f80021cea016c07d008500a6001835b002b0ce401983130f1e000c00a858500660bec000811b025600a43d0833f013a10340178a2306ae0a5c016803718aa02940564037867e000c17d812b013a161400080d704ae055c22d846d004202b468f892316ca190c344402d867e000c17d809d187200ac100886f18ca037a014c03300060bec0148591011a09443648726805300cc00182fb002a00b401b811b0b0a00040468257004200a4549846d067e39bc06881e501f20d5c05685e11592041c2d680f081f30bec01740d18b0a000417a8eb31592189c26b8688811b000c17d8033023637b2016c12b0236034419f8268802b00cc189833f002a22cc11880330006023417d801501f2040407e86b31496171c0c5802c82031acc27583d519f9023619f80151166000c17d80f9011a288c73c80331cde0054359800103fe292c2e3851d05de003439640fd89c61c0c285408d800600cc00a82fb11660bd404640fb89ca1c0c03a40f9800600cc00a82c105f6000407c82571bca02fc09c832081f300cc000800305f603e408080fb01ad03e600182fb1bd9005619f801481c701f403c80a9016a0ab200ac79b0002000c17780330256046c17d823105ea189c25b8ac901c603e407e854f058a151c2498597002a18ec2fc806b021503f607c800305f600cc0718591000208c41778e6f025e170407e82c3002a0c4c252810b0e4d03f607c80fc825f04ac66f410b801a1af207cc03300060bec071823112ee18ec27183130a15038e00080331592000c17a811b02aa08c407c854101c618ec22e810681f300cc00182f505f6046c0aa82310002038c2e0863b08ba042c4b280f9153a1c2a07cc00101f1042e74982f700e9038e00182fb0002035a035c0011651010e03c800d1a1500ce19c833f006605042e0810b00060bec000806b0b0a31940c080e318aa2a540c3878506ae094409780ad097a21bc1ee8e190a6e08bc67a80430811038e00181410b8201ac2c282fb0002054a035c79b006605042e0810b000608c417a8627096e01ac73b811f0f0a05240a08033000608c417a8627096e042c2e0806b1cee047c3c280e300020bbc17d845d08ee0e4c63e8547058a017c6b885a116120532071c0e30293024c07ac01f004611aa049c43f0126149c26c406b84620504000806b029205e2035c00305ea00cc31384b705f636640a085c101ea08c4000810b08ee05241c9854300d6017c2d08a2d0ac225941aa86c9012500ce19f8032830f15fc62a86f50a6900ce0c388b3030e00cc0a08001046205e20c3c003028200cc2e08bb505f600043858b0902b3012c23b414d8a8e00343a540338f361e3c0a6860505e2050422e845f025e0bdc0548032829b0cfc0a6415382a604ba0a6c14d0f35054e4c2870a829b1e3c0018141029a0bec2c2800108be054c097414d84620504000814d02b205e609781759232210a0acc0030282170417a80f502160bec000845f0c4e12442b0896502b204ba0a4c0030b820bd407a80010a8a05242844159953a37b20a6c141025e000c2e082f501ea052610d85c105f60004385866b04ad050619f80030282052417d8d65025e0004117804b029905260a48141000204bc0fc833f123208bc0da803d0086012c45986450211055e0d280cc82930cfc0a0800305f60524097847117ba3ac40a6c2fb1aca) (ReplayFast.packedGroup 6 0x35fc05d8a711b0e22fc0618e090c7a029431f409580320d0c1e68b9700ea007420a8094817b10ec05e885e8177139450b862304861db2052c03f04e1006600c8011023a01d405283910159029600c8011014a02b60168848814b00b43e6811d00ea0e3c2728019044e02b4749802d173235fc0528835178e21bc07f80ba814b030c3b6828905d2029452d40bb88b60cec1868e3b051206c41f1859d147e18da056c0ad00320cec15b811d00ea006419d80ad1b0e00b4538830d002201d45388014815b006408e8075067602b432680cf111902b61c7811d09ca089c749896f05120ba401580a581fe11c200cc11d172e00b400c85390f9902760ec81e10371006608e8b97003214f401687cc812b14f42bc8032810f3aac07281668033021c00c802d023a01d4749838f072e0c2c1a24019803200b44198837107202362b580898b92304c1b1869680330064043c02d10510066016811d00ea13945d8838f072e314c44684e51d2608c40438344800f01d42728d8714e200642c78007051e1dda043c96f051a23c2016c33f005900f646c881f0da222ba016c3410006006c17d803d005a138c6998087176a06bc08a83390a1625dc5518b6f0116040c348863f1d2616a46128bbd0872022424d84a10e3222ec1f588b88117094425283231b76051c5d14087803600f401680fd176902065b38ddd1d5501466f785b88097000c00087fc805b006c001802d0a16012c27484e700022ed40d7811502060144086404b807a00d60008736805b0ce4016801b000600f401a8bb5035e012c1c680871b4e22cc2228baf011a070c0ad80810bd9021e0d7800102962ef429684371b6e3aac0b5404b803600f401a81af05f62dba01ac03d0036012c01680350f1e1e44328842e806b2a2c5da402d867200f40008545056a012c00d8003052a021c1c6802d0dc200d2016c03d000206542e0854500360bbc3c7876b005a17f2043c2ef101a311400686a30f961efc3e480950f8d012e00084e5172e15140308339172e139401e801b00960e54043808b176a382c046c003011a22cc0a58bbd1c4e121a046c4d1175e153c0f08105080d022e00d803d01f62ed2043c3fd0b562eaa025c01b09ca00f46c388f907da2ed201ec03d192600f400d8bf10256046c34680030a162dac025403d80361a3417d8001176a046c01e805f80021ce2019cbab006616e46f78c7080970bec000865900a202cc2d48c588087000c0008740807b0e5c1c78c53092e13fc708802c806716ac5168baa805300043ee401b81b6000439884bf0fb900666528bab051e030c638401589ca0222001c3410672000c00a801b003200a419f817304a20bec323819f1b463a040a584bf000200cc01bc185161100ce2bf819f00022ed40d78033020500a600a80030032006c740814b02e612fc2c282fb12e200043708e05183e315c06b8201176a118419f8c651a0e00a401b8449054900de0008003002a006c00c84bf02e63a043708e050b0a0bec4b88c570296035c5da833f183e080463284610052228435186830f8203bc3fc402988c237d4224808718b5006619f801b005215fc00a819f0006161417d89710002006448c8043094e00dc67a83af03de08bc0098121007a03140b680ed0995010e000801b002a00a462a80030b0a0bec4b880ad003600a40008015033e006448c80030b0a2fcc67982fb12e207cc021846b00d6004c07540438b0a0bec4b88001008500ce0548e11034637fa014c33f009600a40008033082e1fd2025c00305f6006c01984a71b3200a42c2801512e2000402f8c570116150c025405f8006005417d801b00662ed42538d9900520004191815d011900ce014801b0006005417d8001006607cc48c809d00be11ac06680ba80bf005400d80290066027400180010b0a2fcc09284710b82319402f409d800224640f980030b0a0bec4b883e904d202ec2358043930604940098042806700a4001801b0b0a0bec00a897100022ed404e832302ba00cc0568b651b32023604585430b2d022e00182fb002a00a45da8125056500ce09280030b0a0bec4b8800101d6150c1598023020d00a60148019002a22cc10d82290002049423882e901523a745a0816c8053000c00a800100361b744c14019800600545da81251166000c00a82fb12e22ed409b81250036161400080eb04620fa400c807f12a2038440c401b867e0054014801b000605cc0a58251000200cc0458185045d022e00182fb0052005400d81730002052c02a82510c8e2ed40d7810301523a746b3403380060bec0148015003605cc0a5805512ee00cc00585831d3a388a02aca6509661eda019c4e302e6094417d8647097e2ed40d78509020614842858a6518562dba00dc33f000200cc00a802900361fd401bc001024a105c02a8bc480370cfc0198313014a00cc045800b0052000c00a82fb000202341b7852b006e05d4045802900060bec00a8033001602341b780a50a5600dc16d801a806f000422f845d006e056476a403780020bdc11484ab006d0296019808b001600a400a8521062602362f1829702d1022e04583130065022e0018015033200cc01482fb00020234052801b123211ac045801300d5022e00182fb005200540cc80a5000200cc046801b123211ac2f788a10182022c40540c1805202340008003002a)))) (q (q (ReplayFast.packedGroup 6 0x337405f8347012901c600480bd0eb21724181884902962eb41a38c130d3215942508ba712ba10f4038855a817b02f42e480090cee1ad4067872f0f9e240c2508e5b0fa5033e2e48009017a001c03d80cf049a02fc41d8349012b025460940cf817a01ec00480cd982e1724210885e81931f4c05fc8111cbd01ee0048007017e13ac12685b70b8a01ea05fc5c908421d8a05ec0090fa21d6405e85c50b86212434d814b02ee39745d388b108621284062869904920dca05ec5d3017a21240a58a91175a02fc169824500720f1c7138db7090e05ac0318c7a817f052c5488bad02ce0b4c6db40bd849a2a4442440b18b0e0934163405d88b6187c19940098012006e00d87cc80130004417805d0002025c0048839015b31044154009800220dc41385c90cee1ab43498669022220cc08e84eb0712002204bc001105101760008827023a017441c841512a20aac41688330b9a108202ec0010ea6047404b84eb1c9e15dc29d852f0572236c75189450bf61a8441481d906fa01747534097800220cc2e48421104d02562b282c6810b03a42284081997a1a6203dc4710f4e127c23740758006065a00cc4ef0031009e013895a80e70004370406b8002381202cc4ef01b9013e22e813e808301ac57e401986120a1a003c02d000e34cc020804f0e5e038c27185090a16006402c8227071e186c3e980619cbe148c5484059800e0104016804f0fa1010600c800709c600b402080150e5e1b6c030805900e6035c06e80ab0fa501ce1818351067a21bc1984061805a00640038041002a1b6c397806100e61f4c0708b6a80e7138c03a8397071e218430d808b0cbd018600c80070082005401684e31ac21f4a02ccb971d2601d4030858710c2147c0f74041800e006401680150fa100fe058809700b10056699853901be09346ba827501ce0b2a003c02d000e1d6c00a8b6b00320054003802d0d8203e43ad4007802a001c543802d0067011442d4015805a1d64019802d000e006442688490eb207746c3814b1c46059c01f859b00462532004cc4307f215946234007805a0024003801900a21d6a004c0070032002401680ef10b500260048007003200b402880150082016e4cb86ab0be2123c43180bd108d010600a80090032010417a81ff00e501060048015005a00640038051008217242e588e880831a8c50e848f10c62194075836317a100560038e9300ea0e3c1cb89410032186c5cb80090a8a00b42728041007a0d12004c007003200b4077885b0032001c077802d00121f4c069834480130064181800912e21bc2004c02d0032001c077800900b60e5c1c7801510d2174432a87d30a7a356c4a081bb00f601f405b8907099a354416c84d3068e0daa02dc397071e0054619805a802b00545cb407386060d442f189650dda050c168833680c33a4c03a892f01e9016e1cb80610cb2016a004c0090a1501860bd83fa80b70c0c4374051982e0342020c245091500f61228360802b3a4c4a0828d194a16ac04e84d8800f00b44248011000e00b43ac400f81ee2992003c00f000e00b400c8015109a21244ca84b30986257200ac00f007a22cc00c802d00e63a0400a87d4807b003c00c802d05ea3acc3e88015837a14f406680130d75003e016884d00820d1c003802d0032003c424814b00b623b410586ab0d4617c450e85d90079003e0208007005a0064424814b0176142428581db0cda020400a816512ba003c5a984b11d11010602080338066142a020ca711b0e00b433680191092052c0a280c88067006405d80ac802b28e451b8af500a1001e00380150f21001e00c802d000e00cc1a883448067001c00a807509ca2e5c00c80611b0e00cc5cc88b3029601042e28303091238fc5998ca48083052c5488e0d04ca099c41a81e7019d00ce2728e93125a22cc0a58a910b8a0c0c2448e3f086e10ac6524007802a00cc00c807509ca01844598dbf175a0c0c18d84bb000d00ce00a84e5172e006401680330a8a01041818bad116500ce00a84e5173237d449688b31b7e006200ac02d068a00cc3c7802d002a0d140198085173200641a68351060601d46c384e500c23a4c7068385106a00fc05884b105e603940c44085805a1cba019c075005a19b45cb80190066212402bcde904ce3952019c019060601d46c3802d0cda2e5c2a2884909ca3a4c0a58e0d070a00cc01f809d02c900562728075005a03ec3978b99002a02545388d87117e015c05f817d1bee021200ac02d003203ec3978b9900ea29c4272830301fa0a1400a40fd8f1e0c0c706883507ea136421481a881f700b407d8344808301046df884881f70064181802d175a212200ac525002903e622c838f0ed603d61cb838f092d03c66dd846e81df116472d8e5f1bc203b61c7846e81d715a434b40e5863a09c2060c54501810386271886101ae037206fc53911d5037618284a481b7221401585c5075a122206bc23514f20a541498a250dfa080c06181ef064e11f402c40d1976e168c22c813b0ed604b2067c16304e20c5c09440cd84f2077c01f850c8193052c0b48e5d007e306a060c9250a11020651a80808177052c2ed40958a4a001a00cc01906860254016882e814b216c543875e812b00641e68095003200b474980750f9a1d4c0228d8714e20cf40528007095e0ac4024803f1aad029603a833d09ca) (q (ReplayFast.packedGroup 6 0x9cc13a85f700ca2dcc1924017907a09141828025002e013c01880750fb601641918093028e10fc01e81f704da00fc0b681e11a9e0b341eb84d0807f056c26c403d8a9609141828323002e081c01e80d71cea00fc5b9827100ce136202cc45b00de0164697854b0c0d016622d806f036a0c0c1e7403d80b20b3c01e80b106bd012e034806d06820004004820909ee012c2e48c1914b101b64248069803213dc03480010d1a04942df847680d300640388045068a002427b806908de11dc5e7845d0c0e06ec0fa81f719b6056c26c84d300da0d4c6d4406d808a13dc00c800900d22f3c23b8209068a01ec0bf8d51068e0d440368081102d01ee00c8045068a0c0c27b8009045a082412683231cea060c0dd806d14b20e1c23b815b131501c600c84f710b6000c3468339024a0824063805b91461ba200cc33f0031014e0a58a9119b6370c72e8de1075602e200cc01100321d6a026c08702d100d62d186a504a202aa00cc01100321f4a018c04f0fb635c4128883c803300441a1804d109200d4126803100e2013c00c8113016602d419d835f00a500d601a807a809b00443e9834310920274018804d05ce194c004821d042616ec22185b509ee0cec12c809500b6167c6f180b51cfe0924361815d0649016e3798982809b0d0c3e986f300b6212403f821d009901fe018809d00fe013c4a0861b048a084c2b7827304ea0b6404b8387091e314433c869310c615342d3409788de24f423b407f809e0bd435f84b700fe0a6404b821d0c35016e27b800904260874424805b004602a405b8131076e114448a405b813a0ba4361894108de045c31f837b001204a4181805b0552158204ec01110b5025e12482de809b018c026409185f6007c05985a9166d00c6008833f0fa60044018408f849a052c6df8de91442120c0bb84b30cce073a018c343000200c43ad407f887e0314172808f089500c60008849006214ec126803500e2013c00c807d00fe02cc05a80b706762d341af83af00a614d200cc04f049a06643ed866f00ea024c0488303003220242e3409186be36dc0a380908127030c16b8cee81230934191816b00c6186a03ac24d15ae36ec18287d880e3093400080970162024405782f1023e013c1f786f3012501be22d83dd0a96181c2c94035849a13dc01a806f016602d419d813106be03c2037c009043a084c104824d0332000427b866f05d211bc697838704b201ba01ac0090412000469480b1091d00c600084f70a7e00d40488c39088a01d469f833b1306136449b803100e22c6c2cf8bc70492242a048c00110b5013604881230726013204bc35710a500d627b853f05ce000400482090426087419d8259006a025649082a908e211bc08b8dfb02620c62046c35f0289022642a8851011a215a037ca5900db17242e6886a80bb01740368003105e01740368003015a000c414406d8fd2000441c405d80ba00043f0805d00021cc405187dc80bb20bc415806f0ba601b408e87cd0ea601744148095106e2edc3a9811d0dd6022431c86030aca0a342ae4095888a30e45d78d3f01060cec0f08b1b07b61602041c445175e34fc0e1824a80bb01b441687530f9a04742e4806f09ee19dc2e886b50c9e20a40388837023a1ed4412882b1b620d240b8883300ba0cba038cc39175e34fc06a809d068a14ec03a406d80de13dc04a811d0142000404b87531866116c19d8bb3010601c40bd812300da029a050c3390f990256037811d07c239cc014c0291051020e3ae845b178a06d40504075888a34946a1407188b60af453a406f80de000c000800904121cc43f485c914b20e1c09e87dc80df209c417800904120e2452c882910561724620883880d32cac70740359a52123a004c069000e002442e803500d30004004800700d201bc346873c80df000400480070ff101a6000800700121f8a01ac0350012001c41880bf0ec1017617c87e4806b001c004884e805f09145484009806a002401780010e6a1a343f84035805e211c01787570012001c05f8845005f0024017803500021a343fa81af0672000c0008bbd02e610dc1698db700d2388a01ac03510b600bc01a8009109a397c72d83a509421f54021887109761bdc43385cd084206b443640438b921a6433b834706921a045d68dbf060608dc1268515108100be01a802f0ebe00d6003800900e2010c34680bf0fa6002401a80710086001c34680bf00ea01741c48c210de6216424785cd00de10840f0806510be1364126836d01962fdc13840758d1a2192021c071006a010c3b48c410eb501c601a807100961f42038c071006a002403a807b8002212203ac001029622c403a8a21174e12cc42b40758296127442b82f5050a2d7c53284b306ba0d542b28ba712ba19dc66d83a509861a0411b80c50a2e1bea037c2f500de17842f184b7109501c601a80430eb100d60388009006a1a345da810f067e0ce400085c90ba218a439687250e66020c1a4819303a2020201ac00900e20004003807b006a01d4403870f184101ee0388009067e0ce45da82fb0ba601ec0d78115012a13ac5a583cf011600ac1c188ce812b0024038807b00ea000400385c90e1e340c4024075977a01d4169817280f700d4038c0710b921aa433d84df091d01c603d872f00e2002400380c880f7002403880bd00f603342e48007049a) (ReplayFast.packedGroup 5 0x2ec02c4069804a01963e98043002a0194022884880cb013c00a80650012089410b884900cf250417480ec80cb013c0208848809f005c42e40158e5e005c3b0875b002a013c3ac403d9a66052c4528c99072a00f454882510a461212031cead0099012e0a580c0802b14e4025801480bf02ec013805a8033077471181670502006202dc0ab0296189472a8063005612141ba850b04da141a02cc02f0156016472a8e2303ba189202cc06300561df41c6826d0a15013e07c8b6a80871d7c42d80431099012e112824d0a62186c270894a808706b460b4025802e1d84012884e8083013c1ec89531ad900f61c683950c3500de0a883ca801b150c006403384a60c7470f4031829631ec04d808d1cb900660b0808509b1005e00c801700661b6427b8013004208bc03c807d006e00c41a08e110012003461c8546806300cc018872e806f005c01886cc806700c400b80010d8100c600b80130042006427b8031045e1b6c1a0868d01320022018c017000200c43778033011e305a019c0010de500c600086f7002f005c018800100be1cdc17d800108b2168c5db8b6b02360e1c12f8c210e7d00c600b872f006200cc3ac85a3176e04b4183814f064609340684031802e1d6400c80170e8600c439780330b462edc6208b6b02321da41c385c91842340c247876303aa0954126812711fe0eb429a87670aca3642019c0170eb500c63af8017802e00c40018bbd02e60b4c19c835f1d0600640188017000213dc1a08173177a0b4c001814b00660ce45da81af02be389c7018a23022a35bc3e1800d0a861ac412880da806713dc01b4031803200c400b84f7004a1f42018c03d09ee006400b8025006600c40478755011200fe04183a8807b13dc00c8017004a1f4400c84f7002e052c017803304660022019c019002e00cc018402f860a00ba019c14b1162023c27b802503ba1d541408dc1094212d40628673074a010c42b403189ee006400b884d004b009460b8639060a0944548402588b22a1c0a58009030a010200bc01700021fd400b80030d1a0ce409282090e02016a00bc849002e00cc025801910b6260c222883d175e34fc0e181e10b0210b408284cd178e0d140ad8d68802f1f4c00c8033009613dc42d883d048a005c29f803f0062012c41e81f703f6082402783b309ee14fc0128033007a016423681d280b3025c2cb403d803211dc238838708ae36ec27e86790d2600f435f8351094220ec42c84330f7100f601e855d0ac20f6c58a403184e609d4018806508e22dcc6dd403f89ee14fc1228019178e2f3c1c38031041207dc27e809f0cf21a4c01ec48f10c6217c079880e8063))) (q (q (ReplayFast.packedGroup 4 0xb40138001008e086c008834a804f0bec0008315043608a40088384801b00240028001002e003c1a0807300d62ef40b981fd06722ed419f87c50006057c7018d6f0019009627182fb04360ce4045401d8002229200cc3410e05003e00b800500021cf2004c00f000a0c4c002802d0011003e002800905f60c54007821b0452019c01d400f800a0bec00483150452086c361878e8013001400080171005001600483430032010c00e802f0296001425980551b862a42002c00f003200bc00480170fae007400280270296138c01a80250a0d009e00c800f0fa202ac1828060800b052c27180d919da00f410c823f0072001432b852d1c4e199200ec0170032003c3eb802f029602ec02880270c4a013400e402f801e1f4a012c66d0099007611f850a8033003c39740118b82139c30d892b0055003e0048011001d0056335808c801f003c004804f043e001c3bd8848801f0024007821f000e003c020878e801f005c3b04009802e010c00a8065029600243eb832b0176001c01e83d9004e012c3aa850b003a018a004c01500ca052c021808f116200640078027001200740124009805e052c01f800900b608ca00cc04300ca00540a5805900320164021801500ca052c004802f0466023c02f405b8176016a02cc04300ca0054047802700d2) (ReplayFast.packedGroup 3 0x260018730800b1d4c001c00500060024005800f1779002e00480010dba0012004c0030012003400286db011e005c37c80b7016a02cc0548023003e004c010803118f602ec029833d1cbe04d472a805700161422006c6f7000900263798004800700341a0800501660024006801100060bec04888ad12ee0ce400a80370f21004617d8001000a02dc05a80b30152315c18f800f800616a2006c6c10009002600280170d9d00160068009000a0bec323800f02de138c4bb88ad1b8a0d2c5da801d0006012400c80250055003e004800505f60034323800f177a05cc12881030672000c18a800b00650036002800d0012)) (q (ReplayFast.packedGroup 2 0x3a4c2728009000e003c10b801500ce0012004c01b000200240074001801e0004008801300b900060058001001900561128077000d004e02280048023004c008884c8027000c1a0805c8023000c02e83410006029402e40099ab20102002c0090009003e0018028801b000c3f1400980020022005c0031061) (ReplayFast.packedGroup 0 0xc08e801b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24905 : (runProg 6 (evenMask 217) (s24905,get4 s24905 0) p24905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u36 Z2250 36) 44) 60)
  have u42 := (R u60 (R u44 (R u36 Z2256 36) 44) 60)
  have u48 := (R u60 (R u44 (R u36 Z2259 36) 44) 60)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u60 (R u44 (R u28 Z3081 28) 44) 60)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s24905 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5158 u20 20) u43 43) u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z7796 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z3375⟩,⟨⟨Z247,(R (R (R Z5466 u27 27) u42 42) u48 48),Z247,Z247⟩,Z1046,(R (R Z2236 u108 108) u123 123),Z3786⟩,⟨⟨(R u65 Z422 65),Z6720,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1271 121),Z2590,(R Z4314 u27 27)⟩,⟨⟨Z649,Z7145,Z649,Z649⟩,(R u65 Z1701 65),Z2858,(R (R Z4816 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5278 u43 43) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,Z904,(R u7 Z1997 7),Z3446⟩,⟨⟨(R u7 Z306 7),Z5562,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1088,Z2401,Z3868⟩,⟨⟨Z480,(R Z6876 u52 52),Z480,Z480⟩,(R (R Z1390 u92 92) u123 123),Z2646,Z4680⟩,⟨⟨(R u94 Z692 94),Z7300,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1763,Z2878,(R Z4882 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5335 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z943 u27 27),Z2059,Z3517⟩,⟨⟨(R u71 Z331 71),(R (R Z5768 u42 42) u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2443,(R (R Z3988 u12 12) u26 26)⟩,⟨⟨Z520,Z6903,Z520,Z520⟩,(R u126 (R u94 Z1545 94) 126),(R Z2714 u124 124),(R (R Z4767 u12 12) u20 20)⟩,⟨⟨(R u71 Z739 71),Z7501,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1825 36),(R u121 Z2961 121),(R (R Z5063 u20 20) u42 42)⟩⟩,⟨⟨⟨Z179,(R (R Z5386 u26 26) u43 43),Z179,Z179⟩,Z1000,(R u121 Z2121 121),Z3651⟩,⟨⟨(R u71 Z363 71),(R (R Z5798 u43 43) u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1212,(R u57 Z2518 57),(R Z4220 u43 43)⟩,⟨⟨Z583,Z6985,Z583,Z583⟩,(R Z1604 u96 96),(R (R Z2770 u118 118) u125 125),(R (R Z4793 u12 12) u26 26)⟩,⟨⟨Z802,Z7672,Z802,Z802⟩,Z1905,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z5095 u20 20) u27 27) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5167 u20 20),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z7810 u52 52),Z864,Z864⟩,(R (R Z1975 u110 110) u118 118),Z3386⟩,⟨⟨Z270,(R (R Z5470 u27 27) u42 42),Z270,Z270⟩,Z1056,(R Z2241 u123 123),Z3806⟩,⟨⟨(R u65 Z430 65),Z6794,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),(R (R Z2608 u118 118) u122 122),(R Z4338 u27 27)⟩,⟨⟨Z653,Z7203,Z653,Z653⟩,(R u36 Z1724 36),Z2863,(R Z4823 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5317 u26 26) u27 27) u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,Z910,(R u71 Z2013 71),Z3458⟩,⟨⟨(R u71 Z318 71),(R (R Z5708 u42 42) u43 43),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u94 Z1107 94),(R Z2427 u43 43),Z3876⟩,⟨⟨Z485,Z6887,Z485,Z485⟩,Z1447,Z2655,(R (R Z4736 u12 12) u27 27)⟩,⟨⟨(R u7 Z707 7),Z7346,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1791 u43 43),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4886 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5373 u26 26) u42 42) u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,Z2072,Z3545⟩,⟨⟨(R u7 Z335 7),(R (R Z5773 u42 42) u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),Z2451,(R (R Z4016 u12 12) u43 43)⟩,⟨⟨Z526,Z6923,Z526,Z526⟩,(R u32 Z1557 32),Z2719,(R (R Z4774 u12 12) u42 42)⟩,⟨⟨(R u71 Z746 71),(R Z7520 u52 52),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u44 (R u36 Z1833 36) 44),(R u62 (R u57 Z3125 57) 62),(R Z5070 u20 20)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5393 u26 26),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1008,(R u121 Z2128 121),Z3677⟩,⟨⟨(R u71 Z367 71),(R Z5813 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,(R u121 Z2542 121),(R (R Z4254 u26 26) u27 27)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z7007 u52 52),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u32 (R u28 Z1623 28) 32),Z2827,(R (R Z4798 u12 12) u26 26)⟩,⟨⟨(R Z809 u96 96),(R Z7703 u52 52),(R Z809 u96 96),(R Z809 u96 96)⟩,Z1920,(R (R Z3263 u123 123) u125 125),(R (R Z5101 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5212 u27 27) u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z7825 u52 52),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,(R u7 Z1984 7),Z3422⟩,⟨⟨Z292,(R Z5494 u27 27),Z292,Z292⟩,Z1072,Z2332,Z3826⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6849,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u94 Z1320 94),Z2632,Z4392⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7246 u52 52),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1755,Z2868,(R (R (R Z4861 u12 12) u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5321 u26 26) u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,Z914,(R u71 Z2021 71),Z3489⟩,⟨⟨(R u71 Z322 71),Z5746,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1132 7),Z2432,Z3880⟩,⟨⟨Z489,Z6892,Z489,Z489⟩,(R u94 Z1475 94),(R Z2663 u123 123),(R (R (R Z4753 u12 12) u20 20) u27 27)⟩,⟨⟨(R u7 Z716 7),Z7377,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1814 u100 100),Z2923,(R Z4907 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5377 u26 26) u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R Z2079 u100 100),Z3610⟩,⟨⟨(R u7 Z339 7),(R Z5780 u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4040 u12 12)⟩,⟨⟨Z538,Z6937,Z538,Z538⟩,Z1592,(R Z2744 u54 54),(R Z4783 u12 12)⟩,⟨⟨Z758,Z7600,Z758,Z758⟩,Z1894,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R (R Z5078 u20 20) u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5402 u26 26) u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1017 u92 92),(R (R (R Z2185 u108 108) u110 110) u122 122),Z3754⟩,⟨⟨Z386,Z6031,Z386,Z386⟩,Z1231,(R u121 Z2550 121),(R (R Z4278 u26 26) u43 43)⟩,⟨⟨Z609,Z7059,Z609,Z609⟩,(R u1 Z1666 1),Z2848,(R (R (R Z4804 u12 12) u27 27) u43 43)⟩,⟨⟨(R u1 Z817 1),Z7769,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1924,Z3335,(R (R Z5138 u20 20) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5268 u42 42) u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u7 Z1992 7),Z3428⟩,⟨⟨Z297,(R (R Z5542 u42 42) u43 43),Z297,Z297⟩,Z1076,(R (R Z2344 u110 110) u125 125),Z3830⟩,⟨⟨Z473,Z6858,Z473,Z473⟩,Z1379,Z2640,(R Z4588 u42 42)⟩,⟨⟨(R u94 Z684 94),Z7267,(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1759 u100 100),Z2874,(R (R Z4867 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5326 u26 26) u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z938 u20 20) u27 27),Z2030,Z3501⟩,⟨⟨(R u71 Z327 71),(R (R Z5757 u42 42) u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),Z2437,(R Z3976 u12 12)⟩,⟨⟨Z493,Z6896,Z493,Z493⟩,(R u126 (R u94 Z1533 94) 126),Z2696,(R (R (R Z4759 u12 12) u20 20) u43 43)⟩,⟨⟨(R u7 Z723 7),(R Z7459 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1819 36),(R (R Z2928 u118 118) u128 128),(R (R Z4943 u26 26) u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5382 u26 26) u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z968,(R u121 Z2112 121),Z3644⟩,⟨⟨(R u7 Z343 7),(R Z5787 u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4124 u20 20)⟩,⟨⟨Z545,Z6950,Z545,Z545⟩,(R Z1600 u96 96),Z2764,(R (R (R Z4789 u12 12) u26 26) u42 42)⟩,⟨⟨Z791,(R Z7641 u52 52),Z791,Z791⟩,Z1899,(R (R Z3233 u59 59) u64 64),(R (R Z5084 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5427 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1022 u92 92),Z2226,Z3776⟩,⟨⟨(R u1 Z398 1),Z6715,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4292 u26 26)⟩,⟨⟨Z632,Z7074,Z632,Z632⟩,(R u65 Z1694 65),Z2853,(R (R Z4808 u12 12) u27 27)⟩,⟨⟨(R u65 Z845 65),Z7777,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1945 u46 46) u54 54),Z3355,(R (R Z5151 u20 20) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5159 u20 20) u43 43),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z7798,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1963,Z3382⟩,⟨⟨Z267,(R (R Z5467 u27 27) u42 42),Z267,Z267⟩,Z1049,(R (R Z2238 u108 108) u123 123),Z3801⟩,⟨⟨(R u65 Z424 65),Z6732,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2596,(R (R Z4332 u27 27) u42 42)⟩,⟨⟨Z650,Z7173,Z650,Z650⟩,(R u65 Z1703 65),Z2859,(R Z4818 u12 12)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5280 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,Z905,(R u71 Z2007 71),Z3449⟩,⟨⟨(R u7 Z314 7),Z5565,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1098 u30 30) u54 54),(R (R Z2423 u43 43) u48 48),Z3873⟩,⟨⟨Z481,Z6884,Z481,Z481⟩,(R (R Z1391 u92 92) u123 123),Z2649,Z4684⟩,⟨⟨(R u94 Z695 94),(R Z7305 u52 52),(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1764 u100 100),Z2888,(R (R Z4883 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5339 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z2064,Z3519⟩,⟨⟨(R u71 Z332 71),(R (R Z5769 u42 42) u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2444,(R (R Z3990 u12 12) u27 27)⟩,⟨⟨Z522,Z6905,Z522,Z522⟩,(R u126 (R u94 Z1546 94) 126),(R (R Z2716 u100 100) u124 124),(R (R Z4768 u12 12) u26 26)⟩,⟨⟨(R u71 Z740 71),Z7503,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u44 (R u36 Z1827 36) 44),(R u121 Z2962 121),(R (R Z5066 u20 20) u48 48)⟩⟩,⟨⟨⟨Z181,(R (R Z5387 u26 26) u43 43),Z181,Z181⟩,Z1002,(R u121 Z2123 121),Z3663⟩,⟨⟨(R u71 Z364 71),(R Z5808 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1215,(R u121 Z2535 121),Z4232⟩,⟨⟨(R Z593 u92 92),Z6987,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2771 u125 125),(R (R Z4794 u12 12) u26 26)⟩,⟨⟨(R Z805 u96 96),Z7673,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1911,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5096 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5172 u20 20) u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z7811,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,(R (R Z1976 u110 110) u118 118),Z3388⟩,⟨⟨Z286,(R (R Z5472 u27 27) u42 42),Z286,Z286⟩,Z1062,Z2295,Z3823⟩,⟨⟨(R u65 Z431 65),Z6795,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1280 121),(R (R Z2611 u118 118) u122 122),(R (R Z4342 u27 27) u48 48)⟩,⟨⟨Z654,Z7204,Z654,Z654⟩,Z1743,Z2864,(R (R Z4849 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5318 u26 26) u27 27) u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,Z911,(R u71 Z2016 71),Z3469⟩,⟨⟨(R u71 Z319 71),(R (R Z5710 u42 42) u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1113 94),Z2428,Z3877⟩,⟨⟨Z486,Z6888,Z486,Z486⟩,Z1461,Z2658,(R (R Z4741 u12 12) u42 42)⟩,⟨⟨(R u7 Z710 7),(R Z7351 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1802,Z2910,(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5374 u26 26) u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,Z2076,Z3589⟩,⟨⟨(R u7 Z336 7),(R Z5776 u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),Z2452,(R Z4020 u12 12)⟩,⟨⟨Z529,Z6924,Z529,Z529⟩,(R Z1579 u27 27),Z2735,(R (R Z4775 u12 12) u43 43)⟩,⟨⟨(R u71 Z748 71),Z7531,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u44 (R u36 Z1836 36) 44),(R u62 (R u57 Z3129 57) 62),(R Z5072 u20 20)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5396 u26 26),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1009,Z2131,Z3696⟩,⟨⟨(R u71 Z368 71),(R Z5815 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1227,(R u121 Z2544 121),(R (R Z4256 u26 26) u27 27)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z7009,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2830,(R (R Z4799 u12 12) u27 27)⟩,⟨⟨(R Z810 u96 96),Z7705,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1921,Z3318,(R (R Z5105 u20 20) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5225 u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z891,Z7826,Z891,Z891⟩,(R u7 Z1986 7),Z3424⟩,⟨⟨Z294,(R Z5498 u27 27),Z294,Z294⟩,Z1073,Z2334,Z3827⟩,⟨⟨Z467,Z6851,Z467,Z467⟩,(R u94 Z1331 94),(R (R Z2635 u52 52) u59 59),Z4400⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7247,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1756,Z2869,(R (R Z4862 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5322 u26 26) u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,Z915,(R u71 Z2022 71),Z3491⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5754 u42 42) u43 43) u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u7 Z1135 7),Z2433,Z3881⟩,⟨⟨Z490,Z6893,Z490,Z490⟩,Z1485,(R Z2664 u123 123),(R (R Z4754 u12 12) u20 20)⟩,⟨⟨(R u7 Z719 7),Z7437,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1815 u100 100),(R (R Z2925 u118 118) u128 128),(R (R Z4912 u20 20) u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5378 u26 26) u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R Z2081 u100 100),Z3613⟩,⟨⟨(R u7 Z340 7),(R Z5782 u42 42),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z4048 u12 12)⟩,⟨⟨Z540,Z6938,Z540,Z540⟩,Z1594,Z2757,(R (R (R Z4784 u12 12) u26 26) u27 27)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z7603 u52 52),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1895,Z3211,(R (R (R Z5079 u20 20) u26 26) u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5421 u27 27) u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1018 u92 92),(R (R Z2186 u108 108) u122 122),Z3756⟩,⟨⟨Z387,Z6067,Z387,Z387⟩,(R Z1232 u96 96),(R u121 Z2551 121),(R (R Z4280 u26 26) u43 43)⟩,⟨⟨Z615,Z7060,Z615,Z615⟩,(R u1 Z1672 1),Z2850,(R (R Z4805 u12 12) u27 27)⟩,⟨⟨(R u1 Z823 1),Z7771,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1925,Z3351,(R (R Z5139 u20 20) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5270 u42 42) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R u7 Z1993 7),Z3430⟩,⟨⟨Z298,(R Z5550 u42 42),Z298,Z298⟩,Z1077,(R (R Z2345 u110 110) u125 125),Z3854⟩,⟨⟨Z476,(R Z6861 u52 52),Z476,Z476⟩,Z1381,Z2642,(R (R Z4596 u43 43) u48 48)⟩,⟨⟨(R u94 Z686 94),Z7273,(R u94 Z686 94),(R u94 Z686 94)⟩,(R Z1760 u100 100),Z2875,(R (R (R Z4869 u12 12) u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5331 u26 26) u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z940 u20 20),(R u36 Z2042 36),Z3503⟩,⟨⟨(R u71 Z328 71),(R (R Z5758 u42 42) u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1143 7),Z2439,(R (R Z3978 u12 12) u20 20)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6898,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u126 (R u94 Z1535 94) 126),Z2699,(R (R (R Z4761 u12 12) u20 20) u48 48)⟩,⟨⟨(R u7 Z725 7),Z7461,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u44 (R u36 Z1820 36) 44),(R (R Z2930 u118 118) u128 128),(R (R Z4956 u27 27) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5383 u26 26) u43 43) u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,(R u121 Z2115 121),Z3645⟩,⟨⟨(R u7 Z344 7),(R Z5795 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 Z1197 32),Z2507,(R (R Z4128 u20 20) u26 26)⟩,⟨⟨Z573,(R Z6957 u52 52),Z573,Z573⟩,(R Z1601 u96 96),(R (R Z2766 u118 118) u125 125),(R (R (R Z4790 u12 12) u26 26) u43 43)⟩,⟨⟨Z795,Z7652,Z795,Z795⟩,Z1900,(R (R Z3234 u59 59) u64 64),(R (R Z5087 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5454 u27 27) u42 42),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1023,Z2228,Z3778⟩,⟨⟨(R u65 Z415 65),Z6716,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1265 121),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4296 u26 26)⟩,⟨⟨Z644,Z7075,Z644,Z644⟩,(R u65 Z1695 65),Z2854,(R (R Z4809 u12 12) u27 27)⟩,⟨⟨(R u65 Z847 65),(R Z7780 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1949 u46 46) u54 54),Z3357,(R (R Z5153 u20 20) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5160 u20 20) u43 43),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z7801 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1971 u110 110) u118 118),Z3384⟩,⟨⟨Z268,(R (R Z5468 u27 27) u42 42),Z268,Z268⟩,Z1053,(R (R Z2239 u108 108) u123 123),Z3803⟩,⟨⟨(R u65 Z427 65),Z6733,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1276 121),Z2602,(R (R Z4334 u27 27) u43 43)⟩,⟨⟨Z651,Z7179,Z651,Z651⟩,(R u65 Z1704 65),Z2860,(R (R Z4819 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5313 u26 26) u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u71 Z2010 71),Z3451⟩,⟨⟨(R u7 Z316 7),Z5581,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1103,(R Z2425 u48 48),Z3874⟩,⟨⟨Z482,Z6885,Z482,Z482⟩,(R (R Z1392 u92 92) u123 123),Z2651,(R (R Z4733 u12 12) u20 20)⟩,⟨⟨(R Z700 u110 110),Z7309,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1765,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4884 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5363 u26 26) u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z2070,Z3524⟩,⟨⟨(R u71 Z333 71),(R (R Z5770 u42 42) u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u71 Z1158 71),Z2446,(R (R Z3992 u12 12) u27 27)⟩,⟨⟨Z523,Z6906,Z523,Z523⟩,(R (R u94 Z1547 94) u96 96),(R (R Z2717 u100 100) u124 124),(R (R Z4769 u12 12) u27 27)⟩,⟨⟨(R u71 Z742 71),(R Z7510 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u44 (R u36 Z1829 36) 44),(R u121 Z2963 121),(R Z5067 u20 20)⟩⟩,⟨⟨⟨Z184,(R (R Z5389 u26 26) u43 43),Z184,Z184⟩,Z1003,(R u121 Z2125 121),Z3665⟩,⟨⟨(R u71 Z365 71),(R Z5810 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1220,(R u121 Z2538 121),Z4236⟩,⟨⟨(R Z594 u108 108),(R Z6990 u52 52),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u32 (R u28 Z1612 28) 32),Z2825,(R (R Z4795 u12 12) u26 26)⟩,⟨⟨(R Z807 u96 96),Z7697,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1914,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z5098 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5189 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z7817 u52 52),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1977,Z3390⟩,⟨⟨Z288,(R (R (R Z5474 u27 27) u43 43) u48 48),Z288,Z288⟩,Z1067,Z2310,Z3824⟩,⟨⟨Z436,Z6818,Z436,Z436⟩,Z1282,(R (R Z2612 u118 118) u122 122),(R Z4356 u27 27)⟩,⟨⟨Z657,Z7227,Z657,Z657⟩,Z1744,Z2865,(R (R Z4852 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5319 u26 26) u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,Z912,(R u71 Z2018 71),Z3470⟩,⟨⟨(R u71 Z320 71),(R Z5713 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1125 u118 118),Z2429,Z3878⟩,⟨⟨Z487,Z6889,Z487,Z487⟩,(R Z1469 u30 30),(R Z2660 u123 123),(R (R Z4751 u12 12) u20 20)⟩,⟨⟨(R u7 Z713 7),Z7362,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1805,Z2911,(R Z4891 u12 12)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5375 u26 26) u42 42) u48 48),Z87,Z87⟩,Z952,(R Z2077 u100 100),Z3591⟩,⟨⟨(R u7 Z337 7),(R Z5778 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1167 71),Z2453,(R (R Z4024 u12 12) u48 48)⟩,⟨⟨Z532,Z6925,Z532,Z532⟩,Z1590,(R Z2740 u54 54),(R Z4776 u12 12)⟩,⟨⟨(R u71 Z749 71),(R Z7586 u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1871,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5073 u20 20) u26 26) u27 27)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z5398 u26 26) u48 48),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1012,Z2171,Z3733⟩,⟨⟨(R u71 Z369 71),Z5834,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1229 u96 96),(R u121 Z2547 121),(R Z4260 u26 26)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z7017,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1659,Z2836,(R (R Z4802 u12 12) u27 27)⟩,⟨⟨Z811,Z7713,Z811,Z811⟩,Z1922,Z3322,(R (R Z5106 u20 20) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5229,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z7836,Z892,Z892⟩,(R u7 Z1987 7),Z3425⟩,⟨⟨Z295,(R Z5532 u42 42),Z295,Z295⟩,Z1074,Z2336,Z3828⟩,⟨⟨Z469,(R Z6854 u52 52),Z469,Z469⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2637 u52 52) u59 59),(R (R Z4556 u42 42) u43 43)⟩,⟨⟨Z679,(R Z7263 u52 52),Z679,Z679⟩,Z1757,Z2872,(R (R Z4864 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5323 u26 26) u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,Z916,(R u71 Z2023 71),Z3498⟩,⟨⟨(R u71 Z325 71),(R (R Z5755 u42 42) u43 43),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u7 Z1137 7),Z2434,Z3882⟩,⟨⟨Z491,Z6894,Z491,Z491⟩,Z1487,(R Z2665 u123 123),(R (R Z4757 u12 12) u20 20)⟩,⟨⟨(R u7 Z720 7),Z7453,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1816 u100 100),(R (R Z2926 u118 118) u128 128),(R (R Z4937 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5379 u26 26) u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R Z2082 u100 100),Z3619⟩,⟨⟨(R u7 Z341 7),(R Z5783 u42 42),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R (R Z2504 u110 110) u128 128),(R Z4062 u27 27)⟩,⟨⟨Z541,Z6939,Z541,Z541⟩,Z1597,Z2758,(R (R Z4785 u12 12) u26 26)⟩,⟨⟨Z785,Z7634,Z785,Z785⟩,Z1897,Z3231,(R (R (R Z5081 u20 20) u26 26) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5422 u27 27) u43 43),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1020 u92 92),(R (R Z2187 u110 110) u122 122),Z3757⟩,⟨⟨(R u1 Z389 1),(R Z6683 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1233 u96 96),Z2556,(R (R Z4286 u26 26) u48 48)⟩,⟨⟨Z625,Z7061,Z625,Z625⟩,(R u65 Z1689 65),Z2851,(R (R (R Z4806 u12 12) u27 27) u48 48)⟩,⟨⟨(R u65 Z840 65),(R Z7774 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1928,Z3352,(R (R (R Z5148 u20 20) u42 42) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5272 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,Z902,(R u7 Z1995 7),Z3443⟩,⟨⟨(R u7 Z304 7),(R (R Z5552 u43 43) u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1079,(R (R Z2346 u110 110) u125 125),Z3861⟩,⟨⟨Z478,Z6864,Z478,Z478⟩,Z1384,Z2643,(R Z4612 u43 43)⟩,⟨⟨Z689,Z7298,Z689,Z689⟩,(R Z1761 u100 100),Z2876,(R (R Z4870 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5332 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z941 u20 20) u27 27),(R Z2054 u48 48),Z3505⟩,⟨⟨(R u71 Z329 71),(R (R Z5760 u42 42) u43 43),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1145 7),Z2440,(R Z3984 u12 12)⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R Z6899 u52 52),(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,(R u126 (R u94 Z1536 94) 126),Z2705,(R (R Z4762 u12 12) u20 20)⟩,⟨⟨(R u71 Z733 71),Z7463,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1822 36),(R u57 Z2946 57),Z4978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5384 u26 26) u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,(R u121 Z2117 121),Z3647⟩,⟨⟨(R u71 Z361 71),(R (R Z5796 u43 43) u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1205 u20 20),(R u57 Z2509 57),(R (R Z4156 u20 20) u43 43)⟩,⟨⟨Z574,(R Z6980 u52 52),Z574,Z574⟩,(R Z1602 u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z4791 u12 12) u26 26)⟩,⟨⟨Z797,Z7655,Z797,Z797⟩,Z1902,(R Z3235 u64 64),(R (R (R Z5092 u20 20) u27 27) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5464 u27 27) u42 42) u43 43),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1032,Z2230,Z3780⟩,⟨⟨(R u65 Z418 65),Z6717,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1268 121),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4298 u26 26)⟩,⟨⟨Z646,Z7106,Z646,Z646⟩,(R u65 Z1698 65),Z2855,(R (R Z4810 u12 12) u27 27)⟩,⟨⟨(R u65 Z849 65),(R Z7789 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1951,Z3372,(R (R Z5156 u20 20) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5161 u20 20) u43 43),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z7802,Z859,Z859⟩,(R (R Z1974 u110 110) u118 118),Z3385⟩,⟨⟨Z269,(R (R Z5469 u27 27) u42 42),Z269,Z269⟩,Z1054,(R (R Z2240 u108 108) u123 123),Z3805⟩,⟨⟨(R u65 Z428 65),Z6764,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1277 121),(R (R Z2607 u118 118) u122 122),(R (R Z4336 u27 27) u43 43)⟩,⟨⟨Z652,Z7193,Z652,Z652⟩,Z1712,Z2862,(R Z4821 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5316 u26 26) u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u71 Z2012 71),Z3456⟩,⟨⟨(R u7 Z317 7),Z5583,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1105,(R (R Z2426 u43 43) u48 48),Z3875⟩,⟨⟨Z484,Z6886,Z484,Z484⟩,(R Z1393 u123 123),Z2652,(R (R Z4735 u12 12) u26 26)⟩,⟨⟨Z705,Z7336,Z705,Z705⟩,(R u36 Z1771 36),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4885 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5364 u26 26) u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,Z2071,Z3534⟩,⟨⟨Z334,(R (R Z5771 u42 42) u48 48),Z334,Z334⟩,(R u71 Z1161 71),Z2449,(R Z3996 u12 12)⟩,⟨⟨Z525,Z6920,Z525,Z525⟩,Z1553,(R (R Z2718 u100 100) u124 124),(R Z4770 u12 12)⟩,⟨⟨(R u71 Z745 71),Z7513,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1831 36),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5068 u20 20)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5390 u26 26) u48 48),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1006,(R u121 Z2126 121),Z3670⟩,⟨⟨(R u71 Z366 71),(R Z5811 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1221,(R u121 Z2541 121),Z4240⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z7001,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u32 Z1614 32),Z2826,(R (R Z4796 u12 12) u26 26)⟩,⟨⟨(R Z808 u96 96),Z7698,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1919,(R (R Z3261 u125 125) u128 128),(R (R Z5099 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5199 u26 26) u43 43),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z7818,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u7 Z1981 7),Z3415⟩,⟨⟨Z289,(R (R Z5480 u27 27) u43 43),Z289,Z289⟩,Z1070,(R Z2318 u46 46),Z3825⟩,⟨⟨Z440,Z6848,Z440,Z440⟩,(R u94 Z1319 94),Z2613,(R Z4366 u27 27)⟩,⟨⟨Z663,Z7237,Z663,Z663⟩,Z1746,Z2866,(R (R (R Z4859 u12 12) u42 42) u43 43)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5320 u26 26) u27 27) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z913,(R u71 Z2019 71),Z3488⟩,⟨⟨(R u71 Z321 71),(R Z5716 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2430,Z3879⟩,⟨⟨Z488,Z6890,Z488,Z488⟩,(R Z1470 u30 30),(R Z2661 u123 123),(R (R (R Z4752 u12 12) u20 20) u26 26)⟩,⟨⟨(R u7 Z714 7),(R Z7368 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1813 u100 100),Z2914,(R Z4894 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5376 u26 26) u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,(R Z2078 u100 100),Z3596⟩,⟨⟨(R u7 Z338 7),(R Z5779 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2489,(R Z4028 u12 12)⟩,⟨⟨Z535,Z6926,Z535,Z535⟩,Z1591,(R Z2741 u54 54),(R (R Z4777 u12 12) u48 48)⟩,⟨⟨(R u71 Z751 71),Z7597,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1879,(R u62 (R u57 Z3131 57) 62),(R (R Z5074 u20 20) u26 26)⟩⟩,⟨⟨⟨Z194,(R (R Z5399 u26 26) u48 48),Z194,Z194⟩,Z1015,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3735⟩,⟨⟨(R u71 Z370 71),Z5856,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1230 u96 96),(R u121 Z2548 121),(R (R Z4276 u26 26) u42 42)⟩,⟨⟨Z599,Z7021,Z599,Z599⟩,(R u1 Z1663 1),Z2839,(R (R (R Z4803 u12 12) u27 27) u42 42)⟩,⟨⟨(R u1 Z814 1),Z7717,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1923,Z3326,(R Z5107 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5234,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u7 Z1990 7),Z3427⟩,⟨⟨Z296,Z5541,Z296,Z296⟩,Z1075,(R (R Z2342 u110 110) u125 125),Z3829⟩,⟨⟨Z470,Z6856,Z470,Z470⟩,Z1378,(R (R Z2638 u52 52) u59 59),(R Z4572 u42 42)⟩,⟨⟨(R u94 Z681 94),Z7265,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1758,Z2873,(R (R Z4865 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5324 u26 26) u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,Z917,Z2024,Z3500⟩,⟨⟨(R u71 Z326 71),(R (R Z5756 u42 42) u43 43),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u7 Z1139 7),Z2435,Z3884⟩,⟨⟨Z492,Z6895,Z492,Z492⟩,(R Z1499 u125 125),Z2693,(R (R (R Z4758 u12 12) u20 20) u42 42)⟩,⟨⟨(R u7 Z722 7),Z7454,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1817,(R Z2927 u118 118),(R (R Z4942 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5381 u26 26) u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,Z2083,Z3620⟩,⟨⟨(R u7 Z342 7),(R Z5785 u42 42),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),(R (R Z2505 u108 108) u128 128),Z4100⟩,⟨⟨Z544,Z6948,Z544,Z544⟩,Z1598,Z2761,(R (R Z4788 u12 12) u26 26)⟩,⟨⟨Z788,Z7636,Z788,Z788⟩,Z1898,(R (R Z3232 u59 59) u64 64),(R (R Z5082 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5425 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1021 u92 92),(R (R (R Z2188 u108 108) u110 110) u122 122),Z3763⟩,⟨⟨(R u1 Z392 1),Z6713,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1234 u96 96),Z2560,(R (R Z4288 u26 26) u48 48)⟩,⟨⟨Z629,Z7073,Z629,Z629⟩,(R u65 Z1692 65),Z2852,(R (R Z4807 u12 12) u27 27)⟩,⟨⟨(R u65 Z843 65),Z7775,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,Z3353,(R (R Z5149 u20 20) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5276 u42 42),(R u65 Z28 65),(R u65 Z28 65)⟩,Z903,(R u7 Z1996 7),Z3445⟩,⟨⟨(R u7 Z305 7),(R Z5556 u43 43),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1082,(R Z2347 u125 125),Z3866⟩,⟨⟨Z479,(R Z6867 u52 52),Z479,Z479⟩,(R (R Z1389 u92 92) u123 123),Z2645,Z4628⟩,⟨⟨(R u94 Z690 94),Z7299,(R u94 Z690 94),(R u94 Z690 94)⟩,(R Z1762 u100 100),Z2877,(R (R Z4872 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5333 u26 26) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z942 u20 20) u27 27),Z2058,Z3506⟩,⟨⟨(R u71 Z330 71),(R Z5764 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2441,(R (R Z3986 u12 12) u26 26)⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z6900,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,(R u126 (R u94 Z1544 94) 126),(R (R Z2713 u100 100) u124 124),(R (R Z4764 u12 12) u20 20)⟩,⟨⟨(R u71 Z736 71),Z7469,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u44 (R u36 Z1823 36) 44),(R u57 Z2947 57),(R Z5059 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5385 u26 26) u43 43),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z999,(R u121 Z2119 121),Z3649⟩,⟨⟨(R u71 Z362 71),(R (R Z5797 u43 43) u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R u57 Z2512 57),(R Z4196 u27 27)⟩,⟨⟨Z577,Z6983,Z577,Z577⟩,(R Z1603 u96 96),(R (R Z2769 u118 118) u125 125),(R (R (R Z4792 u12 12) u26 26) u48 48)⟩,⟨⟨Z799,(R Z7658 u52 52),Z799,Z799⟩,Z1903,Z3257,(R (R (R Z5093 u20 20) u27 27) u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5465 u27 27) u42 42),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1044,Z2233,Z3783⟩,⟨⟨(R u65 Z421 65),Z6719,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1270 121),Z2589,(R Z4300 u26 26)⟩,⟨⟨Z647,Z7137,Z647,Z647⟩,(R u65 Z1700 65),Z2856,(R (R Z4812 u12 12) u27 27)⟩,⟨⟨(R u65 Z851 65),Z7790,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1954,Z3373,(R (R Z5157 u20 20) u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24905 ok24905)
