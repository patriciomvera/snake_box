import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117012562409111592) (lf 57349) (lf 57349)) (node (lf 1062946280693907620) (lf 7231817306008113594376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 7969876238833885413418) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 81000833945388945089052676) (lf 1008906380545622070) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639529) (lf 8781532959386884407304) (lf 8120639529) (lf 8120639529)) (lf 8120901705) (lf 3424599)) (node (node (lf 84023517546408279781031942) (lf 8412724213885960978504) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377247941) (lf 7969732112650693017622) (lf 125908377247941) (lf 125908377247941)) (lf 123709890961617) (lf 963864887317676076)) (node (node (lf 11476967587) (lf 1008926170815397978) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 972885277557686304) (lf 981896882577490058) (lf 981896882577490058)) (lf 69826572574767) (lf 7896107269240841109532))) (node (node (node (lf 1335443) (lf 136347495776296) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 6789140484234552836104) (lf 12819226795) (lf 12819226795)) (node (lf 14295916741) (lf 7674737344151785357360) (lf 14295916741) (lf 14295916741)) (lf 3490073)) (node (node (lf 1302673) (lf 900825485704495168) (lf 1302673) (lf 1302673)) (node (lf 12953575583) (lf 7010438364923710062604) (lf 12953575583) (lf 12953575583)) (lf 52232909840411) (lf 3506533)) (node (node (lf 5973155873) (lf 9150593979034708475980) (lf 5973155873) (lf 5973155873)) (node (lf 118210990497987) (lf 8191183113528157863958) (lf 118210990497987) (lf 118210990497987)) (lf 195719848542276) (lf 954873081225707592)) (node (node (lf 1026915284114751620) (lf 1117015860944126048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 7305703376888051138596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16510632146) (lf 864785690750451752))) (node (node (node (lf 13221601413) (lf 9150548925446248644652) (lf 13221601413) (lf 13221601413)) (node (lf 97318457409680) (lf 8191102041038283653128) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748119) (lf 7453376419664914595896) (lf 119311441748119) (lf 119311441748119)) (lf 3522861)) (node (node (lf 5435957261) (lf 1008911877164236864) (lf 5435957261) (lf 5435957261)) (node (lf 12953518256) (lf 7674638245168773726220) (lf 12953518256) (lf 12953518256)) (lf 14832853149) (lf 3408249)) (node (node (lf 18143888236557) (lf 981901275455766612) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 8191291199919214952470) (lf 48933166964745) (lf 48933166964745)) (lf 16040911075) (lf 117656804900950)) (node (node (lf 22542605918217) (lf 8456634474) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 6789194543922755797030) (lf 16040730831) (lf 16040730831)) (lf 16577781943) (lf 954868679756480552))) (node (node (node (lf 79791760605864921497911300) (lf 900819989488533558) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322647) (lf 7231952413996934955016) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 7969930293024530235454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490121)) (node (node (lf 1269907) (lf 7896161336625625464904) (lf 1269907) (lf 1269907)) (node (lf 8338874188302428700867) (lf 6125012669280108625942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025195679) (lf 100064618266664)) (node (node (lf 10671579287) (lf 981902374027870294) (lf 10671579287) (lf 10671579287)) (node (lf 14564270277) (lf 891806189405683744) (lf 14564270277) (lf 14564270277)) (lf 15436906696) (lf 9060728944)) (node (node (lf 1417261) (lf 675614713043927048) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 7674701309857208188966) (lf 123709085573325) (lf 123709085573325)) (lf 1040449) (lf 954875276826345512)))) (node (node (node (node (lf 548883) (lf 123152819290152) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 792708304429383688) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 7453313364872084783152) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 112710479126669) (lf 1035927976967716918) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711688377) (lf 7674755336560062316552) (lf 16711688377) (lf 16711688377)) (lf 123709622509769) (lf 3473755)) (node (node (lf 963857191810515078) (lf 1026930673317609544) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7822338331541218279556) (lf 7969741119849947774998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123709958062288) (lf 1008906378532012043)) (node (node (lf 15235113123) (lf 119854284488794) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 972886377069330464) (lf 44535388921869) (lf 44535388921869)) (lf 16040902862) (lf 900805694897848348))) (node (node (node (lf 872488965) (lf 136347898544168) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 7674584199774221926408) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 7231979461982978293816) (lf 14832804037) (lf 14832804037)) (lf 3440925)) (node (node (lf 1695883) (lf 9150503900445091135552) (lf 1695883) (lf 1695883)) (node (lf 12819292319) (lf 8781325796003048243212) (lf 12819292319) (lf 12819292319)) (lf 122610379350171) (lf 3424615)) (node (node (lf 1261056277933719560) (lf 1035940072937799756) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 127008023109831) (lf 7674701301061115166742) (lf 127008023109831) (lf 127008023109831)) (lf 15906676963) (lf 1008916276754251848)) (node (node (lf 88858040197222780681601030) (lf 1117015861346893920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 7231979450987862016036) (lf 5436465227) (lf 5436465227)) (lf 8121147479) (lf 94565113888808))) (node (node (node (lf 1105927) (lf 1035922480751755308) (lf 1105927) (lf 1105927)) (node (lf 1515685) (lf 7231889363602151653384) (lf 1515685) (lf 1515685)) (node (lf 135804250415303) (lf 8781541992974418231352) (lf 135804250415303) (lf 135804250415303)) (lf 3277119)) (node (node (lf 3288604689) (lf 1026926276613275712) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 7231952416195958210572) (lf 5033746499) (lf 5033746499)) (lf 14832804045) (lf 3187075)) (node (node (lf 14832345243) (lf 1008922873220038740) (lf 14832345243) (lf 14832345243)) (node (lf 48933703852041) (lf 855768595756744730) (lf 48933703852041) (lf 48933703852041)) (lf 16040911047) (lf 1117015861950873696)) (node (node (lf 31339370061861) (lf 630578716770140168) (lf 31339370061861) (lf 31339370061861)) (node (lf 14966972615) (lf 8191147093527231856678) (lf 14966972615) (lf 14966972615)) (lf 1693419988264353848) (lf 1116998268757737512))) (node (node (node (lf 109960827576454) (lf 954863183674900534) (lf 109960827576454) (lf 109960827576454)) (node (lf 1107986675685179542) (lf 7969822176946659196936) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106603593) (lf 7969903274725300846660) (lf 48934106603593) (lf 48934106603593)) (lf 3178833)) (node (node (lf 14161240211) (lf 9150539933640156676168) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 828744798566613014) (lf 55531042054213) (lf 55531042054213)) (lf 1008928926708973726) (lf 116557292929064)) (node (node (lf 14966579351) (lf 1008923971792142422) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013001) (lf 972874282441244704) (lf 119311039013001) (lf 119311039013001)) (lf 1630363545429098570) (lf 136347898544139)) (node (node (lf 26941055082509) (lf 6789077433839769534472) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 7969876236634862157862) (lf 123709085524113) (lf 123709085524113)) (lf 925793) (lf 1117004865827602472)))) (node (node (node (node (lf 1335429) (lf 125351439925288) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 891787497707929608) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8781478938181588418608) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 7526974222789667537028) (lf 100064014712886) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1556634) (lf 8191291192222633558024) (lf 1556634) (lf 1556634)) (lf 136904298930389) (lf 3318163)) (node (node (lf 2214780937) (lf 1035937873914544200) (lf 2214780937) (lf 2214780937)) (node (lf 8412670172896167501956) (lf 7010555464011580047382) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7181492323) (lf 100064014286859)) (node (node (lf 88255274378863047984037892) (lf 1117012562812010586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1071975465952673824) (lf 112713566560397) (lf 112713566560397)) (lf 131407076245678) (lf 1008892085954936860))) (node (node (node (lf 4630618117) (lf 8265006130714777223212) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 6494001586253917896712) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 7969849224932702535736) (lf 52232775720983) (lf 52232775720983)) (lf 3227943)) (node (node (lf 1433759) (lf 954868681635692608) (lf 1433759) (lf 1433759)) (node (lf 35738356228129) (lf 7969732107153134878732) (lf 35738356228129) (lf 35738356228129)) (lf 999920078253867210) (lf 3441003)) (node (node (lf 10404368998033136959498) (lf 8265105231896812109908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8486466157489772093574) (lf 7969876227838769135638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906676901) (lf 109960223506504)) (node (node (lf 127005875298467) (lf 125352782200932) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7305793448880598712356) (lf 5302214727) (lf 5302214727)) (lf 8523800631) (lf 864791188308672552))) (node (node (node (lf 581639) (lf 1116987274044571692) (lf 581639) (lf 581639)) (node (lf 34638441930775) (lf 7231916385199915925512) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 8191291218610912624696) (lf 122609976631447) (lf 122609976631447)) (lf 3195205)) (node (node (lf 11879456909) (lf 1116998268758081600) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 7305766414088694906892) (lf 13624713411) (lf 13624713411)) (lf 69825498701915) (lf 3473791)) (node (node (lf 2214846487) (lf 1035944470984310868) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 792723697592205344) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959) (lf 126452897808486)) (node (node (lf 10920724719606218145828) (lf 6789032397843495747592) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712209) (lf 7305739406784581795878) (lf 1712209) (lf 1712209)) (lf 136905708208312) (lf 963880277192015912))) (node (node (node (lf 614411) (lf 963870383332311094) (lf 614411) (lf 614411)) (node (lf 4362543159) (lf 7305766411889671651336) (lf 4362543159) (lf 4362543159)) (node (lf 8120901719) (lf 8191291226307494019142) (lf 8120901719) (lf 8120901719)) (lf 3342673)) (node (node (lf 1745053) (lf 963880278534307912) (lf 1745053) (lf 1745053)) (node (lf 97926681079912863791333380) (lf 936831191234117654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1843297) (lf 125353386082344)) (node (node (lf 6509830161) (lf 1035945569556414550) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 936849882931986464) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 85769423487004)) (node (node (lf 130304007577771) (lf 7674521149379438624776) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322158224) (lf 7969930279830390702118) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260675) (lf 116555749425192)))) (node (node (node (node (lf 1597575) (lf 126450951569448) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 1071931485487104008) (lf 11879702695) (lf 11879702695)) (node (lf 186922882998340) (lf 7969849220534656024624) (lf 186922882998340) (lf 186922882998340)) (lf 3293455)) (node (node (lf 647179) (lf 7822320312737077985344) (lf 647179) (lf 647179)) (node (lf 69823350956087) (lf 6051207673089068548108) (lf 69823350956087) (lf 69823350956087)) (lf 1117012018962530504) (lf 3375461)) (node (node (lf 5972877321) (lf 1117002666804641864) (lf 5972877321) (lf 5972877321)) (node (lf 98530627489893313900199942) (lf 7231952421693516349462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504007363) (lf 105560632983563)) (node (node (lf 11611185285) (lf 1035951066711900256) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 7305658340891777351716) (lf 121510062301325) (lf 121510062301325)) (lf 1666396739890462770) (lf 1035913684658733084))) (node (node (node (lf 11074084997) (lf 900814491930394668) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 7305658325498614562824) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 7453367412465659838520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408169)) (node (node (lf 1187857) (lf 963875881829974080) (lf 1187857) (lf 1187857)) (node (lf 106115624272048) (lf 7969741114352389636108) (lf 106115624272048) (lf 106115624272048)) (lf 999919527894007962) (lf 3482023)) (node (node (lf 14698143899) (lf 963886876946251860) (lf 14698143899) (lf 14698143899)) (node (lf 48933166964805) (lf 7969885235038023893014) (lf 48933166964805) (lf 48933166964805)) (lf 56631493189671) (lf 116557293273172)) (node (node (lf 1035927981531652230) (lf 1117019159479058534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 8191327236412815376420) (lf 7449862223) (lf 7449862223)) (lf 16712130791) (lf 1116992771199516712))) (node (node (node (lf 1630343) (lf 864791192469504054) (lf 1630343) (lf 1630343)) (node (lf 65424633159703) (lf 7969786148149640167432) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 8781650079365475319864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227975)) (node (node (lf 14027202705) (lf 1116998269160849472) (lf 14027202705) (lf 14027202705)) (node (lf 14161600707) (lf 7674737324360576057356) (lf 14161600707) (lf 14161600707)) (lf 105785658228184424664121374) (lf 900805696441352220)) (node (node (lf 4228112411) (lf 1117009263874408532) (lf 4228112411) (lf 4228112411)) (node (lf 14027399367) (lf 792724797103849504) (lf 14027399367) (lf 14027399367)) (lf 16711999689) (lf 136348770959466)) (node (node (lf 11745468587) (lf 7674476113383164837896) (lf 11745468587) (lf 11745468587)) (node (lf 101553310987325458780586000) (lf 8191183122324250886182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 14093884494345342271550) (lf 109958276907048))) (node (node (node (lf 1663115) (lf 8486511180285328752694) (lf 1663115) (lf 1663115)) (node (lf 8120639543) (lf 7453367386077380771848) (lf 8120639543) (lf 8120639543)) (lf 8120901717) (lf 3473749)) (node (node (lf 5838659603) (lf 8265123239698251857992) (lf 5838659603) (lf 5838659603)) (node (lf 125907840311491) (lf 6272631657866327261206) (lf 125907840311491) (lf 125907840311491)) (lf 12986944728738332016672) (lf 136348770959400)) (node (node (lf 2885984291) (lf 117656200757334) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 936853181466918944) (lf 120410416455883) (lf 120410416455883)) (lf 62129856929895) (lf 864776897878818844)) (node (node (lf 97318390243469) (lf 6051225685288554807304) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7969786166841337839658) (lf 6107603027) (lf 6107603027)) (lf 3449251) (lf 1008923970718318632))))) (node (node (node (node (node (lf 155653) (lf 119855223881768) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 7674539163777948139528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 7010591507102250238000) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 81000834017446539126980612) (lf 8486529194683838267446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526455) (lf 7674737322161552801800) (lf 12953526455) (lf 12953526455)) (lf 123709622509781) (lf 3473751)) (node (node (lf 118209782145171) (lf 1008916275210747976) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 6789149499130388987926) (lf 125907840311429) (lf 125907840311429)) (lf 1013431976714764496) (lf 864791193073483830)) (node (node (lf 15235063971) (lf 1008926171754922074) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 999906875724562464) (lf 981897982089117834) (lf 981897982089117834)) (lf 69826438324327) (lf 8043681221830785957916))) (node (node (node (lf 1597587) (lf 8456585256) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 7231862342004387381256) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 7969885249331675054128) (lf 121510599237829) (lf 121510599237829)) (lf 3522841)) (node (node (lf 1433745) (lf 900825486107148352) (lf 1433745) (lf 1433745)) (node (lf 106115691372719) (lf 7231799293808627335180) (lf 106115691372719) (lf 106115691372719)) (lf 1558297154224275530) (lf 3539301)) (node (node (lf 5973155849) (lf 8486529206778466173004) (lf 5973155849) (lf 5973155849)) (node (lf 118211393167559) (lf 8781478923887937257494) (lf 118211393167559) (lf 118211393167559)) (lf 195719848542244) (lf 963880277192015879)) (node (node (lf 30239321546787) (lf 123153758896224) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854107422429315212) (lf 7453277329477995986980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543) (lf 954857684640038952))) (node (node (node (lf 1351813) (lf 963864886713696300) (lf 1351813) (lf 1351813)) (node (lf 105564995960976) (lf 8781397851398063046664) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610110881991) (lf 7674737348549831868472) (lf 122610110881991) (lf 122610110881991)) (lf 3211569)) (node (node (lf 2214731785) (lf 1008911878103760960) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 7969786150348663422988) (lf 1597507) (lf 1597507)) (lf 15101305045) (lf 3449251)) (node (node (lf 156132597514252) (lf 8412724220483030745172) (lf 156132597514252) (lf 156132597514252)) (node (lf 48933703852101) (lf 8191327228716233981974) (lf 48933703852101) (lf 48933703852101)) (lf 15504007367) (lf 1026943869403299936)) (node (node (lf 31339370061863) (lf 136347898544234) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893198023) (lf 7305703377987562766374) (lf 13893198023) (lf 13893198023)) (lf 16577650871) (lf 1008911876090232872))) (node (node (node (lf 79174032212100) (lf 7896125297933001785398) (lf 79174032212100) (lf 79174032212100)) (node (lf 855785096552431766) (lf 7305739390291907379208) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798001593970114710) (lf 7674737355146901635140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162443)) (node (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 1613893) (lf 7010456384819777716246) (lf 1613893) (lf 1613893)) (lf 123710025162959) (lf 105562176487464)) (node (node (lf 12819095707) (lf 9150566962934502342742) (lf 12819095707) (lf 12819095707)) (node (lf 119310502109321) (lf 828759092217905184) (lf 119310502109321) (lf 119310502109321)) (lf 16644882632) (lf 8456634379)) (node (node (lf 26941055131685) (lf 6051207670890045292552) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 7969849215037097885734) (lf 123709085573321) (lf 123709085573321)) (lf 991345) (lf 1008918473160097832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944044072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 828737101985218568) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 7674674293757002055728) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 112711552868493) (lf 1035927977370370102) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261814) (lf 7969903241739952013320) (lf 136352328261814) (lf 136352328261814)) (lf 136904298930391) (lf 3162463)) (node (node (lf 963870385950048390) (lf 1026930674659786824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412634141899923931268) (lf 6494019608349008805910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709823844560) (lf 100064618741814)) (node (node (lf 1017906985415508131) (lf 119855224012890) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 42336231399437) (lf 999907975236206624) (lf 42336231399437) (lf 42336231399437)) (lf 16040902830) (lf 9150485866255372320796))) (node (node (node (lf 2483101701) (lf 819749697698054188) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688745) (lf 7969732104954111623176) (lf 62125695688745) (lf 62125695688745)) (node (lf 990910679573217476) (lf 7305766438277950718008) (lf 990910679573217476) (lf 990910679573217476)) (lf 3490077)) (node (node (lf 1302663) (lf 918839885556187200) (lf 1302663) (lf 1302663)) (node (lf 864796144030826654) (lf 882782497342226444) (lf 864796144030826654) (lf 864796144030826654)) (lf 122610245066955) (lf 3457383)) (node (node (lf 1269787) (lf 1117004865827897420) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 7969849206241004863510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15369789637) (lf 1026930675263766600)) (node (node (lf 88859811084653856798556166) (lf 1035953266137808996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 7305766427282834440228) (lf 5436465223) (lf 5436465223)) (lf 8121147447) (lf 94565516541992))) (node (node (node (lf 73735) (lf 94566456573996) (lf 73735) (lf 73735)) (node (lf 1507492) (lf 7969759126551875895304) (lf 1507492) (lf 1507492)) (node (lf 119311441649815) (lf 8191264197013148352568) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 5436088337) (lf 1035933474928508992) (lf 5436088337) (lf 5436088337)) (node (lf 5570617411) (lf 7305739392490930634764) (lf 5570617411) (lf 5570617411)) (lf 14832738461) (lf 3219847)) (node (node (lf 14832345229) (lf 9150611997831264501844) (lf 14832345229) (lf 14832345229)) (node (lf 12101460469257547055112) (lf 6789149501329412243482) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040911015) (lf 1117015860944044043)) (node (node (lf 26940786647049) (lf 6051162634893771505672) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 8781442903887011250214) (lf 16040714439) (lf 16040714439)) (lf 16712130777) (lf 105561572507688))) (node (node (node (lf 106507) (lf 954863184077553718) (lf 106507) (lf 106507)) (node (lf 1107989974220062870) (lf 8191183105831576469512) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401685) (lf 7969930296323065118788) (lf 5973401685) (lf 5973401685)) (lf 3211601)) (node (node (lf 1286291) (lf 954873080621727816) (lf 1286291) (lf 1286291)) (node (lf 55531042086981) (lf 855766396733489174) (lf 55531042086981) (lf 55531042086981)) (lf 1008928926708908190) (lf 117656804573224)) (node (node (lf 14966841503) (lf 9150593984532266614870) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 855785088431357984) (lf 14027399305) (lf 14027399305)) (lf 1630363545429098538) (lf 136348771008632)) (node (node (lf 1351106279510458380) (lf 7010438362724686807048) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322191048) (lf 7674737338654227218470) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 925761) (lf 963886874261880872)))) (node (node (node (node (lf 1597573) (lf 125351842578472) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 936823494652723208) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 7231979457584931782704) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 7527046280383705464964) (lf 1116992771199991862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12752076954) (lf 8781587002582412951560) (lf 12752076954) (lf 12752076954)) (lf 136903762026697) (lf 3342687)) (node (node (lf 3825475607) (lf 109958679838792) (lf 3825475607) (lf 3825475607)) (node (lf 1630279) (lf 7305703369191469744150) (lf 1630279) (lf 1630279)) (lf 15504023779) (lf 900825487650652224)) (node (node (lf 11611185315) (lf 1026943867859796064) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871693) (lf 1071978764487606304) (lf 130305886871693) (lf 130305886871693)) (lf 62129856716849) (lf 1008892086894460956))) (node (node (node (lf 4630814725) (lf 864785693971841068) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 6789149491433807593480) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 8191210153817619808312) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 1695903) (lf 9150539929242110165056) (lf 1695903) (lf 1695903)) (node (lf 35738356162593) (lf 6789149493632830849036) (lf 35738356162593) (lf 35738356162593)) (lf 999920078253867162) (lf 3457387)) (node (node (lf 10671595675) (lf 963886875604074580) (lf 10671595675) (lf 10671595675)) (node (lf 8486466157489704943750) (lf 8191237156723686408214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369543845) (lf 963882479503720524)) (node (node (lf 819750800901554310) (lf 1117018060370149476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 7674737337554715590692) (lf 6375989323) (lf 6375989323)) (lf 7986798679) (lf 900819985864507432))) (node (node (node (lf 1122439) (lf 7379562420672666271798) (lf 1122439) (lf 1122439)) (node (lf 31339772698647) (lf 7305703361494888349704) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 8781587028970692018232) (lf 118211661586583) (lf 118211661586583)) (lf 3227973)) (node (node (lf 14026940557) (lf 105561572851776) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 7674701295563557027852) (lf 14161584323) (lf 14161584323)) (lf 69825498701911) (lf 85770966892555)) (node (node (lf 4228128799) (lf 116555749605460) (lf 4228128799) (lf 4228128799)) (node (lf 13490512069) (lf 882795691481792544) (lf 13490512069) (lf 13490512069)) (lf 9076870067985174806694) (lf 126451354222603)) (node (node (lf 1400875) (lf 7231754255613330292744) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 7453313359374526644262) (lf 53331750395977) (lf 53331750395977)) (lf 1941725) (lf 981894675969933352))) (node (node (node (lf 1155211) (lf 9150548930943806783542) (lf 1155211) (lf 1155211)) (node (lf 66524816023607) (lf 7674701293364533772296) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 8781587036667273412678) (lf 53332287332425) (lf 53332287332425)) (lf 3375445)) (node (node (lf 1745029) (lf 963880278936961096) (lf 1745029) (lf 1745029)) (node (lf 112713432342723) (lf 972859988789952534) (lf 112713432342723) (lf 112713432342723)) (lf 53332690018337) (lf 9060614184)) (node (node (lf 6510092321) (lf 1035945570495938646) (lf 6510092321) (lf 6510092321)) (node (lf 58829979623499) (lf 972878680487821344) (lf 58829979623499) (lf 58829979623499)) (lf 15906480301) (lf 7084324429206577840156)) (node (node (lf 95119232770189) (lf 7969669054559328321544) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229187940496) (lf 8191327237512327004198) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163) (lf 1117009263874179112)))) (node (node (node (node (lf 1204363) (lf 126451354222632) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 6125057697579801018376) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237843) (lf 7305793455477668479024) (lf 121510599237843) (lf 121510599237843)) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 7896107289032050409536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96114251527134608588390430) (lf 6272568601973985820684) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1117015867454570696) (lf 3391845)) (node (node (lf 5973155863) (lf 109959619412040) (lf 5973155863) (lf 5973155863)) (node (lf 98531217785703672605851654) (lf 7305739397988488773654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504007331) (lf 1116998269764829248)) (node (node (lf 15369347237) (lf 1035951067114553440) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 7969741127546529169444) (lf 130306155323533) (lf 130306155323533)) (lf 2023651) (lf 1116978477548830748))) (node (node (node (lf 13221568645) (lf 9150503889449974857772) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 7453232278088559411208) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 7674728341350577111096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522857)) (node (node (lf 1140957193) (lf 981890279399964736) (lf 1140957193) (lf 1140957193)) (node (lf 12953567416) (lf 8781397853597086302220) (lf 12953567416) (lf 12953567416)) (lf 15101305051) (lf 3359091)) (node (node (lf 14698111123) (lf 981901274113589332) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 8191246163922941165590) (lf 40136939708425) (lf 40136939708425)) (lf 61029808136231) (lf 1008923973335646294)) (node (node (lf 8486322024707295297670) (lf 126452293828710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 8781623046772594769956) (lf 14027448523) (lf 14027448523)) (lf 16712130775) (lf 100064014286888))) (node (node (node (lf 1122313) (lf 900819988146356278) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 8191147077034557440008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 7305793463174249873470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342663)) (node (node (lf 936845489248239752) (lf 8265060189303468556360) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15235342531) (lf 7969930265536739541004) (lf 15235342531) (lf 15235342531)) (lf 105785658228184424395685918) (lf 1116978478555529244)) (node (node (lf 6375596059) (lf 116556689178708) (lf 6375596059) (lf 6375596059)) (node (lf 14564270279) (lf 828753594659684384) (lf 14564270279) (lf 14564270279)) (lf 16711983305) (lf 136348502524016)) (node (node (lf 11611234467) (lf 7969624018563054534664) (lf 11611234467) (lf 11611234467)) (node (lf 101553901283135817486237712) (lf 8781478932684030279718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040505) (lf 109958679560232))) (node (node (node (lf 1155085) (lf 1008906379203444790) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 7674728314962298044424) (lf 4362543145) (lf 4362543145)) (lf 66526963769417) (lf 3490133)) (node (node (lf 3691241495) (lf 981894677043822664) (lf 3691241495) (lf 3691241495)) (node (lf 125908377182403) (lf 6493992586751244533782) (lf 125908377182403) (lf 125908377182403)) (lf 123710025212121) (lf 9060728872)) (node (node (lf 3422871587) (lf 1117010363386036310) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 972881979022753824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574827) (lf 864776898818342940)) (node (node (lf 130304007577765) (lf 6125012661583527231496) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 7010591503803715354666) (lf 6107619411) (lf 6107619411)) (lf 3482023) (lf 117655261069352))))) (node (node (node (node (node (lf 548869) (lf 1035951066443415592) (lf 548869) (lf 548869)) (node (lf 1062946280693858444) (lf 738665108095631368) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 7231952435987167510576) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 81000834017453136398098442) (lf 1026920778115612726) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16711622839) (lf 7969885227341442498568) (lf 16711622839) (lf 16711622839)) (lf 119311441764553) (lf 3359067)) (node (node (lf 118209782210711) (lf 9150593976835685220424) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182341) (lf 7231871356900223533078) (lf 125908377182341) (lf 125908377182341)) (lf 123709958095064) (lf 900819990092513334)) (node (node (lf 11476983971) (lf 1035947768177016922) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1071964470836232224) (lf 1679437) (lf 1679437)) (lf 61030076833839) (lf 8265042150715703230492))) (node (node (node (lf 1597603) (lf 136347495825448) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 7305649318299359805448) (lf 12819226791) (lf 12819226791)) (node (lf 14832836821) (lf 7969930285327948841008) (lf 14832836821) (lf 14832836821)) (lf 3195163)) (node (node (lf 1695889) (lf 900825487046672448) (lf 1695889) (lf 1695889)) (node (lf 106115691372703) (lf 7674521151578461880332) (lf 106115691372703) (lf 106115691372703)) (lf 1558297154224275482) (lf 3359079)) (node (node (lf 1261056277933719574) (lf 1026932872340865100) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 127008023060679) (lf 7231979443291280621590) (lf 127008023060679) (lf 127008023060679)) (lf 1603336999258325028) (lf 963880280480464968)) (node (node (lf 30239724216359) (lf 1117015860944175200) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898083468) (lf 7969786163542802956324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523817079) (lf 963864884028997672))) (node (node (node (lf 1613957) (lf 8486529189186280128556) (lf 1613957) (lf 1613957)) (node (lf 105564995944592) (lf 6494019600652427411464) (lf 105564995944592) (lf 105564995944592)) (node (lf 135804653084887) (lf 7969885253729721565240) (lf 135804653084887) (lf 135804653084887)) (lf 3244337)) (node (node (lf 3288473609) (lf 1026926275673751616) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 8781442889593360089100) (lf 4765294659) (lf 4765294659)) (lf 15101305037) (lf 3473785)) (node (node (lf 156132798865420) (lf 1008922872280514644) (lf 156132798865420) (lf 156132798865420)) (node (lf 44535120437257) (lf 8781623039076013375510) (lf 44535120437257) (lf 44535120437257)) (lf 15504007335) (lf 1035951068658057312)) (node (node (lf 26940786663433) (lf 136347898544240) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 7453277330577507614758) (lf 14966972619) (lf 14966972619)) (lf 1117028512710705334) (lf 1026926274868150312))) (node (node (node (lf 900799099506311300) (lf 918834387058524214) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1107989974287311014) (lf 7453313342881852227592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 7969885260326791331908) (lf 1777753) (lf 1777753)) (lf 3195211)) (node (node (lf 10403111059) (lf 954873079279550536) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 747680004065984534) (lf 46734412161093) (lf 46734412161093)) (lf 122610245099727) (lf 109960223064104)) (node (node (lf 14966579355) (lf 981902374967394390) (lf 14966579355) (lf 14966579355)) (node (lf 13490495625) (lf 882802288551657504) (lf 13490495625) (lf 13490495625)) (lf 16644866248) (lf 9329164400)) (node (node (lf 26941055131661) (lf 6124994647185017716744) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 7305793449980110340134) (lf 123709085556937) (lf 123709085556937)) (lf 991329) (lf 1026932871938015272)))) (node (node (node (node (lf 1106053) (lf 123153758814248) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 855758700152094728) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 7969822198936891752496) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 112711552966797) (lf 1035927978309894198) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819194011) (lf 8191264170624869285896) (lf 12819194011) (lf 12819194011)) (lf 136903762043081) (lf 3244383)) (node (node (lf 963870386419851398) (lf 1035937872572366920) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8412670170696942895236) (lf 7305676347593705472022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6913040483) (lf 1116992772206690358)) (node (node (lf 1351717) (lf 1117012562409291866) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 972891874627551264) (lf 44535388872717) (lf 44535388872717)) (lf 16040706222) (lf 900805695837372444))) (node (node (node (lf 4630585349) (lf 9150404810258172526636) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 8781388844198808289288) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 7453340390867895566392) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 1433735) (lf 7896161332227578953792) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 972854491231813644) (lf 1581121) (lf 1581121)) (lf 122610245066907) (lf 3359083)) (node (node (lf 10404098780955983101962) (lf 112158642667596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8486430125394151096454) (lf 7305793441184017317910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369789605) (lf 1035937874518523976)) (node (node (lf 88859811120685952352403462) (lf 1035953267077333092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 7674701308757696561188) (lf 6376005711) (lf 6376005711)) (lf 8523800679) (lf 1116987273641295912))) (node (node (node (lf 188423) (lf 1116987273641852972) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 8191120055436793167880) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 8781560007372927746104) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 5436219409) (lf 1035933475868033088) (lf 5436219409) (lf 5436219409)) (node (lf 6644359235) (lf 7453313345080875483148) (lf 6644359235) (lf 6644359235)) (lf 1826911) (lf 3416479)) (node (node (lf 120956816408716) (lf 1035944469642133588) (lf 120956816408716) (lf 120956816408716)) (node (lf 12101460473106039095304) (lf 7010591495007622332442) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16577781959) (lf 123154363039840)) (node (node (lf 31338833158153) (lf 6272523563778688778248) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 7010591501604692099110) (lf 16040845519) (lf 16040845519)) (lf 16712130745) (lf 918844280247222312))) (node (node (node (lf 221195) (lf 954863185017077814) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 8781478916191355863048) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 8191327254005001420868) (lf 6510288983) (lf 6510288983)) (lf 3244369)) (node (node (lf 1745043) (lf 8043744296414825070664) (lf 1745043) (lf 1745043)) (node (lf 55531042021381) (lf 882787994900365334) (lf 55531042021381) (lf 55531042021381)) (lf 1008928926440472734) (lf 123154362794024)) (node (node (lf 4362346525) (lf 1008923972731666518) (lf 4362346525) (lf 4362346525)) (node (lf 14564270217) (lf 882806686598234144) (lf 14564270217) (lf 14564270217)) (lf 1630361895557480490) (lf 864776894657396764)) (node (node (lf 1351106279510409228) (lf 7231799291609604079624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8265082710607389065360) (lf 7969885243834116915238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 794689) (lf 1026937269984591912)))) (node (node (node (node (lf 1204359) (lf 1117018059967332392) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 972852292208558088) (lf 7449468967) (lf 7449468967)) (node (lf 186922882998354) (lf 7305766433879904206896) (lf 186922882998354) (lf 186922882998354)) (lf 3244303)) (node (node (lf 7527046286980976582794) (lf 100064014762038) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1392794) (lf 8191327221019652587528) (lf 1392794) (lf 1392794)) (lf 136904298930377) (lf 3440993)) (node (node (lf 5972959255) (lf 1117002666804592712) (lf 5972959255) (lf 5972959255)) (node (lf 56630151028807) (lf 7969786155846221561878) (lf 56630151028807) (lf 56630151028807)) (lf 15369789635) (lf 1035933476472012864)) (node (node (lf 125905692565667) (lf 9150612004428334268512) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301381) (lf 6494001601647080685604) (lf 121510062301381) (lf 121510062301381)) (lf 1657386792661942320) (lf 8486529180390187106332))) (node (node (node (lf 9463472261) (lf 864785694911365164) (lf 9463472261) (lf 9463472261)) (node (lf 91880723694654925561987088) (lf 7010510420318724866056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 8781505964177399201848) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 1695919) (lf 954868682575216704) (lf 1695919) (lf 1695919)) (node (lf 35737953509409) (lf 7010510422517748121612) (lf 35737953509409) (lf 35737953509409)) (lf 999920078253801626) (lf 3285391)) (node (node (lf 10537361555) (lf 963886876006727764) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 8781532967083465801750) (lf 1646665) (lf 1646665)) (lf 1062975421309026468) (lf 963886877550231636)) (node (node (lf 1035923583015338118) (lf 1117019159479009382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 7969885242734605287460) (lf 6375989319) (lf 6375989319)) (lf 7986798647) (lf 963870381587218472))) (node (node (node (lf 1237127) (lf 864791191529979958) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 7453277314084833198088) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 8191327247407931654200) (lf 135804653068487) (lf 135804653068487)) (lf 3162439)) (node (node (lf 11879456905) (lf 1116998268758130752) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 7969849200743446724620) (lf 15235326147) (lf 15235326147)) (lf 69825364451415) (lf 109960223064075)) (node (node (lf 6375612447) (lf 1117009263874359380) (lf 6375612447) (lf 6375612447)) (node (lf 110514274869385) (lf 891802890870751264) (lf 110514274869385) (lf 110514274869385)) (lf 16711999717) (lf 1117019160485757030)) (node (node (lf 10994466657705893576714) (lf 7305541231908302716936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843418185) (lf 7674674288259443916838) (lf 62127843418185) (lf 62127843418185)) (lf 1933532) (lf 1008916274136809512))) (node (node (node (lf 1269899) (lf 963870384271835190) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 7969849198544423469064) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 8191327255104513048646) (lf 6510288981) (lf 6510288981)) (lf 3391829)) (node (node (lf 116558702723204) (lf 9150548940839411433544) (lf 116558702723204) (lf 116558702723204)) (node (lf 117111478853827) (lf 999881586956828694) (lf 117111478853827) (lf 117111478853827)) (lf 53332689952801) (lf 9329049640)) (node (node (lf 1335331) (lf 117655261233238) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 999900278654697504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130307430383788) (lf 8264916049926136627228)) (node (node (lf 130303739125925) (lf 8191029983444245594120) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 8781623047872106397734) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 116556688949288)))) (node (node (node (node (lf 1335435) (lf 126452293746728) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 6272631650169745866760) (lf 16040468655) (lf 16040468655)) (node (lf 14564368595) (lf 7674728336952530599984) (lf 14564368595) (lf 14564368595)) (lf 3227927)) (node (node (lf 1187979) (lf 8265042170506912530496) (lf 1187979) (lf 1187979)) (node (lf 12953575607) (lf 6493929530858903093260) (lf 12953575607) (lf 12953575607)) (lf 1117015867454554312) (lf 3424613)) (node (node (lf 3825475593) (lf 1117002667207360584) (lf 3825475593) (lf 3825475593)) (node (lf 98531217821735768226848774) (lf 7674674279463350894614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1035953273856082082) (lf 105562176995392)) (node (node (lf 125905692565637) (lf 1035951068054077536) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 7969759141945038684196) (lf 130305886822541) (lf 130305886822541)) (lf 2023635) (lf 85770363600924))) (node (node (node (lf 1155205) (lf 918828890439909420) (lf 1155205) (lf 1155205)) (node (lf 864788446912544912) (lf 7674593206973476683784) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110882003) (lf 7969876246530466807864) (lf 122610110882003) (lf 122610110882003)) (lf 3195179)) (node (node (lf 2214731789) (lf 981890280339488832) (lf 2214731789) (lf 2214731789)) (node (lf 12953567408) (lf 7969759128750899150860) (lf 12953567408) (lf 12953567408)) (lf 14832853205) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 981901274516242516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933703852103) (lf 7969903249436533407766) (lf 48933703852103) (lf 48933703852103)) (lf 13208400242012121219142) (lf 117656804786262)) (node (node (lf 26940786663461) (lf 1117019159881777254) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 6494019617145101828134) (lf 14027448519) (lf 14027448519)) (lf 16712130743) (lf 900825483422728232))) (node (node (node (lf 4899086345) (lf 900819988549009462) (lf 4899086345) (lf 4899086345)) (node (lf 105015777091735) (lf 8781442887394336833544) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 7969876249829001691198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408201)) (node (node (lf 1812127763) (lf 918844282260521032) (lf 1812127763) (lf 1812127763)) (node (lf 14161633475) (lf 8191327223218675843084) (lf 14161633475) (lf 14161633475)) (lf 123710025195735) (lf 85770967695388)) (node (node (lf 4228112407) (lf 1117009264277127252) (lf 4228112407) (lf 4228112407)) (node (lf 13490512009) (lf 891803990382395424) (lf 13490512009) (lf 13490512009)) (lf 136354878750920) (lf 136347495825419)) (node (node (lf 11745452195) (lf 8190984947447971807240) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461298487312) (lf 7231979452087373643814) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1040497) (lf 1117002666804314152))) (node (node (node (lf 42334217805837) (lf 1008906379606097974) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023593) (lf 7969876220142187741192) (lf 66524816023593) (lf 66524816023593)) (lf 6510288969) (lf 3539285)) (node (node (lf 5838725143) (lf 981894677446475848) (lf 5838725143) (lf 5838725143)) (node (lf 117111747322053) (lf 7010501420816051503126) (lf 117111747322053) (lf 117111747322053)) (lf 123710025212113) (lf 8456044555)) (node (node (lf 6644097059) (lf 117656200806486) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 891820483057057824) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826572574823) (lf 7527172387765978988572)) (node (node (lf 130303739076749) (lf 6493947543058389352456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7305739408983605051434) (lf 14430150867) (lf 14430150867)) (lf 3514795) (lf 1117010363385823272))))) (node (node (node (node (node (lf 548875) (lf 123152416636968) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 747672307484590088) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 7305739412282139934768) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 95118293082253) (lf 1026920779055136822) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184567) (lf 8191246156226359771144) (lf 136902151184567) (lf 136902151184567)) (lf 136903762043093) (lf 3440987)) (node (node (lf 819742003734659206) (lf 1008916276150272072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412670172896167502018) (lf 7305658333195195957270) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 123709958095056) (lf 1008906381149601846)) (node (node (lf 15235080355) (lf 1035947769519194202) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 936857579513495584) (lf 44535388921925) (lf 44535388921925)) (lf 69826438291503) (lf 8412616103305648078876))) (node (node (node (lf 7158066364012550996100) (lf 8456634408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 7453223270889304653832) (lf 16040452263) (lf 16040452263)) (node (lf 14564368581) (lf 8191327243009885143088) (lf 14564368581) (lf 14564368581)) (lf 3277083)) (node (node (lf 1433739) (lf 918839884616663104) (lf 1433739) (lf 1433739)) (node (lf 12819292335) (lf 7969669056758351577100) (lf 12819292335) (lf 12819292335)) (lf 1558295504352788506) (lf 3408231)) (node (node (lf 1261056277933637640) (lf 1035940071998275660) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 127008023044291) (lf 7305766419586253045782) (lf 127008023044291) (lf 127008023044291)) (lf 195719848296484) (lf 1008916274136809479)) (node (node (lf 56628540153895) (lf 123153758945376) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 7010591500505180471332) (lf 1695823) (lf 1695823)) (lf 8121147495) (lf 1026915279751708712))) (node (node (node (lf 13221798021) (lf 1035922479812231212) (lf 13221798021) (lf 13221798021)) (node (lf 3691405331) (lf 6789167505832317108232) (lf 3691405331) (lf 3691405331)) (node (lf 122610110881943) (lf 8191246182614638837816) (lf 122610110881943) (lf 122610110881943)) (lf 3359031)) (node (node (lf 5435957257) (lf 9150611986836148224064) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 7010591487311040937996) (lf 5033730115) (lf 5033730115)) (lf 15101304989) (lf 3506553)) (node (node (lf 10537361549) (lf 9150593983432754987092) (lf 10537361549) (lf 10537361549)) (node (lf 48933166948361) (lf 747682203089240090) (lf 48933166948361) (lf 48933166948361)) (lf 16577847527) (lf 123154362925152)) (node (node (lf 31338833174537) (lf 5534653800828964536328) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714443) (lf 7969786164642314584102) (lf 16040714443) (lf 16040714443)) (lf 2039929) (lf 105560632983592))) (node (node (node (lf 109960357789828) (lf 9150503894947532996662) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107989974287310998) (lf 7674674271766769500168) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53332287348821) (lf 8191246189211708604484) (lf 53332287348821) (lf 53332287348821)) (lf 3342667)) (node (node (lf 14161207443) (lf 954873079682203720) (lf 14161207443) (lf 14161207443)) (node (lf 55530505183301) (lf 792716001010778134) (lf 55530505183301) (lf 55530505183301)) (lf 1008928926708973774) (lf 109960491499560)) (node (node (lf 12819095703) (lf 1008923971389489238) (lf 12819095703) (lf 12819095703)) (node (lf 14564335817) (lf 891809487940616224) (lf 14564335817) (lf 14564335817)) (lf 61030076604459) (lf 136348502573176)) (node (node (lf 24741897609229) (lf 6493929528659879837704) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 7674728331454972461094) (lf 123709085556881) (lf 123709085556881)) (lf 991297) (lf 112157702848552)))) (node (node (node (node (lf 1204357) (lf 1035953265466703912) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 882780298318970888) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 8191183127821809025072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326221)) (node (node (lf 6346382602072256233604) (lf 100063075188790) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1556650) (lf 7969930263337716285448) (lf 1556650) (lf 1556650)) (lf 123709622493385) (lf 3277151)) (node (node (lf 7896026205551422750854) (lf 1035937872975020104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 6789194535126662774806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181475939) (lf 100064618856502)) (node (node (lf 55528357437477) (lf 119855224062042) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323595) (lf 999917870841004064) (lf 130306155323595) (lf 130306155323595)) (lf 131407076245678) (lf 7896161312436369653788))) (node (node (node (lf 2483134469) (lf 819749698637578284) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672361) (lf 6272640657369000624136) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 7674701319752812838968) (lf 52232775721031) (lf 52232775721031)) (lf 3211559)) (node (node (lf 1695879) (lf 8412670166292385923136) (lf 1695879) (lf 1695879)) (node (lf 35738356228145) (lf 7010501415318493364236) (lf 35738356228145) (lf 35738356228145)) (lf 122610245001371) (lf 3391851)) (node (node (lf 85232590831888008332066826) (lf 1117004866230616140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466154191170060422) (lf 7674728322658879438870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676933) (lf 109960223391816)) (node (node (lf 127005338427555) (lf 1117018059967430756) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 7969849213937586257956) (lf 7449747535) (lf 7449747535)) (lf 8523800663) (lf 94566456066088))) (node (node (node (lf 319495) (lf 94566456623148) (lf 319495) (lf 319495)) (node (lf 34638441930791) (lf 6789194527430081380360) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 7969930289725995352120) (lf 122609976631495) (lf 122609976631495)) (lf 3178821)) (node (node (lf 9731940489) (lf 105560633327680) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 7231979437793722482700) (lf 13356277955) (lf 13356277955)) (lf 53332690034775) (lf 3383707)) (node (node (lf 2214846491) (lf 1035944470044786772) (lf 2214846491) (lf 2214846491)) (node (lf 12101460473106039078920) (lf 747687700647411744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16577781927) (lf 126453166194790)) (node (node (lf 31339370061833) (lf 6493884492663606050824) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 7231952430489609371686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16711884985) (lf 954873077803057192))) (node (node (node (lf 352267) (lf 8265105215404137693238) (lf 352267) (lf 352267)) (node (lf 35737953558569) (lf 7231979435594699227144) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 7969930297422576746566) (lf 5973401673) (lf 5973401673)) (lf 3260753)) (node (node (lf 1286277) (lf 8265105225299742343240) (lf 1286277) (lf 1286277)) (node (lf 97926090784102505085681668) (lf 891795194289324054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1004422578034032798) (lf 123151745089547)) (node (node (lf 6509830173) (lf 1035945569153761366) (lf 6509830173) (lf 6509830173)) (node (lf 7969930299079227113608) (lf 891813885987192864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676941) (lf 1008892084880736284)) (node (node (lf 97318390292645) (lf 7305586267904576503816) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 8781559997477323096102) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195139) (lf 116555346772008)))) (node (node (node (node (lf 1335431) (lf 125352782102568) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 999873890375434248) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647172) (lf 7674701315354766327856) (lf 186922681647172) (lf 186922681647172)) (lf 3260687)) (node (node (lf 7527046286980775231620) (lf 1116992771602710582) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564735) (lf 8781623031379431981064) (lf 1564735) (lf 1564735)) (lf 1008925627905638600) (lf 3514795)) (node (node (lf 3825393673) (lf 109959619362888) (lf 3825393673) (lf 3825393673)) (node (lf 56630687899719) (lf 7010591492808599076886) (lf 56630687899719) (lf 56630687899719)) (lf 15369789603) (lf 105562176880704)) (node (node (lf 15369281699) (lf 1026943868799320160) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323589) (lf 6789149506826970382372) (lf 130306155323589) (lf 130306155323589)) (lf 811091) (lf 1035913683719208988))) (node (node (node (lf 1122437) (lf 900814490990870572) (lf 1122437) (lf 1122437)) (node (lf 91882494582086001678942224) (lf 7231871349203642138632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 7305793459875714990136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 7600842271574581133446) (lf 963875880890449984) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691389105) (lf 7453232280287582666764) (lf 106115691389105) (lf 106115691389105)) (lf 990912328639266970) (lf 3457393)) (node (node (lf 14698127515) (lf 9150548947436481200212) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 1892455) (lf 1008922873824018516)) (node (node (lf 1035927981061849222) (lf 126452293779558) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 7969930278730879074340) (lf 7449731143) (lf 7449731143)) (lf 7986667575) (lf 100063074762792))) (node (node (node (lf 1368199) (lf 9150449851752004452406) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 7674638242969750470664) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8781623057767711047736) (lf 122609976533143) (lf 122609976533143)) (lf 3211591)) (node (node (lf 14026940553) (lf 105561572900928) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 7969876222341210996748) (lf 13624729795) (lf 13624729795)) (lf 105784551419033653416149022) (lf 126452897726475)) (node (node (lf 2080595991) (lf 116556689129556) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013063) (lf 972867685371379744) (lf 119311039013063) (lf 119311039013063)) (lf 15504023753) (lf 126452293746699)) (node (node (lf 90068884478223274941366282) (lf 7453115184498247565320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 7969822193439333613606) (lf 62128917192777) (lf 62128917192777)) (lf 8523735135) (lf 1026930672914726952))) (node (node (node (lf 1400971) (lf 981884782781349942) (lf 1400971) (lf 1400971)) (node (lf 66524279136297) (lf 7305793433487435923464) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 8781623070961850581072) (lf 5973385289) (lf 5973385289)) (lf 3424597)) (node (node (lf 3691175955) (lf 963880279876485192) (lf 3691175955) (lf 3691175955)) (node (lf 125907571876035) (lf 1071939182068498454) (lf 125907571876035) (lf 125907571876035)) (lf 53332287299617) (lf 136348502523944)) (node (node (lf 2617548835) (lf 1117010363385987158) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1071957873766367264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999) (lf 819740901605031964)) (node (node (lf 130303739125901) (lf 8781325793804024987656) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 6789194546121779052586) (lf 5839167571) (lf 5839167571)) (lf 3350935) (lf 981902372551442472)))) (node (node (node (node (lf 1597579) (lf 7517061160) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 6493992579054663139336) (lf 11745452199) (lf 11745452199)) (node (lf 14832804051) (lf 7969876242132420296752) (lf 14832804051) (lf 14832804051)) (lf 3424537)) (node (node (lf 1187975) (lf 8412616123096857378880) (lf 1187975) (lf 1187975)) (node (lf 12953575599) (lf 6789077436038792790028) (lf 12953575599) (lf 12953575599)) (lf 1794139) (lf 3457381)) (node (node (lf 5972959241) (lf 9150548943038434689100) (lf 5972959241) (lf 5972959241)) (node (lf 98531217821735768159698950) (lf 7969822184643240591382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1876069) (lf 105561572507659)) (node (node (lf 15369281669) (lf 123152819372128) (lf 15369281669) (lf 15369281669)) (node (lf 8117504253868195217548) (lf 6789194542823244169252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795) (lf 1116978477951549468))) (node (node (node (lf 11074117765) (lf 954857687458938924) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 7969741112153366380552) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311441748167) (lf 8781532985775163473976) (lf 119311441748167) (lf 119311441748167)) (lf 3457325)) (node (node (lf 3288473613) (lf 8486511185782886891584) (lf 3288473613) (lf 3288473613)) (node (lf 106115624272048) (lf 7010555458514021908492) (lf 106115624272048) (lf 106115624272048)) (lf 14832853197) (lf 3375481)) (node (node (lf 1286173) (lf 9150566961834990714964) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 7969930271034297679894) (lf 44535120453641) (lf 44535120453641)) (lf 13208400242012121219110) (lf 1117010364392734806)) (node (node (lf 31338833174565) (lf 136347495825514) (lf 31338833174565) (lf 31338833174565)) (node (lf 14966989007) (lf 6789167522324991524902) (lf 14966989007) (lf 14966989007)) (lf 16577781975) (lf 918839882200645672))) (node (node (node (lf 4899282953) (lf 9150485880549023481910) (lf 4899282953) (lf 4899282953)) (node (lf 101717107859607) (lf 7010591485112017682440) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 7969885257028256448574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457353)) (node (node (lf 1237139) (lf 918844283602698312) (lf 1237139) (lf 1237139)) (node (lf 15235375299) (lf 693636808134836246) (lf 15235375299) (lf 15235375299)) (lf 123710025195727) (lf 94567328481320)) (node (node (lf 6375596055) (lf 981902373625217110) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 972868784883023904) (lf 14027399365) (lf 14027399365)) (lf 16644882660) (lf 136348770959472)) (node (node (lf 783720904639398026) (lf 8781280757807751200776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298454544) (lf 7305766428382346068006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040481) (lf 109959619084328))) (node (node (node (lf 80999653353768227677749252) (lf 9150593966940080570422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120705081) (lf 8191237149027105013768) (lf 8120705081) (lf 8120705081)) (lf 8120967257) (lf 3359063)) (node (node (lf 5838921751) (lf 981894678385999944) (lf 5838921751) (lf 5838921751)) (node (lf 125908377215173) (lf 7305649325995941199894) (lf 125908377215173) (lf 125908377215173)) (lf 123710025179345) (lf 900814492802809900)) (node (node (lf 11208532131) (lf 1117010363788755030) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 936856480001851424) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856897071) (lf 7822320292945868685340)) (node (node (lf 792728653582860428) (lf 6789095448238279049224) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 8781505956480817807402) (lf 14698586323) (lf 14698586323)) (lf 3178761) (lf 117656200593448))))))
set_option maxRecDepth 524288 in
private def p19865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c15b8d469a970b4c1844d49877a0cb26a3c0d9048535161a9832c9a870eb43084d4182d2041a096c159025934fe15080b69a5f086c0b58d2e9a7b12141fe82fc9a7713dc1ec4d39858a0c62676c16700aa33b2696c2d30619098613085a09a4b0f241954d19871a02021ccc3bd0655052e069814b07320242688cca303413416114858e99d30b3c1994ce38c06018218dc2c5063532a633483d88d9f08a41554237846e17ac11a42d385aa0b4c2d046cb82b618420fec1fd0ba91b0e36181088d9300e464e46c38b86099235dc06b1a591ae605e8ce88d6b016465446b387623492356c0c71a311aae1d68d048d530ecc671469d87563442030c04b00c104b6036812c8353013c0d4408380d6020a097c06d025d04c603681308637014418d407f80d601fa1bbc07106ed0c660288318863f014418f431d80a20c720d6c04f035906ae02781aa86eb01c41ba408180d60202042c06b01091a5e36186a88d031b0c340461f8d86187a331c6c30d39184636486108c9b1b2433146418c9a190231dc64d0c75188e32686228cf71a5c33d46618d2e1982315c6970c551a9635c86b28d3f1ae4355465f8d72197a349c6b90d3d166636785988d231b3c356468f8d9e1a92325c64b0d2519c632586708c5b1a4431646518d6a1a3a2f7c6cb0bdd17d636586508b331aec2cc400b8bea002a2f8c5f1001517be2f7800a99eb015c67a4ccd8b7633321f9c07707e50dee03c837a812f01cc04b409380e6024a0d9c05703650df603c837c870301e41c041b780ae06da0dac057036906e602b81b883bf01dc0ef432d80b20cb2083c055020d043602a810c821f0154087406980a601a2048c0730121023e039808e812b01cc04a410b80aa042a084c05502110196029806481d301d4074413d80ea04f2197c059065d0cc602c8330865701641954ca185ae32820ddc057037533b61148cec8c7f1ae431f46438ade175231ec6430c790cce02c83329a6f070c0e38a548ccf192c3334ce180d602fc0f4802f00fd152e0298ce0844f05fc11380570a9534d60bf81a09a670c9422f45918446164230bc3c90aa5026e30b809a99bb00d40298cdc9a63178c4c74d2f81b20efc05b4d2d99ce020a695c05519c134a610e82429a4f164c1ed454b8a9606d2692c04b00e233946874d238c4a195a690c33507e1347e32b86658d96199268ec077042e02da1bfc07906fd0e0e03c83829a37206c40f8583104d34661a283d89a2f029405a82409a2b0efc2774d13814a090a687c3a900960b246874d118096343e19f831a9a1b088c2c6461b8c36026a685c4270939342605080b10481323627a8c8c8c23184404d4d07816602c42c64d0589ea0f7a324c6b50c91340e05080b10485184e005809b0c2617ba35ec0df0d79340605a83f08d7b01540b484470211194e35e865299ff0d84184465b8c96196a673cce70135323604d83df191a184267ec5db1361335e06f805519ad33ee1fd84cf0949336602b8cd883ab01bc0ea4cf380a633ca67cc0d103f2090267bc6710c96183a469c5dd11a533ae03980d103f233aa2fbc5f70ce133d610c81b280c7014c01b806301aa0af2677c0a10156338266cc21919b11b3667789c28c33186404d46758d9a19d2679c0d519c133c62f589c099df178c4e04ced878202da657c2290b19075e0eb809b0c2618f2656c039195d0dae02980d706d601a2318c6bd0c61180e35e86028c6b015431a425d80aa059c12e86348c3b014c01b8cac8203013404d861d0201182e365860a99d700fc0474ce9829e050404d808119cf1844364860899cb196c2fbc09b0bee186a30ac6150135196635e865899c70b2421a831e8c871b2c3214ce1806e018a30ec61d0d7a1852313c6b50c4d337e0218cb08c4b1b2c31246558d921952309c6cb0c25337606780628c6b037c08345f38be618d2357c6cd0d5d0d8e1b180668f5b1eb42ed87ae99b7015c1128cd982fe06ca66bc167020d019e02980668d6f015c112817f036917ee2fd86b699ab334c42885dd1099334e2ed85e3109d33461e4850285fb0bf4667c4c90855333624385d0830f061c2d044378b660c5c21b4ccb8b7a0a1c2e84cc99946009a663c03f0341191e36786468cef0fe420a425b81fe096a314c6290c431b0c33b45fd8bfa1882662c05f08de27ca661c6730d0b1b3c34245f98d02128c2fc86869983131c0a64cbf8ce619fe367867e8113132c044814c997b16dc2368cbb81fe10e21f9c21f03bd0fae1f580a507e532e623483f7082532de0078023061132d60c0829499670a4414a8077030208840ef4cb180a603540314caf80a632b61b6806688c30b5c2304cab80f20f0c16b838299530cb4653c5430a9a1682652c0a9015e009a651c1830b41328602c83c30655327e2cd859f08b9327602980628d171b243454c9b81be03d264cc4c50749325e2b985d4992b15942b08c938b721742648c3d9191f1954646c6c90cd1322e10e858e88c301e41e1837a88b711842ce845a89d313f42ea44e789d202cc2734c89877e13aa643c4070812092c642c19f032e009a641caa1022a2b52640c4cb0ba931fe360869b8d9a1a6a63ec57318f713142ea4c7986e6129a201c3e307d202da074c0e9027909f62008403004d06ee0c2821f037509ce139827d0f6d09be0d3826f03a124861ea83d71241) (ReplayFast.packedGroup 6 0x1062367cbc3163a02b4055809f00aa2dc438186e11c561b8c57982430de6095c5b4859316f61b3c5c847038e062f0c056809f00aa090c71581c5162a04445b44713971e2d0a381ce1f178602b404f805700a62a5451f8e1d0512285438985590486296414287030e2a1b8a70fcbc3163a387c02c8053152a0cfc63a4e3180b2015419f8e21967204445c44e1b8ab6385e37283d70de52f0e5e186ed08da385c2dd86ea97872f0c5e4c2891c352f0e5e48bc3038a047c08c8e2096e316f41428b709c43027c056805504862b9a5e1cbc917862c7402c805500a638cc1428e3113de278419e84f70e2615647104e3380a638745354e31813e2f2405680531c3604541248a05037a090c5044bc980ae01540298bc913ca04545034bc980ae015408c811f15c92f0e056809f00ae014c1368e1d178629040e7824317912f0e056809f00a6071c0e1824314b51cb62aa872d1c420f5c3a8c70b034e1d425cccb9903962f0a717c5bb1c4911ce02c805700a60cf41a48a3888cf38bc23384730e4938be39484690e751cb62aa855b0e591c563a882330e2938b60de81c114b12d5e5808a2b02222d5a70bc6ed1c2e11b471286ea9c57015c02a8053147e38a6584811116bd389e713873b08fa1c92713c46d08de1ca2712c05900aa0ff422f4e218e0e069c3a24e178dda11d43744b1d9c2e2c7470fc0af015613b402a80af015601642dd845f080a13aa70bcb1d1c4201545a18e171c3e2e3e0888b8e9c432c7470b8e211c3e015408f8af49c471c1c3a281a70dd9388658e8e170232387e02c805500a62a544fa8433150d385e02a8b1d00b2116c70b46fb8df617743794e1d815e02ac70e4e1b815e02ac02a8e1b1c3e388408c8e1d1641388670f80af0156387462a4e1f9c3602bc0558055022e048c5a18e1d9b4e13b270dc0af015601540298da709da2a54535811b13e92d065a0805500a6285470cc9e10236282a5a0c05500a62d04534811513d12d0602a80530242044c4f94b1d96822c72628c11116e92c762e780af013e0fc458e4b41815e02ac24684ed16811c0e38181a70dc71bb40b986e29683015402985cf06ce31445a081171521385e3a085df0e75385639885df0e511c0e38381730e051c4e39481730e25384e0f7823c9c231bac07f86e0973f07140e08b9e8e5b1c140d3872c9c1f1c1c2f4870a9c1b066c1254e0b802a0034704c56f1c0f175426580f496e3015c02a8268963b01540298e07163a299c0888b709c0f01540298e0713e2044c5094e07823a045c5784e05815e027c1f84cbf87ee35f465f8cbc9c070db40344e018b3e062a6ffc1611bfb112c0844dfb858a0ce418c4def82ee08540d54ce387b2338c3364035806a37ba1b1c03b06c537e6652832c9bef0f2c1964df585a20dea098c4a1026137ce2038df185be16826b2c4bf06f235926f7c0cf00c937b624485031b26100a6f5c3c705be0df2344c6a50d1109ae084826a9bd30ff46f3c5c30b41379601b80669bc7124c17e4de185d2377e28785209bbb131c2834ddb987e29b419d8c489bb328cc5e7833b17a1375e5df8bd30ace2f6a6eac07300ee15c40cd82029797159c5e54dd381fe2a8a6e8c18f0a4d373e2b08aa5891a369a551cdcf154a0e1c5514dcf87120e2c5974dcd81fe2c8457a811d13e9372e12082c09b93122c6d34dc787ca142a6e2c67b08251d962f185db0ec9370e247842a9b8301cc03a8cc09a6716fc6994dbf84820af26dec4150cf61b1c2e44dbb86e615a26dcc373094536de23a86769b5f01e403a84bd1b5d096e2db825a9b6b0fdc23584149b6716dc07f846b1b6310e465f84149b5f0ffc25b45418a8216826d6c18f1afd36ae28785229b53029c04e82409b4f16ec2e84ce599ca0c623f0c21f030a06d2173c7ed0fc20b9c3e74da5831216826d1c5a103120a526d0c17f036935161678d449b3f01c41d98610939302fc06489c89b3b13cc27b8a909b3730f41a28c4e9b330f2c1984d978046362413e80f491b3176c2f189ba91ab178c2ed891a8bcf11542f385dd0bc223522f3c9c50bd6236222ac5e30bb6179c46b42db880e115416d85a09b2701546c94d6f880a35ba292c50f0a4936560238d2c8017199c0054d9380b2116a6c8c4a106e9363e03b8221016d36361cd87568c0317bc3004d8b808e009a6c4c5190c7b17042d041d5840e08d431e81d49b0f14d42b78571012d043e0b080e5021d36161e4833086230f0c18842458b7a0a142e8423f848a028c11f4d83853a0a3a697c2c11a5e142a6c0cbd704a22c226bfc50d0a4535f61fb846708291a3e34786989af7130c2154629880a12ca0a1c629028535e61ff82fc9aef08841554d7587fe10aa188c2d706590c1e183801306211d5e06980928ea71d5c2ee87528b2f19d434d85210b2e104a6b9c3010a6935c62608d6f826e12ca6b6c5f50cd535ae28b8515004d35a60c081de8adb143c2b644a787f2129a560c4bf096d0d461678351065502ee06380bb018a2b02611c0bf071600c435d4c1b983e308c1a38c1a983f0cec1a08c1e9acf00d40484d6589ca10142584d638ae60e8a6b0c4ad01d1357e05280a30b1935760b081069ab7101425d84dd0961349616784571a49356612080b507dd0da61b480689aaf03641204d558a3a16826a9c4c90ba9354616d82d90b41353e1cb85d49a9b)) (q (ReplayFast.packedGroup 6 0x173c055861914b502ae02a805313ea054406480af013e0fbc02980ab14fe17541c2805300ae29041048059150e02b40248017071e15cc1cd8a8d03be27741d88a4d006203ee0f286ba8157109c055400b88e60cd40298019001a03ec0058a91066e1a5453f400b813211cc07d833509f6002c19b80530032003433081010d2a2982330c05700a600640068695146d02ae0558660820304042ea809f00a6003405585cf0aca15bc2b885310126288c01789d28203015402985d5015627b450781510196173c1d5805300920404524806f041e18443048565015e027c0298019001a15bc2b8853101260df451189d314f2079c1c48082820302b400b81df0ae21592055c4271785002e04c84fb0baa11cc0298a670b9e0cd42cc80fb08e6014c04c8a670202109c53d848300aa27c402b8a3d015e027c00c800d0156127c0788249012228a44ec803302ee002c1be8a88801701ac162804907620e2c399837501f2002a36dca8907162762055c47300a602645338101090602bc05584ee8203173c27d833509321754222843d020103ee029847300b22a1c00c801501f61b6c20e843d081d1b6e07d847300a6016404c8a87066a014c02c8a630b9e13ec05780ab09de11142ea81018b4214a42b240fb88e6014c02c8a630b9e026454384dd0202014c239805900aa27bc5318099150e28442e784dd066a126427d80ff0dba1c3407d871b02da03c436d40fb8baa03ec14e82bc8dbb014c239805900aa27bc5318099150e28442e784dd01fe0cd424c85db0e1e03c414186dd02da1c72239c0990de611ca1c7c0af013e0e3c1f746f386760d1402c80550dda13fc59d811117151bb602c8055166e1ba60888b8688e711cc04c46bf96fa0cfc5bf4695884e382a30fc3ef0b3315bc2b24473866a006400a800d08e6109c1868e09061113e62b78c8088e7016402a8473067e1bcc596447388e611ee597811116fd11ce27f8b3302222e0a04cc09901ee096612c87488597027c69042558492095416542cd80b2015c5f6847317d50b2e5da8349176509662f1874684ab0704376417d815e027c1f7417b82fa05ec2cc410188f61cfa004c53b042a185432c831f00120b34165810104b209542e485990d7d11ee2ed8740813313c423d86e90132014c02c84f1066a3814541409989f21ba423d8099066a02bc04f805307e2092451444f98dd211ec19a80af013e014c1f88a66813311ec374809908fa13e434a861f02511bde26486608da7167c2cd845e81330cd4057809f08f60fc404c4661802a003470345ef8cc21b1a04cc6e900a6026423e8a8e8133014c3748a91066a03dc6858a7b093a0b1401984250bde026452b861981f617522f9c5650ac6144c29a40fb815a027c2b285710481026602a805313e2054402b8a3d02ee06f4064809901f517be029806b00da2764501816f028e1b4a07dc209009218642f980fb0351026602b8053147a082402a89f1015e02ac0248099062a0ec40d58a890c5e17bc06e8a03095e13aa23dc6e9066a03dc02a847b1a161bdc19d8751163b38140888b2e8d7301b435c475181ee342c395c0af013e0fc45bf46f7815e027c02c86f707e22e1a37bc0af013e016402a83f102222cda23dc5e508f60d0439586e9066a03dc057809f00ae0fc45f88249176e070437b4743967e04445c6447b81ee1d0c23d85df0ecd1d0e3748335015e027c02c83f118dd1cde2df8e248e5b05445a3472b8dd20cd423e872b1c0a313a395c33501ee016424e84271c0a1c52394cb1902222db238acc430e0f0cec61d46f382222df2374c3d701ee1ba2378c2c906e91ba62f2875a8dcb1b6453146e1834e2c0a36cc33f068a30da367c4bf0ba903de5b880f685db17a43b040f78d9e173c58e805900aa03dc17686d9067e0d143708117084e2cb2370c059084e30da36cc6cf01ee124c24385cf0e0a1c9407f8b8f01e21ca402a86d902de2ba2176c6cf01ee124c24382ed0e521c14370872485db1b3c07b84870b9e2c7417683d70e7a1c2c370c0ff0d9e124c2e78b1d00aa014c4f482751c2d0bb6383873b16861bb207bc6cf0b9e2c7402a80530032003438a872d0ea21bcc18680f70e0e1ca439b82ed0e8503de36786f3092e10b400c800d163a1cb418685cf01ee1b9402a80530dc21ba437882ed85d2298412989ec81ef1cb42b0853701ee1c141eb870a81ef0064006830d00b20154029804904ea068c4f48a6114c603dc1d582c5066e0c7436a87210e56195c17685ee9687015402980ff04ea27a23a8c7150d9e2d0c24b86f38ab2388c2f487510de52d0e58e87150e5a1b3c2e78019001a12341868b431c2903ee07d80f70c252d0e02c833f068a2d0c61b472d8e5a386c3764b43960a045c02c8055165a0cfc5c74b058032003470547158d9e173c58e805700aa006400a800d168610b42468bc90e2a383c08b8b0501ea0c245e18c809c1f015c00c800d179e382e1868e0b06111c5602b8055068a1c1470787151605383e0168345018e016402b8055022e09d4583806107560b142ff865506312f2602b805300aa28cc4f28113140d2f0e00c800d0a5e0c325c7c70504ea1b925a1c6cf0b9e015c02a8053168628cc4f28e1104ea383a5a1c6cf00ae173c02a8b43160604745724b4380ae045c38ac11116b51c0e2b885d48d9f2f2436746e38cf6) (q (ReplayFast.packedGroup 6 0x52e01e814a8e5704dc25a471f8e3e289c0e28ba28e3f06f40e08a548e370f2422183508e2b17742f5871e8e1b05fc0d947018922174237bc59d0ba11bce242842a8c731a6c31c46ed82fe06da04ac0d301291bae1e385908dbb0f340b584ea8daf0bac29246bf8b86170419746bb8d2a24442bc89168d2b15f42bd890c8cc30354121461f852a07bc65945f785d60ba43e645f5819e359a2f7c0371935162e2998589830206822aec05f105113ee1ff84b288f7146c0134375858e0e1c1ba44738a9237da1f9c18507e500665cc81c500310fb60b382aa8697162405a858a863f166c2cf8187043206d2166c343071a00c406083ab058a0b346fd86570cb217d433682ef08ea0f62166c343071a00c4060846b08da0bbc6b683d8859701b406e81570c250966235846d08e2251a0d5c0d51c0505f60348067014a004c1954171899a141205ec3f9082502be257813c815701ac0388ab6813f12442b2407f8c1601fa00cc1c11741002e2e485ef0695002605780bd013e0cd41f8817d01560164029800914c6298419b8a66801302ac0be80bd0032002c02c80530b9e0b2c0048a8309ea0962004c0ab02fa00642e783350016133402c8055017a126c24e841d08c616fc16682cb085a06ac232805700a60ed41f68009066e13d451b8a810a761d12004c05700a6012451e8a930a761d143aa86d702e20022166c0af015a163a165c05900a604065078a13066e284205ec0190016040405e817d00a6282a05ec2cb02fa02ac00c800b066a01640298155059a298c53083b5066e0b145338501063e02f423989d0817b183c057809f00a6012403580bd0062186c109820f07de297c52383850102050414689fe863f014c02c8a6300aa27a421a83b5015e02b432d831f0a6e14ec2c78a6c88e71754057809f07360fba166c0190016040626681010baa0cd42e782cc87db015402989ed071f0cdc4f842cd8ba60fb428342cb82fa02ac00c833500b2015c0298a39146628dc19b8a3d0a02173c166417d80b2015c02a817d05962c1c0888b5c859b0fb42ea42cb80320e3c16682cb08cf14042ea42cb815e0b2c166c2cd068a05f4376438f88ce0b34016834502fa02ac0058335015e02b404f805900aa012400b871516360e3c0af83ef18822dbc1c2857307360ecc06181df15962ff410786bb03ca0904603446780320b341a2817d066a173c37683ed815e027c30f439d83d2020a1cac1110d7d0b36055817d00b20e520bec0ab00aa0cec3948019059a05f426283350b9e0c562cc85d4859b0cfc19d80ab066a015458e872a82fb0cd40be833f067602ac02a847a84ab109c18441ab80aa014c0aa815f13c106a62fb83dc81f705dc0d440ab866a2c142138018813302645318347186d02661a0833914c100ce19d8c3c803300cc00a800d01f600cc2e98335003202bc04f86f707d90066019800b099a364c02c8099020202ac00c82cd035631bc5c484f504a906ae19a805900aa119c1a3834918c62cdc21484310e6902ae26681011b260cd402980ab08ce0d0419e842f06721cd42148a7a815713346c9805700aa02ac19f8bf1167e092421a8bb703821baa080c015001a03ee26384c301e9026602c831501320d0419f8c4e813331141a48c428067002c2668505066a38142668d930066026471380ab899a364c02a8053142a2a3c4f984f5086a1cea04cc055067e0d043a14033866a38142668d9300b200647138e3118dd00662668d9300b201540298a11150a36744f784310e75002e19a8099001600cc080833f06760d0405580190a160cd419f833b068202ac05780ad013e18641f740ab88e631b427e8c6a803300cc080800b00320d0419d8335015e02b404f805700aa012400b85d501562cc45f48c1f071e03141048b8107de31a40a883850ae60e6c1d881df15ae03ec600401986820cec19f833500ae01540248019001a2fc46358c4f167e30942ea8249018a07142978bc3176e0c2c27d802b070a15cc1ce8adb03d219840d541018132002c019805900aa04042ae834902322cda2aec059066a31bc1a2855d18c90406019800b00aa01640808e20815702bc04f80aa820300cc1a3805902020e561ca8b7c8c33325c120439580b201540888b2c81f700a407d4101813e0cd405783ef0132002c019810109fa353a080c335015e027c02c8c75068e0d246338c71072a0402019c00b01320cd402c8053006618645428a830686157453b461980a60cd430c8a8f066e157453e466181fa1c0230cc053066a0cf419c8a7b0abb142c239c019001a10a42628308862b01640298a6314d20cf4533403380162d04019809f066a02bc1f740338132002c2398619006506ae104817703d21aec04183150c1a18c40d5403384920e1427e8335015a027c02c805500a6012400b8695150a27cc50a8a2b14fa054401985d5071e15cc1cd8a8b0482077c4ed83b114b2198405e855d0d751a5602c805500a61a544f7811514211a5602a8053067227b408a8a0e8cc3015c0298209040e28ba30cc3970132002c27484728abb07940f48a1c89f71cdc717855c88e70cd402c8053152a2a1c19e8339152229fc2398395803200341ca8429061111ce0298059150e2a5419c8a7f067a2a4419a80af013e04062ea80ab872e0fba005c099066a014c239800b09fe14045358a1700a6) (ReplayFast.packedGroup 6 0x262c49d8989130a0ba418b850d0afa165c353853c917722ec47e85dd12ca2fc447f48fd92c22fc447e4b87892a371a1c9c4b50726262c2ee898892830a2415d82c1053e355c1208ddd127b02942774393917624f44b083f7072524f62ee896507ee0a242e88b87092a23fa45dc93d0bba25021c9c2890ba212546ef82e911f9022609b8291053e0a84044426b872609ac15382a901120de21c9c4b5098e17541c9837986f21cae2f085eb131d0de645e85dd1175022668584b5026e08840448017016e0de426f872a960b12d42638df895af0fe41fd893693bb0f9c1f080b68d131a2463c49a98302331a272c5bf0b4211ee28c847a8983300401344b7804a06821f9cd0b026e32cc110829507e604dc14a8189004a0a4415084c10e76101427284b7197e02241be44b5896a26a425a8ad692db04d44b646d785d61b8c36b4983880e36224b6cd83053a0a0c1f98bfd0b86338a4b4c64d0c11252663f8daa8c7716dc31d49118516092a25ac4b518ea244425a8c750bbe17a44d844b581e212d23aac8810bba21f2340ccfb12d912d64868c7514aa12d44868c751ada05246fc463b81fe18ea25ac681096a260c2738755121a2e841448da304960634160894919be17744b489dd10f912d63aa8681121a04dc25a80890b3a167c685829119660a5411082a103a60fcc65f83790e560f241e68553142635c43588621160a35846da8cfb8bba25a2340c0f1121a31d452a890d17420a246b68da3049604ac09b818d0582139c66f868095272a2436b46818bd2177c5498cfb131d18ee34084a484df1a8c31d826e8a4b2a24292409b8136194426b4bfd97fa09925c3c2e908ee2e624a4c96d12922e1c6da4b3b86e62cea09ac021026935864a48db512d9284e5098d61134d29562dd828901e235b41258aa5026e051c077814905820aec2ea821b1aae06842ba8241004a02941868a55073d368e087810b0042088267dcda3099e33ec34386211afa37344364da3927236dc5c3cb870cf10dc61b8839e9ae3143c2b54ac19b46088225ac137158235c41bc8c1f09d90e4e26081371ace307c25a8393029938162278b429c0714442da85790a7f069c29f46818d0210e2253c4a71bff1a242b44ddf882e2a246ef4df98aea17526d2c221052a00846d24df79aa20cca6d2c025081e36926f9c2eb017a3716544852698eb371463a89a89be3119420a4983930626062ee89809adb0a246b64595845e16526e2c5e90bca177c4e28c7598ea24326e1c47d08da23826d9c47708d623ba6cec0a509d9366e23e88e89b27101c6424d77878a0dfa6b7c3bb06fd35b6659824a98eb0a241258cb30a6205242ea40ad9a16009c63a80ad05560a3a65ec3fb099e32f26b3c2951aee0a426b0c579133935761e2837c8c4f060463645f18c4e17c26a7c011004a0c22690c5130c79346623a8477120932fe00b818b03ba02da65cc4d3197d31d665c8c749a1701d400e822099e316942d585a71119338e5bf829d026604241314cb9815a077a149c07500ee0a4a63ac027026b04d41104c7188e212044774b3396660e8a636c21703bd31a6168837c98cf145c2898df8984b0ff4243842a983f05ac1484b3b87f62cea135c5bd051e0a441f98133026a09aa340c6810d0d303e01e808e9817133c43a4c018b82146c2d04bfd87e60a3a110c295052208840ef46398b7e16820e8c63903a12fc61fb8bc985d237846e286a092c70fdc4b149978bca265a46ec2eb05d223725dbc2eb0b2d2e665cc86790825210e41780ff10851b8e37186a09743360c14e85bd050e2e825dac5bd050e0992290c2eb0a411c860048720974717041344ba187e60992094c67d0c4604a2092c0ff0cfa188c0924b9f8b7e0c9422c4b878a1e2e1a5ccc6931bbd2e3e01f80968baf175c2b44b8b85ba37c25c3c6930a4508f606c823c970726cc2ef899496ff0a741484b7d8776140a5b1c0d301212d761dd837c968f0b5c1e1837c968716e42a94b418b7e154a59dc4d509452cce1c183bb07491f5605982aa8e7b1d843a384d30e7917b63ea85ed0f7925164a285e90bc6251a4a2c9450bca256258ecb070bba176c4ac4b0792b6178c4ae4b05960a17742ef8944960b256c2f4894895b72b5c4d4c9a90bba176c4d249a995ae269c2f189a895af177c2f485e513891d565498754934717744d14a938bbe17a44e04a91880e009a546c417151319ec350459b8b3e166c22c4a8784ce29fe0b080e5027929566f98382949b302c5b184f5181d243e2bd8583121d289e26a8744942715ec2c1899a942315ec2c1894e881310242d04a039b3629a24eec4d51b9922d668e82bc9163277445a85dd116127762f085eb12b524364ee85eb0bda24324eec9dd0bbe177446049dd91ae17a446149c985d232e24c9c5530ab20caa469c8d30bc233c234ac6951225234e46988ce8ecf0f9424a8502833b067429a46cd8d9a17742ed89be8eb71d6c2ee85e30ecd1d6e3b085db0eb524464cb85dd132524364d385e111811d564d185dd133d1d460638ce28d67031c359439d805e0e720adc1c7173d04c60ad81308e93030468c474587ee36ca355c0cb0d551aa602886a88e87130c6e1472b89821caa1bac3a906e91d060b280ae8e7f03946ff40c5818a272239dc4c11add1cde0728d5c863f151418f4735890e38ba399c1651ac1)))) (q (q (ReplayFast.packedGroup 6 0x273450e81e9148935064ef8a5d03d228b269dc5131a75337e66f81db051d337e013813b052106762b883050339193e66f82c0847308e415e4237842a08dc6f745b58caa193a29fc5b50a7d34fe66d824a9a77087c2a944ab888632821c1c2dd09560e0a693c1930ae9347601e80969a331324180842a983f059460f4d0b8096013402889ee897b12f42ea4cfb8976131c09e4ce38986120c022842a998f0f34657423783d202fc3188645046d226e070889a8de70ff43794cc38b3a099265fc2250365322e1de833093e7322c4f98115022629a24f9cc8b13d204844f94cbb9976047c0888b14997732fc4f34b019976047c5804cbf822a296265dca2b022a278a645c11f023a044458f4c898bb6178c3ce4c7f86be142a63cc49f02792b8e0a98ae298eb028405983ee98e33474147478d82d204323c2c17903c607521b4c0d706d11e0e3c6878509a21e0a628c1691911087e0c2821f0365262606f8cef020d0396072898887870f0c16b83328f27010c69a477b8f26230c0b7877a8f2705cc0b68792843b08746898c8a984f0cf469d4c2185a23572606c0df021530060b3810c96fb137c5be84b0874b13241d24bfd8506092a5fcc0cd1a4d2fc60a3813c8dbf01dc03981ff0dbd2ee61d584331bf52e761d882c9063113ee25e84fa8cbb19d432e4b0182222c025c3c25718610bb63a382ed0bbe1d1a5bdcc350a7630aa597ca330a76298a300c60100c11d3620e85a08e8f1d1c2ee874c8ecf13143b348b5811a22d2596c4c5170d2c862b78d72873b02fc1ce4629897618a2582c4bd1ae90e860128d96873f0e842e9839e847308ec11c80b695bb011465b80f48613011418443a380e601e41d14ac388be258c22e4ac1820609a2157c2af18320ad45bd4abd979a070452f462989ba18a2204c5bf08112ac603a80770529295e1fb88ec94ab29545fc8ac303ce2e9252aca5503c607a455e4a55956207945ce4a2197722b740f48c26931700ec033498982c204223a4c0310e912616134826502ce04224abcde712ae364a4b6ca69181a07145eb493d814224f24b2c2250369258e1e4832c8d871b0c131496194ae307419d8c20927f2b5c4b1893e91e303ac642415b91e228840ad8b9692bf11fc63840e784d2039c2d049578b8610224a4c0eb004d251e22688fd88821682478c8fd11e1250623c847f11c524ee5358c51164124d661784f716d5247668c8d9b128d23f60e581bd146523ee6188c0d05662dca157c2af05622da2479c4751b8523c65e0815b149d239e0228d4a90af215c138827b0f71215e42b82750f9122ee07185a0872716941c948b58996358a456c5cf1875226e20684b291330a7c69f4873898e1752425c87308ee212a439c93908de23aa42dc87308ee216a439c8ad08de226242dc46b1135212e23588f6906f20e42ee88368e731ce423b846b11e91fde3fb85e10bba20ca3fbc84f0bd620d239dc8b108ee11ac47985dd11ed1ce649b846f11d117e66b4828e87f72cbc4f6833f16590f762db83fb06e613542fc83dc8d3f117c6a084588d0f16942d588948d07171c2b2463b8146028415544a7898e1412044c2cf065d005e0788089002e104e2e386cc87bb13541ee43f3831e25242e44089802e178c2ed83f3011225b444a4089802e171c58e85e30bb612d41f984c70baa15d4044898f07f2104c13588ba8827131c4be84a7082516c61fb87f68b5f03fc58f45978912140a252c6c10b910fce22a801687bb0fec65d426b8912371a00bc017160904d626e873a817b33dc1ee401784d6005c2f383f3163a10dc25a84c70baa342c3ad80bd07ce0f841cd814d026604d44ee40bd87f212d42638ddd0a16133421e844509122b0409584a50d0e188405e82e90a4b24742ee8918886f165c4c842db8a4a02f200bca55002d04d614f88b5051d005e00b84b5050a3722056c4c70a15005e25a8dc90b76122c26381351a162e1c282850b0ac2138c2d783e7020e0b6c07782490b3e101c0568017197e06bc4ee42db8b42117c16d85431a9109ae582826b086d16be0998c1e886f1b342f38089086e16bc2d885dd12f516c626a8b1d0bba25b420988928b5f02242cbc5dd1319129e2668ddd0a0a0f9424c4437896a25fc4ae899107ee2f2448e83e51bba1334209889716fe04ac2cb8db488270fdc2db80ff1b610e4e2d785b110e50dc614482ba862f1994335426b896a131c135839317422e1c6b6812b062e0dc421b83f9094e0ba420986730d0a129426a85dd12e9129e47888fd10b510de49988fb10d10dc62638b8712ae212c48b83f905d2104c33c86931ba2208a18bc4b504d60e4c6b6812b098e2e1c5d083710bba0c5c1fc8bc912750c5e287893511ce16bc26a83fb094e16e4508894f062e10dc29e869f0d05129e49a83fb174221ac24f8da5025618ea1b8c50f096a131c5c3849f1a161ce41fc89410b7222ec5e487310d762e6417182891ada0aec0958133053e051c25389dd06e1250625a8da50266250239cc4b5174224e439c886d07f60a246b682bb025604cc31d829f099a27746ee493b91e6217447ec4d50c7523ee26a83fb0c750e4e1c988d28b2f330c252439384d612d445883f90726165c45d85e11792228a45dcbc91235165e2f585dd179222921c9c4c7170d09ae25a84c704d602241c985a30b722e1c45d88fb12be) (q (ReplayFast.packedGroup 6 0x154029804908d62dc438280ff0b6e2c7c5818b1b13d2125c0068db505762f0c3398ae9052e2c64323867f02f6030c162802d04b610e412383b502aa18040d2861281ef1cd4397874701ee17a439e472f8e5e124c26187310ba2167463f8d7a8e630a24385472f80121cbc2ee873093c7279c4f281bd13c5287e5028cbb023e04545808a09837a279249bca0915ce04645b4476187560c62394c08d126d1c5e3948a6085db1254176470b8e2e178438b85eb0ec100562ee870a801b0054006887301e9283e0e18a1e93db1ca44f6871d8226283a38bc7170e39308e0e58a3e8e2f177438b45e58bc6179440449978bb6265a604c567181116d61c68031066e0b1418d85b505e12e4627a8d969693213c11688d6961f05446114ae5876e0c722d2c5a90b49020e1d4838907b233dc04149af936617744d742b395ca0ac41598b0e95cb2c5c15a8b1095c7176c4fac5e3125910362d0840b881a102c01342dd85ba362232bc57313e901fe03f865695c30ebc2c983de95bf037c67781088e5b351c05a89b482af122c281414f8e5a053c0ab8ae48e5b1cb4570415d82322e420acc15902ae05440ae8b4882b32b7c0a7815915d52b7e5718ade8d970f1c1be406d80da1b2a6cbc3a90196365c6544c9f814202cc1f848f789a2133c47b496392c6327a711c79f0bba1e6a6bac97b1a3f17744bf406f80de081c30a49b581b20fc24afc42d12be11b44824579936a15e25cec6f11a3e2e726b9c2eb0dc614826b6c95f11ea11f44b54ce39b86154a664cd190b3e2c824b1c9630da522f61fe8d7a8e571cac45e4c6786a614d22d2c5ab0b4a21d2632c3930b6e225a631c3b51ae52df625d8b7c97f30ebc5fc40178a3e005a378c3b10de12a0e1c38d6c94f70eac6ba46cf8ae61b3a4d4c1f31351264e1fe8ce28743007c1d047398b72264a165c04d05951206240873884d713141354a778a2a319a476c8ed11fe134c47c4941808633221d9c3b3070e13d41ba83170d5912a6262850a82cb059407081490951088e1118d68863f0c7c4a08341067a0ce453d431f863e29dc1a38343150529de631834914ed0c7e18f8c648dcb1b946214e21844a06e20b4c48702d1387e50e84b4810f021c06d4d79892635e270ec73308bd386e0d582c09b67037c0844d2f898e34bc15d41d782aa075a637c3250b7e0ff422c40f981fa03e4309453f8a1a14fa57cc4710b5d0c7e18f8c6e95370ffc0218d10936b26d44dc8583137d26d62bd857d136915e64de89c50af2270a4e7c9cf14bd24e65bb8b23022229b2498c5bf08bd1b0e361810691c311e449c4481890211c423c88e091e723cc6d988e308de24c20ebc06f03ad078e57c81e3153524d649a8c309c33117c06f869e9c2f06e4709c225051d384609b8220830f099c1348225030d383e5ad8b03022228ca705c2850495382629785608d130a24125456981fe2c5a185c3730d1215a216ac50d0a4105a61fe842b008a0c2c01182d5059e116422f81691bd2041a703c5db104d37fe2f18def8bba20a26f3c5c715b5377e1b383ea961704dc27747e5822204544ed45f194f60e2453c42e78be20b9c3f24af980f6078c57c81e91615214e13d827510a53736014802f0062288a6e1cd51065536ee008802101e933060708cc085cf0b9c2f882e50fad364607780eb08f517de0228d2c8be317dc173412d80da05e42f8812c86f70eec1bd4d058766364264cc2eb1bbd2a460718a9098d70ef422d4bb58b22341414744c19b1213025b1cd6b033636925acc0e102792d4601e8b62812300f40484b4f9aa20cba502ca05169e28240e08b58969f072c0de8a06940b2d4450281c5169d2bd6010800f034122b64568c6a942f010c5fe49378ae6081223fc4c30a15096612c893708f211fc498493784b224dc4b549f587ca326249bc25908ea24da47ec93b11fa2bd408b8a1691fb047408989f4836b02c40da431f92820d1454242b98b7a332c5da826705720c7c47e80e49b6f15cc1f7417f80ae05fa6d8c4430792368a3e1c9f30f8536962b885349b4705ac276408f81a6023a5f8c0e117e1350e0658d4282ff05fc6b14d9f83de08fa26dc4f509b52dce016834516e536662a48d98895312a409e462d842e384a302c33f16e506460e0817700562dcc0c8862d0c09061e0c381b49b3700e4033431b87560cdc18d4473859e11ca30cc3ef1b36036430c4d9b87de13141f84d9782aa367a6c9c5dd09b132360aa8c8c9b170d641cc4d75866e34e26b9c435063935b61d482c706ed32361d68c8c82a7054c10586109ac70b4c6c54d6182d204226abc36513152dce063806087070f141c145418a8e150257dc55715e715c42f9447386a611ca4a0c94114fa0cfc6354941866e0cec547491d923a12044a04aed84962a6602180f4928711e423f894291f7112421f85a08f871f0c50a8b73022e2bca3e1ce190232048c57441e7814232720f1c7c303ce078c54e47c39532079457d478f855e23ea394c729023a045c576476f852a058c147476d8ede05cc0b7876c8edf1f0c0b6876e8f03355c3c784770f01355e237846b0efd35262888dba9a470ff431c4a438ade132418083a2945f0bfc37944a386e637fc2514a1d8ae632024e7cb6b02222c5a4e6c9cd143a272c0f189ce943b07940f38a1e8d5328bc2b38a4282631aa46918130939b) (ReplayFast.packedGroup 6 0x16e41a5803318ae1fbe487891a8e9f03fc43f4089868e0d0461f808918911b664da82c08b5f1b6419b8a6085cb0fdc4be404991a6012417243658496010c64d40498d9a0a242ac8aa50b5e119466586890ba2156c60686ed0b3a1d3c1b2888f009225d21b2c2890ab22a942d784650d1217442ce8ccb0dda30343f788e508da201c6bd83650f851fbe60687ef08d623923a7c46512de1d3c235846d129a266417e87430986389469385d48b5f0a24552855910d216bc6658c0d06962c7c62b88890afa224407f89789113222407f896e90d30a245528493092a2d8c434899f111e25d44a98cb9138121a624a89088093012440f47ef90d21fbc4998b02927315e461347ef90d21fbc0d3894c922f29a419d8c44922b0ba46e289c885cb234c17289170eb2245423b846f08fa25544bb89a11326158a48bc4650512332c3448da7181a366c3e142e591a61b3448b82e48b5f0a246658da7181a223c2d78974924b14c42b042e585ca267c2ef89c090f714cc68c8d9b07d6280a403c87b1332201c0248966922f0b94484c5e913450b961448dc905ca1a242e885b90696315c46e80330d2b1a5448b48dd851217442dc859d098635ec408ce090ba900ce02180f500460cbc6228de50ac229a4299803285cb0a246e4849116c60b94447895312ea244c1fb80ff082a19f4311812700be207a172c2e506960a246e4849116c6303416081ab11ba2044472c5dd12f1237641188190afa24e2408c9390d76017c4f480ff0bba2242172c2891b9212445b18c0d05ca21a447289330fde017c70d89e885cb155471f88dd124a242440883d500be0b9246ec2890aaa124471f83071b922d8c60688dd058206ac38b4e3f898a12441448555192e2a625b1c2890b7a2bb46dd80e301be2d8c13485a10a8a259232ec50d1ae50b96172834f0cba106271ec7251bd1356e03b8073040518a63148d5b09ba37c2523ca6514da159c5234e3b83b638e614a876f16b138de2b785f29993130c51746d59486332436a8d189c030bfc5704dd591461774452483182de20c2691c5131a45350e0b6877899bf017c5344c719b76092c110819f13ad319601e89d6984f0d2c62b4b8384fa076c70047919642290c66f47798ef205cc3c84ae181da03cc38749978a2631c2066c0cd15c116a62d48c6489b70eb426d472f81961cba390c997170503e602680f885731c143904287850e0ae20b4c5bb02d1054e06481528e8f05546a144db82aa136a397c3ab184d1c3e6ea874685270a4c39741d58e1e092a0bcc17903a938d62ce840c9c6701141874e3187820fba139c5e304e538be2d082d308420c22715ce250e85264e1fe899301da1392713c0e91acd1a7e1f8839e864f008c193869e84b311942858258926703fc4994e2585ea2382703ce070855385619285bf1ad9381e20088e0973f12245cf4df18e6e2d1a36ac0ed08021b526dcc1371acd367613c82810f6d2be613c8af898df300415d4277890a31ba139c2730f8e09dc42a4d978bd61f025cfc40509ba2e7a6c8cb170232297a098c0dd0261363e1fc8db892af255c1254b47968e116a6b6c3fd1c311a7e203869e9ad7010c0134a9984962bd454c4d638162077c150828e91df13744774d618a16345668a85048bf302c415085f8918b17844624d2f81be3582643c197033e321a67ec8bb01e933de13e842a96fb12246ad8b7d06f9338e2f18e0681ef15c407b4cdf8a2a145c4704c8784fa3482153c513060a0a9a642c6d50a2a1c2a63dc4cf133931c628a8962987314442514be7897617525e1c28104fe1f125dbc025002606825b8c28317fa1e4c1324b638506099a58ccdb304d12b3605080a509d518f60508d9c85530ffc2d042a784fa18f205bc2a7055202da1d0c013074123860798acc8c5718ac148447188e22382574c3bd1b852b9e201850a950f0a745438b7e959b03b401344e18976142c28284e108052a7e2f18cfc9523037c1344a8980fa2a7a31cc73d0c71277620384e493af038407a48ef898623ba45ec483117923be241850491ab23b426884d511dd149646a85248eb737043ad84a692bf354435a495796b232ca4a4c1e302322732348c6990d2235c24a0c3fd09c91b6e36d8389070e2b2236dcc39071a2b320f6c1ed0db60e1c1c689d691e3090c0ff489999762da2206c59f19c509be0c78dad045a09ba004c0090819102e004840a8efb00244a0475b801234ba3a3c00916c51cf60048a9088f7002423d44e58012139239ac0091b21130600484c08e6300246b14239801208e2397c00919bd1c960048d6a8e430024638470f801223c2385c00912ad1c1600488988df700244ee43a180120e82370c0091b1d1b560048c848c8f002464340b7801202da201c0090805009e004802684fb002413e462b81ca099a309c2eb0ef918062f488ee894b2edc2524143828619da2f8ca891b690bbe6f8824485db178c48a425b92be35b2123c00901de25220f6c5f113a505ee19d8be6828b0b1417740f78336081202cc56f18f5015e6228bd70a76315a02aca0b14d613d45334053892a332a00ac6a100fa18ac0a2400980121d6c5b880150e1d002600482750df5003603e81ec80131d6c0048731001a37245528e14809303fc370400d801a1cc4176805500a61f0a006c0f70e42002439283f70daa1cc4385805900ae))) (q (ReplayFast.packedGroup 6 0x71c5f9421999b20864120809d190d100658284c9199e10042cc8b328bf31094019849b0b7215542fc41198b8e00cc08c8048884b109412546bb8bc63672212c4250336158234ac6bb0d29109621282c091a7324c2b243a380660fac40384c90746126c67b4425806607ec0cd85650b72174421285d49123275c14a488999c621fe6f7882490cf2f4419f8bd4907329f45478a850b6a276a403c28905811ea667a8cbf05791e9e3d38e2d145607145d247a7978e308c5cd47a3808a33f2371c7a70f521b8c3d14805900a177c40e47ef9916219c6c547df8086328c2d0877d0a2a06822b3c5670386071452345678ace2fdc6048c108acf071c2b3474f92da1d3c0e181c714b11d3e51f81cf178d1b96372874f170e2c7a3a7c253049e2caa372cd8117c512de6038c050676293a107c20f042a084c5ff417b82f61f7a019c033096e1a2436644b780661b3425b82890fde3252176c2ed122512de24c8289049612dc24c828918e212641448a99096f126414481990e9d0c3625b830c8067379401946838046004c07a44818bc6176c44a8af912f900ce01986830b8e1264240887f00b2201c2b185131b762b7457d822101c203d4009803d0b8e17cc2e985630a161414405839916ba1ccc15e85a10a820a342a786e50bb6295441c88890f5d201e1248806911f15346e14889983607145f4833b17d921fe6f38032900f00cc2e3849906ca1f0a3e9c5e310c9189e0f78626854b170413282a50b822c62019c03304da1f4c01b806501aa0b023e9c7d30ac61594289803304da1264403887b981a1f0a434c54d1aa232946e148678a9a354242ec1cf039a071c5ca482d944a28b44e58a1b1452288c29d85b48fa720b43e9483b8bba21723efc83b14791f4e01987cd84da092a1eec7b30fbe1f443e983dd0f99217e46a88ed11ee241a416c03304da0b04019882d0aaa09b454c81990c3f03d4070861e908323ac48588df1be623fa41dca37066e28e22b3cd3714ba159c522482d806609b42b087ef833631c20bdc17b068a0cfc5f2417b82f62faa3cdc9d313b20cdc4ea471d8fb617743ef4707977a2f2c5e246e594962a5c2b38a8a8d771aec3f746a98d5228ea2d7c11304a6281a2aec11702520fea23ec71d07f504a61a2833b166d00d60198119025200d423e837b08ca130c12480f31af610042cf859d160a15746f282830ac6159457d8e371b0e18641cc880b18ea1b942d789cd078234ea372c465068e0d0460d81cb176118666bd859f0b3a37943cd831e8b5f11bc420455d88de1ff21bdc4c3012b16bc2b2403580660464094847d0aba130c6f282830ac6159429b851f0c3209240768ae11c6e042c63a80950dca202c383859d07fe100420e837b006a29541e083991a750f061e084ef0a0900d6420803510591c1e04a85410e0d202e06c8d588e0f1c1c2ee88290f3e25fc44b885101fe08bc03e8a9c8abb00cc08c8de508fa158c2b28513025218642ae854d0f37130c3a6878b99a2370a2aec31f0a260a0c26180590e0603b408580f3083a025c2a086e50f16141c6ae855d0fd2247c433892f00be03fc2bd89f68abb15740f6478b8986009417085071aee12bc11047898bba24ba383c7e9107624bc02f857b1a811b963cd897b104a2134449892b00be01f407f89c68c47017c4e64619898616be29785d488fb04a426185d50aca14c412543018dca16bc3838a66825304a423e846f12d504a61808de5093604a42b185650a2618641f58921151e15762ee855c8c3309245904301893624e42b28de514d215741808c450a92315c2bd805f10490c0619f833b189e30f418083ea8c0315bc6a94129934a1e6c412816f00be285208cc2890252119412286890ba230342ce85b911ba0d2c6f285190f121aec08c45199bca15840cd85331a320fac18f833106e302d43c541298512188c28c81290ba216e41a58c570d761e22094c6230c320a241a587890d7618041b8828902523034591824b05420a7c21285d510161e2c0fd82c0901713b440547899206246c3c4816f121e2dda405cc59066210d621a8c488f1702946e546238922237228cc2890a321a242e8859d10f6325228cc5190c3316e455880890e9917e6144824b0bf22a6c4ab45198512092c21282a3924a1752094c28917fa16f415182a51b422c62044c5190a362382019c03308ca12041228289181a17442dc884b06963794044890f02332c8c08c8a6c811304a40448a6c825315ec508858308d225c2019c78b0a4a00cc3c584990c4604a414186191a3e202c07f885e8c330434600878d0162028405982bd0c32142242fcdff1bca3312405c5dd112d04a63c581290ac9201e57685c1117505f607f87fc806b03fc59e8807198a00d44c5817d06d62a9c5988b390b6a2cfa403c7e906e6200233ec9171879188e3c5849912f625646da867d0c46202c1418806901720946f28cde900f224c41280ff00be049a3c5c2890496010c3a7c0f501c2187c16046e385d21b8c6f041299c1a31c2019c03305060a2409488f311ea1e2c474890510be05bc0928db482530a2409488f3128a201c14482830bd2202c3a78db500be19f43118126900f17a44b5412991e6209448c89a50f3625ec4ac805f02de04a46da4033900e2b6c47984970ba2092c2dc834b00661aec62b480795b623cc24b85d10496) (q (ReplayFast.packedGroup 6 0x16842dd856281bb0374403856481bb03740ba818d0066006400580ef03420c3409381830aca16ec6d38ca308ca251c47d84050202387c42085df11f2238c4808df311b505d6078803282b337242b2413180e601e404e80a90d3d04b62b387071bae073c35441279a2e26d2019c03300320374403800b199a010c30f41018602157412d40338ac600cc00585650a2603740218197033636a431c40dd8032092a019c2c1003300cc00c84f901b900ce00582891562006401980eb01e203bc18489dd0ac500ce00582891562006401980dd024e202c08080ad1bba10f422280eb01de1c942d0412783362bca080c01901ba03ac077870f096903e6285850501b201761df83ee809314bc43940338092037400c8ab10512002c0788d4f196e03bc39280328093006406e8ab10512002c07580ef04921c9438785350ac6174c07c84e5096a0124056843d1bb9012600c82bd04ba03bc144856304921d5c0a6828d0316154429280490c463352024c2ad0f5a273402e89cd03c604441b8833b16a62d940f48aaa80332ac4144800b0092037455882890016049c6dd801900b21274080401981ba002c1448019024e2b746dd82b70ac62bec636828e824f348c2b1411996ae07047144019803203740cb819f00162ac4144856301f3144c31c404981ba067c0cb852d006718e42b140198092037402c80dd0512012400c85630a26002c2df84831b762b7457d80f880330124005828301ba00646dd82890ac62b7457d86290065006600580191179012655882890016012406e8791093a36ec080ce3705f20c0c01380df132e10242b140dd8512159206dc0db07a60f5c3f340db90120f543f140498512036c24e80f301da002c1fe8ab10091036e15e828301b636ec3d48289123a2b746dd825d001603744cb8da50ac616fc07cc5a1080a00ca06ec7a705ce2cc453e81111701036e07980ed00160ff45588289009313942b1400b9bca002c06e84f901b60a2434482bb0582086c67c800b0092036c06e828901e2125c07786890582132c15d821b01d637040a681630df631f428385cb1a5a1f7c1c1839e81bb002c06d80dd098e03e4176868881f3002c06d80dd05120b0426386890baa07ec2ba40dd80160124078849681b7002c02480f1093101260248289048a21ea062c397190102ee55387e51559027e4398ada8093002c02480ad15b5025642f8713152901262b2800b0092131c25383bf00b231d41f780d3029a2c2c253404980160fac2658314806b0a0c3c982a48017379400540338442358c5ac402182fa1ee2005c09f0512149404f80490512002c0cb8564801700cc04f800b08520a2404a401985120dea005c049013e0a2401985650ac617cc3c885d300162c142158019030a154418f8c7501d20a5200cc09f051217cc2e98033001610ac02480250aca1e4458285630a5200641cc861915b500662ce831f0aa631d41e083ea8017027c1448565006a00cc3c880490022158c57d80970be6174c29b85290a3e00941418021021605d41368465093610743a685410b46153c2a685c903161b1432f8ce300320adc40582170a0e0a440bd811904821d0405c805f0f3607b40358dcd0016049c12b87d2801729bc53c800b0426095c1d882c901f2218a00cc46500320f4427f8b5d057a0a3402f834f069a0b144f180bb13f629040988a3a81771c7c1d880bb13fa04c452d40bb818a06f410489cb13f23734165401982f602ec00c80db038a0cfc60e40bb82f61e6c41681bd12c229442da8a528093027c019804915620a2410c85648093027c1448525013e0a242b180331562159417d85f30ba614a4079827d0b42153c2d1842b093603b443488e105c21504161879115f6025c29b851f0506042c13680350092037405d40db82f60cec1a28ad9003225845d9823718e502ee0858119055a0af428380db02d60f142ed86e11086273405d81790729037608c817b1a160ab415b8c6d0a0e083c3a0815901ba04044168177024e095c0d686330c92176c14d412794e20cdc539410186760d1437440dd872a1e6c5378a01149220b40808dcd01ba0504096404988ca172436385fd055a0f444058d6f09fe0eec25982bd07de0a3405c804902f2273409385db108505e619d801906e204440f18aff161a05e4589437196ce2d543c28b6080931724362865f069e017c6714035813e09b401a804885f7092404fcde5013d071e0728262813f027c125412990ce28ca08cc3fb0252071a04fc033013e2ac417d8033013e109c64a409f8066046404f8d7b0b3a17442618370813f00cc08c84c305da027a1b8c56505db14c42ea41198232092a12dc10108fa044c0e3c38f13dd046608c81c70ac5046617681c7006617442ce8ccb0a32096c08c42ed8066109c17681c70066109424d837106621b640cf819706e214c429684bd100e33ac6d488e104fa0b841d2837e85db071c2b0425b84b609d438e425b907621820e3c5f9038e14cc46941c78bf2071c4698197006603cc2cc80ed160a324c29883a308020a94434831f04b60bb43a783dc8b33333c521827c8803144c2a785a1156209f20e3c5f9192610940198da9038e159417dc19704330bec47041c78bf200cc2128c9319d603cc2008b05101615940cb851f01da14dc10c82a510d20c7c12d82ed1072139c42f83dd18aa) (ReplayFast.packedGroup 6 0x14662ee87f4893b09b424e824b032614622a7c27b1141149613d88a28a332434247c5bd00162a942ac81b4881b123c20644e58f820ba43de4265894a099225ec9850d6e368413380b10211129612580ef01d634d44c242659b7606d60da8965152226120dac26704ca06d46d9449d974224320e6c4d10ffd06fe0df81cc893709b44f641cd90ba283c50d41bf839206fc0e68a3084c31104130448f8bd217744064483929e17744a84287853a0a1c5bf446995260bea047c3f708d22f2201fc03f011d09fe49782eb12b9038e13f80e30a3e285c5fe85891b0512065d180df13091036205882681c7171c28f826d1bce092c0cc819304fe002c20684890eb6038c2af440d84da09fc2e3851f0abe17041f940e3881a170413680e288031704071caed06ca038c5d185450b410fce14e862a85c31aec17083f301e2100223ec2490f850fce2e383f308f331f456d43f385c2002c6f380f104d616942e383f30d99118e39b845c85c3176c13c82e0882731f454c42e188aa171c56d82e118fa379c00582e1082611c423183f288e30f94262848f0a150fce2e38b1d19a6338c23c83f2882f193465442e18a3e0b82205c5df10110b866f384550bb609e400582e10802010c2058193081b1d940d6440b8802002c170848f0086162471c88ef181a0924240427f8bb609fa17dc2eb082d0b862e385e717fa1aec05642a1891e130c0b5850b084a0f8c37982a0852710b42d44239813a08e2065c0cb191902b66f38bfd015a03c420082e0815b002c056840b0986123c17d829288170b845fe8400856f0a3c15b840a8803171c2f186870801102e0ff8c6505290a4e00580f304962ac40f180251c76076c14982b703fd02b65fe80ac85c3012454f40ad9bce338c02480ad098637e2056c0490bb6103417080ad0d821a6c6e8840b05d627d2056c0ad08e10b86417883d107e11e417044718b92118e2f18686888b0c942448930881b178c4d842b98e0a0ae20c3c0a51abe1032060c103030d020e0608082887b123c57342639b062dfc3f08262860b0c1471e426394fe098a212c36118fd10561af83610a050a8658284ee826b2e9c5e681bd180501262ed8049026a2b840568049026a2b846d2851308aa2ff420585c719e215c4706826d0b921b0433a86771a622f9c56d4135809211540058e01026a176c056413585c6012422a800b1c1a09b45fe855719e2172436086751c02176c20c840a815b11e4205404987060a845588397009214d42e984b50b8e03c42b1813508ca115409380ad15ce0fa41f1829f05730ae415e4135849611542ed826d050633c42e486c10cea12d420586770bc6263c09a8db512f90fee25383671bb90e8e00585e680930a8402484b4872f145428b824686731224056427f84fe0a043e542a18542171c5fe85e68543176c15042e598da0b2e15b828e85430a8415683970b8e0a84165800b0746155c678824b04da178c5718b1d112a0ce417283fa8817178c4ad43a385420b2c341800b049609b43dd87f50b5611e42e486c10cea36d433b84150ffe200c1fa85e500b22df2165c24b0b8e0a2a150cab10b8e244407680f300161c9417f85570a6a174c51785c50e9a0aa41658e3903ba0e8c1508ae71bcd0e8e1d182908803176c58e847908010ce61a7800b1b7606dc68e85e30bb62c7456d89bb109e1e7424484790671102655e8ba68803178c4ad84a515c509e614082790f750fee2ed8b1d08e236f2169c2d3071d0f0603987a707810f7620584c087af1ef42f587da87ab151467e43d38a861b4a1e0ca550dbd0eee2968de8876301dc039809d014e23c21d2c36b0a150e8e5ac80a11b7d0e5e25f8642872b1a446d5438f994635521c1c34f08a90dee29f868f1b590dc66d78e2516090d3e2ab800a869b0fe42d843478dda092a1a0c24b032623820f6c1ed19390ce603e81a715710c562988be6861b365c3f8430981e62502181c5eb136104ce099892a855b36ec15642fb96a2142a17cc3f905350176282893d00ba142a015c02b0c090bce2878d72838f071c14842cb81da03cc01382d31c0d05ce0b982ca85c316ac25242cb82da1dd2156c22116b20a9605881df0edd0a6e1758a8d0a41096e39b8d6704af059c1484165983e05946b34241811a0bcc32b4237851e1dbc155421992fe03fc44b40bb81762d5c0f4889884272e045c683451429083e3bf86130f0d046e090811a83db0fa428541e381e606b208dc11b15d505e60f681e302f107b662d8a6f068231720f1c347067229c20c2ca0b030a2db20eac0b50fa9073e05180a50b1d004e009802500f200241bf41c192b215ec4ae419f8bba2312091c19f024636420d6c27d1c5506862f585e11235067e5958a75022e30c2091c11b024627aa0c2c33b16dd060e6178b2902262de20bec9cf02fa047408989ea82fb2bac08b8a0c82f71cdc66b829082f329d419d8c5e82ef265423a894a82670bac4ac41278266049a0bac5df10f9049e150829081bb11741ad84628017379400540339aa2117a00cc44104d1002e019800b01ba00646e484c7024e1c0c2b241279b820b0415d821b0eb6090406c80d11bba330421e84450fbe092a06ec01901ba383455880330016037400c81010046004c20384e50ac104061258193048d037606e8ab1006600640ea85150026008c005864713ba))))) (q (q (q (ReplayFast.packedGroup 6 0xa3a04ac8f30016017414585550b7217dc1248dbb1bca303407c8095047e20dc44c8dd5045a0f5a04ac00b192e1b3c0b2809481f323cc5ab828101f204640e58cf5113103e653e8a1504fa083a04bc00b051601741248c0d012e15542dc85f71b76379400580f9098a31f42ea823f069a0e6c11085050e6616842a2839f047e0ba423b846f0fd503e62fb86831bca002c096839918ea359c0708cfb0a0a0efc39980f907de168431d854502f20a643d382db05ce0eda14cc85b10960a64174846f0f6904b66f2800b063e0ed42a88543065604b428240978492002c145805d0aaa379460685b907aa0f7463e83e7047e20dc6078dd5012e02ea1eec5f71bca002c1408c751ace038467d85050e6603e42d085450f4e281442d816d0f010f5600583b50a15084e18f82130aa20cac3b687a7077302d4689439f8f4e02ec371434d863e0d34650839e876f2cc40888a7c872f002c0d08dd485df029c04e824280bb2ac402e42db97022e2419d8a14855b0ba423789490f490a9611b821b051d0a063e787b30fa20b9c07f846b1661085e50282810175017602e8560832302d46db40f789ca1f1202ec0f701e2017400581910515080e25a8e11054a35820c8c0450b9a13e46a540f780ba0114005828b01ee17342958cfc81ef10a440840978bc2212a02ec00b0516092402e84f901d603bc1cb85cf0e1e14d42e9809718ea36e463a8d1507d5025e28584b480bb002c14585cf0016017404b83eb193e15bc2ea84bf16b2359a04bc05d04923794606851f00160a2c2e68b4f06960c7c34a809703c22b840ca88f3036e31dc54b8bbb03222fd204bcde5001620dc04b8dbb11e606dc16d4097801608fc34a834b1bca03cc3008b05012e139c42f8a2105022e4a02ec24900160a2c2e682ef00b201745a8857101ee080c10b8d4680bb002c02e805918ea0ab425d8be70a0a14a42d084ad1acd01762618601160a0172177c00b08fe0bbc38183b582ca14221a6c4a91a390bbe15684bb0a150b6e11f82db0f4e1db216dc23f05b50ba6502805f022a2c045048cba85b728141eb4281823e04545808cbb03d2271a13ec16f02da227204cc0990cf906d656589d106762b220cbc04b00a2298a0bbc3b9076e311a096c3cd0c2d038e6448e22813f2f441da8bd8811f01e403b86f9025a1d62004cab1013e023c13680090a261c2c1254009811e027c4c1826d0f9a010c0cb800902ee027c04782ef036a1f34021834d04da2bd411f8d3508f62e8c4a385591bca038c13e84770e9d09f63e285eb102505de0bb809f011e09b450b8bfd1306065e0c98639004e15141744177813e023c177800b064a09b42ac8a1717fa170c0048d110f262dc454c859f17462d0416d8947195e357c68b8c9d07aa1d3c4a18176813f09b404f808f0f9a0306021819701821c2a04fc09f011e00241368dcf0699038e44f827b0fad027e047826d00162a942af408f811e027c07185550bcd038e004808f01c506d63f6827b115d038e0cf881704f6232204fc1c7036a09b412580e30a6209b412580eb097a16f404f40e384da092c07584bd0b7a038a0e3c28119c506d61ee81b504da09f43e68531038e2b6a1eec5e7036b09f413685bd036a065c12543d5902e176c40a427d84fa00241368309069b2f0c40a827b118d0c262de826501da12f4125427d84fa002c029855e84fb09b45fe827d03260024247872084fb002c004826d153209f4390419d832a06743a141c797ce071a047c26d011d09f62498cca8183167c28a85c30182009a0cac5710a2e065429a419d8b3e067413e42e98b862b02131c4c3087909062de870083331e2449540e3935e00260cc80e300121dac2ee875e8333098c28f826d090209040cc82db1306040216dc73501de03ac1258bb71a6a2e8c26385c10efa251c22885048333090424082630012147c13682db049606640c9873d05d20d94222856485d3092c0c981990a9d0b6e120848104c6147c13689931531090624085c104c60024071851f04da0f54078824b01d603bc252818d0326009c1ee893f011e0b6c18482e904821592174c34d09390b6e3fe88210fe6200423582db0dae0ba43f482410fb90f5624085250aba09b42e0824b03320f5413f455d8a4a09b41258199090209fc0d8800904c6147c2a7c1ad0ac9149628f826d0a4a2a621a6c46906991496240851f04da092c13f80f31a69127613d88b2890300241f9c51f0abd0d3613d88a8861309ec46842ef81da0c2213fc5c10901098e0048ada826704cc2ee827e838f0a7413185c1150d023e1f98d83053a17043f081c680132ac42de851f04da12746e485d1092a1244177808f04ca153c004800b04f615741a685248abb1fdc1a6818f122a22da2a7c49d04da16f42e88491092a159a004c55d01de092c39a81930011106641385e10f8d023e24e826d0b7a174424a84911b92106438e854f0bba1ffc04788228a9f1fec047881e8a3317743fd44198a321fc2132c265036a0c360c9824a85df09b42de849d0ba2124424a84651b920c34005824b031a159c17786790d26153a177c41905de19dc1748a568a9f36ac29382e90a9d159e00588b0869b17742f587f7117222940c78914861b127413685bd0ba212542488dc90016092c0c6830d069a0bbc33c86930a4e36ac17487d88abb16f42e884910801) (ReplayFast.packedGroup 6 0x1c8c393844b0a1100ee0308bd5014a0cd401d8bd706920d0c19e8a33179e2f4406a80cf059e11cc5e08ab316b60cac5ed859309ee10b410680d717b2055435a80bd08a6013458140d780c22f5401d8bd7067a2f441a18bcf066a2d6c6928115160503160578bd2817b01845ea83ad00d602e40d4809b070a0e2424f80ab88c22f4a01dc0c5066a01845ea80a5007611cc6cc85490896110c0ec831116062f6406a80cf0db602ac0268bc115662d6c05f86090e8e081c2c88bbe8077031419a80a517b6035c5ec80bd179e0d442258b03009a057c707806117aa0ebc05c80d5019e2f04559820d00d6339c01d40bd81ae2f640308bd5075e02e41a28a3301aa033c5e08ab316b6164c1c680bf09ea02f206bc06117aa0ebc062833501720294050871b0956110c5e78bd306560d140388387004628cc06a80cf1bfa2d6c5e08ab3160602fc106804d02a2339a062c33500c22f540948bd1066e262c5e7403b807602fc1c2838917a60b4412a40bf873a32b45cb40af827e05045a580e1015d018e6d98b0280c3035c519804b01a62acc014806b16b603645e080a1013a047c70781d117ae36cc06f842d0896111c220844d17a2027c5ec815500c601842ff86030caa054c05f8d3906322f345df8bcf058609840c48045004d018e06b8a3316b6047c5eb8e0f014236cc225844d01be0cd46ec8045084e239c06280f480c3012c06b80d901720274030815b06ce1df403182c304563392101c6bd1c1d01a67078db3085a112c0348bd083ff047c51941ed86b21ad20f3c11f17ad07665198bd502520d146a28bce83a318d470741c9845e063c13a81a703a236b20dfc559001506560ca855b1a9d06f62de82851b9e09920c1c00b09120ce425383bf030506861418bfd0c4e0afa0c1c00b024e0fa415c4121937217744de411980160a24552410798b210d459140fb986630ac2178c3081930b1c1c58d0512d20202053c58506ed01de24f84e680d334e418e8c3f0a762f3a033c00b0342002442987bc80c7068400588a28073066c024402f850a0072007c36b1aae00e466e8de506da0d74007824900cd003e6f2835d06da0dac6ab807700c6093466e800f041206f407d862f0c6e18c4305865b0c8a00bc56a8ad115a62b3c64183ab1bf610b456f402f819207a4670816d0469003e1ae836d066a0dac6ab807700c600e40078cdd020e01a40538119071a00ba08ccbe118c2097c08a8b28814f31745ee811504be2c92017c02f073a183c05386710e5e3172034c0691905041e5ef8c5f04be045459340a78c1a194c32c82c506360bc429b83f280ef355c679861d19ba2afc6098c191bca152c06b8c17059a0d7460a406984be2ad2031c039001e018c1454039801e00e402e8cf3057d0176004827310ad00e630e8cdd1862045458b8de51a56035c01c400f99ba0174007854b01ae18746f280399aae0d74034400f8a96044c004803900ba337405080d501ae01dc15f8363001e060c57e8aa105662c445928de503d207241c684950eda1e8439487be807300e464e80d70142366c02e8cdd195a0d7403b8d5700d101de0048113024218d4595406998622b1c6178c29059a30aa02ec5cf050a0172033cbad17562abc5d482cd175d01762e6805d1bca00dc08c80f10a9626241ae807708be116c2028acc80bb173c02e8de506d6142c26185cd06ba019c01b8cfd050a1b4c03b406786d6142c26185ee80bb018c02e400f814e123403480670142003c083405d80ba06ce3bc816f1a862302085c44b0215056e0df815a835f29ac25089fe83230cb42a686b5089e370a0c3c3250b7e38620bcc0bb062e0dd206dc38d19220c6a05fc0bf00dd02ee1d483870d59029e085810d001e079a03bc5cf003a0a2403b803719de359c4eb8119121901de144890d0b9e0a2400e8077098e142c28283e3183e36e4277407785122ac412485cf0b9a00742ad85590d0636ec03b83e516a20fa40bc80a7051200741f4817907ca2d4460682490b9e061c06d88b108d602ec3fb40a783fe14740ec88bb0b4213842074077876a029c6dd868300ed061e14480f90492173c1f4809502f308fc6a68243025b07641474119898e07b206dc5190ffd029e1b78503079237da04aca1f0f4d01de28e87a280bb17743bd40258f9617ac413401d80160a2c2e7800b0516017400e8c0d049209b403b8025001603e2012c09501e216e42aa85f71bca009447987a71c3e0fac06d82e71159009607885b90bee37942638119014e0f8450e8024814f16e46f280f10bee131c08c8ae9014d04663c5831e812b1554005809501f3087c7098236812b03c46f2800b012a23cc3d385ec812b131c04a8a1d09520f84012c203004a146c0c58d0d0e71025607885b90bee025414040a790e615d42dc800b07621cd42d08553030e38c204ac00b1bca1e9c078873a80ef007402e800b05de1cd41458077043e33d40d7823680ef16e42d0800b0772370c5a181871a5100766f28c0d0492002c14580950b9e007405381b3013a01cc03b83b104860f0415680730dce085c37f409580160a2c2e78094812f08fc6a380d903210256005828b00ba02542dc80ed01e611ec2d082a9001638e4713821f0166341c71a409580160a2c02e85551bca09242dc8dbb0d0617dc04b88f3012a084c1cc82db0eda1cb43d3821f197e)) (q (ReplayFast.packedGroup 6 0x4fc0b78a7f051a127c05b8bbf0136135c108865117b619bc67683c717aa04a45e9838907b1001e03a814717e202dc6b28090800b0394220873701be016c014842d0b8601d45e8824b1946010c64287311a222f3c6ec81e100fe34e2001c6591a7100065ad80011466000c0f3400180062f5c000803b00c22f5405c80a1019e2acc5ad84f7000e2f3c1c68005027e05045a580af16b22f4c24f83a9082e0dd2002c0cf156601845ea8007179e0e340028bd100062f5c5ad80d51782000401d87490c1e19c45fc8bdb022a0d746cc84571605001e0028bd1000202941678355032100160678ab300062f5c000806117aa001c5e78005070a0e246108bd2800b01845ea83ab16b6000c5eb800100760284397866d0cd61964332860b0056001418c842d0866018a015c0cf15662d6c05c80a1010200b409f8141093e2d645a5400796b6033c559803b00c22f5405c838d00621cbc336866b0cb2194c3058bb9028a02045818411027e17ba001c001000e2f440158ab3008201345e7806117aa0e3406a8bc10076000c5ed8bf90cd6182c05f400380a201845ea83ab071a01a45e6803b0172000c36e893d09e210b41ec8c8f14f501a65ad80d5178201ac0a98609017d000e0308bd5071a0eac028803b093e01a45a584af17a62e74216800280d300c40308bd5071a2d6c06a8bc10d72082c6638bcc809b0d8c020400396b601845ea83ab007602e4050863d127a13c424f83d90cd61894332860b005a1bc40018bd3095e02bc6978b4b029e04ba020c203000100b605c80a101021bc4062402b8002033c101400780020294221835b111e3612000c0070001004e1ad8449087e257a003c06117aa2f6427a8b5a80032f640008bd1000e2acc5ad806b00a201845ea83ad007602e405280130e8e19a41ec838507120e340418bd2802700ac0308bd5075a00b451980d51782082c1038bcd177e004c33586650c1601045e982c90712341405e404180c22f5405c80a300820e745cb8d6903c20a3406b808480830e141c686cb05a22f3a009c03b00c22f5405c80a507b20e141c4801317a500b60aa806117aa0eb401d80b9014a00b4336868d07b20f7c1c28389071a2f4c5e78df5093e364a016c05b007601845ea80a1013a196408f8e0f03a22f5c06f8db3085a170c220876105861df4125402b80a201845ea83ad007602e45ed8b5b00562f4c164838907b22e44336866b00821994053402b97b600ac5e080d516b6014401d806117aa0284016804d0d5619b433480410d16161c26d8e0f085a36ca026cb5b02aa01845ea83ad007602e4052857f0b02036c5e780410cda1a341ec84d9070a127c6fa40418076028432c8ae518c610b4031402d94662d6c0aa806b00c22f541d6803b017202843a386150cd2196408f83d917ae0e140348045084e0b4467f402b80d601440308bd5007608342c980cb16b5001e0008bd100a22f6401d806117aa03445e08b5b000e2f4c038802b17b608342c980ca80572f4c1648b5b01a22f040678a3300a201845ea8bd9007615dc016802b179d00b61d6802d01760e1c3a8866d0cd62e440e586530cca081c1788395150500ae5e98b5b02aa03445e080cf146601845ea802b177e081c02686b2805701045e980d1019e28cc0308bd500da00ac0f9858a805728cc0ad802b172d01b60308bd50bfe19540268d0e800f03445e0806117aa0eb401d80b9000e17fc30386550ce201b41ec80cd05860e143658bda800f2d6c0aa80d1178201440308bd5075a00ec05c80a5000e0f64066838517b6004c5df806f0116196403640139bd61b2c37585470025022e05282c5010731a45e7406d807601845ea80d1178203345ed80cf14661a74026c537039d001e5ad80cf00a201845ea83ad007602e433686690cb201343a3806d000e383c5a58319085a0392026c0d11782033c519806117aa02941068bdb009a0df4161869d0a6e2ed2026c0d11782081c5df820d17b6033c519806101162f52000c06117aa2f64000808317a60b5c0558ab3019e03445198bc1041a081c0268bdb177e19b436586030117022c1c88223179e056c5b940ab81b2183c338804d178203540558a3281b32f64000808317a60b5c04e80ab146603545e0820d040e2f6c5df86cb070a32ac1ce84bf172e226c0c08d6a81af05045a540ab96b6016c05080d6810701845ea83ad014202ac335866501062f0406a8b5b1466035e08f8e0f17ae112c6d9408380c22f54105820d040e2f345ed8bbf01060dd425080bd851a2d2a055c03b00c22f5405c83d907120e1c5598bcf01a22f0410680aa80032f640008ab3019e03445e0804d1466012c5ad806117aa0eb405c866900da047c7078b4b0e7e2f5a026c03b00c22f540668bdb0a92073a000c06117aa2f641d6803b017202940358001160601340af86110c3619a432583d9070a0e341c48bcf17a6118424f84d7085a10c41a88bd6800300045ad40ab88e62f6a041c473179d0006035806117aa2f641d6803b014602ac21680bd0e8e012c0008a3301aa2f0406b8bd3010607840f481e5172e35a45df40d7809628cc1ae8ca0817b00ec0308bd50172029433483d9071a0e245e78bd306a232845eb835503fd02ae5ec815500d601845ea83ad007602e405e8611013619a424f83d9070a0e2405540bd807601840258a3306ba) (q (ReplayFast.packedGroup 6 0xef400987ee81d33704005812707d20f8c15c401f81d20fd41ff841f083a1b542ab857902422b6c0b8801f0bba24bc4c88c39138503a617f874315b5036e0558115023e27da014c0290bb6178c3b1409d8b8222ec16e80268053027401487150ec502762f080290e321c54014c029013a01be037800c813b1da42ee875c805302741438289037e0d1c3a980e90052036a074c7110bbe1c2206dc6fd0bbe1bba04ec7690bbe1d2a00dc01b00460d0457a408f8bba232a025cd83053a0682023c0ef01b603a402585c307fa328c24282d31a66040c3988daf013a011c17a8ca504ee04146f480d909d6130c12486c90a8215142ea81fb0eca023a025c4850b860ff445e8b050086328c085838f0642012c0198acd18a21b241b7410b890a0ff469982771b12040c0828ca509d503be5fe80d90bcd03a606d80d90ac9036e70083bb0ae2356c0748103060a036a074cde91c02265c07484230e0503a670083bb0ae2036e2f980d9890e091206bc8bd15b5035614283a281a316fc19340cf87260a4c4bf40cd8e0a0a42065c0a31a01031639b8e1d08b503060dd8e1680c3101407440418a66365200ac5e90ea90036144800d1926369c665800b15620d1c344855b031a031406680150082032c6bf86a10cf6033c03080c110e9033e3ff8db50fe9005634480cd032603140c6800b0ab600346d38ccb002a205c3dd87ff101a35fc34c86a10cfe19ec0678371197a200a00ac0c51926332c1a3800d002a00a444040158bd20052066c0cd100d033e3ff880d1afa1fd2066cda70d12332c684810d0c9e1f0a065c8870052205a062c5dd002b00346498ccb002a002c1a380530ab600a44424015819a00342e8859d1926369c665850d0196002c55883470d12014c606818d0c9e00a44f9887d0eb6005443580c507ee0a6c43240158eee010417e882b002a2192065cccb192600342ef80cb112903360068c931b4e332c43880cb868e00a402940c19b6a21b205fc5df1119003664980c109061a240c6800b0ab617446658c93156202fc3ad80cb0b3a35ec06680411bc60b8c68e80d1001a220c3ca880f108a033c491400d8a4e1a8c32085dd103a24a43cc8849045e0032068c0531116249c3cb8847019f03fc13a8a88819b369c6658c0c817f324c05f899d0bba266a05fc0cb1926369c66580bf111a207460680cc817f324c66580bf0196332c6d38c0d0bba014c066c0ff04ea11b458f40cb9926369c06140c19926369c06080c392e617744b840c18822324c1fb800b0d12156c0c680c10186266c4d580c50192249a061cc930016156c344818d0bba030a064c2eb1b8a0bea062c00b0ab61d6c20940c3935a17c46d589b68183177c2f489ba817f177444540bd966a2a040888b84817709d413d8854816f029c3b640af87420d02053c1b3045e029a055ca1902ba2bda053c17310621dca04fc30705ce026e24d87168123284c4cc402f892202446bd84c30ba200bc717852b02d102462ce83fd005e1742045c5dd00a50216142830881070304289870a80a7209c029840a81030bfc0ce407f8012214a02dc5a700b500ce203803280f3045c2d74071814208e2029c419104e014c2ed882480a7014c037c4950015014e02982890eb5014e3b886f500de046414481bf0016206c24a80530d1217443db8c0d0ab60634327859d00e227cc40987f10a1a01046f187ab0fce005600a852280e3093408c800b051206fc3fd8c0d10360d1c23580ff0b6e209c03883f70cf219cc349867f087210ec26684d3101212543b38b090ab61f9c29c8521102501c608c8db50ff501be671882480db122c2718c6b02ad01ae2de8285048a382c25280ef003334d400c8d1080d310040de40659692209a031c22f04621f2a030c3470053069c014405d843e336c100405b8b5a16cc4bf4007800e016c13a8828800f0024003405b801209e444b40518012216413d87ba809b092c65980e115d9010618681e2807b05ac58540078bba001a008c03d04da0a3c1258d9f04da00f4008804118322f1c127804d0f1e1ec2026c041002209b43a7898916d2044c58a404184da00f400882af00821d3c0e1898916be044c584404b9aa21162020c26d007a0a4400887cb0f621b940b0810d0bb6369c3e4403d84da18ec1258043193a335c23e403b8c5a0a92008c26d00ba00f431d8e21197e089415585590022019401d4005800a346a01ec21f051d00ee0b387c2806329b40e28c10805b2cbc536402b868e0002014c2750001007e4df892b18722632003c89304ea2092002c57d0af62062001c3bd03d900065ad80010006152c519400380b6047c7078bd701be080c5ec80030896042c08480e504fe02cc5a58ce907860cc45e78bd306ae12841d98bd48007016c707800504ae001402d811f17ae080c04f8bd902aa383c06f80c30096074408485c3085a11044a38007156601cc01e872500e62f441258ca3135234440fc8731177e2f045e78dd9000601ba003c0df0212251c22085c316962f6406180290282001c03d8b4b049603bc078802b029a007c03c84cb17a60324296830f179d00ae651877d0e620b7c5e780c917a5001e02d800706ca2f6421388bd090a37643c1400789f60d92002c05b023e2f5c101809f17b2055470780df0186012c000807502c21cdc07286c3085a001c559806b000a) (ReplayFast.packedGroup 6 0x20401f84cd09c604a406580d30946037a010c0e50d9a14442b183e30abe00fc2b880d30696008428a85d5022a04cc1e783130646016c29e86a70d5e352406f402187c615c429a8c67082a0bdc1e781330229005e00b802116fe048407140178042005c07480e2802f002c010804d019e021400b86cd01c637740908291099a0a5414b81d30aae039406985110ad61ac435286970da202342ec80991c0602b2042c00b00d6021200bc00b009a008400b80e2809b04540264085822a007c2ea40178046045412c8016807304540938dec8043012c010811500160f9401c804d824e165a01cc021001601ac02684cd163a00e43a2808c809b008400583e5022a141a010c07d004100de08a8127021212240428df1005500860608115001605ec010810909122d1c0424021827e347408a85d5003e36ec11089d7009a0b942ba803702f6008400540c1827e04542ea81270f1a002c68e801f009a36ec172822113ae00dc2ba80218aae034c1a580c1158a277c5548abb038a008200fc00b003e15d203eccd500fa037a046c0670bba02320a3c0af0af6025a06dc63b03aa0fc2055c0db01562d140888a96808b011462c4145866a0f6a0a0c337072d04f619d839682770cfc1cb4139868a0e5a09bc49f09d504d624f837e8267127c1c0402b896600aa098c4b9005504be09c802a8253137c015412789ba00aa092c13b0055048609b802a822b12ec0154109880a00aa032c51300c9040e1ab8102814b2ac40c14071814a01c200fc55b003d0406003813481d7001c20440e796de173c5c44023804626ba039c02300e5018e0118062803f008c00f40cf8046033a072c0230241037e011819881ab008c10c402180460082069c0230af1032e0118ad6817b008c3af40bb804625ea05bc023123d02be011892a815b008c41440a78046213204fc02310a1027601189a48133008c4e24097804624ba049c02312fd0236011889680cf008c449404980461e7a01ccd750047379c01184c50c86019a011c02300ce0c54024402380ce00e4011402f807a179a011c023098e019c1768048804700bc2ed802b00ce01245c78ce30b8e334c2f18ae30d9a1e7444a837300fa023446c86ed034e2adc1bf8381016a02cc0118d69027a0a52046c38300cf019c54f4087973e00aa042c4b10055019e22a802f05c100f62638703098e002c0338cdd029a0e9401b848906d232c464e8ddd057a029401e4067811a0af4049816b00160214160825d04da31f46e08087015a019c27f8403044a025443f4087811a092416040678126021c26f800b06720214263808d057a0b041508259084a331c63e825d135e24fc09980bd00ce2e643664087811a0af40438dc10e09024e1fd800a811b131c2ea81fb0496131c2ea81f10595021624a800c810736d4235812480f722dc2ee88b880d701ac249800d00f61d9c486407b80d6124c6bc84c91a7a371c2734075801a2432039cdab138501ae2388ada801f003c5b5402b86f2002c015806b06f2003424a85df13010076004801c80d710dc2ed802a80d305ac155406783822552032cab10496022439a8043020a224202ec29d00b9018e414818f1365017e288830a808b14ec623403f898a1c0a017c5c70053012c2f3401b8052186a00cc06500c620d411987ae80130e5c06a801b00ce002402281850496010c00d800900ce011404c8301005e06d4039814b00be01a401f80f1092e020c00c406984960024022801b00ce0c0404c802f036a01ac021814b00be383404680cb00d101ae021814b01a607f4049405f88ce07f46c6402f814e039c00d80450012019c00583010132092c0538467012e12dc017807b098e053403a84ff01d603c4021819702b2039424c85bd00d602144c281e1032631f439a809d044e027c6ed820d02ee017c53089e9161e2992053c02f01e2092c021801b0012019c02280990602125c2e180a700320fac09888b51716040200cc5c30031029e041813107d500be05d801b0012019c0228301001600bc0348e0d047a02dc25b4069801600bc00d800900ce011404c83011a8e12dc005876d1bbe029c2b08131015e1002017c0e701be31f42b285bd005e01a2073c009008a006c03383010132092c29884668177006c0048067008a026418080a3016a02ec06584671b6e0fbc02c80df953209042b240bb816a028c00d800900ce011418083f1016a028c00d800900ce011404c830108ce36dc1f784f900d61592022cd9b0495006e05d85c10036144c2978d211c5e108464087a2803702ec2e0801b008a037c2fb84211562130205dc5610ac614cc705401b81aa02ec5d18ab1049606c42e0817f00820a9c00d40bb8176099c2de85628177158c2de82690d6e092a03fccbb126d019e03f80671aa1004e009832a80ff035403f8561065e0cb40548083049501fe35f8ca70a8615440738cc31746059c229810880cf16f42a68562800f09d4003403b83aa368a00ac63b0075001e00a81c7000d0056004801500ce225405d800d092a05d2033c115001601fa00ac009024e002408a8067001a125400a41278bd6177442c4115866a002c08a80090bba02ea08ac33500160142085c4d109aa21ba015cd31132200ac143872a8057200c43b82750e56200c1268d31132206fc01581a7130d00ae14481bf005504160fa85888207)))) (q (q (ReplayFast.packedGroup 6 0x2dbc29d8b76801f000402b8045086210bc58d4005802e003c10d8807002e000c05880050146092c6b3825b024a1b24021812101ea124c3e1400f8162003a002c0b1000a004c00740058042002400c80048027005c0048013004234fc0008003034e156400c8084804700140d38084804302c405a8009026e005c0058c330436028c403824b04b61b2447e40138026006600b81190146092c00186c9091a096c3e1400f8016003c0384013816202d40048137002202c4051810d12761b24125400b852e0aec00540118216302c440400b921a002600b824b00120a5c001855b05220a3c55880e10302010c0d68027020a21cc3414009801201bc00b4009802e00241258dc90016300431d80030d9212543e1400b8016002600b8245092a0022005c0171b92303400584951bca05f2005c00b0246046c007400b802230c2002c005039a1fe2002c4cf09aa2032001c0170006173c12580430b96008c0098ab1001600246f28005004200642d08ca70112019402689d708ce327c6b34021802e00142aa80030b9e092c2e5800b001203e455880f10e6a168401485d500b608dc14780b5045238d447d8b42800b005c00185cf04962ac400280f100420a8c014c0430292131c65a873d092d008600b80030b9e092c2e585a10a5a1582002c003000a158200cc59f083a33f2002c0170b9e092c02185cb0a6214b42ea85a1083633f2001c00b0012096c00b800b001203e45588de5005200742e68047006600d4001856112c62b0c010824709f2065411f834b00fe02ac04a80050031008608488bb008e002c0048dbb010200e43d180b11b4a077a001c017005200742e680330012002c01a83d3004203e40178039183e000c282890c8007002c0048003076a243201cc0611acd00be00b8ab1048e062c0ee81db096a131c036858d005d00d612480288007005c2e98029003a1734019800b001200d401c84c501b6327c14880c500c2000a01cc3eb18ea13a46b3806108b900d64398c8107d500be70285048027004c004817a802709b400980299bca1f0a009c01704da092c00580090b96008c12d8de50136002c004800700261ec4136824b1bca00a408e8113056a0ac44f3801502f9004e00b826d0496172c01180070016002407c825b1bca09c404d8079002600a408e89f1005e1244233853101ed00be08e800b001203e46f2807904b6002c00489f113ca093c06d89ea8027005c2e58141027200bc4f789e51aa2004c12781d513d500be00b85cb04a6094451c8a351aa207540094029800e002c00480f90052278403c808b00a100a609c813d022e2bbc0818af08047109c0204021802e092c2e685a0803f130c03a80178bce2b6c00b84c301e2002c03585d5003e005c55881e30326076c01f802e802f2b6c01a8b07007a024c23583f7005203540678023015a008401c809f045e179c6da86790ce618fc2fd867f0b2a10e41e884cd1bba141c00b8049098a01f40a181eb0256074c14a403d807200f2011c5e70016016401a803900be008c583803d012617c403940598aae034a01cc0210bba00e423c8adb160e025c2f3834f0046002c02c8c990d9901661fc83f7010e024a01cc0390bcd00d62ee802180ba00842f3800b04d6016463e80bb0bce157c0318067006a2ff2031c099163a179c513801680432c7404680211b6a02ea010c5e715b6018c010803c811b179c56d8063004200f433986850bce2b6c0318099015e02ec04e801700430d3c0104063804602340538053031e02bc58e85e715b6157c0058063019102362f38adb0abe008c04c80af163a002c03182fb0cf219cc3528685011a1b3428783730bae363a04ecb3b0d990236011855f0016018c05e86cd08d20634017406387ee0fe404380ba809b013403140858186135463d404d809a298409d8c36809b050409c8a628073008456d402f8bce00bc09780a101660332017c5e7005e0a7c096402f805e15c40268ada805f179c0178adb04c6002a017c5e717fa05ec017868300720adc12540398d9a008c28785e70016074c56d8b1d18fa00e4201804d010a38cc0fb86b10ada35c404685dd028e0354551408d80ce02bc6e980ba810b198c3108db50a4202da01ec03d096a02942f3403d808e179c56d80171b7608846b1803c80e318d40be405d80ba0272023c0710bce002c03880851992157c24280471c2902160388ada81031dbc63c829480e3121c02385bb1ada003403883fd06a630940bd816501b901c604080710ac1020624380470b7635b41fe818701a20ca435a40718ab616ec243804707fa03cc0768d6d14ee1682023c0d9008e0ff406b82ff1a42158a031cc3b14ce04f462140478b86011c1fe80f31a2203ba02fc063013d01762ef809880b7010c082402f805e2b6a01fc76f052a00f60708c788043157c0cd8563007a0fa42af8571009a008401f8d5b0e06020428084fd0d9a034c1af8da506b2166c06580e5019a04ac02f80de807b157c2b8805b004200fc01e85d5022a1b3409a834b01a6021411d8071040a01742fa80df06e62fbc38f8888810b00842af857100b6356c15c876f0abe15c402d8d5b0042175415c85630102034c07286cd0a2204540e9856b0d62188460f850908ca19dc58e405b8336157a026c1150ba900862af804d03360082026c0e50d9a1444054855f0ac6) (q (ReplayFast.packedGroup 5 0x17842c1857d0075001e0038082800309240004035806a0002025c5e10605001e0038018804b00942f589ba800b00140cf4049800a1dea022c0050fed005e5968016808716ec00b4041800a22aa01fc00500f500f600288a6807700144674039800a215201ac5cf002d00ce002883480630014419402f800a2302016c00510b100a600288d6804f00144644025800a2332011c005118500862ad8016803b001400680f880370014047401980a617740094015803a0002009c00500490046002890c801f156400b400d802e0a14000400b802e122c08a81270a0900264588005802e0a24000c0090002012c486400180120004003840c8003005c001800f001200042ac88048003092c00b80030ab2005c009864f0016000c006848d1802124c002870d0002002402180150c4e0a544eb812100ee004447e4015900e005a009c00d000a1c34000800b0006003c004863b03aa01a400a86c90b1e00c41b38091149a071402a400d802e0014005800d07da18ec36487c28017006c00280130372006400b800b020203ac0d5800d0cc1006e010801b0016008c6068b168047004c007801b018603fc05f40218026003c00d80c3003200140dc8001009e002c0048879034606940108c6f0ad10086004899b001622fc1198c031a8e087468183b9048608fc0f78c2f186a13b405c8b6b03c22fec1d78a1303ae30ca00dc017154a000a00cc0090026003c4024013802e1564001400f8006005c55280170a6e0014005801300320034007858f03aa0f341e580fa801f005c00c800d0026002c004800f003600ec6188b6b023e0d7452f401b802e14dc0098019001e0f0c00680050016006c08783ed169a30b461984a10dee04c200dc0130032003c29b800b003630c458b84311865006e00b8005037200041e1800d00120754155833302c60b64098801118aa312c5ba835d023e06ba008c0230021003e00b800d000a14dc0dc8001001600245bd83ed0076003a00cc013000a14dc0dc80010012119400c8c0d00420d6c1b6836106ce00b401380771b460e9c1e2801b187e314c62680c702f20e1c1ba864d0cd217a40a2401b809e085429d8b1b188630dc62080c706ea199c07e801a804f005c002853703720004083853b1636044407340218002002c1ad8b7a8027004c00cc5370695004e60680050a6e06e4000800b001200640108027186a2c8c6d88012804f000429d835b1636004e1b6802d0222004a010c017000a14dc0dc800100160024006803b0d022dec1ac8934803300641ad835d0f85006600285370372000400480450d0200641b3801309ea310c29d8c528033000402b84f30027) (ReplayFast.packedGroup 3 0x7c00885eb003a00b40e48033143a19740204011803a00442f580088023004401a80130a1a00342638873002a0a6c2f58041005a15cc0e48032802b00341fa83f9024e005200fc003004a004c286800d005600a400f889504de11d4235884f134e25f450e8037007f0be4496402b80520094009800d003e22541378045143a2704179892c804300840014001800236ea00fc00112b50026000800908d600fa00ec0010011005602184630055000600a8035003e00042128010800300d400f842b002a01ac01080010baa007455880f3170615d200ac0470029009e0258005004d00e62ee85e1007100be2ef802e8077))) (q (ReplayFast.packedGroup 2 0x6004802900120094008800d000206dc44a80130a1a069c3ce8003003a05b4003897d002a11d44d38017007e002a00ac03516bd002600880250bd6000c00e850d001a00040db801508ea0024011801700160be402040158026003401681c90066069c01a801d0cba010463e804916bd00460128013001a) (q (ReplayFast.packedGroup 1 0x6c2f08000800b0004002800d0071001600080050032178400e803b0a7e0dec353869b05aa1774018803d18fa00ba002c021000a00060008021004d) (ReplayFast.packedGroup 0 0xc00780050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19865 : (runProg 6 (evenMask 217) (s19865,get4 s19865 0) p19865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h90 h93 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5170 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1124 u94 94),Z6771,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z7663,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨Z269,(R Z5493 u127 127),Z269,Z269⟩,⟨(R u12 Z1414 12),Z6862,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u12 Z2262 12),Z3719⟩,⟨⟨Z519,Z5687,Z519,Z519⟩,⟨Z1755,Z7211,Z1755,Z1755⟩,Z2491,Z4218⟩,⟨⟨(R u65 Z843 65),(R Z5820 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u117 117),(R Z7464 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2834,Z4993⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5188 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z6796,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u74 Z2171 74),Z7713,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3437⟩,⟨⟨(R u71 Z320 71),(R Z5594 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1582 93),Z6908,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2310,Z3782⟩,⟨⟨(R u12 Z565 12),Z5736,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1793,Z7254,Z1793,Z1793⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4474⟩,⟨⟨(R Z913 u84 84),(R Z5848 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,Z7515,Z1973,Z1973⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5283,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6815,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2219,Z7748,Z2219,Z2219⟩,Z3534⟩,⟨⟨(R u7 Z338 7),(R Z5635 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6987,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u126 Z2384 126),Z3859⟩,⟨⟨Z654,(R Z5767 u127 127),Z654,Z654⟩,⟨Z1827,Z7284,Z1827,Z1827⟩,(R u116 Z2640 116),(R Z4618 u127 127)⟩,⟨⟨Z973,(R (R (R Z5870 u117 117) u120 120) u127 127),Z973,Z973⟩,⟨(R u71 Z2013 71),Z7578,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121),(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5453 u127 127),Z164,Z164⟩,⟨Z1386,Z6840,Z1386,Z1386⟩,⟨Z2240,Z7787,Z2240,Z2240⟩,Z3658⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5663,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1706,Z7175,Z1706,Z1706⟩,Z2431,(R Z4130 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5793 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1858 116),(R Z7427 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z4726 u120 120) u127 127)⟩,⟨⟨Z1076,(R Z6749 u80 80),Z1076,Z1076⟩,⟨Z2058,Z7600,Z2058,Z2058⟩,(R u64 (R u62 Z3268 62) 64),(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5175 u84 84) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z6782 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z7691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨Z288,(R Z5499 u117 117),Z288,Z288⟩,⟨(R u90 Z1433 90),Z6869,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2273,Z3738⟩,⟨⟨(R Z541 u76 76),(R Z5694 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1760,Z7223,Z1760,Z1760⟩,(R (R Z2505 u80 80) u128 128),Z4343⟩,⟨⟨(R u65 Z856 65),(R (R Z5832 u117 117) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z7470 u80 80),Z1928,Z1928⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5192 u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z6801,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2180 74),Z7733,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3454⟩,⟨⟨(R u71 Z326 71),Z5606,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1591 93),Z6916,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2325,Z3787⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R Z5746 u127 127),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1808,Z7260,Z1808,Z1808⟩,(R u116 Z2587 116),Z4486⟩,⟨⟨Z938,(R Z5852 u127 127),Z938,Z938⟩,⟨(R u7 Z1981 7),Z7531,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3021 57),(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5306 u127 127),Z88,Z88⟩,⟨(R u90 (R u74 Z1328 74) 90),Z6821,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2223,Z7753,Z2223,Z2223⟩,Z3610⟩,⟨⟨(R u7 Z342 7),(R Z5642 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z6993,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2391 126),Z3866⟩,⟨⟨(R u74 Z685 74),(R Z5773 u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1836,(R Z7298 u80 80),Z1836,Z1836⟩,(R u116 Z2645 116),Z4666⟩,⟨⟨Z981,(R Z6716 u80 80),Z981,Z981⟩,⟨(R u71 Z2021 71),Z7585,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3095 u52 52) u58 58),(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5469 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1391 u89 89),Z6844,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2244,Z7804,Z2244,Z2244⟩,Z3689⟩,⟨⟨(R u65 Z431 65),Z5670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,(R Z7192 u80 80),Z1726,Z1726⟩,(R Z2450 u127 127),(R Z4150 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5799 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1862,(R Z7440 u80 80),Z1862,Z1862⟩,(R (R Z2740 u54 54) u61 61),(R Z4731 u127 127)⟩,⟨⟨Z1088,Z6754,Z1088,Z1088⟩,⟨Z2074,Z7608,Z2074,Z2074⟩,(R u64 (R u62 Z3278 62) 64),(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5179 u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R Z6786 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z7696,Z2136,Z2136⟩,Z3382⟩,⟨⟨Z295,(R (R Z5505 u117 117) u127 127),Z295,Z295⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6875,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2280,Z3756⟩,⟨⟨(R u12 Z551 12),(R Z5701 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1764,Z7239,Z1764,Z1764⟩,(R u57 Z2518 57),(R Z4367 u127 127)⟩,⟨⟨Z887,(R Z5837 u127 127),Z887,Z887⟩,⟨Z1957,(R Z7485 u80 80),Z1957,Z1957⟩,(R (R Z2877 u117 117) u127 127),(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,Z6807,Z1197,Z1197⟩,⟨Z2196,Z7737,Z2196,Z2196⟩,Z3501⟩,⟨⟨(R u71 Z330 71),(R Z5614 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1612,Z6955,Z1612,Z1612⟩,(R Z2342 u125 125),Z3805⟩,⟨⟨(R Z625 u29 29),Z5754,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1816,Z7268,Z1816,Z1816⟩,(R u116 Z2599 116),(R Z4510 u127 127)⟩,⟨⟨Z958,(R (R Z5861 u120 120) u127 127),Z958,Z958⟩,⟨(R u7 Z1990 7),Z7539,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3031 57),(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5312 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1347,Z6831,Z1347,Z1347⟩,⟨Z2228,Z7760,Z2228,Z2228⟩,Z3633⟩,⟨⟨(R u71 Z363 71),(R Z5648 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),Z7002,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2404,Z3884⟩,⟨⟨(R u7 Z710 7),(R Z5782 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,(R Z7400 u80 80),Z1846,Z1846⟩,(R u116 Z2649 116),(R Z4698 u120 120)⟩,⟨⟨(R Z992 u52 52),Z6721,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2030,Z7590,Z2030,Z2030⟩,(R (R Z3120 u122 122) u128 128),(R Z5129 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5478 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u12 Z1400 12),Z6849,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2252 12),Z7824,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3696⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5676 u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1735,(R Z7197 u80 80),Z1735,Z1735⟩,Z2454,(R Z4166 u84 84)⟩,⟨⟨(R u12 Z776 12),(R Z5808 u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1871,(R Z7448 u80 80),Z1871,Z1871⟩,(R u126 Z2816 126),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨Z1106,Z6759,Z1106,Z1106⟩,⟨(R Z2081 u120 120),Z7623,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3323,(R (R Z5154 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5183 u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z6792 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7701,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u7 Z310 7),Z5588,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1560,Z6903,Z1560,Z1560⟩,(R Z2292 u76 76),Z3775⟩,⟨⟨(R u12 Z555 12),(R Z5705 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1787,Z7249,Z1787,Z1787⟩,(R u121 Z2547 121),(R Z4459 u120 120)⟩,⟨⟨(R u90 Z907 90),(R Z5843 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1965,Z7494,Z1965,Z1965⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5257 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,Z6811,Z1210,Z1210⟩,⟨Z2212,Z7742,Z2212,Z2212⟩,Z3509⟩,⟨⟨Z334,(R Z5624 u127 127),Z334,Z334⟩,⟨(R (R Z1654 u94 94) u128 128),Z6967,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2347 u125 125),Z3830⟩,⟨⟨(R u93 Z641 93),(R Z5760 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1820,Z7274,Z1820,Z1820⟩,Z2629,(R Z4586 u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z5866 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),Z7561,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121),(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5442 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1361,Z6835,Z1361,Z1361⟩,⟨Z2236,Z7767,Z2236,Z2236⟩,Z3645⟩,⟨⟨(R u71 Z370 71),(R Z5652 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1700 65),Z7017,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2425,Z4074⟩,⟨⟨(R u7 Z719 7),(R Z5786 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1850 116),(R Z7412 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2700 116),(R Z4716 u117 117)⟩,⟨⟨(R u93 Z1051 93),Z6726,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2052,Z7594,Z2052,Z2052⟩,(R Z3237 u61 61),(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5489,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u12 Z1404 12),Z6857,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u12 Z2258 12),Z3712⟩,⟨⟨(R u12 Z497 12),Z5680,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1744,Z7203,Z1744,Z1744⟩,(R Z2476 u46 46),(R Z4184 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5813 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z7456 u80 80),Z1899,Z1899⟩,Z2826,(R Z4988 u120 120)⟩,⟨⟨Z1114,Z6765,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z7639,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333,(R Z5158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5171 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),Z6774,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z7688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨Z270,Z5494,Z270,Z270⟩,⟨(R u90 Z1421 90),Z6864,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2269,Z3721⟩,⟨⟨Z535,(R Z5690 u120 120),Z535,Z535⟩,⟨Z1757,Z7217,Z1757,Z1757⟩,(R Z2501 u128 128),Z4318⟩,⟨⟨(R u65 Z847 65),(R Z5822 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),(R Z7465 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2836,Z4994⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z6798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z7714,Z2173,Z2173⟩,Z3439⟩,⟨⟨(R u71 Z321 71),(R Z5595 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1584,Z6909,Z1584,Z1584⟩,(R (R Z2316 u46 46) u61 61),Z3783⟩,⟨⟨(R u12 Z566 12),Z5738,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1796,Z7256,Z1796,Z1796⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4477⟩,⟨⟨Z919,(R (R Z5849 u117 117) u127 127),Z919,Z919⟩,⟨Z1975,Z7516,Z1975,Z1975⟩,Z3018,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5284 u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6817,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2220,Z7749,Z2220,Z2220⟩,Z3546⟩,⟨⟨(R u7 Z339 7),(R Z5637 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,Z6988,Z1659,Z1659⟩,(R u126 Z2386 126),Z3861⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5768,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1829,Z7287,Z1829,Z1829⟩,(R u116 Z2642 116),Z4650⟩,⟨⟨Z975,(R (R Z5871 u117 117) u127 127),Z975,Z975⟩,⟨(R u71 Z2016 71),Z7581,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121),(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5455,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1388 u89 89),Z6841,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2241,Z7798,Z2241,Z2241⟩,Z3661⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5665,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1712,Z7179,Z1712,Z1712⟩,Z2432,(R Z4138 u84 84)⟩,⟨⟨(R u71 Z745 71),Z5794,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1859,(R Z7434 u80 80),Z1859,Z1859⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨Z1077,Z6750,Z1077,Z1077⟩,⟨Z2061,Z7601,Z2061,Z2061⟩,(R u64 (R u62 Z3275 62) 64),(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5176 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z6783 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z7692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨Z289,(R Z5500 u120 120),Z289,Z289⟩,⟨(R (R Z1445 u76 76) u84 84),Z6870,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2274,Z3750⟩,⟨⟨(R Z543 u76 76),(R Z5697 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1761,Z7227,Z1761,Z1761⟩,(R (R Z2506 u80 80) u128 128),(R Z4358 u120 120)⟩,⟨⟨(R Z859 u89 89),(R (R Z5834 u117 117) u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1931,(R Z7471 u80 80),Z1931,Z1931⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z5000⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5219 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,Z6802,Z1189,Z1189⟩,⟨(R Z2183 u122 122),Z7734,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3456⟩,⟨⟨(R u71 Z327 71),(R Z5607 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1604 u127 127),(R Z6938 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2332,Z3789⟩,⟨⟨Z599,(R Z5750 u120 120),Z599,Z599⟩,⟨Z1813,Z7261,Z1813,Z1813⟩,(R u116 Z2589 116),Z4490⟩,⟨⟨Z940,(R Z5854 u120 120),Z940,Z940⟩,⟨(R u7 Z1984 7),Z7532,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57),(R (R Z5070 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5309 u117 117) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z6825,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2224,Z7756,Z2224,Z2224⟩,Z3613⟩,⟨⟨(R u7 Z343 7),(R Z5644 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1674 1),Z6994,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2394 126),Z3868⟩,⟨⟨(R u74 Z696 74),Z5777,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1842 u52 52),Z7322,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2646 116),Z4667⟩,⟨⟨Z982,Z6717,Z982,Z982⟩,⟨(R u71 Z2022 71),Z7587,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u116 Z3105 116),(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5470 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1393 u89 89),Z6845,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u12 Z2246 12),Z7808,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3690⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5671 u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1729,(R Z7193 u80 80),Z1729,Z1729⟩,(R Z2451 u127 127),(R Z4154 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5800,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1863 116),(R Z7444 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2741 u54 54) u61 61),(R Z4732 u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6755,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u120 120),Z7613,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5180 u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z6788 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7697,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z296,(R Z5506 u120 120),Z296,Z296⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6877,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2282,Z3757⟩,⟨⟨(R u12 Z552 12),(R (R Z5702 u117 117) u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1765,Z7241,Z1765,Z1765⟩,(R u121 Z2535 121),Z4422⟩,⟨⟨(R u90 Z895 90),(R Z5840 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1960,(R Z7487 u80 80),Z1960,Z1960⟩,Z2888,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5244 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,Z6808,Z1200,Z1200⟩,⟨Z2198,Z7738,Z2198,Z2198⟩,Z3503⟩,⟨⟨(R u71 Z331 71),Z5615,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1614,Z6961,Z1614,Z1614⟩,(R Z2344 u125 125),Z3806⟩,⟨⟨(R u93 Z628 93),(R Z5757 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1817,Z7269,Z1817,Z1817⟩,(R u116 Z2602 116),Z4518⟩,⟨⟨(R Z964 u84 84),(R Z5862 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z7547,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57),(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5431,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1349,Z6832,Z1349,Z1349⟩,⟨Z2230,Z7762,Z2230,Z2230⟩,Z3635⟩,⟨⟨(R u71 Z364 71),(R (R Z5649 u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),Z7004,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2407,Z3899⟩,⟨⟨(R u7 Z713 7),(R (R Z5783 u117 117) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1847 116),(R Z7403 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2665,(R Z4699 u120 120)⟩,⟨⟨Z1023,Z6723,Z1023,Z1023⟩,⟨Z2041,Z7591,Z2041,Z2041⟩,(R u126 Z3207 126),(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5479,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1401,Z6851,Z1401,Z1401⟩,⟨Z2253,Z7826,Z2253,Z2253⟩,Z3707⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z5677 u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1739,(R Z7198 u80 80),Z1739,Z1739⟩,Z2461,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u12 Z777 12),(R Z5810 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1879,(R Z7449 u80 80),Z1879,Z1879⟩,(R u126 Z2818 126),Z4924⟩,⟨⟨Z1108,Z6760,Z1108,Z1108⟩,⟨(R Z2082 u120 120),Z7627,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3326,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5184 u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),Z6793,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2163,Z7705,Z2163,Z2163⟩,Z3390⟩,⟨⟨(R u7 Z317 7),Z5589,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1578,Z6905,Z1578,Z1578⟩,(R Z2293 u76 76),Z3776⟩,⟨⟨(R u12 Z556 12),(R (R Z5706 u120 120) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1788,Z7250,Z1788,Z1788⟩,(R u121 Z2548 121),Z4462⟩,⟨⟨(R u90 Z908 90),(R Z5844 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1966,Z7497,Z1966,Z1966⟩,(R u121 Z2955 121),(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,Z6812,Z1222,Z1222⟩,⟨Z2213,Z7743,Z2213,Z2213⟩,Z3515⟩,⟨⟨(R u7 Z335 7),(R Z5629 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6970,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u126 Z2377 126),Z3833⟩,⟨⟨(R u93 Z644 93),(R Z5764 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1822,Z7275,Z1822,Z1822⟩,Z2632,Z4594⟩,⟨⟨Z969,(R (R Z5867 u120 120) u127 127),Z969,Z969⟩,⟨(R u71 Z2007 71),Z7563,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3047 121),(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5450 u117 117),Z141,Z141⟩,⟨Z1364,Z6836,Z1364,Z1364⟩,⟨Z2237,Z7769,Z2237,Z2237⟩,Z3651⟩,⟨⟨(R Z386 u80 80),Z5656,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1701 65),Z7027,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2426,Z4114⟩,⟨⟨(R u7 Z720 7),(R (R Z5787 u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1852 116),(R Z7413 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2706 116),(R Z4722 u120 120)⟩,⟨⟨(R u93 Z1054 93),Z6727,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2053,Z7596,Z2053,Z2053⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5135 u84 84) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5490 u117 117),Z247,Z247⟩,⟨(R u12 Z1411 12),Z6858,(R u12 Z1411 12),(R u12 Z1411 12)⟩,Z2259,Z3713⟩,⟨⟨(R u12 Z499 12),(R Z5683 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1746,Z7204,Z1746,Z1746⟩,Z2481,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5814 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,(R Z7457 u80 80),Z1919,Z1919⟩,Z2827,(R Z4990 u127 127)⟩,⟨⟨Z1115,Z6766,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z7643,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335,(R (R Z5162 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5173 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1128 u94 94),(R Z6779 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),Z7689,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨Z271,(R Z5496 u120 120),Z271,Z271⟩,⟨(R u90 Z1424 90),Z6865,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2270,Z3733⟩,⟨⟨Z538,Z5691,Z538,Z538⟩,⟨Z1758,Z7219,Z1758,Z1758⟩,(R (R Z2503 u80 80) u128 128),Z4322⟩,⟨⟨(R u65 Z849 65),(R Z5828 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z7467 u80 80),Z1924,Z1924⟩,Z2838,Z4995⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5190 u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z6799,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u74 Z2175 74),Z7723,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3443⟩,⟨⟨(R u71 Z322 71),(R Z5597 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1585,Z6912,Z1585,Z1585⟩,(R (R Z2318 u46 46) u61 61),Z3784⟩,⟨⟨(R u12 (R Z569 u10 10) 12),(R Z5739 u117 117),(R u12 (R Z569 u10 10) 12),(R u12 (R Z569 u10 10) 12)⟩,⟨Z1799,Z7257,Z1799,Z1799⟩,(R (R Z2585 u54 54) u58 58),Z4478⟩,⟨⟨Z922,(R Z5850 u120 120),Z922,Z922⟩,⟨Z1976,Z7518,Z1976,Z1976⟩,(R u57 Z3019 57),(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5298,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6818,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2221,Z7750,Z2221,Z2221⟩,Z3547⟩,⟨⟨(R u7 Z340 7),(R Z5640 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),Z6991,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2388 126),Z3862⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5771 u120 120),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1831,Z7289,Z1831,Z1831⟩,(R u116 Z2643 116),Z4654⟩,⟨⟨Z976,(R (R Z5872 u120 120) u127 127),Z976,Z976⟩,⟨(R u71 Z2018 71),Z7582,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3069 u127 127),(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5461 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1389 u89 89),Z6842,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2242,Z7799,Z2242,Z2242⟩,Z3663⟩,⟨⟨(R u65 Z424 65),(R Z5668 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,(R Z7189 u80 80),Z1723,Z1723⟩,Z2438,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5795 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1860 116),(R Z7436 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R Z4728 u120 120) u127 127)⟩,⟨⟨Z1079,Z6751,Z1079,Z1079⟩,⟨Z2067,Z7605,Z2067,Z2067⟩,(R u64 (R u62 Z3276 62) 64),(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5177 u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z6784 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z7693,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨Z293,(R Z5502 u127 127),Z293,Z293⟩,⟨(R u93 Z1487 93),Z6871,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2276,Z3753⟩,⟨⟨(R Z544 u76 76),(R Z5698 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1762,Z7231,Z1762,Z1762⟩,(R u57 Z2509 57),Z4362⟩,⟨⟨Z864,(R Z5835 u120 120),Z864,Z864⟩,⟨Z1937,(R Z7479 u80 80),Z1937,Z1937⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6805,Z1193,Z1193⟩,⟨Z2189,Z7735,Z2189,Z2189⟩,Z3495⟩,⟨⟨(R u71 Z328 71),Z5608,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,(R Z6942 u80 80),Z1606,Z1606⟩,Z2334,Z3801⟩,⟨⟨(R Z620 u29 29),(R (R Z5751 u120 120) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1814,Z7265,Z1814,Z1814⟩,(R u116 Z2590 116),Z4494⟩,⟨⟨Z943,(R Z5856 u127 127),Z943,Z943⟩,⟨(R u7 Z1986 7),Z7534,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5310 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z6826,Z1341,Z1341⟩,⟨Z2225,Z7758,Z2225,Z2225⟩,Z3620⟩,⟨⟨(R u7 Z344 7),(R Z5646 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1675 1),Z6995,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2401,Z3875⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5779 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1843 u52 52),Z7353,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2647 116),(R Z4670 u127 127)⟩,⟨⟨Z984,Z6719,Z984,Z984⟩,⟨(R u71 Z2023 71),Z7588,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z3106 116),(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5472 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1394,Z6847,Z1394,Z1394⟩,⟨(R u12 Z2249 12),Z7812,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3691⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5672,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1732,(R Z7194 u80 80),Z1732,Z1732⟩,(R Z2452 u127 127),(R Z4162 u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z5801 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 Z1864 116),(R Z7445 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z2744 u54 54) u61 61),(R Z4908 u84 84)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6756,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2078,Z7614,Z2078,Z2078⟩,(R u64 (R u62 Z3280 62) 64),(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5181 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),(R Z6789 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7698,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z297,(R (R Z5507 u120 120) u127 127),Z297,Z297⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6878,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2285,Z3760⟩,⟨⟨(R u12 Z553 12),(R Z5703 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1771,Z7244,Z1771,Z1771⟩,(R u121 Z2541 121),Z4450⟩,⟨⟨Z897,Z5841,Z897,Z897⟩,⟨Z1961,Z7490,Z1961,Z1961⟩,(R (R Z2901 u52 52) u54 54),Z5042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5246 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z6809,Z1203,Z1203⟩,⟨Z2207,Z7740,Z2207,Z2207⟩,Z3505⟩,⟨⟨(R u71 Z332 71),(R Z5616 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1623,Z6962,Z1623,Z1623⟩,(R Z2345 u125 125),Z3823⟩,⟨⟨(R u93 Z631 93),(R Z5758 u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1818,Z7271,Z1818,Z1818⟩,(R Z2611 u122 122),Z4554⟩,⟨⟨(R Z966 u84 84),(R Z5864 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z7548,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57),(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5440 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1355,Z6833,Z1355,Z1355⟩,⟨Z2232,Z7763,Z2232,Z2232⟩,Z3642⟩,⟨⟨(R u71 Z366 71),(R Z5650 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),Z7005,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2413,Z3927⟩,⟨⟨(R u7 Z714 7),(R Z5784 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1848,(R Z7404 u80 80),Z1848,Z1848⟩,(R u116 Z2694 116),Z4702⟩,⟨⟨(R Z1044 u29 29),Z6724,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2042,Z7592,Z2042,Z2042⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5480 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u12 Z1402 12),Z6852,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2255 12),Z7827,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3708⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5678,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1740,(R Z7199 u80 80),Z1740,Z1740⟩,Z2463,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨Z811,(R (R Z5811 u117 117) u120 120),Z811,Z811⟩,⟨Z1893,(R Z7450 u80 80),Z1893,Z1893⟩,(R (R Z2821 u117 117) u120 120),Z4930⟩,⟨⟨Z1109,Z6761,Z1109,Z1109⟩,⟨Z2083,Z7629,Z2083,Z2083⟩,Z3327,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5186 u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),Z6794,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u74 Z2166 74),Z7707,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3425⟩,⟨⟨(R u71 Z318 71),Z5591,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1580 93),Z6906,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2294 u76 76),Z3778⟩,⟨⟨(R u12 Z563 12),(R Z5707 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1790,Z7252,Z1790,Z1790⟩,(R Z2556 u117 117),(R Z4466 u127 127)⟩,⟨⟨Z909,(R Z5846 u127 127),Z909,Z909⟩,⟨Z1969,Z7508,Z1969,Z1969⟩,(R u121 Z2956 121),(R (R Z5055 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5267 u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1229 u84 84),Z6813,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2216,Z7744,Z2216,Z2216⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R Z5631 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6978,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u126 Z2380 126),Z3854⟩,⟨⟨Z647,(R Z5765 u120 120),Z647,Z647⟩,⟨Z1823,Z7279,Z1823,Z1823⟩,(R Z2634 u52 52),(R Z4610 u120 120)⟩,⟨⟨Z971,(R Z5868 u127 127),Z971,Z971⟩,⟨(R u71 Z2010 71),Z7567,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121),(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5451 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1373,Z6838,Z1373,Z1373⟩,⟨Z2238,Z7772,Z2238,Z2238⟩,Z3653⟩,⟨⟨(R u1 Z398 1),(R Z5659 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1703 65),Z7031,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2428,(R Z4118 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5788 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1854 116),(R Z7416 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R u116 Z2713 116) u120 120),(R Z4723 u120 120)⟩,⟨⟨(R u93 Z1060 93),Z6728,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2054,Z7597,Z2054,Z2054⟩,(R u64 (R u62 Z3266 62) 64),(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5491 u120 120),Z267,Z267⟩,⟨Z1412,Z6859,Z1412,Z1412⟩,(R u12 Z2260 12),Z3715⟩,⟨⟨(R u12 Z500 12),(R Z5684 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1749,Z7206,Z1749,Z1749⟩,Z2482,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u1 Z827 1),(R (R Z5815 u120 120) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u117 117),(R Z7461 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2830,Z4991⟩,⟨⟨Z1121,Z6768,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z7645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3337,(R Z5163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5174 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z6780 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z7690,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨Z287,(R Z5498 u127 127),Z287,Z287⟩,⟨Z1427,Z6866,Z1427,Z1427⟩,Z2271,Z3737⟩,⟨⟨(R Z540 u76 76),(R Z5692 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1759,Z7220,Z1759,Z1759⟩,(R (R Z2504 u80 80) u128 128),Z4342⟩,⟨⟨(R u65 Z853 65),(R Z5831 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z7469 u80 80),Z1925,Z1925⟩,Z2843,Z4996⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z6800,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2177 74),Z7727,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R Z5605 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1590 93),Z6913,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2320 u46 46) u61 61),Z3786⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z5744 u120 120),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1805,Z7258,Z1805,Z1805⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4485⟩,⟨⟨Z926,(R (R Z5851 u120 120) u127 127),Z926,Z926⟩,⟨Z1977,Z7522,Z1977,Z1977⟩,(R u57 Z3020 57),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5304 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1251 57),Z6819,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2222,Z7751,Z2222,Z2222⟩,Z3572⟩,⟨⟨(R u7 Z341 7),Z5641,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z6992,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2390 126),Z3863⟩,⟨⟨(R u74 Z683 74),Z5772,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1833,(R Z7294 u80 80),Z1833,Z1833⟩,(R u116 Z2644 116),(R Z4662 u120 120)⟩,⟨⟨Z978,Z6714,Z978,Z978⟩,⟨(R u71 Z2019 71),Z7584,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071,(R (R Z5124 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5462,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1390 u89 89),Z6843,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2243,Z7800,Z2243,Z2243⟩,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5669 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1724,(R Z7191 u80 80),Z1724,Z1724⟩,(R Z2448 u127 127),(R Z4144 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5798 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1861 116),(R Z7437 u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2735,(R Z4730 u127 127)⟩,⟨⟨Z1082,Z6753,Z1082,Z1082⟩,⟨Z2071,Z7607,Z2071,Z2071⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5145 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5178 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z6785 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,Z7694,Z2131,Z2131⟩,Z3380⟩,⟨⟨Z294,(R (R Z5503 u117 117) u120 120),Z294,Z294⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6874,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2279,Z3754⟩,⟨⟨Z545,(R Z5699 u120 120),Z545,Z545⟩,⟨Z1763,Z7238,Z1763,Z1763⟩,(R u57 Z2512 57),(R Z4366 u127 127)⟩,⟨⟨Z877,(R (R Z5836 u120 120) u127 127),Z877,Z877⟩,⟨Z1953,(R Z7483 u80 80),Z1953,Z1953⟩,(R (R Z2876 u120 120) u127 127),Z5012⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5221 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,Z6806,Z1195,Z1195⟩,⟨Z2194,Z7736,Z2194,Z2194⟩,Z3500⟩,⟨⟨(R u71 Z329 71),Z5611,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1611,Z6950,Z1611,Z1611⟩,Z2336,Z3803⟩,⟨⟨Z621,(R Z5752 u127 127),Z621,Z621⟩,⟨Z1815,Z7267,Z1815,Z1815⟩,(R u116 Z2598 116),(R Z4502 u120 120)⟩,⟨⟨Z956,(R Z5860 u120 120),Z956,Z956⟩,⟨(R u7 Z1987 7),Z7535,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3030 57),(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5311 u120 120) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1346,Z6829,Z1346,Z1346⟩,⟨Z2226,Z7759,Z2226,Z2226⟩,Z3632⟩,⟨⟨(R u71 Z361 71),(R (R Z5647 u117 117) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z7001,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2402,Z3881⟩,⟨⟨(R u7 Z707 7),(R Z5780 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u52 52),(R Z7398 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2648 116),(R Z4696 u117 117)⟩,⟨⟨Z987,Z6720,Z987,Z987⟩,⟨Z2024,Z7589,Z2024,Z2024⟩,(R u116 Z3117 116),(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1399,Z6848,Z1399,Z1399⟩,⟨(R u12 Z2251 12),Z7823,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3692⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5673,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1734,(R Z7195 u80 80),Z1734,Z1734⟩,(R Z2453 u127 127),(R Z4163 u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z5807 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1866,(R Z7446 u80 80),Z1866,Z1866⟩,(R u126 Z2815 126),(R Z4914 u84 84)⟩,⟨⟨Z1103,Z6757,Z1103,Z1103⟩,⟨(R Z2079 u120 120),Z7622,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3319,(R (R Z5153 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5182 u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z6790 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7700,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z298,(R Z5508 u127 127),Z298,Z298⟩,⟨Z1553,Z6880,Z1553,Z1553⟩,(R Z2290 u76 76),Z3763⟩,⟨⟨(R u12 Z554 12),(R (R Z5704 u117 117) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1773,Z7248,Z1773,Z1773⟩,(R u121 Z2542 121),(R Z4458 u120 120)⟩,⟨⟨(R u90 Z899 90),(R Z5842 u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1962,Z7491,Z1962,Z1962⟩,(R u57 Z2945 57),(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5255 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1205,Z6810,Z1205,Z1205⟩,⟨Z2210,Z7741,Z2210,Z2210⟩,Z3506⟩,⟨⟨(R u71 Z333 71),(R Z5622 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1637,Z6965,Z1637,Z1637⟩,(R Z2346 u125 125),Z3829⟩,⟨⟨(R u93 Z635 93),Z5759,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1819,Z7273,Z1819,Z1819⟩,Z2613,Z4562⟩,⟨⟨(R Z967 u84 84),(R (R Z5865 u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z7557,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57),(R (R Z5099 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,Z6834,Z1358,Z1358⟩,⟨Z2233,Z7765,Z2233,Z2233⟩,Z3644⟩,⟨⟨(R u71 Z367 71),(R (R Z5651 u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),Z7012,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2423,Z3955⟩,⟨⟨(R u7 Z716 7),(R (R Z5785 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1849,(R Z7407 u80 80),Z1849,Z1849⟩,(R u116 Z2695 116),(R Z4707 u127 127)⟩,⟨⟨Z1046,Z6725,Z1046,Z1046⟩,⟨Z2047,Z7593,Z2047,Z2047⟩,(R u64 Z3219 64),(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5487 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1403,Z6856,Z1403,Z1403⟩,⟨(R u12 Z2257 12),Z7845,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3710⟩,⟨⟨(R u12 Z496 12),(R Z5679 u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1741,(R Z7201 u80 80),Z1741,Z1741⟩,Z2472,(R Z4182 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5812 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R Z7452 u80 80),Z1894,Z1894⟩,Z2825,(R Z4963 u120 120)⟩,⟨⟨Z1112,Z6763,Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z7633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328,(R Z5157 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z6795,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u74 Z2169 74),Z7708,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3434⟩,⟨⟨(R u71 Z319 71),Z5592,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1581 93),Z6907,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2295,Z3780⟩,⟨⟨(R u12 Z564 12),Z5723,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1791,Z7253,Z1791,Z1791⟩,Z2560,(R Z4467 u127 127)⟩,⟨⟨(R u90 Z910 90),(R (R Z5847 u117 117) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1972,Z7512,Z1972,Z1972⟩,(R u121 Z2961 121),(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5276 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6814,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2217,Z7747,Z2217,Z2217⟩,Z3531⟩,⟨⟨(R u7 Z337 7),Z5633,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6983,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u126 Z2382 126),Z3858⟩,⟨⟨Z652,Z5766,Z652,Z652⟩,⟨Z1825,Z7283,Z1825,Z1825⟩,(R Z2635 u52 52),Z4614⟩,⟨⟨Z972,(R (R Z5869 u117 117) u120 120),Z972,Z972⟩,⟨(R u71 Z2012 71),Z7568,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3058 121),(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5452,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1375,Z6839,Z1375,Z1375⟩,⟨Z2239,Z7778,Z2239,Z2239⟩,Z3656⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5662 u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z1704 65),(R Z7173 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2429,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5792 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1856 116),(R Z7419 u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z4724 u120 120)⟩,⟨⟨(R Z1072 u117 117),Z6730,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2055,Z7598,Z2055,Z2055⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨Z268,Z5492,Z268,Z268⟩,⟨(R u12 Z1413 12),Z6860,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u12 Z2261 12),Z3716⟩,⟨⟨(R u12 Z503 12),(R Z5686 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1752,Z7208,Z1752,Z1752⟩,Z2485,Z4208⟩,⟨⟨(R u65 Z840 65),(R Z5816 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),(R Z7463 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2832,Z4992⟩,⟨⟨(R Z1123 u94 94),Z6769,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z7659,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351,(R (R Z5164 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19865 ok19865)
