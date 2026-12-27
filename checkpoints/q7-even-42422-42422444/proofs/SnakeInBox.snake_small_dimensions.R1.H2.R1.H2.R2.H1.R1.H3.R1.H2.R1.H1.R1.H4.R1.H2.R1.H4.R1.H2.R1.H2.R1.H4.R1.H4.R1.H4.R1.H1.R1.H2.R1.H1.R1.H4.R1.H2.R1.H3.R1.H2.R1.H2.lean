import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s13636 : Store4 := (node (node (node (node (node (lf 155659) (lf 1482805) (lf 3244321) (lf 98962489540660)) (node (lf 1812111379) (lf 40136939708425) (lf 756688306724732952) (lf 117655797940296)) (node (lf 18143888187405) (lf 9076798002144061571222) (lf 810733702887145500) (lf 972865489569316872)) (node (lf 3288670247) (lf 130857656139978) (lf 954862088592457780) (lf 972865490777276442))) (node (node (lf 1122313) (lf 1107989974220161174) (lf 3457353) (lf 1053959972629168180)) (node (lf 14295670933) (lf 114362968260748) (lf 7896017195049270280216) (lf 15302492256)) (node (lf 10805829787) (lf 122060489244826) (lf 810742502201393192) (lf 972886380290555912)) (node (lf 1044931881915941000) (lf 679987) (lf 15302230088) (lf 972891879727824932))) (node (node (lf 13758734477) (lf 1414162721943142426) (lf 3440993) (lf 954863182198407222)) (node (lf 2214797335) (lf 1712209) (lf 83569326751768) (lf 125358687649878)) (node (lf 10805813393) (lf 193520556818512) (lf 1026919682361688104) (lf 1044939576550342668)) (node (lf 95119165653132) (lf 7986798679) (lf 1035945573582946390) (lf 127557845729322))) (node (node (lf 3288473613) (lf 1450145) (lf 3219847) (lf 100063611977782)) (node (lf 972865490711134344) (lf 186922681532436) (lf 128653061783576) (lf 15704457312)) (node (lf 1026919682631073957) (lf 128108608643271) (lf 125358017151016) (lf 972891878654083092)) (node (lf 16040583343) (lf 3178765) (lf 7822239241346715402292) (lf 1044949475913236548)))) (node (node (node (lf 1613961) (lf 12148162724) (lf 3260711) (lf 98964100153396)) (node (lf 46732801155093) (lf 1477224663142154248) (lf 810742501127651352) (lf 15301607496)) (node (lf 88521223397517) (lf 119311441764505) (lf 125354795139100) (lf 1044925282630533128)) (node (lf 26940786647049) (lf 1071985919098699946) (lf 125356406571060) (lf 1044925284241145888))) (node (node (lf 92919001391241) (lf 3691421721) (lf 3424597) (lf 1053962171652456500)) (node (lf 84022336846697872777953286) (lf 6376005711) (lf 1053941279052169240) (lf 15302492280)) (node (lf 12819095707) (lf 53332690034775) (lf 981879288041783336) (lf 1044949471886704648)) (node (lf 129205167038635) (lf 2023603) (lf 116561924161620) (lf 7010555472807673069606))) (node (node (lf 385055) (lf 104466155454618) (lf 3457393) (lf 100063611781174)) (node (lf 1677893641) (lf 14027440272) (lf 112160387366936) (lf 125358687846486)) (node (lf 2886000675) (lf 1859683) (lf 7822239234749645635624) (lf 972859992816402452)) (node (lf 4228259887) (lf 16577650871) (lf 119858311135322) (lf 972886382974910512))) (node (node (lf 3288604689) (lf 14295867589) (lf 3408255) (lf 125356808405050)) (node (lf 85232590831888008332066826) (lf 117112082825364) (lf 128653061980184) (lf 1044912088490803208)) (node (lf 100617059377319) (lf 131407143297191) (lf 1026938374059638824) (lf 972865490508840982)) (node (lf 11879702697) (lf 3162383) (lf 1026920782678638644) (lf 1044949476047454278)))) (node (node (node (lf 1351829) (lf 1499191) (lf 3211569) (lf 128656552132660)) (node (lf 99516339658901) (lf 129207314784459) (lf 94568201322520) (lf 15301804104)) (node (lf 87971467575436) (lf 119311374647448) (lf 125358017052700) (lf 1044926382142177288)) (node (lf 128104984289447) (lf 131407411994799) (lf 112162401255478) (lf 972891879459389472))) (node (node (lf 352267) (lf 8120623129) (lf 3490135) (lf 128654940831796)) (node (lf 100066162573463) (lf 14966989007) (lf 8043600154838469885976) (lf 125358553432148)) (node (lf 14966841503) (lf 122610245099727) (lf 94569275260968) (lf 1044957168468213768)) (node (lf 128655344124075) (lf 135255098540210) (lf 126457528811622) (lf 1044939578295173158))) (node (node (lf 1695889) (lf 4228341815) (lf 3252619) (lf 1026937275487518774)) (node (lf 88520954929289) (lf 6107603027) (lf 954846691940007960) (lf 119854821277786)) (node (lf 125905692598437) (lf 128108474425509) (lf 1026920781873332264) (lf 1044925283435839508)) (node (lf 11879702695) (lf 210014640652350) (lf 11543707744) (lf 127557845778480))) (node (node (lf 14026940557) (lf 1630279) (lf 1026906487148216344) (lf 102262635233338)) (node (lf 120409073901723) (lf 12618104422856248672326) (lf 810742501396086812) (lf 1044916486537379848)) (node (lf 100067236446375) (lf 9076843046387410583718) (lf 125355600642088) (lf 1044926383081701398)) (node (lf 11879653521) (lf 3227927) (lf 837768493180338228) (lf 127557846040656)))) (node (node (node (lf 73735) (lf 100617327796375) (lf 3309881) (lf 8043744285419708792884)) (node (lf 117110136316053) (lf 128657491869899) (lf 6715425574329711493144) (lf 125358554316884)) (node (lf 2214846487) (lf 1558297154224275530) (lf 125354795335708) (lf 1044939576281907208)) (node (lf 792726454291169416) (lf 131407076245678) (lf 100067101835318) (lf 1044926384021225508))) (node (node (lf 112710479126669) (lf 8120508441) (lf 3539291) (lf 1053968768722321460)) (node (lf 1253401) (lf 16040714443) (lf 819738703118647320) (lf 1035944470581657684)) (node (lf 10625756950164884619280) (lf 122610177982622) (lf 7822230227550390878248) (lf 1044925282898968588)) (node (lf 97318390243469) (lf 8121147447) (lf 116559776251988) (lf 999917875672891430))) (node (node (lf 113261375897744) (lf 860289795624386718) (lf 3449251) (lf 1053962171786674230)) (node (lf 119307817394313) (lf 14698602707) (lf 1053959970750119960) (lf 126459138850912)) (node (lf 12148121765) (lf 1044961022799544484) (lf 963862685005971496) (lf 972874286467776532)) (node (lf 12819226795) (lf 3178761) (lf 126455380901990) (lf 1071975471321563198))) (node (node (lf 14027071633) (lf 15436726471) (lf 6715371531134182948888) (lf 13691191368)) (node (lf 1286173) (lf 122610110881943) (lf 94568469954588) (lf 7305586267904576503816)) (node (lf 1384489) (lf 15638249700) (lf 128654135722024) (lf 1044942875756363798)) (node (lf 3959873587) (lf 3391773) (lf 112162266218548) (lf 130857454731374))))) (node (node (node (node (lf 1155209) (lf 3557072917) (lf 3277089) (lf 125356405751860)) (node (lf 1220629) (lf 44535120453641) (lf 1026913084218081304) (lf 119853210615880)) (node (lf 1279039888305635348) (lf 9076770979996205891734) (lf 819740898920677404) (lf 1044923083607244808)) (node (lf 26940786663433) (lf 130857656139946) (lf 963869287847215156) (lf 1044931880908357658))) (node (node (lf 9740061028098951421958) (lf 1107986125593821334) (lf 3490121) (lf 963869284357554228)) (node (lf 954862087519273109) (lf 112713499443340) (lf 8043591147639215128600) (lf 13691191392)) (node (lf 10805829783) (lf 122060489179290) (lf 819749701456150568) (lf 1044943974328483848)) (node (lf 1400875) (lf 1666396739890462770) (lf 126455380754504) (lf 999917875538673700))) (node (node (lf 112711552966797) (lf 105015911276699) (lf 3490145) (lf 981884780365283382)) (node (lf 1677910025) (lf 6510223433) (lf 125354526703640) (lf 1035945568885276758)) (node (lf 10805780625) (lf 193520556818464) (lf 810740299956912168) (lf 972891878117212172)) (node (lf 96768634421388) (lf 7986667575) (lf 128657223155798) (lf 1044939578966261808))) (node (node (lf 5435957261) (lf 12752126112) (lf 3416479) (lf 128658162761782)) (node (lf 972865490711117960) (lf 118761551708356) (lf 83570937561112) (lf 126459138998374)) (node (lf 30239724216359) (lf 131407277777095) (lf 128656552034344) (lf 1044949472692011028)) (node (lf 1450033) (lf 3195149) (lf 7896026217641687826484) (lf 127557845942340)))) (node (node (node (lf 1220749) (lf 12148162708) (lf 3309863) (lf 954875283268862004)) (node (lf 46732801187861) (lf 1663051) (lf 94568201125912) (lf 8053850184)) (node (lf 86322065875085) (lf 14564376788) (lf 85769960620060) (lf 7010510420318724866056)) (node (lf 2751766537) (lf 1957999) (lf 128654941454388) (lf 1044926383752790048))) (node (node (lf 92369178460297) (lf 8120623157) (lf 3490133) (lf 981883682867068980)) (node (lf 118208171548823) (lf 6375989319) (lf 810731503863889944) (lf 126457528385638)) (node (lf 14966579355) (lf 6510338139) (lf 94569275064360) (lf 999917873659625480)) (node (lf 102266259734699) (lf 1859795) (lf 117661435789398) (lf 972874287675736102))) (node (node (lf 81605370723245044590002182) (lf 104466155389082) (lf 3482023) (lf 125358017265718)) (node (lf 2214797321) (lf 14027423888) (lf 125358017019928) (lf 1053968771004022870)) (node (lf 1351717) (lf 15504023779) (lf 7896026211044618059816) (lf 972862191839690772)) (node (lf 3154468903) (lf 25233924214) (lf 15302230112) (lf 972891880533131312))) (node (node (lf 5436219409) (lf 15369609413) (lf 3441023) (lf 102262635036730)) (node (lf 102815008792731) (lf 118761551593620) (lf 918826693429624860) (lf 5534689829625983565832)) (node (lf 127005338443943) (lf 9076870068535266394310) (lf 963862687287787560) (lf 1044925283570057238)) (node (lf 11879686313) (lf 3195157) (lf 8486322028001467220020) (lf 127557845958726)))) (node (node (node (lf 1613973) (lf 4228309031) (lf 3244337) (lf 112162266611764)) (node (lf 117108525703317) (lf 129207314800843) (lf 125355869536280) (lf 128658296324168)) (node (lf 86321998758028) (lf 14564376728) (lf 1026937273742688284) (lf 972874285662470152)) (node (lf 128104447402121) (lf 131407344877774) (lf 981884785868357686) (lf 127557845647392))) (node (node (lf 1155085) (lf 3557105689) (lf 3359067) (lf 98964100350004)) (node (lf 117658348617879) (lf 16040730831) (lf 819738701508034584) (lf 128658163007572)) (node (lf 1318945) (lf 122610245099679) (lf 6715425583125804515368) (lf 972858892767887372)) (node (lf 97318390292645) (lf 991351) (lf 15705145516) (lf 972885282792177702))) (node (node (lf 1433759) (lf 12819325111) (lf 3375481) (lf 954863184614424630)) (node (lf 119307817394327) (lf 6107619411) (lf 8043744270026546003992) (lf 1035953273251348570)) (node (lf 12148088997) (lf 128108474179749) (lf 1053942379637555240) (lf 972868788909555732)) (node (lf 12819243183) (lf 210014640521278) (lf 15705342124) (lf 1071975470382039088))) (node (node (lf 11879456905) (lf 56630687899719) (lf 702645112806801432) (lf 128658162794554)) (node (lf 102265185861787) (lf 12618104422856248672278) (lf 112161730035740) (lf 5903633718300100444168)) (node (lf 126455515512999) (lf 9076870068535266164902) (lf 92367030583336) (lf 1044931880639922198)) (node (lf 797232803100295312) (lf 3277079) (lf 1026922981701926964) (lf 1071975472529522768)))) (node (node (node (lf 188423) (lf 135801968320663) (lf 3391803) (lf 963869282746941492)) (node (lf 12147990677) (lf 114912724082885) (lf 810731500642664472) (lf 125358688534614)) (node (lf 4228128799) (lf 1558297154224275482) (lf 128653330219036) (lf 972885280778911752)) (node (lf 1044931881915957412) (lf 909393) (lf 102266125090874) (lf 972874287541518372))) (node (node (lf 112711552868493) (lf 1405152774043533336) (lf 3318163) (lf 1035926878395613236)) (node (lf 18143619768341) (lf 14966972615) (lf 112160387170328) (lf 128657088512084)) (node (lf 10805829789) (lf 122610177917086) (lf 7896017203845363302440) (lf 1044926382410612748)) (node (lf 792728653582860428) (lf 974951) (lf 981902378054402134) (lf 127557845696550))) (node (node (lf 1187857) (lf 12819243169) (lf 3473785) (lf 981884782378696758)) (node (lf 720660063086346376) (lf 186922681647172) (lf 981868288093667352) (lf 15705342048)) (node (lf 125906229502117) (lf 125909249589412) (lf 92365419773992) (lf 1044931880505704468)) (node (lf 16040452267) (lf 3227913) (lf 15704883320) (lf 972886384317087812))) (node (node (lf 14027202705) (lf 15436792007) (lf 756688305114120216) (lf 116556286296136)) (node (lf 18143888236565) (lf 119311441649815) (lf 6715425576528734748700) (lf 972859992011096072)) (node (lf 26940786663461) (lf 128108541542568) (lf 819754099771097140) (lf 972891878788300822)) (node (lf 12282405043) (lf 3440925) (lf 954862082686779444) (lf 12282405043))))) (node (node (node (node (lf 1220745) (lf 1387137825643986964) (lf 3162407) (lf 1035926877187407924)) (node (lf 29139004497941) (lf 44535120437257) (lf 1053934681982304280) (lf 125358956036168)) (node (lf 1279039888305586188) (lf 9076798002144061472918) (lf 1026920781068025884) (lf 7674584199774221926408)) (node (lf 2751782921) (lf 130857655943338) (lf 981883686356729908) (lf 972881983451938842))) (node (node (lf 9740205143287027277830) (lf 1107989974220062870) (lf 3375445) (lf 981883681256456244)) (node (lf 1237015) (lf 114362968211596) (lf 810731502253277208) (lf 126459139686502)) (node (lf 14966595743) (lf 120410617757850) (lf 112161730134056) (lf 1044946173351772168)) (node (lf 1342097980609806346) (lf 2023651) (lf 15704883272) (lf 127557845680164))) (node (node (lf 253969) (lf 105015911211163) (lf 3514795) (lf 125356539969590)) (node (lf 18143619751945) (lf 53331750363153) (lf 128653061586968) (lf 117655798022230)) (node (lf 725166411895472272) (lf 1585320401457250336) (lf 819747495990444072) (lf 127557845483532)) (node (lf 3288719403) (lf 16577781975) (lf 117659287879766) (lf 972885283463266352))) (node (node (lf 2214731785) (lf 1613893) (lf 3359103) (lf 125356540362806)) (node (lf 1269787) (lf 118761551708308) (lf 128658162515992) (lf 15705342072)) (node (lf 88858040197222780681601030) (lf 131407277777063) (lf 112161461305384) (lf 999917874464931860)) (node (lf 1369121227842846736) (lf 3244301) (lf 8043600170231632674868) (lf 1044957172494745668)))) (node (node (node (lf 1351821) (lf 99517749035156) (lf 3162411) (lf 981896881033134132)) (node (lf 10182836931263069331474) (lf 120410416455883) (lf 112161730002968) (lf 126459138850888)) (node (lf 88521223348365) (lf 119311374647448) (lf 963882480913006620) (lf 7674593206973476683784)) (node (lf 3288670217) (lf 909415) (lf 98967590207540) (lf 1044931881311010848))) (node (node (lf 106507) (lf 3691323417) (lf 3359063) (lf 125356405948468)) (node (lf 118209782161559) (lf 14027448523) (lf 819738699897421848) (lf 15705145464)) (node (lf 12819095703) (lf 6510338135) (lf 125355869667368) (lf 127557845450760)) (node (lf 128654538801323) (lf 1859763) (lf 13691617376) (lf 1044931881713664038))) (node (node (lf 1302673) (lf 102816283967642) (lf 3391859) (lf 128656552149046)) (node (lf 88520954929301) (lf 1728595) (lf 1026937273474252824) (lf 128657222729814)) (node (lf 99517413531813) (lf 15772459235) (lf 8043600163634562908200) (lf 972865490374623252)) (node (lf 7449600047) (lf 7449862207) (lf 126455380754528) (lf 1044949474571059248))) (node (node (lf 10805715085) (lf 15369674949) (lf 3506559) (lf 125358017298490)) (node (lf 120407194837147) (lf 1761367) (lf 756690505747988508) (lf 5903624711100845686792)) (node (lf 127005875314855) (lf 9076870068535266394278) (lf 1026940573082927144) (lf 6494001593950499291158)) (node (lf 97318390276241) (lf 3227925) (lf 1053942380442861620) (lf 1044957172628963398)))) (node (node (node (lf 1613989) (lf 4228309015) (lf 3391797) (lf 1026937275353301044)) (node (lf 12147957909) (lf 119860593524939) (lf 128654404419608) (lf 126451891093576)) (node (lf 87971467526284) (lf 14564360344) (lf 954848890963263516) (lf 1044931879700398088)) (node (lf 128104984289445) (lf 131407344877742) (lf 125356540788790) (lf 7674593222366639472676))) (node (node (lf 1206980094371930122) (lf 8120606761) (lf 3391835) (lf 128658162745396)) (node (lf 117659959230615) (lf 13893198023) (lf 1026920780799590424) (lf 125358553628756)) (node (lf 53328528777241) (lf 122610177982670) (lf 810740296735686696) (lf 972862191302819852)) (node (lf 97318390292621) (lf 8121147495) (lf 13691617400) (lf 972891879862042662))) (node (node (lf 1695903) (lf 12819292335) (lf 3408249) (lf 963870383869182006)) (node (lf 119307280507017) (lf 14430150867) (lf 963853889584152600) (lf 128658163056730)) (node (lf 125906229469349) (lf 127558718603460) (lf 819747499211669544) (lf 1044926382947483668)) (node (lf 16040468655) (lf 3318163) (lf 15302230136) (lf 1071984266475061296))) (node (node (lf 14026940553) (lf 127008023109831) (lf 774711505085333528) (lf 125356808798266)) (node (lf 119857371906203) (lf 12618104419007622332438) (lf 954857689472204828) (lf 6124994647185017716744)) (node (lf 126456052383911) (lf 9076870067985174806694) (lf 128658162647080) (lf 972881983183503382)) (node (lf 3691421747) (lf 3293463) (lf 1053944579466149940) (lf 1044957173300052048)))) (node (node (node (lf 319495) (lf 855784546461073558) (lf 3522875) (lf 1026938374864945204)) (node (lf 14295474325) (lf 114362968260804) (lf 918833290231054360) (lf 117661435363414)) (node (lf 6375612447) (lf 120410684874907) (lf 128658162548764) (lf 1044942874816839688)) (node (lf 1044928033423917192) (lf 663601) (lf 117659287601224) (lf 1044931881579446308))) (node (node (lf 11611119757) (lf 1414164371814629418) (lf 3375457) (lf 128654941028404)) (node (lf 1677910037) (lf 16040714439) (lf 954846689523990552) (lf 1026940576169934934)) (node (lf 10805829785) (lf 122609909481630) (lf 8043591156435308150824) (lf 1044931879968833548)) (node (lf 96768634470564) (lf 974935) (lf 117659287683158) (lf 1044957170481479718))) (node (node (lf 1140957193) (lf 1564849) (lf 3506553) (lf 125356540166198)) (node (lf 972865490711134356) (lf 186922681647124) (lf 1026940572009185304) (lf 15301804128)) (node (lf 15369347237) (lf 127558718357668) (lf 125355600445480) (lf 972881983049285652)) (node (lf 12819226791) (lf 3260681) (lf 819754093060210740) (lf 1044943978355015748))) (node (node (lf 7674638256168252833928) (lf 126458200178887) (lf 7822176175558769311768) (lf 981902372551442504)) (node (lf 18143888236557) (lf 9076798002144061571270) (lf 1026919681556381724) (lf 1044917586049024008)) (node (lf 2751782949) (lf 15638249640) (lf 98967589814324) (lf 1044949472826228758)) (node (lf 12550840499) (lf 3178785) (lf 963869282075738164) (lf 12550840499))))) (node (node (node (node (lf 1351817) (lf 99517816152213) (lf 3227943) (lf 128654940635188)) (node (lf 46731190542357) (lf 1477224663142154308) (lf 756688308335345688) (lf 119854821228616)) (node (lf 88521223397525) (lf 9076798001593970114710) (lf 819740902141902876) (lf 972867688592605192)) (node (lf 3288670245) (lf 129207784521898) (lf 98967590010932) (lf 127557845598234))) (node (node (lf 11342651529) (lf 3691421737) (lf 3391829) (lf 1026940573888233524)) (node (lf 47832447000599) (lf 1695823) (lf 1026919681287946264) (lf 15705342156)) (node (lf 10671579287) (lf 1826911) (lf 963864889532268584) (lf 972891877848776712)) (node (lf 129204361732267) (lf 2023635) (lf 11543707720) (lf 1071975469576732708))) (node (node (lf 385041) (lf 104466155454634) (lf 3285391) (lf 128655074852918)) (node (lf 2214797333) (lf 14027440332) (lf 83570937364504) (lf 1035953272982913110)) (node (lf 2885984291) (lf 193520556703776) (lf 918834390816440360) (lf 5903633724897170210836)) (node (lf 3288719399) (lf 16577781943) (lf 1035947772606201946) (lf 1044942877501194288))) (node (node (lf 3288473609) (lf 125908377247941) (lf 3383707) (lf 128655075246134)) (node (lf 50031738724379) (lf 972894631594852500) (lf 125354527096856) (lf 128658296471654)) (node (lf 88859811120685952419553286) (lf 128108608413863) (lf 1026937274547994664) (lf 127557845549076)) (node (lf 11879702701) (lf 3260685) (lf 819754094670823476) (lf 972891882009526342)))) (node (node (node (lf 1613965) (lf 12148048020) (lf 3178801) (lf 125358017249332)) (node (lf 10537345173) (lf 129206509478091) (lf 954857689203769368) (lf 15705342024)) (node (lf 87971467575444) (lf 119311374647448) (lf 112160655802396) (lf 972868788104249352)) (node (lf 97318121824421) (lf 131407411994831) (lf 100067101442102) (lf 1044939577892519968))) (node (node (lf 221195) (lf 8120623145) (lf 3424599) (lf 1035926877187604532)) (node (lf 118209782210711) (lf 14027448519) (lf 918834389742698520) (lf 1053959974776651860)) (node (lf 14966579351) (lf 6376087639) (lf 128654404550696) (lf 1071975467697684488)) (node (lf 128655344107691) (lf 1728691) (lf 15302492332) (lf 972881984257245222))) (node (node (lf 1433745) (lf 1564735) (lf 3424627) (lf 112162400829494)) (node (lf 119307280507029) (lf 5839167571) (lf 1053958871238475800) (lf 125358956085338)) (node (lf 11611218085) (lf 15772475619) (lf 819747497601056808) (lf 972867689397911572)) (node (lf 11879702699) (lf 210014640652382) (lf 15704883296) (lf 999917876343980080))) (node (node (lf 11879456909) (lf 125358554316997) (lf 774704908015468568) (lf 1026940574290886714)) (node (lf 120409073885339) (lf 52232641372183) (lf 1026913084486516764) (lf 972858892499451912)) (node (lf 127005875364007) (lf 8781695141208057757862) (lf 981877085797302312) (lf 972868789043773462)) (node (lf 11879686289) (lf 3162391) (lf 819754096281436212) (lf 999917878491463760)))) (node (node (node (lf 882795696851353736) (lf 3691307031) (lf 3277113) (lf 954862085102796852)) (node (lf 14295441557) (lf 128656686547147) (lf 94568201519128) (lf 15704457288)) (node (lf 2214846491) (lf 52232909840411) (lf 1026940572277620764) (lf 972881982243979272)) (node (lf 128104447385737) (lf 131407344681134) (lf 128655075672118) (lf 972868789983297572))) (node (node (lf 1206980094371930122) (lf 8120606745) (lf 3440987) (lf 125356406145076)) (node (lf 117659959279767) (lf 14966972619) (lf 1053942378563813400) (lf 1053968770869805140)) (node (lf 10625473221738958618640) (lf 1004422578034032798) (lf 918833291304796200) (lf 972865489837752332)) (node (lf 95119232770189) (lf 8121147479) (lf 116559776055380) (lf 1044949473899970598))) (node (node (lf 1695919) (lf 12819292319) (lf 3424633) (lf 1026940574022451254)) (node (lf 119307817394325) (lf 14698586323) (lf 1026938372985896984) (lf 125358956281946)) (node (lf 15369314469) (lf 127558718603428) (lf 1026922980896620584) (lf 972870987932844052)) (node (lf 11745452199) (lf 3482023) (lf 128658296897638) (lf 972891881472655422))) (node (node (lf 11879587985) (lf 14362984647) (lf 6641584554839210524696) (lf 15302492232)) (node (lf 119859250954395) (lf 122610110881991) (lf 94568469757980) (lf 6493929528659879837704)) (node (lf 126456052433063) (lf 128108608659625) (lf 125355600838696) (lf 1044939577221431318)) (node (lf 3959857203) (lf 3162395) (lf 837768494790950964) (lf 127558248759390)))) (node (node (node (lf 581639) (lf 1107989974220161190) (lf 3547567) (lf 8486466143189543338036)) (node (lf 117110136348821) (lf 936861435992506508) (lf 7822230218754297856024) (lf 125358956970074)) (node (lf 6375596059) (lf 122060489244874) (lf 125354795532316) (lf 7674737322161552801800)) (node (lf 1044931881915957384) (lf 202317522141232) (lf 11543511112) (lf 1044939578160955428))) (node (node (lf 13758603405) (lf 1414164371814629402) (lf 3408225) (lf 837769592691966006)) (node (lf 18143619768329) (lf 16040845519) (lf 963853888912949272) (lf 981902374564741206)) (node (lf 10805813401) (lf 53332689952801) (lf 810740298346299432) (lf 972881982512414732)) (node (lf 96768634470540) (lf 974903) (lf 125358688272470) (lf 1071984265803972646))) (node (node (lf 2214731789) (lf 1564833) (lf 3187075) (lf 128655075049526)) (node (lf 972861642219094152) (lf 1531270608053633044) (lf 125354526900248) (lf 126451891093600)) (node (lf 15369412773) (lf 1892455) (lf 92367030386728) (lf 1044939577087213588)) (node (lf 16040452263) (lf 3293449) (lf 918834391621746740) (lf 972891881875308612))) (node (node (lf 1543675923) (lf 44535120453701) (lf 7895963151853741735960) (lf 117654187327560)) (node (lf 15944730714125) (lf 8191327264458147414166) (lf 1053941279320604700) (lf 1044919785072312328)) (node (lf 22542605918217) (lf 15638233256) (lf 112162267037748) (lf 127557845565462)) (node (lf 12550856883) (lf 3211553) (lf 981883680853655604) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p13636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f7614187dc8d270e3434948b98e5a22e43f548c385ae0c82095c12b01e5200e1d98803079d21361b183e6872b0174426802287270e4c02b83948e9306a40de46ef8dde030c3a448c185a20b6a112c10100be089239ac10101f61cd23eec7dd050a1fa245fc355117b0eac1744423862a0c4c16a82e8850f108c14348bb85021f8a45cc2830fe1228e1e488a290fb0d2c1ab487787560e941814423884611721b9c37f06fa0d2c1ad436f86e60e941b7474785aa21da379c3b3079d1bb614883808dd7010c15243c1859e0f020bdc17b02fe1c4a289c1450e99133606086ea87e31bcc05e86ec862f032c06480c30e8d029e01b80a6823f056c031c87d041100de216843c805f018c08f80ff062e00dc1f8802e87d7046c1f5402f810203fc0174331851a0cc2238c8b9099a11c40448512899b021404584cc9173129c27e80870c2922de1e483b0916b02b41e482d9063e205418348b38222002c08748b185220a8a457c3c905f90c661958318915b010c0df48ab875a0822454c2dd0ebb10ac39fc45d07950f7e16882dc84770f7c11d44198eba03fc39f43df88320f7a219c0e705a20b742128433114f0cac18d473781fe1cda452c1d702e5228e05682d506020c0c450c2bb04f1227e04a820e913b04a412280f291370af413e4899839e06cc0d5471591321c540c287ac913306040c68710912f101c229489588ae0c6a426c84d006d224e0ec8058856b0e0c15a4891878e0ec21cbc051009e0e5a447c1ef007606fa446c127016d222e12981ff048d222602181148edf08543b74887859e0b72214c2cf085122161a1846d887611b2214c46105ba10a4235488385b20c82440c2d705c521fe02181c290fb0eb41ad42e585ae0b9243cc80110f121ee16b82e890db0ecc1a68291063e21b41c0487987160f3a43bc26705d121d6056887387920c1a438c2d505cd21be0aa820e90db0e2c19383ce90d70d5c434c01506a9219e16a82e490cb0a44192483b864e20ea431c26706b521861e480ad0441217e0d4824c90bb0d341c0485b8882109c1e5485985220c7a42bc3b307952156207832d10a1214e1958851887e0d02427c3c9015a0c2418047c9813a0ba23e2c2dd05b6020c1328115054a04cc160834688c706a41c14459869a0d5a208c1fd048d09060fb824087df0764122841087c320a402c40bb8036017c22c80bb07de0f8222cc101006d11461a78380889f1f2414087c486630cc416c831e8897049c07942f9816202dc17c80e2820f048408380f2888f0acc1cc4445885e10dc18c444383f6082220bc19503e51026096805887db04bc05843e5869a0d52112c225006d078615f81e0811b00dc04683ed07c90bfe158833c82930bfc0a4440383ee08f20f0c1e107310f9e15e827885ff102420b823a844b0f9c2018136828f045c07d85ba806300c40a341a58192008a0a3c147034900d60308034843b02cc1e4821e838b08741d48224834b07140d24035805a00d2074c2ff060102ee08c80ba80470064011402580320092017c02f01d1059e00e81668153006c0544037805a00da217c459089d107e22c842e87f3118c1fc43ed88a20fb220ec41f083910ee222844288631114218442b888a10aa211c445084510862258420883310ec20c4417888e105a201c447080516ee03280190b75052600e81488b77213c01140cd82460334058445f869a0e1a206c12301a202c2034c06903c9069620681a4889b0b6419243f7865a16ea1f8c3e108be0fda05dc07f017602a20e5c12300b105260e5814887d301ec0e7805887b702fc1f843a388c611341d1413987b6104a025c04b07d204e2427c3ff026d21361ed83e490970b4c194831a883711a4200c46308350fc600c8065023204dc05483f10801119e195884281a70c1c06982fc88cb07440b8445788d210d62318434884f116422b440f88c6109a206c40d081e0792230c3bd065a0f4a208c12904b1102e0fc8251047d101e233846510751016228840687ff10041edc45107b50f8e02a8258806b00d40f283e308c210421fec2ad00b10fc622883f087df117c1f743d987b210121f5c13700960fa61f483fc87b3117c1ec43d5826e02341ff846107d505961ea840a829305240b243e988be0fa2424c04f04b111260ee817287af0f5c224484787660f44401c8030795211603981f290870b0c40f4841826a0d0a41fc3b5079520f6073810290770ecc1e9441588c6105241cc091106d0f061e0827305e120de0fd820a906b0efc1e9483383fa082a418c341084e118c21f482f85aa0c2404982e4905b0264105444f889e0e8a1fdc3fb08531164214443388ce10ca216c467085920ae0d6824a9053050401c8110814f0f0c05382f2904f07640d5482583ae06b2411c26705392086148829c903f0f2c165c34108ae116422042c7858e0144165481d859e0b6a40dc249049a07640d642b5856a0a62207c45f081d2066028805502890fce22383f2902f07f410442ff878a0bfc40ac2b504f1204e15a827690230e941d58300866f049419b40d781ae0c52182c305074e0bfa407c2b10592013419d480d824a051219cc2af04f10cd619c80550669202e157827690130ebc1d3816d0445201e1d783a7024e04a4110480580260452401c4531003119c23247ff83ae05da3fec32905a60c623fdc2c30d45) (ReplayFast.packedGroup 6 0x22c31d44cd869e0e0a0f6c1ed038504ae17b881280930c94095831e803f099c171401b8522012200cc0190036007c37c4035839200d209cc4cd031204e2379c32b0de51cce1db8329103d08f616a884e83f309440fc823c843f0e9c10f46fb83b606c213ec2af04f9061e37d817d030e1eb237dc79d03021e620cdc16d033503f6399874b01fa1d32060c0c101961bea012c119017e009209cc13903c913360c4802287eb093c1fa40c783f208fa03ac0c702660c5c266402b80ea00aa4a2c4a5065a12820ebc1d702e107ee0fd89438022082a498c34b126125060f581bc927f000c0cc493d815a0382287c16d038913b628784ed0a32054427b450f8a1e146249dc1a3080524e616888a8926f00141074935827a146e12b82628a1f143c1a6851a8a1f0d6c135850e92670b644364287850e0f2a498c37706ad24be09f8262925b0484079492b869a0e0a425c383034609021ffc28b070104de073884a804b019409b83ff00491f8614087e092530e2c4234927875a0e941114925917a0d6a491c04305450f4e1a0846d07a5079e0f781e700b124860a68208907b053440b43fb85a2021c16e83fb1079247e0e181c103ce06c224fc49f046e08e429c449f893e08d423e491d865620d248dc38300fe0dd245bc91303e5051e0a3872c8da3099c1aa46c5878e0dc235fc0110229113636286bf0da105fe3d2872d02fe1eea17fc44d05fe0c8a448c2d9116d0dbe448836e9227073c0ea83829223073c0d54127824e02ca485c34d10d521a61d688688ddf08b411985ee81931bbc06480bd0df5242609380b083b307640d84907813e0ba4482c3af04150ade15b8324843b08740e248fd81da0c82455c8ab06ad23d602a82788d7f0cb435f48e580860a8226dc0ad03891356048820e843f0ebc10f44d389a6136c19784d4914f0cac0754895869a228a401c327100522461e2836c890f089c1f6c229090d0bf618183ed05f922160a9820890ab0ef419782d3112a0f3a049c0930ba5214607788ea9057003c08a4829905224142f44829845623f232bc6570456189a1d0c1f100b10c6e1d0831a904b005417444578656101c22b8834807f00fc08a481d910a0f4a1fbc32b07ed134e195832d09a50cee180830305760cea106c1df02e1029e05383408127024c0fe820c8ebb020c41b420d8136057c10646e190aa207235dc13f01b91ade19683ba8227003c08946af84ca230232fc3b70eba20722adc2c1064e0d022a7c34b06b1024e049858a81d7214418c409381d6024c2ed822b0c991526168831a81d7222c41288eb01d6094c02381c5079202cc09f891088c30d2c448440785a2229a049c4071052024c4838331059200fc35b440781de241a16fc2350ab50ac61158548849b08ac2a74093920e03bc04988f512160c9c19e8057051a0aec15f82b110560c94132824f059a0e9c1d583af049a20941ba88eb1212020c16f840711c90b7e35d86e105be10944008461106a1952203c22b0cbe1abc16f840708490ac6158828d0539225e44b88569213241c077803f02250ade15b833c920f09ac483436f84ee0dba483c03f0559024e48480928f930b8c48382e88127024c16b87c890370ecc4214619865a0cac30c409381260b543e44093812616ca0f1c1e304c5108e0e7806f03e5043e00681148127024c211810f06260b8a087c3af1036042c1564093812604fc1748115021e0eac43180071226223406d442388460baa156c2ad054506b60e781ac92330f1c0b6834b06ee0db2213c42710ad245e1298046922b0acc164491391d6222c1298109122306b40e78262921f0dc41b6890d857a09da485c053026220aa476c25311160f24476490984ce16ca420c32d10811af619586bc920f024c18946c5865e0cac3624905846e12d22a8c22b046a1542360c32f0d81240e1d68246920308a432748ff85ae005400882e885970b2c42b47fd8ffa0f2a47ec231094d23a6129816d11d123ee2a0822f0bd123e619683ce91ef09ac1ae48cd887610c421583bd059e0cb446648f581de0c841d7881a91e709ac1ad48f1878e088a477c22b0cc523b641280468b2f08ac2cb48eb83fe094c12448e9878e011a457c151037921ce43988af015a0c523fec455086a1ff2473c1eb03351426073850891cb18f446c86388aa708d42a9485b88da0d02156c299055a0a921a1c85b06851af619686bc91c709a43e448e180aa02c2428c43510a1237e0a588dd83d6070a46dc35506b605441be48c5918a0b6a3e2c45508ba103c21d87c491b30e3442348d78442235609380f491a70cac45d407980f20b22468c1eb02a2070a1ddc3bb071a0f3a467c2c30c0d233616d82f104fe0d02465c22f0bcd23261858315015a036a463c0b701c12316215845d10ad22ee4218606914709ac3eec15d06b51ade13582a48cbb08ac32e46af8d761adc1ee86ae8f0b0cb430e4499845e126220bc22b046e08d423c43f58266098a1f9c1d703610f761c683d9865a200a17cc12f05f10bd618488a2834b0edc17a416585821f720a3c8bb0fd5031603d8416815303140a3407f83ae06aa024c0ef0645011e0ff821e808b085c061818500fe011c0548049008a059c1ec8022808f06141fa83f302ca0f740b3804703491e061d782228e6f063c23242f5859e0bd220cc4190f091cd639a87370f01)) (q (ReplayFast.packedGroup 6 0x54447c48fd85861a8247cc1bd038614563ff893e835f0d2c28a413980fe06ba033c067027120f60af883c8fdb0c5417e47e58142083a2f6c3770a9d06ee47c814d102e06ea0f6c03b03d90a063f287ed05021cc20ddc8f9029a17b437d81eb001600140dd81988bdb17b447cc8bd0ba523d605087c182a6083a0a4c7c102921eea070c8c7025a038246dc153113d1af604588868d1f1af434748d782ee067a094c12901e5234e0a9883d8136083a23cc03d038511de23c822b046211da23cc533046e11e22a2c22b0a8917b60a6883d041217b44a048cf846a180a30fc3b7076a187a0b9c8a502e522ce1a5890e84470eb4111484f9002108a0e8c04311a105ce0b981d10379086610c80de90770eb41d282228c4b025c312436f8612219a172c36f05c91d2e127883a8d83049c0e2468f8d821b3a2b8c62d046a15c22b4c569046a18722a0c13b01db03b445944d389a608dc30c44a7894e08e42a08482894f1d2c253467f812e09a4175422183fe08841244669807a045230dc09b0229156e0ff825311ae23aa26bc4d7046e1872284c2650ab513fe0fe888489871914063822b045e180c2ae81fd1242168211fc251123a0cac073823e881713fc195832f0cfd07e60218110813f027c3ef8906823307ac49f88dc818f1a4430d8691018e19a442b84550802191420581f901ca068c33b81190d1d031e34884c30c8a19a442b825108aa100428480c689871a44322822f04621574261884f0b4114262848684917f0e3c1c88058917722ec118822f08f522ee25682390a89030e1168648817b030c05e86f091571cb4061877e8c031804261489d91ea02c231cc3ab0c71180611b86028443049c110432381e60c8a16fc2df0c01220e11b822b095922061a7891a90ef06a44818768848b003c00684f483c30784122886483c30a4438d8385069e078200dc85900360eac148871b113a0c8a2a0c577046e150241ac23701e120b613080da904b056c455481187660d0a3f4c09f05d11f8604f82ea8ee3085410987708d071a0c3d847238dda0eac42c471d83121c3a089c01302250dc60ed85d286d72094107416582ca1ca43f087e8841b0eb41d48371041a0daa0edc381070e076c0d54099905a0ebc04c881105d105960b2871d0e45204604c87df802a083a312c267117d186e301822b0c89186630c861b0c491f6e36b832b0db91e061c0878081771d0c3b080bb0f211e061f981be8eef0d3426884488e7f0044009835a8e430544498834d11b51bee0a6820e848704a412180f28c370cbc30d455b9042156c42c45158a2a2042341c2170eed19f62cc858d0452125a07fc053009a07ca046c08101fe0232150c3a9075a0db214ec2a1001e0a7231ec29108a118e613b8374803f007c1d588628c630c9c43a462986fa1162310c47308a9184604b87de8c0f068c2664515914221da268c39108a101764a381dd074d008e02e802288e7103c1ef408788e6145404380850c2d11ce2688473011612aa074c2d901d20c7a20dc0e5064e102c20d8834837706441f981ba81d30b64441844b01d117d63ff817703be24aa2f6c3ad07520fcc37d836c8863094441a42f185a60edc19482f108621cfa211c3bd11f106d60da8422890f08ac24344ff8cfa0cb4341436f8146004c44041af835606bc02b836f04f10e9e1d3878085070a0c39087da89530cb41e940f18c0e18f431880f10c420cb4220c3bd108503c62c5863d117603c427f8611088218a416c88fd0662010c0f381c302ba18d2220c3b311a618c2213c25111b103c6078838d0c7218442c584410c6903c6213863d0c220ecc45d86310796114c40086f307a2162c3148331110618d407885f504a217b445a84418696228a213c4a90c7a109c22044a98c6212a409a88cf068d22ee19383b30c6222ec31e43a183d20e82390c7210fcd22be0f588ae92b325543ff824685c3022c1704957871a1b9a0d7c1af03560d3c02b827888930e1c1c081db073108160fb820484470884224822292ab07740bb495384a607fc43045bb85b2216208cc71b0756219205fc0bf023216ea1f4c2d7054b0a4402440f184d6057402082a501e207041f481c2863713d400688b0847f11a42008435063608fa068c0d1038925460b4825509b51c261f8818502fa1c224a7c1a903810cfe381833f0e61253613482e883f707ec221494b8022001c06f47d587360e743ea4949800604524a3c3a7075e08821e6c7f30fae0f343f747178e561cbc1e687168e430a0c1428720918b231424f4869869e0d341bc446f82420512060c0c108dd219e16a801e8fbf0c24433476983520e1a38dc291070d1c060a889308b030e4c1cc82b9070d13d61a6835a85670acc14cc07b0591073e1908298818b073c0d980c489e3015402682c8891f01dc0e5407380e60162141c48f0e360a0c3ef448f84fe0a04393446f8e02030c3b4408988de123c27a808909e1123e04280870b0111be247846f01161222091c1230165037600280dc8f3302b418543f18f32062c388431790d2058203ac31700ea0fc238ec28304fe1c72465c86b04dd22f60aa89308e6b022c08240fd8e6a03f21b5c3a9075a0daa427c14d09a9207e13388bd10c51f7613687dc8f5b0dd440983808f3b0c9c42c474d846a232a3a5c23509051be60d4888a8a2b145404485008c77) (q (ReplayFast.packedGroup 6 0x8c1f180a104c60cc403c40a180460f8c40780d304c5026612c829881270ae4011820f04120ebc04940638572241c01183af0752236c3f64045857201144a182b900c6011449f820c80c70ae40a9804580460f1404c402f83f600ba01cc0a7031606143ca402f805e00e40f4804502a602843ef806306f102f618a88a104f2238418040938752024a050c1770339011601c802f058e011447a80a102a613fc10780130bda0254054c2a3018d02860f484ff03d60d8442681ab070606ea022c03909fe00bc1638045014222f4137830c8143008c1e281950133083c10483af012702543f6404591ea00e601780390126026410780a1008a083a050c15f04de02a2049c039005e008c1e28099041e082c39b83ad012602841b6820d03aa0af405a80df091e038a05ac02305f620b2050c93f041d0266008802f08ca026401c80950141029e382817d0e19028616383150026047c27a80b5031214bc0be81850e0d0266017837f0ac200442328708807300bc01c80a1041e0264022c159008902660508039041e057c154404584b209e201cc02f01321194011835f0142083c10582ab041a057c41982c7018e1f7c43882fb028e02f40bf87630f6e0114394402f858e0ae40178039014e20cc105886f0df6031c1d6826f06f2059440a8370814f0b1c053820702aa09bc1bc88d7033e07744ac8263018e035c15940a7833202540984039805e0ae43e082c70022008c27f83c5041206840cc83af06ee05ac1b3826f018e03341418263062a033c01c8306805f029c107802f06fa05d438a815f0ac100be053820b1066083c15c80230126057c1d682c706fe09bc0638561041a0acc38a827505f60bdc0eb836901b60e0c496800d052e060c0178285031a1f1a017c6f10dfe1c94374802f0e61060e3e6818d0e51024e18a815f0125029e04a80a6819b035c0668302814f008c15c83150026024c0088373014d04c64aa818302ed00e609880388573028401182d506d50aae107802305aa0dfc1a982e88553005405440d38552082c1d783a901a50aa606680d706090a6e14d82a3862a0aca049c37f01250a6e16a87e884b3015c02881f2814f0d642a780a6847702041ea41af8a3e1b5c33a83fb0d69051e11d86fc81270b1c1378092821b0a5422440e185560aa438f40a986f60b1c0b282b8814f0eac1d281af113a0bf2049c2b3057100960d7835a8047008c04d890f004900e6221881704b1009601280e1061500963ef8025107a008a012c02305ce009415981fb018e130c33c86eb012620840544025804613c40128839027e231a012c0230fc20b9c01c814709e20b1c16080a7106e02cc07c872d0efe00944558793098e12f426084bf021a1f1442b40a789860a6c340868b0c9219ec167832d014d00e61638813055e0a8c01c82c885cf0dfc46980228573130c33c42b38fc61fc4142872c84771df41428778831f06ac1c3417f85861322061c8131136217205ac8bb0abe22ec26388bb0185008e01187e5002a05fc01180a10169060e029826282ff008c070c099062502d648282e68047008c05a89368153102c19a87f68047008c05480e102fe02d448181a109ea0de20bfc0230152038405a8209102e083c0d0819907520d9c1b2800b11ba220205ac1530151008e054817f01c207ac0f480230886240c104881709ea0eb448880b5030605dc1bc819c830707a40f88311018e060c14140b5902624341c44023815205fc05a8179040200340c781950622258c3bf87bb0046085c11d429b8986131a0c1c4f105660ff4228417f91b602a648d80a882931cc40c287bc8153060c054814908860c44070845902fe258c2414183815203841bf890309e9052644f80a9924202a2094c581070502a649f80a9061603840948149104a060c1f2834d08be24ac40988cb05720a4414d83371172102c3fb407780ee22da0a4c93f02520c2c3968963090606340c287d10f7607ec39b412981520c2c09e801105dd02a6185895d016a030449f872d0f26052413187d1049e04a40c68787090211fc23e80a908510526100889903f61cdc0a481850f750c360b280c68307014c0d5417b861a05ec38381830f350c363d5871d0f2d06260c4870e85df20dc4b041898f660a143da404b80be012a0adc15b03020614389415b8e1e06343d5414d829a085c1098774829b1dbc3d740e181c224dc00380e181c202d40a6830d12c61dfc26284d909c213a41db82c310861fc4177880b0fd505360a6890300c6256a070c8db01c105360708155029a174a070c30b01c2056c242417f8e5a1e940bf818908ca1f420adc15b109112164b184e909b2133c24282cf076e08bc454875d096d056e070830b127e25940ad896309292596185893f01c213944b1c0b51155257e1f1826281c3227c4af830b03f6038409e801112c302dc06f495f82b2227a490c1fd12852126107801306e5014e027805287c70f8c27888490591014e029814481c30384490826292bb0c2c00880e292b70de40dd837e82931dfc3dd8217029102d60fd80b480471cb40118744835b06cc0d64941855e0a62227c18d089d24fe0af837e924303fc46347bf830a1efa3efc0130fbd246e002890f800e083a1f1c05707c5241e4a18208823f047c0ad89038026083a40fc097103d1f1616787c486bb0dcc1ae48f98e02) (ReplayFast.packedGroup 6 0x11541fc84010806093c13181330d321cd428840f5804600c430740e98aa223ea06fc41708ee08e424c40d7869620ea00dc1e10035015e02b877681a30ef425440c98c0e1a9205dc4cb0a22210434d405180a20e5c31c405587160ffa024c2d710f6041c0224031809201540f58031004602ea063c13f00f902ee07882350ac50226130807d81c61e6406d4077811e0452024c049069601540e1800f06b501d61bb819a8093012402a8159038501b616a8309079202b419d4049809211e402a406b846e14d2024c031022601241858055037a070c00182c700d606641c983f304a623ac131800f00da04840a2827b01720a0c34987d30fb21cbc3d381c900cd01ae007835c806b00d40cc40498062044c0248055037a070c1f98003033203a41ae4055806216ca024c1ff04a623ac47681c310c2098c036846e806b03441314031827213d4018811312620d3422c804900d6043402a803503d60644063800f03fe094c10e813f100900d60188049028e13d40188931022601241a6806b01f20b1c0bc82650046031c0078253125e0c5442b815f046e02a43e587d7006a1d0a035c14710a224c41a680bd0261012627a8031126211640898023002601240358009032207ac1a6891302f2018c0ff825311d6224405381c501ca0c2c1d980e3091e0f2c099829308a62174400838b00ea13b4211850c80eb0f2c22a83f9020616a4045857e809324c427a8075069a04340638055009101ae27a803100d601d600788dc80d713d40048031022613d41a6893100d60c2c0098265033205a403a806311d6049c064848c80eb037c10c821b07620ecc16683cb08aa103c16d85a880d722440ff800f11ba002405e8198809b222c47588a511aa0712024c0f511d500c627a80310092013413080130cd1014e09d851a8093044c22c8023006213d40048265069a004c08f804d001e070402480f704c2232407e885702be08d4275404983de003c009837d04ca014c024830b062a02b4416404992260b1c1be821100d6012440c880d039603240e280a906ca0f32024c0750896127c42b845d08560b6c166804906420a4c097805880eb0b1c03a80a901761dea029c25700a6224a035c91301c6037c09e848f00a722fc1498380809b13d400781c2806313d41a68031009a244c03b81f300de2012026c11308b2008c018837d078e13d4132834d009a035c0ff8253076224bc16688c4809b00c427a8053062a004c09f804c80a700c40898459069a0df4023854109ea0024009804d028222fc495807f02f61492026c82b09e900c627a834d08b2044c0118013048a18a41e382c700a6011c018891303e60974488804d125603cc1c58365043e200c1904053869a035c0ff88eb0762201c07a4031878e0d3427a8459008e00c4185831505b224d407981db06420024095807d1102050c45f403188b20d3402384f502ee002403e8053035624ac1b2808902b61d643b0874f0eae01ac018407d8a36098c03e8827117e24aa0bbc459069a011c1e384f5126a05dc0a18009117e037c1c08881015a0a4c13b417789ea00240714047878e07fc12988eb008e0ec41b2831d070105d62bf82350a49035e1a6837d01ae0e3c1c88295031d044e011811302ca05d40bb85de82eb008c1158113045e14dc0b2c1eb11f1051e01e88dc8227044c3268113004608ac2c541138b2204e40898023045608bc29b89310bea04c2089c023028e08ac1dc84f504ca0f2c089815f88aa103c0af413192620d3427a806303d204c2089c4f501de044a0a3c147004605940ba8177846a151a0bac023028e05ae2ef8165845608bc29b415f8c1623043064159801e002c492415584da0d720a9c74d049a14fa0a3c14711ba22bc38081eb0a29051e2d9813910ae13d413284550046103c2d484f305c215fa09cc26d09e904c6004819882530a44376876908920afc02a8322823f003c4a7410f85160e2c42e40e9801e247a06bc92b10ba06ac02b829481a720541f38384819f0d3c3d640cd8e5a0e543a240c780c6015c08640bd82d2018a05ac6c9110e1ad2054c17f0975029e360824881430cc41488448813f0c9c1c5872281370d34031404f809e01441cc409385861b82048c7fb0cf101c61b2838280c706ac0944045856e0c82017c1290ba5008e48d81fb004620f40174023805e024c0178023027e024408784d4804707f41d483af005e008c02280630fda031c3ef829b055e0b2403c80710c35025616183448127026c105406386fe234c0174045813e00be0fd8045057200bc03188150672025410787df001a0a7a031c02f00c6011415c802304ea024c107883304160ebc1d687df02a6057c0ac800d06fe031c0538275053e0acc18a82fb05ee036c09e892d0286073c45f81390705024e022806305720284008802304ea205c04980a780f2257a050c01103420d9c0cc4063808a0ae44a08063041e20cc3ef815302be0dfc06382b3016a0c52031c2b9008a018c04ac011004608241d783a9012a02f2031c0450572008c13a829900c60044049c8170fbe0d7404a837f0151018e022802304ea07a40f881eb00b2002c442802309fe00bc45e80c7008a0ae41d687df03560a7c46d831505660d8c15a833301d1011615c8045005e008c031837d01260054008815f02b220cc10580c7075e0ea40b287ed0132)))) (q (q (ReplayFast.packedGroup 6 0xb3c234846b081e107c16e83c10c7502be12f89468133065c1ad406b871618f4372405d882a081202bc2090ae5011e04c8576804f009c02380af00d603ac05e895300ea169402e837d00ad01ae11c806a81d7040c23d40bd804e011c05782df015e009c02380bd01a70f64196839b059502f62ac82350bf901d6467855c808f011c013859e808f009c2be80d3017a01d40578027046e122c4a983b30796114c40080470b49034e05e80af004e01d42ce83dd0b4502f601385a0815f009c2d340a5833e08d411b848080e3215c22e843b08aa10d420780710be613f4098862700fb0b641524071846a155c277802b05c2057c2b640638ace08d430a405d921601c426d824f104e24a44954057815a0f24111817504d60d52023c0ad069a018c05e805700ba136c40a874b10e9007e189801e805f1a3c090402b811610ca013c02f005608d42c38027005600bc11a8179008e066c2c4817905860ecc1658857064e0cb422d845d0b06108421d82d9068e21cc0998271050e0a24132802101a601f2023c2c3046a011c2c240a1808e189a04dc81f0061009e013802b058600bc11a81790336028404d82f50c3e081c42140a181421e14165402780560b0c017823502f2029405783090142009c4338030815f0b0c30c82ca814b0674023c32b059500ae2e8802f005617540bc85b50bb60a441a6890b06fa011c0ed402b805e00ac05282c302f216d42ed858d0b721724168832b01d607dc1a0807f051610fc2ec845109a2103c21a838f05ba101c0c780e507c102962c68233092d00ae2e8802f00560294308802f02f200ac05281f705ae17540d180af08c209b40ff87c901e502be2da817906fa1892052c09911fe04e42ed402b805e05e401581f700da00bc16185d502f200ac2268335014a0f1c057803f0b6902be2ad82c3068210fc21a84f90b8a172409b859a814b0df43fa82c704fa099c40f8007050100ae161802f005600bc04c85b502f2064204cc6370466139a015c5d5062605e4226833503e21fbc13380990056202c227872a81370d2c47f809a8107055c018402f805e020c295409b90c600c2041c02f015e161c04185cb00ea08dc2e7809b0921020e2c385cb00ea065411b85ad092216f42e683cb04e61154229840f085a06ac18585b7059e22a435e81a5010613dc05286ba8357055c40f4195876e0ed436140af805e1742050c611094d00be05780a1005e0b0c29685250a5e215c16584530656200449985288323099c3a380d380220d72057c0a1005e149c1968194814300bc298409590ae117421d889707ea0252017c02f014201d61e38377069624640b686c5057a01d41d080af116501d60ab8074814300bc16180d30322215c165845d065610ec1a381330342175c2d885c7069a02820d0c85708b60f5c0d088d88323034c01782c30bb616d42ec834d01421724195807e813725444a9809a81a70b0c06983b310860f2c22d845308ba0f5c400843b068e04cc19683f7032216ac2e0809f03430e3412781e3073d034e16185d90416171200fc157003d00be2c48219005e23a40b681a112a202b426d81ab124e093c2ea85d312520e0a017c1a112a2254c0d582c30baa174c01782cb01a60eac31841a18342175210cc2c30b7e041c2ea420d869a1bb2105c32d00ff0d0423683ba80e30d3c03f807083ef03fc49a40e783ee0ef407382d310aa04dc1c58437087210bc20e834910950136129804d078e156a0c7c5b9011613e2053c1ff031e222c12983c7114a029a104c6330466138a01bc03705e5081e1968582815f095c05781c483c30c540f041fd81220b1c3b041dd862a07720fdc1c504c60fcc08481be824b113419a8379024907c619a844d058e024418987ee83b305b447882430a1d049e0b68127078e07641ba41278756249c093804483b3204c0ec831f01660e9a0a7c14f10fd07a618982e483c30de43fc41dd86f21d9a0ecc2bb0679073e1bc8313058e02443f841cb85ae238c1f4409d84d2027417541bd858603420ddc84f0849068e16b8044834308dc249419f894a08e429f419d8a7a08e4251419b8336122411c8520833708d411b8474832b14ac22085268243048444b41918bae173c35b85c2824b0c4c3fb4077827e01da06ec0ad01ba24f200bc14f002d009e11e830900da0494003893c802f009c00b418f84a608820c1c575046a18d20bfc14f009105ee47481d90247098c091850e82ef05b40a78118819f22fc067416b802201f204bc2d7012e253200bc041012e09a400b415f85b214220a3c0131111051602188dd02be1afa088c043022207ac0a28146807f04fc01f404f809e24520afc1410276010c0f588dd115a069c02c828f002a248a0acc0130559051e0f58262828b0fbc456403f811e00fa098c0e7080d04ae078822b0aa603c204fc847013e225a090c3f50685015637980550631006e148876910ee0eac00d411385160c62086c62110ad01260188049021a110c07e410d809200c401180e8820f0cb41654103846a126a07ec60f046a158207bc16b046a08ac2a340f5846e132a024c0f5006203dc0f585110046183c42b86a708aa06f446e87490802068c336822b046e100c120864b0996093c073893504c61a7c308800f009103de01885ae81eb03d401885af0d4e23740f58749006606f433681a310ae) (q (ReplayFast.packedGroup 6 0x1da200cc20d0ccd005e01185ee802b1c041a6871b0dda0a4409481a7088e2392009c2270cc1002e22a8453086a200402a4001804600040098027002e005400580ad01ae05741ab4015801600541b9802702ba005a00ac001002a004c004882f0031004e0138017005600f41a58355008e004a015c0270016005c015815d06e500ae00b8015004e0d4c015801384da004c027402b828e098443f400180020054017802a806b00240038372805f000c03b402b802a00d40008019811e031a000c017007a009c0228041002a000400289488003009c0058015002e00d401f8041058e0c2c07c800104ae097405980c101521e443e5877b0e4e063405f40018016009c00b8015006a00f401f802b00820c2c07c80ed04c60b1c10880b303ce03040e282a701520d9c1b287910fae1dec39387f3003201941ed81cd00020faa015c2c7061600ac19a802f0e561fbc06580a88083005c013803d008201160ae887c8083005c01e834b002a04ec0058141016604cc013803f014e00bc12f8261015e0714022816f06ca07ec084805905261e02017c02f005620440f8403f814e010201ac017006a009a01ec0170092009a00bc0150016005c01f80fd0d51005601e80150016009c02680510026057400780090112070a026c03d0146005402680270016013c028c15d06b9013e18a8027001605741638031001202443b087a10e4e080c0c58542809b013400a834b1146009a026c027002a0126005837d02ba0d7422c835702e6003c1d28917123d011e0ae88f6808305741358041007500f60138015006b002c01a403b89ea247a01ac15d02a900be05280568057134c2264029865620c41ef4015802a002c01d80290056005c017895300160b6401a86a9054a1b92015c00b0c22005a014c00b002a00ec014802a807715c436e402b809a00bc01a802b0c6d00d607e8071030500ae36b86750056147a017c0630d6900a600a800b002e01b4184813d01b9005e2538046802b002c00a85710ad20cb440d8074802b002c36486dd0c6e147c00a80170d6a00a404586a9016a01ac0dd401780161b7431b80150016011c04b86a8802b1b2428f804d0dae19d407386e48017002c013801502a2040c01840158016005c00a803b006a009c0f58953027e24bc127802f10ae068442384550716100430786a70cda0324201403b806a002c00a801712a618443078049029619b442b85110d321154045805c806b005401f8017002a1844013895312a207ac49a80350362147431a86db0ce61acc447802b00b20cc436a4035802e00544a980270c22002c01a862d0d62146404583b3021a22a436782cd054900d64a980ad0766215c22a84530802200401a850f03b22024127886507a2225c1c5839b06561334050893b0cdd00d642b845d0876114c400895103d600d41658347064e0cac09981a1116a1b4a01ac37907360b0c3ea86f30d0a0cc41cc40158016005407a860e802b03ac01381eb028a01a41d986010586210c1e5832b08ba10ec1a3813304c6093c04f8517026a1372005c027002e005445788d1001625444a981b1001e1c82005c10311a20b1c048803d02a204640b4800b010e0c540518760801723444578151079204e40d8826d0ab6002c43d4015802a1aa2019c135068d005601381eb002e1b7431b8033006a24d44a88953007e19d435a851f00561b5c19880590076223c0f681b1002a22c201ac027002e18dc01a81450dc900d636e80330dca1b74273851f026a1be403e81ae8067184434881eb09ce00cc0a7851e80670b0c09a8085068e1b9421f86f907f2105433a8105040a00cc46f401f90fe00c200bc05300a2013c1858027002e1c040a8801f00ce0e4c365885708a6200401a88d880cf054444a803080a7014401380170d3a22543664051809e009c00b8053061605440188091058e1c04028895707261fca028c30b02a200c404882c70e02030c39087e704ca014410582730d1500d61c683bb0ff20c9c3d3824f017207ac01a87d303260724033871680a7009c081801680a31a5435c80930dbd013e00f8027002e054440f80310d5a0d343ee4017802e1aa434d86a1020e00be47e86768053025436e4017803e00fc013801f03d624d400b8029009e00bc47483c702da03cc0228809043e014412a8409051a0bfc14e402983d624d402783c702da033c0f68143005205aa027c30b06f21f4404e8053071a0e743fc804f0fe1027636e86c9012b1a4435a851f0dc60cb405e86b6802f009c00b801e805f1b941d9868f012a00bc34440958766210c36d40538db21b1c346832d0129007e0138053003e00f446840698c5a137c11b86dc80a7007c01381eb00a601a404e8123049e02ec42388970716049c26940bb8dba1b2404880d0813b0b1c1898379039e1fc447e860080d3009c0f58313003e03e40bc8043115a21fc04e814502f60e4c003837903c2033441a8956803f009c00f8069061e028c05d81510062021c0fe40bb8d52215c22e843b01761a82034c01f004e05fc0f481f0803f007c01381eb00d2040e02088d080d3028c1878179042211c40ee875906be05b4091875304ae071c0b3840508260794034805b0a25007e00f802702ee09ec0f581030766180426b831306f21fac13980eb0db21be40e5802e8207009c0bb81e9024903ae41a84e4817b) (ReplayFast.packedGroup 6 0xac333400b80aa05e40098227007e002c02882d3012a0ca416180368017004c113822f02f2002c2808637005e00ec2c6400b8016010c33f8013044e08bc31b800b0026010c07c805504d600941138095045e185c1df832b047e17dc006824f123a115c40e846901f611ca012c8d512960092006c227007e05e4000824b0492075c1d6835b06aa0044003800d02b6106406282130311010e0bc8013045e00ba009c00b02f2004c02880870086005402282c300b20b54433809b058e1fc41a982e280b30204022c01500aa05e40098051010e010c00082c30b32193c1b78062802701540bc8001010e004c11a803f05e21ccc038827f0cbe1782009c05502f2002c04383290002005c00980450e5606340c287cf08ca1ee2022c007000a1e8c101876480270bb419a400b80aa05e4000800b044e08d4022808700ce004c02882d305860164453810f0ccd004e1848227000208d40bc80850089002e009817900160dfa01bc3c3012a0f4c1a08215006d002e0bc8055002600fc04a800b00a20c2c038801705a6022440f8351012102260bc802e80e30004034807101ed00fe0bc80010bba08bc01f400b80260254184808900aa05e40008093045e1784168837d01e20d2c00588568127004c04a8309011201540bc80170c2e0b441be834b01230b0c1df832b114e0d04078828b087a21e41c0408982f20dfa009c01300cf05e40348043044e18da021c17900d2019a009c05502f200040448309010200fc0098043044e021616185990c9e018e00086530076018c014404381120c240408179007e05e40008013008609941f2808480870b0c02a8043081e214a040c179014208bc00082350bba178402a832b01720ecc1e5834308aa1174207843508760f7c2a4834101f6020408b82c507a902260bc808900020c2c31280f681130224000830b0c4a193a044c179045e0c2c312802e810f0004050866080ab021c117802300a9021e000865b046a008c2f2407d800208d4115854c80af029429c40558002021c32d402f800200ba028c05700aa014202bc00100ae152a00fc01f00ef139c0118097092d010e30b88c10c5500ce011801f80fa007c11b8001017200f4021803300ca0ddc3324033803e08dc05c803d0066020c049403381720d7c1bc8042803f02e40218089000214cc01985eb003e1772019c0b906ee017403b401f812a000400f84fb00ee0ed41e5845d087600ca00fc089000214cc05c807700ba007c2bd408981720222019c2c30065022e2f4808b0a09012e0258181030a1bda025c6f5031a1db200cc04b0032027c16180d104a20004331404b8122012c00c80d300ca02b4148863d07160a741608058815b034c19680ad08d210c403340ad81a610d409b86d680970064025809e80330244069832d015a09440008015058601641a0838b087e10d409b80190cb502b606880a985860052048c0d30122034412880010c9d015e00080570ca9029e01e808300b9012e161820a808b0804022402d805a012a052c0010561028e38c81850f61027e0118603000219141158690812b028c04a809f0c5e18cc00084270bcd028e31980010c5a03c42c381a9115e054a04fc633000218b404f8586814300040a9409f8e02054a04ec2d710f622c41f4810b10c9025e041803c808f05740234095800218fc01185f1045619c2049c0010cf9023e24e808f0956126c1d984a510860c9c19580f10b76128a047c4a1077a2514252849b108612aa044c179007902160008579010a03c2043c2270c5500be0178564810b089c333406380c617ba030c023007b00f403040178002005a01ec0b9004600f2041c00102c901f6114823100ef008c03b863701e222542c64043808601f4011805c80fb010c033c0010cc9010e011804300ce00042ef82370c9d019e02180670079010e0218001096e12d41a686d1095d010e00084b5062a12e425684b305861fc416582c7065612dc02184b080ef00044808612807b000406f86ef0002037c01e40618002037c25584870971017e02f80610f1901d6168800a80e30edc39987fd05820a2c411406d85161da2035c2cd10b1004e31980130ae501a600080e880cf055c47b404384d60c6a01dc15d112a21fc130888903f2010c0a3815901de00ea032c6ab0bb21b8c44a86e680c7141c045865280bb00044144059865a216c2114057846a178a02ac227045e188a028c56b045614ea026c7710d0500560008023009a011400a80510106130a029c37710d5014600a8678809f04fc0884015800200542618690802b01441d9804f00020134028822b0c82014c281808b004601142c78647002a24e4321405380020134028822b0046011400f858e80a3008c026804500a207442d3405180021924011804d008a142c2d381510d161a5c02380150cd608fc343404f8046013402281ab0002220c00086490452131a026c0230bf2008c30480010bba08c424d822f0a6a130c0d580230c12000426185dd045e14d402686050bf620fc22a840f0afa03c400a87210d5e17fa026c0230c1200042ee822f0a6a130c01187010af90126169832f0889011e08f84f4803f07ac0a8801e808b011401fc001007d011611a80010a89010600085dc807f19242af82270c1100f62aa83ed0a8500be30982270c9d00ae3278599112a1992013c85f075a))) (q (ReplayFast.packedGroup 5 0x239c0cc80090cb1003601180170006004c29e870102a222bc0f587ff11ce0664078800990d200240064017802e08ac2c9401780461612009c0230cad0046001856e800f055c003400d81320f92005c60f0456192a003c8f30061000e0118002800b1334032400380ce00340bc80010006075c0b881df125603c2001c013045a0034011808f0006093c1178179000a025400a800b05860b641df83d301e20c9c42c802e800b003401180950046000c1278179002a06f40284003802608bc1168077000e05e40018011000a0dfc1a580350e7e036a008c261002608bc1168077000e098c00880d90299004600380130096085c10a8010800f008c00340118e1606343d44007800e05e4009822d001a023c005801101560074001837f012a00541618016803b0b1c19881e700f2098a00bc013002e03540ae8038802f1f5c10987b48023004c116800d011e002c00a809502f2000444680b7025e13c4461805106160b0c19687ee800f004c006822f0b1900160bc837c8007004c00b817d0426000c0028011000e028a008c011002e1c540c08013042e1dcc0968001016203543e84011802e05f40098213000600140c2817903a603fc12c825b03e601cc02d806f00f61ba40088017030a1c0c009822d001a1bc4080801d0dfe045c11d401d802e061439487030026085c37e8163003a08b4000888d12120be40718149067e0bec08e80e1005900160bc81870e121e7c0e988448007004c00b821702fa08bc0068179000200dc0c387090ed61034002820f0042000c0e040218ea21e240da80210e7100de0098017042e084c0c0822d001a000401b81b3036e1c543e187730e7a1034002805f0eb602341f78782806f008c01b8715000606fa01bc25d0026003400b8213030208bc000804d01461f0c206800503721e3c3af87410043045401b4017802e008438a803b04c21e2a01dc02302f2004c117801700420fc438a803b007e07bc02180a3001a094402085f6808706b4011890b02c100fe00b80210e2a0fc402181b9007e1cea021c01700421c540bc81f3002608bc00b80210e2a07543df804307e200344a1858c808707541d682a11226255a020c411062e091a01fc017004200ec051811b00260fc4116822500221d5201dc0170042097438a401780461c44001873b002600341178007002e00143c581150eaa00de0808500804b147c36e823f0ce9005e38481870026000412d840d0099004e0118013001a0102009c013001b08d4006401382f2008c043806100260094000801707660f2c22980f11002206c196802b80a20b6443680f6804b05e4000802300d217bc006c001044e) (q (ReplayFast.packedGroup 4 0x1433a8251001a0c7c20d8324801b0a4437240058baa001400886e4800b003401186e50026254c33280090c221f6c35a82d10dba18dc0fa83bf0baa06a400283cf08d210d41d18319069201b2009c5d50dca008c31b86c9000219940fa8011001206a41de86dd00260e2c1c2828b08c60d24024401385a6108c42a846901ca10d408980268023006c354400d806601da005c5d50d52008c00580010006013c2bb400b80ba007a003c0230016003400380830b2e03c2003c00d000e002a006c023001a002c008812b0456000c02385228023002c01180f1001a000c0238520801b008c095802300160034008801300a20054133809d001201c40504015804603da009c023001a004401e800b06de03da008c00300ad003601183b307961174229880100160d3400a80a100ea233401580088017002c008822b0b29002e011800b00460044009800d002a23bc32e822b0ca2022c1d982c3108600a4454832700d60022006c0110cba00541d9800d0766005400882d70456210c3ce8662802700440118069014e08ac027864a8023008c00a85e9077203c404a8843064e0cb4195861d00120b6442c860e801b119c0044007869a001a002c38b071a0012004c00100121b5c00485c902ca0044004c013002e0034115807d0e02054445781eb0ffe) (ReplayFast.packedGroup 3 0x48003000a0004005800900060014007800680171c84003400980060044002400380060004002800900360062004c013002e0004005820b00fe0034193832b0011004e0098001000a225400a401b869e014a005c0a90025000e001800a801f003c4684011912a0002003c0030021001600380048033001c0324017800e16d200ac0070d45004e00385d08023001c2b2400d800e1712005c0070a6100060038005000e002c000800302ca15e2005c0070bb500262dd8008800f000400340058dba003436480050cea002c00c851e801b001400086650016009400482d90d52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13636 : (runProg 6 (evenMask 217) (s13636,get4 s13636 0) p13636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s13636 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1288,Z3471,(R (R Z5356 u100 100) u112 112)⟩,⟨(R u1 Z392 1),Z1822,(R Z4761 u112 112),(R (R Z5678 u100 100) u124 124)⟩,⟨Z663,Z2238,(R Z4950 u124 124),(R Z6789 u44 44)⟩,⟨(R u28 Z975 28),(R (R Z2766 u118 118) u125 125),(R Z5198 u22 22),(R Z7303 u44 44)⟩⟩,⟨⟨Z141,(R Z1390 u92 92),Z3656,(R Z5386 u53 53)⟩,⟨(R u66 Z486 66),(R (R Z1974 u110 110) u118 118),Z4790,(R (R (R Z5732 u38 38) u50 50) u112 112)⟩,⟨(R u71 Z733 71),(R (R Z2344 u110 110) u125 125),(R Z5057 u22 22),(R Z6865 u44 44)⟩,⟨(R Z1022 u92 92),(R u57 Z2947 57),(R (R (R Z5252 u22 22) u50 50) u100 100),(R Z7557 u44 44)⟩⟩,⟨⟨(R u66 Z292 66),(R (R Z1472 u30 30) u61 61),Z3760,(R Z5444 u100 100)⟩,⟨(R u28 Z552 28),Z2030,(R (R Z4842 u100 100) u112 112),(R (R Z5796 u50 50) u112 112)⟩,⟨(R u96 Z798 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5082 u50 50),(R Z7007 u52 52)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z3032 57),(R Z5280 u22 22),(R (R Z7683 u44 44) u52 52)⟩⟩,⟨⟨(R u7 Z337 7),(R u128 (R u96 Z1652 96) 128),Z3868,(R (R Z5492 u112 112) u124 124)⟩,⟨(R Z597 u92 92),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4885 u53 53) u112 112),(R (R (R Z5848 u53 53) u112 112) u124 124)⟩,⟨(R Z912 u81 81),Z2642,(R (R Z5142 u38 38) u50 50),(R Z7163 u44 44)⟩,⟨(R u71 Z1175 71),Z3372,Z5317,(R Z7810 u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R Z1336 u92 92) u94 94) u122 122),Z3503,(R (R Z5361 u100 100) u124 124)⟩,⟨Z456,(R (R Z1843 u44 44) u52 52),(R Z4768 u22 22),(R (R (R Z5687 u50 50) u100 100) u112 112)⟩,⟨Z680,Z2272,(R (R Z4996 u50 50) u100 100),(R Z6804 u52 52)⟩,⟨Z982,(R Z2771 u125 125),(R (R Z5202 u22 22) u50 50),(R Z7409 u52 52)⟩⟩,⟨⟨Z184,(R u28 Z1397 28),Z3710,(R Z5393 u53 53)⟩,⟨Z514,(R u7 Z1986 7),(R Z4795 u53 53),(R (R (R Z5741 u38 38) u50 50) u124 124)⟩,⟨(R u71 Z745 71),Z2402,(R Z5065 u22 22),(R Z6876 u52 52)⟩,⟨Z1058,(R u121 Z2957 121),(R (R Z5258 u22 22) u38 38),Z7579⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1496 u94 94) u125 125),Z3829,(R (R Z5452 u100 100) u124 124)⟩,⟨(R u28 Z560 28),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z4852 u38 38) u112 112),(R (R Z5805 u50 50) u124 124)⟩,⟨(R u1 Z823 1),Z2507,Z5092,(R Z7049 u44 44)⟩,⟨(R u7 Z1137 7),(R u121 Z3060 121),(R (R Z5290 u22 22) u124 124),(R Z7714 u44 44)⟩⟩,⟨⟨(R u7 Z342 7),(R u66 Z1756 66),Z3882,(R (R Z5526 u50 50) u100 100)⟩,⟨Z621,(R (R Z2187 u110 110) u122 122),(R (R Z4899 u53 53) u124 124),(R Z6729 u52 52)⟩,⟨Z948,Z2658,(R Z5159 u50 50),(R Z7198 u44 44)⟩,⟨(R u96 Z1213 96),Z3382,(R Z5321 u50 50),(R Z7825 u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1341,Z3546,(R (R Z5369 u38 38) u53 53)⟩,⟨Z478,Z1905,(R (R Z4777 u22 22) u112 112),(R (R (R Z5696 u50 50) u100 100) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2292 u100 100) u124 124),(R (R Z5006 u38 38) u50 50),(R Z6816 u52 52)⟩,⟨Z1003,Z2864,(R (R Z5211 u22 22) u38 38),(R Z7479 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u28 Z1404 28),Z3722,(R (R Z5399 u53 53) u112 112)⟩,⟨(R (R Z540 u67 67) u73 73),(R u71 Z2012 71),Z4805,(R (R Z5768 u50 50) u112 112)⟩,⟨(R u71 Z751 71),Z2438,(R (R Z5071 u22 22) u124 124),(R Z6881 u52 52)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5263 u22 22) u38 38),(R Z7603 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),(R u63 Z1566 63),Z3854,(R Z5467 u50 50)⟩,⟨Z577,(R u57 Z2089 57),(R Z4866 u124 124),(R (R Z5821 u112 112) u124 124)⟩,⟨Z903,Z2590,(R Z5096 u50 50),(R Z7093 u52 52)⟩,⟨(R u71 Z1161 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5296 u22 22) u112 112) u124 124),(R (R Z7728 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z1765,(R Z4745 u50 50),(R (R Z5570 u112 112) u124 124)⟩,⟨Z641,(R Z2210 u44 44),(R Z4921 u22 22),(R Z6746 u52 52)⟩,⟨(R (R Z964 u67 67) u81 81),Z2663,(R (R Z5172 u50 50) u112 112),(R Z7225 u52 52)⟩,⟨(R u96 Z1225 96),Z3425,(R Z5333 u112 112),(R (R Z7844 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1381,Z3586,Z5382⟩,⟨Z482,(R (R Z1923 u69 69) u97 97),Z4784,(R (R Z5711 u38 38) u50 50)⟩,⟨(R u7 Z710 7),(R (R Z2316 u46 46) u61 61),(R (R Z5036 u50 50) u112 112),(R Z6854 u52 52)⟩,⟨(R Z1017 u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z5220 u22 22) u124 124),(R Z7499 u52 52)⟩⟩,⟨⟨Z288,(R u28 Z1414 28),Z3741,(R Z5408 u53 53)⟩,⟨Z546,(R u71 Z2019 71),(R Z4811 u124 124),(R Z5781 u124 124)⟩,⟨(R Z783 u32 32),(R (R Z2450 u112 112) u127 127),Z5078,(R Z6957 u52 52)⟩,⟨Z1114,(R u57 Z3022 57),(R (R Z5275 u22 22) u124 124),(R Z7627 u44 44)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1605 u127 127),Z3861,(R Z5484 u53 53)⟩,⟨Z590,(R u121 Z2121 121),(R Z4872 u53 53),(R (R Z5838 u50 50) u112 112)⟩,⟨(R u66 Z907 66),(R Z2610 u122 122),(R Z5129 u100 100),(R Z7124 u44 44)⟩,⟨(R u71 Z1169 71),Z3351,(R (R Z5305 u22 22) u124 124),(R Z7793 u44 44)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1814 u67 67) u97 97) u100 100),Z4753,(R (R (R Z5661 u38 38) u100 100) u124 124)⟩,⟨Z652,Z2222,(R (R Z4935 u22 22) u124 124),Z6757⟩,⟨Z970,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z5188 u53 53) u124 124),(R Z7270 u52 52)⟩,⟨(R u57 Z1248 57),Z3452,(R (R Z5352 u38 38) u100 100),(R (R Z7851 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u28 Z1302 28),Z3472,(R (R Z5357 u50 50) u100 100)⟩,⟨Z440,Z1825,(R Z4762 u50 50),(R (R Z5680 u100 100) u112 112)⟩,⟨(R (R Z675 u30 30) u46 46),Z2239,(R Z4954 u100 100),(R Z6791 u52 52)⟩,⟨Z976,(R (R Z2767 u118 118) u125 125),(R Z5199 u22 22),(R Z7351 u52 52)⟩⟩,⟨⟨(R Z162 u2 2),(R Z1391 u92 92),Z3658,(R Z5388 u124 124)⟩,⟨(R Z489 u73 73),(R (R Z1975 u110 110) u118 118),Z4791,(R (R (R Z5736 u38 38) u112 112) u124 124)⟩,⟨(R u71 Z736 71),(R (R Z2345 u110 110) u125 125),(R Z5058 u22 22),(R Z6867 u52 52)⟩,⟨Z1023,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5253 u22 22) u100 100),(R Z7561 u44 44)⟩⟩,⟨⟨Z293,Z1485,Z3762,(R Z5446 u100 100)⟩,⟨(R u28 Z554 28),(R u56 Z2047 56),(R (R Z4843 u50 50) u100 100),(R Z5797 u112 112)⟩,⟨(R u96 Z801 96),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5086 u124 124),(R Z7027 u44 44)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z3034 57),(R (R Z5281 u22 22) u53 53),(R Z7703 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3875,(R (R Z5495 u50 50) u53 53)⟩,⟨(R Z598 u92 92),(R (R Z2183 u110 110) u122 122),(R (R Z4887 u112 112) u124 124),(R (R Z5855 u50 50) u124 124)⟩,⟨Z922,Z2645,(R (R Z5144 u38 38) u53 53),(R Z7165 u52 52)⟩,⟨Z1182,Z3373,Z5318,(R (R Z7813 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z1337 u92 92) u94 94) u122 122),Z3505,(R Z5363 u38 38)⟩,⟨Z459,Z1871,(R (R Z4772 u22 22) u100 100),(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨Z683,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5000 u100 100) u124 124),Z6809⟩,⟨(R u28 Z984 28),Z2825,(R (R Z5204 u22 22) u53 53),(R Z7421 u52 52)⟩⟩,⟨⟨(R (R Z192 u67 67) u100 100),(R u28 Z1398 28),Z3713,(R Z5395 u124 124)⟩,⟨Z526,(R u7 Z1995 7),(R Z4797 u124 124),(R (R Z5745 u38 38) u124 124)⟩,⟨(R u71 Z746 71),(R u63 Z2404 63),(R (R Z5066 u22 22) u112 112),(R Z6878 u44 44)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u121 Z2961 121),(R (R Z5259 u22 22) u38 38),(R Z7584 u44 44)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1497 u94 94) u125 125),Z3830,(R (R Z5458 u38 38) u50 50)⟩,⟨(R u28 Z563 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z4853 u38 38) u50 50),(R Z5807 u53 53)⟩,⟨Z864,(R u121 Z2535 121),Z5093,(R Z7064 u44 44)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z5292 u22 22) u50 50) u112 112),(R Z7723 u44 44)⟩⟩,⟨⟨(R u7 Z344 7),(R u66 Z1757 66),Z3883,(R (R Z5530 u100 100) u124 124)⟩,⟨Z628,(R (R Z2188 u110 110) u122 122),(R Z4910 u38 38),Z6731⟩,⟨Z950,Z2660,(R Z5163 u124 124),(R Z7213 u52 52)⟩,⟨(R u96 Z1219 96),Z3413,Z5322,(R (R Z7828 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u28 Z1346 28),Z3547,(R (R Z5371 u38 38) u124 124)⟩,⟨Z479,Z1911,(R (R Z4778 u22 22) u50 50),(R (R Z5698 u53 53) u100 100)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z5015 u50 50),(R Z6835 u44 44)⟩,⟨Z1006,(R (R Z2872 u120 120) u127 127),(R Z5214 u22 22),(R (R Z7484 u44 44) u52 52)⟩⟩,⟨⟨Z247,(R u28 Z1408 28),Z3733,(R (R Z5401 u112 112) u124 124)⟩,⟨(R (R Z541 u67 67) u73 73),(R u71 Z2013 71),(R Z4806 u112 112),(R (R Z5775 u50 50) u53 53)⟩,⟨Z758,Z2440,Z5073,(R Z6897 u44 44)⟩,⟨Z1103,(R u63 (R u57 Z3019 57) 63),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z7608 u44 44)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1580 96),Z3858,(R Z5471 u124 124)⟩,⟨Z579,(R u57 Z2095 57),Z4868,(R Z5823 u50 50)⟩,⟨(R u66 Z904 66),Z2602,(R Z5098 u53 53),(R Z7103 u44 44)⟩,⟨(R u71 Z1163 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z7729 u44 44)⟩⟩,⟨⟨(R u71 Z366 71),Z1773,(R Z4749 u124 124),(R (R Z5573 u50 50) u53 53)⟩,⟨(R (R Z646 u69 69) u73 73),(R Z2212 u44 44),(R (R Z4926 u22 22) u38 38),Z6749⟩,⟨(R (R Z966 u67 67) u81 81),Z2664,(R (R Z5176 u112 112) u124 124),(R Z7246 u52 52)⟩,⟨(R Z1231 u120 120),Z3427,(R Z5334 u50 50),(R Z7845 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1387,Z3591,(R Z5383 u112 112)⟩,⟨(R u66 Z483 66),Z1951,(R Z4787 u100 100),(R (R Z5719 u38 38) u50 50)⟩,⟨(R u7 Z713 7),(R (R Z2318 u46 46) u61 61),(R (R Z5038 u53 53) u112 112),(R Z6859 u44 44)⟩,⟨(R Z1018 u92 92),(R u56 (R u54 Z2881 54) 56),(R (R Z5233 u22 22) u124 124),(R Z7518 u44 44)⟩⟩,⟨⟨Z289,(R (R u28 Z1415 28) u32 32),Z3756,(R Z5410 u124 124)⟩,⟨Z547,(R u71 Z2021 71),(R (R Z4838 u38 38) u100 100),(R (R Z5784 u53 53) u124 124)⟩,⟨(R u96 Z787 96),(R (R Z2451 u112 112) u127 127),Z5079,(R Z6969 u52 52)⟩,⟨(R Z1123 u94 94),(R u63 (R u57 Z3029 57) 63),(R Z5277 u22 22),(R (R Z7628 u44 44) u52 52)⟩⟩,⟨⟨Z334,(R u96 Z1640 96),Z3862,(R Z5486 u124 124)⟩,⟨(R Z593 u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4876 u112 112),(R (R (R Z5839 u50 50) u53 53) u112 112)⟩,⟨Z908,(R (R Z2611 u118 118) u122 122),(R (R Z5131 u100 100) u112 112),(R Z7126 u52 52)⟩,⟨(R u71 Z1171 71),Z3353,(R (R (R Z5308 u22 22) u53 53) u124 124),(R Z7799 u44 44)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z4756 u100 100),(R (R Z5670 u100 100) u124 124)⟩,⟨Z653,Z2224,Z4937,(R Z6760 u44 44)⟩,⟨Z971,(R (R Z2716 u100 100) u124 124),(R Z5193 u22 22),(R Z7283 u44 44)⟩,⟨(R u121 Z1265 121),Z3454,(R Z5353 u100 100),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z1313 u30 30) u58 58),Z3498,(R Z5358 u100 100)⟩,⟨Z452,Z1831,(R Z4764 u53 53),(R (R Z5681 u50 50) u100 100)⟩,⟨(R (R Z678 u30 30) u46 46),Z2240,(R Z4960 u50 50),Z6801⟩,⟨(R u28 Z978 28),(R (R Z2769 u118 118) u125 125),(R Z5200 u22 22),(R Z7366 u44 44)⟩⟩,⟨⟨(R Z163 u2 2),(R Z1392 u92 92),Z3707,(R Z5390 u112 112)⟩,⟨Z493,(R (R Z1976 u110 110) u118 118),(R Z4792 u112 112),(R (R Z5738 u38 38) u50 50)⟩,⟨(R u71 Z740 71),(R (R Z2346 u110 110) u125 125),(R (R Z5062 u22 22) u38 38),(R Z6872 u52 52)⟩,⟨(R (R Z1046 u22 22) u53 53),(R u121 Z2955 121),(R (R (R Z5254 u22 22) u53 53) u100 100),(R (R Z7562 u44 44) u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z1487,Z3763,(R (R Z5448 u50 50) u100 100)⟩,⟨Z557,Z2048,(R (R Z4845 u53 53) u100 100),(R (R Z5800 u112 112) u124 124)⟩,⟨(R Z806 u112 112),(R (R Z2479 u44 44) u64 64),(R Z5090 u100 100),(R (R Z7032 u44 44) u52 52)⟩,⟨(R u7 Z1132 7),(R u121 Z3058 121),(R (R Z5283 u22 22) u124 124),(R Z7708 u44 44)⟩⟩,⟨⟨(R u7 Z339 7),Z1712,Z3880,(R (R Z5497 u50 50) u124 124)⟩,⟨Z599,(R (R Z2185 u110 110) u122 122),(R (R Z4890 u50 50) u53 53),(R (R (R Z5858 u50 50) u53 53) u124 124)⟩,⟨Z938,Z2646,(R (R Z5146 u38 38) u124 124),(R Z7167 u44 44)⟩,⟨(R (R Z1203 u22 22) u32 32),Z3375,Z5319,(R Z7815 u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z1339 u94 94) u122 122),Z3517,(R Z5365 u38 38)⟩,⟨(R Z461 u2 2),Z1899,(R (R Z4773 u22 22) u38 38),(R (R Z5693 u50 50) u100 100)⟩,⟨Z689,(R (R Z2290 u100 100) u112 112),(R Z5003 u38 38),Z6813⟩,⟨(R u28 Z987 28),(R u63 (R u56 Z2830 56) 63),(R (R Z5206 u22 22) u124 124),(R Z7442 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u28 Z1402 28),Z3716,(R (R Z5397 u50 50) u112 112)⟩,⟨Z529,(R u71 Z2007 71),(R Z4801 u100 100),(R (R (R Z5748 u38 38) u53 53) u124 124)⟩,⟨(R u71 Z748 71),(R u63 Z2407 63),(R (R Z5067 u22 22) u50 50),(R (R Z6879 u44 44) u52 52)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u121 Z2962 121),(R (R (R Z5261 u22 22) u38 38) u112 112),(R Z7586 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1498 u94 94) u125 125),Z3835,(R (R Z5460 u38 38) u53 53)⟩,⟨Z573,Z2083,(R Z4862 u50 50),(R (R Z5812 u53 53) u124 124)⟩,⟨Z901,(R u121 Z2538 121),Z5094,(R Z7078 u44 44)⟩,⟨(R u7 Z1149 7),(R u63 Z3231 63),(R (R Z5293 u22 22) u112 112),(R Z7725 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),(R u66 Z1758 66),Z3885,(R (R Z5536 u38 38) u50 50)⟩,⟨Z629,Z2189,(R Z4914 u112 112),Z6733⟩,⟨Z952,Z2661,(R Z5166 u50 50),Z7216⟩,⟨Z1220,Z3415,(R Z5323 u53 53),(R Z7830 u52 52)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u28 Z1347 28),Z3564,(R Z5376 u50 50)⟩,⟨(R u66 Z480 66),(R (R Z1919 u69 69) u97 97),(R (R Z4780 u22 22) u53 53),(R (R Z5700 u100 100) u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5019 u124 124),(R Z6837 u52 52)⟩,⟨Z1009,(R (R Z2873 u120 120) u127 127),(R (R Z5216 u22 22) u50 50),Z7496⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),(R u28 Z1409 28),Z3735,(R (R Z5404 u50 50) u53 53)⟩,⟨(R (R Z543 u67 67) u73 73),(R u71 Z2016 71),(R Z4807 u50 50),(R (R Z5777 u50 50) u124 124)⟩,⟨Z771,(R (R Z2448 u112 112) u127 127),(R Z5076 u100 100),(R Z6928 u44 44)⟩,⟨Z1105,(R u57 Z3020 57),(R (R (R Z5266 u22 22) u38 38) u124 124),(R Z7623 u44 44)⟩⟩,⟨⟨(R u71 Z331 71),(R u96 Z1584 96),Z3859,(R Z5479 u124 124)⟩,⟨Z581,(R u121 Z2112 121),(R Z4869 u112 112),(R (R Z5824 u50 50) u53 53)⟩,⟨Z905,(R (R Z2607 u118 118) u122 122),(R Z5100 u124 124),(R Z7105 u52 52)⟩,⟨(R u71 Z1165 71),Z3326,(R (R (R Z5301 u22 22) u50 50) u124 124),(R Z7732 u52 52)⟩⟩,⟨⟨(R u71 Z367 71),Z1808,(R Z4751 u22 22),(R (R Z5575 u50 50) u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),(R Z2213 u44 44),(R Z4927 u22 22),Z6751⟩,⟨(R (R Z967 u67 67) u81 81),Z2665,(R (R Z5179 u50 50) u53 53),(R Z7261 u44 44)⟩,⟨(R u57 Z1239 57),Z3428,(R Z5336 u53 53),(R Z7846 u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1388 u92 92),Z3596,(R Z5384 u50 50)⟩,⟨(R u66 Z484 66),(R (R Z1971 u110 110) u118 118),(R Z4788 u38 38),(R (R Z5723 u38 38) u124 124)⟩,⟨(R u7 Z714 7),Z2339,(R (R Z5043 u50 50) u53 53),(R Z6861 u52 52)⟩,⟨(R Z1020 u92 92),(R u56 (R u54 Z2894 54) 56),(R (R Z5249 u22 22) u100 100),(R Z7520 u52 52)⟩⟩,⟨⟨(R u66 Z290 66),(R (R Z1469 u30 30) u61 61),Z3758,(R (R Z5413 u53 53) u124 124)⟩,⟨(R u28 Z549 28),(R u71 Z2022 71),(R Z4839 u100 100),(R Z5790 u50 50)⟩,⟨(R u96 Z790 96),(R (R Z2452 u112 112) u127 127),Z5080,(R Z6990 u52 52)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u63 (R u57 Z3030 57) 63),(R (R Z5278 u22 22) u112 112),(R Z7630 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),(R u128 (R u96 Z1641 96) 128),Z3863,(R (R Z5488 u50 50) u112 112)⟩,⟨(R Z595 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4877 u50 50),(R (R (R Z5841 u50 50) u112 112) u124 124)⟩,⟨(R u66 Z909 66),(R (R Z2612 u118 118) u122 122),(R (R Z5132 u50 50) u100 100),(R Z7141 u44 44)⟩,⟨(R u71 Z1172 71),Z3355,(R Z5315 u100 100),(R Z7801 u52 52)⟩⟩,⟨⟨Z386,(R (R Z1816 u67 67) u100 100),Z4758,(R Z5672 u100 100)⟩,⟨Z654,Z2236,(R Z4946 u50 50),(R Z6762 u52 52)⟩,⟨(R u28 Z972 28),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R Z5196 u22 22) u100 100),(R Z7285 u52 52)⟩,⟨(R u121 Z1268 121),Z3469,(R Z5354 u100 100),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1322,Z3501,(R (R Z5359 u53 53) u100 100)⟩,⟨Z453,(R (R Z1839 u44 44) u52 52),(R Z4766 u124 124),(R (R Z5685 u100 100) u124 124)⟩,⟨Z679,Z2241,(R Z4964 u124 124),(R Z6802 u44 44)⟩,⟨(R u28 Z981 28),(R (R Z2770 u118 118) u125 125),(R (R Z5201 u22 22) u112 112),(R (R Z7393 u44 44) u52 52)⟩⟩,⟨⟨(R u66 Z181 66),(R u28 Z1396 28),Z3708,(R Z5391 u50 50)⟩,⟨Z503,Z1977,(R Z4793 u50 50),(R (R (R Z5739 u38 38) u50 50) u53 53)⟩,⟨(R u71 Z742 71),Z2401,(R Z5064 u22 22),(R Z6874 u44 44)⟩,⟨Z1053,(R u121 Z2956 121),(R (R (R Z5256 u22 22) u100 100) u124 124),(R Z7563 u44 44)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1495 u94 94) u125 125),Z3823,(R (R Z5450 u53 53) u100 100)⟩,⟨(R u28 Z558 28),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z4847 u100 100) u124 124),(R Z5802 u50 50)⟩,⟨(R u1 Z817 1),(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5091 u38 38),Z7038⟩,⟨(R u7 Z1135 7),(R u121 Z3059 121),(R Z5287 u22 22),(R Z7710 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z1755,Z3881,(R (R Z5504 u53 53) u124 124)⟩,⟨Z609,(R Z2186 u122 122),(R (R Z4892 u50 50) u124 124),(R (R Z5864 u53 53) u124 124)⟩,⟨Z942,Z2649,(R Z5151 u50 50),(R (R Z7168 u44 44) u52 52)⟩,⟨(R u96 Z1210 96),Z3376,(R Z5320 u112 112),(R Z7823 u44 44)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R (R Z1340 u92 92) u94 94) u122 122),Z3545,(R (R Z5367 u38 38) u50 50)⟩,⟨(R u66 Z477 66),Z1900,(R Z4774 u22 22),(R (R (R Z5694 u50 50) u53 53) u100 100)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2291 u112 112) u124 124),(R (R Z5005 u38 38) u112 112),(R Z6814 u44 44)⟩,⟨Z997,Z2863,(R (R Z5210 u22 22) u100 100),(R Z7459 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u28 Z1403 28),Z3719,(R Z5398 u112 112)⟩,⟨Z538,(R u71 Z2010 71),(R Z4802 u38 38),(R Z5757 u53 53)⟩,⟨(R u71 Z749 71),(R u63 Z2413 63),(R (R Z5069 u22 22) u53 53),(R Z6880 u44 44)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u121 Z2963 121),(R (R (R Z5262 u22 22) u38 38) u50 50),(R Z7601 u44 44)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,Z3837,(R (R Z5462 u38 38) u124 124)⟩,⟨Z576,(R u57 Z2086 57),(R Z4864 u53 53),(R (R Z5817 u50 50) u112 112)⟩,⟨(R u66 Z902 66),(R u121 Z2544 121),(R Z5095 u112 112),(R Z7091 u44 44)⟩,⟨(R u71 Z1158 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5294 u22 22) u53 53) u112 112),(R Z7727 u44 44)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1759 u97 97) u100 100),(R Z4734 u22 22),(R Z5560 u50 50)⟩,⟨Z635,Z2207,(R Z4915 u50 50),(R Z6744 u44 44)⟩,⟨Z961,Z2662,(R Z5170 u124 124),(R Z7223 u44 44)⟩,⟨(R u96 Z1222 96),Z3422,(R Z5325 u124 124),(R Z7843 u44 44)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u28 Z1349 28),Z3585,(R Z5380 u124 124)⟩,⟨(R u66 Z481 66),(R (R Z1920 u69 69) u97 97),(R (R Z4782 u22 22) u124 124),(R (R (R Z5703 u53 53) u100 100) u124 124)⟩,⟨(R u7 Z707 7),Z2310,(R Z5030 u50 50),(R Z6852 u44 44)⟩,⟨Z1012,(R (R Z2875 u120 120) u127 127),(R (R Z5218 u22 22) u53 53),(R Z7497 u44 44)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R u28 Z1410 28),Z3737,(R (R Z5406 u50 50) u124 124)⟩,⟨(R (R Z545 u67 67) u73 73),(R u71 Z2018 71),(R Z4809 u53 53),(R Z5779 u53 53)⟩,⟨(R Z779 u32 32),(R Z2449 u112 112),(R Z5077 u38 38),(R Z6942 u44 44)⟩,⟨Z1108,(R u57 Z3021 57),(R (R Z5270 u22 22) u112 112),(R Z7625 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R u96 Z1585 96),Z3860,(R Z5482 u50 50)⟩,⟨Z585,(R u121 Z2115 121),(R Z4870 u50 50),(R (R Z5826 u50 50) u124 124)⟩,⟨(R u66 Z906 66),(R (R Z2608 u118 118) u122 122),(R Z5109 u50 50),(R Z7114 u44 44)⟩,⟨(R u71 Z1167 71),Z3335,(R (R Z5303 u22 22) u53 53),(R Z7787 u44 44)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1813 u67 67) u97 97) u100 100),Z4752,(R (R (R Z5657 u38 38) u50 50) u100 100)⟩,⟨(R (R Z650 u69 69) u73 73),Z2220,(R (R Z4930 u22 22) u112 112),Z6753⟩,⟨(R (R Z969 u67 67) u81 81),Z2696,(R (R Z5181 u50 50) u124 124),(R Z7263 u52 52)⟩,⟨(R u57 Z1242 57),Z3441,(R Z5338 u124 124),(R (R Z7849 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1389 u92 92),Z3620,Z5385⟩,⟨Z485,(R Z1973 u118 118),Z4789,(R (R Z5726 u38 38) u50 50)⟩,⟨(R u7 Z720 7),(R (R Z2342 u110 110) u125 125),(R (R Z5045 u50 50) u124 124),Z6864⟩,⟨(R Z1021 u92 92),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R (R Z5251 u22 22) u100 100) u112 112),(R Z7537 u52 52)⟩⟩,⟨⟨(R u66 Z291 66),(R (R Z1470 u30 30) u61 61),Z3759,(R Z5424 u112 112)⟩,⟨Z551,(R u71 Z2023 71),(R Z4840 u100 100),(R Z5794 u124 124)⟩,⟨(R u96 Z796 96),Z2463,(R Z5081 u112 112),(R Z7005 u44 44)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u63 (R u57 Z3031 57) 63),(R (R Z5279 u22 22) u50 50),(R Z7632 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),(R u128 (R u96 Z1642 96) 128),Z3866,(R (R Z5490 u53 53) u112 112)⟩,⟨(R Z596 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z4883 u50 50) u112 112),(R (R Z5845 u112 112) u124 124)⟩,⟨(R u66 Z910 66),Z2613,(R (R Z5136 u100 100) u124 124),(R Z7143 u52 52)⟩,⟨(R u71 Z1174 71),Z3357,(R Z5316 u38 38),(R Z7808 u44 44)⟩⟩,⟨⟨(R u1 Z389 1),Z1819,Z4759,(R (R Z5673 u100 100) u112 112)⟩,⟨Z657,Z2237,(R Z4948 u53 53),(R Z6777 u52 52)⟩,⟨Z973,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z5197 u22 22) u38 38),(R (R Z7288 u44 44) u52 52)⟩,⟨(R u121 Z1274 121),Z3470,(R Z5355 u100 100),(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13636 ok13636)
