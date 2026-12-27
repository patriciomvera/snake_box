import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37707 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 7895981168451274506268) (lf 6644097059) (lf 6644097059)) (node (lf 1630405) (lf 102262635266106) (lf 1630405) (lf 1630405)) (node (lf 13134604253569890156580) (lf 1130534359763107882) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1400971) (lf 1008892087498440732) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1053928082228723740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 117654590095446) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7453115184498247565320) (lf 2007267) (lf 2007267))) (node (node (lf 3422773267) (lf 112159515148364) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 1103490769484300296) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260675) (lf 7969732112650693017622) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 8264952076524132401176) (lf 10805780617) (lf 10805780617)) (node (lf 516151) (lf 8633913996089433210934) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1130525562596212762) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 7453277330577507614758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 810733702350274588) (lf 55528894275589) (lf 55528894275589)) (node (lf 1777801) (lf 112156897656908) (lf 1777801) (lf 1777801)) (node (lf 58830516477995) (lf 1130534360165761072) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 918833289090400308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 7822239236948668891180) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 128649974825050) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7010501413119470108680) (lf 958549) (lf 958549))) (node (node (lf 10537345157) (lf 1008923973604081750) (lf 10537345157) (lf 10537345157)) (node (lf 65425170161703) (lf 918833286741590068) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061472918) (lf 1130491476795719692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 7969732114849716273178) (lf 3293453) (lf 3293453))) (node (node (lf 102264984453258) (lf 7822257240352062128152) (lf 102264984453258) (lf 102264984453258)) (node (lf 499745) (lf 954863183406465078) (lf 499745) (lf 499745)) (node (lf 105784551419033653416149022) (lf 999887086058979360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 7969849217236121141290) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 837755299309240348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228418) (lf 8634040113371674230868) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906480301) (lf 1130512371275055172) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 98964099989511) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 918828888829296684) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 8053981286) (lf 15101206735) (lf 15101206735)) (node (lf 16577642678) (lf 7674521151578461880332) (lf 16577642678) (lf 16577642678))) (node (node (lf 47832447000599) (lf 9060679782) (lf 47832447000599) (lf 47832447000599)) (node (lf 991285) (lf 963869283149594676) (lf 991285) (lf 991285)) (node (lf 119311441764505) (lf 1130525561656688652) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375389) (lf 7453277327278972731424) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 8634031073187070640152) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1008906378935009334) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600452128) (lf 1103512761596231716) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424597) (lf 8781560002974881234992) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1008889888743620632) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 954848890963263516) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323595) (lf 116555749556308) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344681134) (lf 1130517869235929162) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5435957257) (lf 100064618741814) (lf 5435957257) (lf 5435957257)) (node (lf 7583703057) (lf 94564711612460) (lf 7583703057) (lf 7583703057)) (node (lf 14295916691) (lf 1103458883646619656) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936815324) (lf 7453340366678639755276) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 18143619768329) (lf 6862963498122637312024) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078618) (lf 1053941275965554740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 1103503964563554326) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 87046200935750735069642768) (lf 8634085116382599184408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931077) (lf 918836586618650682) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191888) (lf 1130525563401519142) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277151) (lf 8781587032269226901566) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8633850931400998748188) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 1053944574903140410) (lf 14027382921) (lf 14027382921)) (node (lf 65428391780423) (lf 1130511270421233712) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42333143965709) (lf 85771236016156) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350187) (lf 6862999537914772619308) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 117655798071382) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7010438362724686807048) (lf 2023651) (lf 2023651))) (node (node (lf 1466515) (lf 1008922873824018516) (lf 1466515) (lf 1466515)) (node (lf 3557187621) (lf 819754095073476660) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151174) (lf 1130514566271811592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 7453250300183650320406) (lf 3449251) (lf 3449251))) (node (node (lf 17044376608787) (lf 810731503327019032) (lf 17044376608787) (lf 17044376608787)) (node (lf 105015911309487) (lf 7896125297933001785398) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 1130496975696117792) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 7674701309857208188966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 7822239228152575868956) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 1008918473562914892) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630361895557480490) (lf 1130512370872401982) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 963869285632622644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 819749698234925100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 128650914381914) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 7453340364479616499720) (lf 2023543) (lf 2023543))) (node (node (lf 14295441541) (lf 9328967770) (lf 14295441541) (lf 14295441541)) (node (lf 855784546461073558) (lf 918833288083767348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1103478675124649996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 7453277323980437848090) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020239958042) (lf 837753100285984792) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1597507) (lf 963870381855916086) (lf 1597507) (lf 1597507)) (node (lf 15034212558) (lf 1103475378200330276) (lf 15034212558) (lf 15034212558)) (node (lf 3293511) (lf 7453376411968333201450) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 1450151) (lf 837755300651417628) (lf 1450151) (lf 1450151)) (node (lf 1053955576127045770) (lf 116554944168020) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 1103503967650562116) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695883) (lf 837769590141796359) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 137998776573974) (lf 15101206673) (lf 15101206673)) (node (lf 2056379) (lf 7453205258689818394636) (lf 2056379) (lf 2056379))) (node (node (lf 84023517438318590189256710) (lf 128652189565034) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1008905279020679220) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 7969849211738563002400) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 8265105198911463276568) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1053942375477182518) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 1130500274633703462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408215) (lf 8781532989073698357310) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188963496369373188) (lf 83572212678680) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532266470469812234) (lf 1053928081825939484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724033677) (lf 116556286443604) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 1130534361910591562) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9731940489) (lf 100064887242806) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 94566053789740) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133264076869) (lf 1103469878763061256) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449862207) (lf 7453376395475658784780) (lf 7449862207) (lf 7449862207))) (node (node (lf 48929945346057) (lf 774702704831594520) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124085) (lf 98963563528244) (lf 4094124085) (lf 4094124085)) (node (lf 12765561280206010400794) (lf 1130493676758532122) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260715) (lf 7969786163542802956324) (lf 3260715) (lf 3260715))) (node (node (lf 123705863905425) (lf 83570400722968) (lf 123705863905425) (lf 123705863905425)) (node (lf 47834057990211) (lf 954865382295502906) (lf 47834057990211) (lf 47834057990211)) (node (lf 9445746397715736690848) (lf 1130500274902138922) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3490145) (lf 8191327255104513048646) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 6862999529118679597084) (lf 12013854883) (lf 12013854883)) (node (lf 1712325) (lf 8265096220299510841420) (lf 1712325) (lf 1712325)) (node (lf 13208400242012121219110) (lf 1130514568956166192) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000833945388945089052676) (lf 94564040146951) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 810742496966901804) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448523) (lf 123152013983834) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 7969669054559328321544) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 116557293076564) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7822257255745224917044) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1103503963624030216) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 7969849206241004863510) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 7896026202248525037592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819284142) (lf 918834386387435574) (lf 12819284142) (lf 12819284142)) (node (lf 53332690034775) (lf 1130507970812559392) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7674755353052736733222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 8633895967397272535068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1053954470105104460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 1103500668712976446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 98965107015732) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 837764094731173932) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1053965465624068192) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 7453367386077380771848) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670941) (lf 9329115226) (lf 14295670941) (lf 14295670941)) (node (lf 1107989974220062870) (lf 954862083760619572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882073) (lf 1130507969470382092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 8781505947684724785178) (lf 3227927) (lf 3227927))) (node (node (lf 10537361549) (lf 918817893578801176) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 963870383869182006) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 1103489671851704356) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391821) (lf 8781559999676346351658) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 810731504870522904) (lf 73735) (lf 73735)) (node (lf 1351817) (lf 918820092736274460) (lf 1351817) (lf 1351817)) (node (lf 44535388921869) (lf 116556286345300) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960551) (lf 1130514570432561222) (lf 7449960551) (lf 7449960551))) (node (node (lf 927837190414745734) (lf 954863185889493046) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226795) (lf 954857686519414828) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 137999850315814) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 7969732107153134878732) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 6715317487938654404632) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115755) (lf 98963563429940) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627905638552) (lf 1130500273559961622) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178789) (lf 7453376406470775062560) (lf 3178789) (lf 3178789))) (node (node (lf 6509830175) (lf 963853891194765336) (lf 6509830175) (lf 6509830175)) (node (lf 55531042086981) (lf 100063075156022) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 1130512369261789222) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277145) (lf 8191246185913173721150) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187977) (lf 83572212760600) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 1008892085283848220) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 117654455795798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 1103503968992739416) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 102263641915450) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 94566053871660) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262711230532) (lf 1103473177297993736) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 210014103650366) (lf 8781559983183671934988) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972959257) (lf 774702706307989528) (lf 5972959257) (lf 5972959257)) (node (lf 499757) (lf 98964100481076) (lf 499757) (lf 499757)) (node (lf 6241869901) (lf 1130500273828397082) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 7969849213937586257956) (lf 3457325) (lf 3457325))) (node (node (lf 123156108116112) (lf 83570937610264) (lf 123156108116112) (lf 123156108116112)) (node (lf 12027736546106338197510) (lf 963872582892437562) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181475939) (lf 1103492970789290026) (lf 7181475939) (lf 7181475939)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 1613961) (lf 954875279242330188) (lf 1613961) (lf 1613961)) (node (lf 1925227) (lf 1130522265537675312) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 94567329103916) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068316684945203691532) (lf 8633886968994110799916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13893198023) (lf 6845923418) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 7010483398720960593928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295441555) (lf 116557293224020) (lf 14295441555) (lf 14295441555)) (node (lf 3691307031) (lf 7822338320538517733428) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 1130485979237498892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 7674728322658879438870) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 819738701910687768) (lf 102814874558611) (lf 102814874558611)) (node (lf 516145) (lf 7896161326730020814902) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 1103492970118201376) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 8191327237512327004198) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 7822257242551085383708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 112158240014412) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224435015574619766954) (lf 1071961172771455038) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 385055) (lf 1053941275965161479) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 8633913990591875072044) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 128650914381924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798679) (lf 8191264170624869285896) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087250788484) (lf 9328967780) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 450585) (lf 954862085102796852) (lf 450585) (lf 450585)) (node (lf 66526963769369) (lf 1130514566540247052) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 7453223284083444187168) (lf 3195163) (lf 3195163))) (node (node (lf 14832345229) (lf 954846689926742040) (lf 14832345229) (lf 14832345229)) (node (lf 13356277955) (lf 1053942375477100598) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 1130517866685792292) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244369) (lf 7453376415266868084784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 837753102903230488) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 8265096193911231774748) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094493458500) (lf 1008922872280514644) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040935598) (lf 1103503967784779846) (lf 16040935598) (lf 16040935598))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 963864884968865836) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 138001997799494) (lf 5839151123) (lf 5839151123)) (node (lf 2105565) (lf 7010555458514021908492) (lf 2105565) (lf 2105565))) (node (node (lf 7896026202252887867526) (lf 702645111464624152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455804051498) (lf 8634085131775761973300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 51133398212635) (lf 1130514567211335702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211559) (lf 8781559994178788212768) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 83570400641048) (lf 6509830173) (lf 6509830173)) (node (lf 13758931139) (lf 100063612108854) (lf 13758931139) (lf 13758931139)) (node (lf 141302345441489) (lf 1130517866820010022) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473755) (lf 8191264200311683235902) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 819740903148535836) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 85768752889884) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 1008923971121053782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 1071978764957499486) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1053936878858616876) (lf 12148170915) (lf 12148170915)) (node (lf 14564368581) (lf 1130500272620437512) (lf 14564368581) (lf 14564368581)) (node (lf 3195139) (lf 7453205264187376533526) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 7527082313574408159256) (lf 14563877015) (lf 14563877015)) (node (lf 4094009373) (lf 837769592289312822) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1103492969715548186) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 8191327236412815376420) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 6715389547731715719196) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 1053944574500356154) (lf 14430036163) (lf 14430036163)) (node (lf 128658095751330) (lf 1103503965905731626) (lf 128658095751330) (lf 128658095751330)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 774704903854850076) (lf 3422904355) (lf 3422904355)) (node (lf 13356277897) (lf 1053944574500454458) (lf 13356277897) (lf 13356277897)) (node (lf 1603345245796859940) (lf 1103486374122078256) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1663115) (lf 85770967498780) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 1053928082765594652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 117655261184086) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7674476113383164837896) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 963886877550231636) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 819754094268170292) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1130512367248523272) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 7010510428015306260502) (lf 3293443) (lf 3293443))) (node (node (lf 14563942553) (lf 810731502521712664) (lf 14563942553) (lf 14563942553)) (node (lf 516143) (lf 837769593765707830) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 7231979452087373643814) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 810733702887145500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972891882010476680) (lf 112157031874636) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1630363545429098570) (lf 1103489673596534846) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 918833289358835764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 7896026213243641315372) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 7517028442) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 7453232278088559411208) (lf 958517) (lf 958517))) (node (node (lf 12147990681) (lf 117656804851798) (lf 12147990681) (lf 12147990681)) (node (lf 100617327796375) (lf 918833286875807796) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 7010510430214329516058) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 7896044216647034552344) (lf 1286173) (lf 1286173)) (node (lf 4094042145) (lf 8634031089679745056822) (lf 4094042145) (lf 4094042145)) (node (lf 123710025162959) (lf 1130525562998865952) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211591) (lf 8191210146121038413866) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 11879637157) (lf 837755299443458076) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 963886876006727764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307833036972) (lf 1130517868833275972) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1433745) (lf 98965107179572) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 918828890037256236) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 128650914431082) (lf 15101206733) (lf 15101206733)) (node (lf 8121147481) (lf 6272586616372495335436) (lf 8121147481) (lf 8121147481))) (node (node (lf 47830836371475) (lf 9329115238) (lf 47830836371475) (lf 47830836371475)) (node (lf 8120606745) (lf 8634040095779488186420) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 1130534357749841932) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 7969786161343779700768) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 954846691403137048) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1008906379606097974) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 1130534359360454692) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473749) (lf 7305793463174249873470) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 83571944226840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 963856090218020892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 116556286427220) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 1130522267282505802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 100064887177270) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 94564845830188) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 1130480481410842632) (lf 14430134467) (lf 14430134467)) (node (lf 7986864223) (lf 7969849200743446724620) (lf 7986864223) (lf 7986864223))) (node (node (lf 2214797335) (lf 7527046284777389129752) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 98963563511860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12765570287955625001034) (lf 1130525562327777302) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162411) (lf 7969759141945038684196) (lf 3162411) (lf 3162411))) (node (node (lf 88521223381137) (lf 1008889886931681304) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 7896161328929044070458) (lf 14295801989) (lf 14295801989)) (node (lf 8302034753247350751392) (lf 1103512761730449446) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3318163) (lf 8191327250706466537534) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 774704905331245084) (lf 12013838499) (lf 12013838499)) (node (lf 1777863) (lf 1053944575440011322) (lf 1777863) (lf 1777863)) (node (lf 65428391780391) (lf 1103490772168654896) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 42333143932933) (lf 85770967646236) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1053959968065929302) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7231799291609604079624) (lf 2023635) (lf 2023635))) (node (node (lf 1728659) (lf 1008922874092453972) (lf 1728659) (lf 1728659)) (node (lf 11363716799950764785700) (lf 8633895980591412068404) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151126) (lf 1130517864806744072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 7453277321781414592534) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 810731503863889944) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844192430) (lf 918834385582129206) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 1103478676466827296) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 819740900128636956) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1008918474234003532) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245291) (lf 1103492972131467326) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 139275) (lf 1008905279020367879) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 7527109346167288709164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434573) (lf 8053981274) (lf 62127843434573) (lf 62127843434573)) (node (lf 991351) (lf 7969849198544423469064) (lf 991351) (lf 991351))) (node (node (lf 14295670937) (lf 128652189450330) (lf 14295670937) (lf 14295670937)) (node (lf 1107989974220161190) (lf 7896161325630509187124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 1130500272888872972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 7453340374375221149722) (lf 3293455) (lf 3293455))) (node (node (lf 10478164998020239958028) (lf 837753100420202520) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4765294659) (lf 8265105215404137693238) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 1103478676735262756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342663) (lf 7674755355251759988778) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 1368201) (lf 7822338307344378200092) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 116555078385748) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1103512763743715396) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433735) (lf 837769595577647158) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 954857685714108460) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 137999045009434) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 761917) (lf 8191075021639542636556) (lf 761917) (lf 761917))) (node (node (lf 84023517546408279848181766) (lf 9060679792) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399019) (lf 98962758123572) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622493337) (lf 1130494776001740822) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 8191210140623480274976) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 963853889852588056) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 100063075139638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1130507971215212582) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424599) (lf 7453376422963449479230) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496839159814) (lf 1053925884748972056) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267569981440010) (lf 85769423896604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 1053958868554301524) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317723467824) (lf 1130522267685158992) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805715085) (lf 102263641817146) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1008900882047959084) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1130491476527284232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014640652382) (lf 7674755338759085572108) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972893719) (lf 8264916047727113371672) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 98964100399156) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1130494776270176282) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 7231979450987862016036) (lf 3309867) (lf 3309867))) (node (node (lf 88521156264080) (lf 83570937593880) (lf 88521156264080) (lf 88521156264080)) (node (lf 56630687883331) (lf 954865383637680186) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746396616225063072) (lf 1130507971483648042) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 7527082315773431414812) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 954875277900152908) (lf 14027366537) (lf 14027366537)) (node (lf 13208364209366475784230) (lf 1103496269726875696) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 81000834017446539126980612) (lf 94567328940076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 8264952087519248678956) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448519) (lf 123152148201562) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 8191029983444245594120) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 116557561512020) (lf 14161240211) (lf 14161240211)) (node (lf 3691405335) (lf 837768493582991412) (lf 3691405335) (lf 3691405335)) (node (lf 119311441649815) (lf 1130525561388253192) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 8191210135125922136086) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 819738701105381400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192430) (lf 8633995060882726027318) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690034767) (lf 1103489671583268896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375425) (lf 7969903258232626429990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 819740901605031964) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 112157703061580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 1130522266477199422) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647185) (lf 98965375451188) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8264979109117012951084) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1053965466160939104) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 7674728314962298044424) (lf 974951) (lf 974951))) (node (node (lf 14295670917) (lf 123154631262304) (lf 14295670917) (lf 14295670917)) (node (lf 9076653868811560468630) (lf 954862083894837300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1103489670241091596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7674755346455666966554) (lf 3277079) (lf 3277079))) (node (node (lf 14832345243) (lf 918817894384107544) (lf 14832345243) (lf 14832345243)) (node (lf 5570617411) (lf 1008906378532306998) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 1103490771363348516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 7453340386469849055280) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 810731505138958360) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 918820093407363100) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1008922871475208276) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1130517868967493702) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 954857687056285740) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 138000118751274) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 7453232280287582666764) (lf 2056413) (lf 2056413))) (node (node (lf 118209782145171) (lf 6862891440528599253016) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115739) (lf 98964100300852) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189267) (lf 1130507970141470742) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195173) (lf 7674755349754201849888) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 1008889885857890328) (lf 2214830105) (lf 2214830105)) (node (lf 55531042021381) (lf 100063612026934) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961617) (lf 909818392046288934) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359067) (lf 8781541996272953114686) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253513) (lf 83571944390680) (lf 1253513) (lf 1253513)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 117654590013526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 1130525566756962392) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1053944576446644282) (lf 11879456905) (lf 11879456905)) (node (lf 92484965266054652776169490) (lf 1053936877919060012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564368595) (lf 1130494775062216712) (lf 14564368595) (lf 14564368595)) (node (lf 2105568) (lf 7010456384819777716246) (lf 2105568) (lf 2105568))) (node (node (lf 5972893705) (lf 774702706844860440) (lf 5972893705) (lf 5972893705)) (node (lf 499741) (lf 7527109351664846848054) (lf 499741) (lf 499741)) (node (lf 6241869853) (lf 1130507970409906202) (lf 6241869853) (lf 6241869853)) (node (lf 3522861) (lf 8781505953182282924068) (lf 3522861) (lf 3522861))) (node (node (lf 123156108083344) (lf 1053925883742339096) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736550504854511622) (lf 1008908577555562554) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181492323) (lf 1130514568553513002) (lf 7181492323) (lf 7181492323)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 55528357404707) (lf 810733701544968220) (lf 55528357404707) (lf 55528357404707)) (node (lf 1777873) (lf 963882476483821644) (lf 1777873) (lf 1777873)) (node (lf 61030076801099) (lf 1103503966308384816) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479093893) (lf 819754097288069172) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316686594672459788) (lf 810742498443296812) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972619) (lf 128649974808666) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 7453205256490795139080) (lf 2007157) (lf 2007157))) (node (node (lf 12147990675) (lf 116556286296075) (lf 12147990675) (lf 12147990675)) (node (lf 7986405399) (lf 7896125296833490157620) (lf 7986405399) (lf 7986405399)) (node (lf 8191327264458147414166) (lf 1130488178260787212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 85772310036618) (lf 8633895965198249279512) (lf 85772310036618) (lf 85772310036618)) (node (lf 516129) (lf 954863182601158710) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 1130514567882424352) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 7896044218846057807900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 8265105231896812109908) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444022773874507946) (lf 1103512763341062206) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647199) (lf 1053941277911760948) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 837764096207568940) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078755344) (lf 8053981284) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986798647) (lf 8781559980984648679432) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087519223940) (lf 9329049700) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 991287) (lf 963869282344288308) (lf 991287) (lf 991287)) (node (lf 12691792317210438565912) (lf 1130517865075179532) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244315) (lf 7453232291282698944544) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 8265096191712208519192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 100063075057718) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1103500666968145956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 7674755358550294872112) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 963853892201398296) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 954848889621086236) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249052440094493458444) (lf 1008922872817385556) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407344681134) (lf 1130525565549002822) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5435957261) (lf 100064618643510) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 963864885103083564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 138002266234954) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 7453277316283856453644) (lf 2007277) (lf 2007277))) (node (node (lf 963870386017198214) (lf 702645112806801432) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11584834534455804051482) (lf 1008905280094470196) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905995) (lf 1130517865746268182) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 8191327234213792120864) (lf 3227943) (lf 3227943))) (node (node (lf 53328528744465) (lf 83570937511960) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295802051) (lf 918836584605384762) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 1103500667102363686) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490139) (lf 8781560010671462629438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 614411) (lf 819740903416971292) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 85769960849436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 8634085150467459645526) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 1103512765488545886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7674638256168252833928) (lf 112159514902604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 94566053969964) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1103486371437723656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 7969714098252183502870) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929289) (lf 7822230218754297856024) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1130514567479771162) (lf 6241820749) (lf 6241820749)) (node (lf 3277107) (lf 8781623046772594769956) (lf 3277107) (lf 3277107))) (node (node (lf 3422855203) (lf 6862963500321660567580) (lf 3422855203) (lf 3422855203)) (node (lf 14430101703) (lf 102262098313274) (lf 14430101703) (lf 14430101703)) (node (lf 55531981545509) (lf 1130525563669954602) (lf 55531981545509) (lf 55531981545509)) (lf 3408231))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 774704904525938716) (lf 6644129827) (lf 6644129827)) (node (lf 14564335815) (lf 102262098411578) (lf 14564335815) (lf 14564335815)) (node (lf 61029808365607) (lf 1130507971886301232) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155085) (lf 85771235934236) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 85769960947740) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 117655798054998) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 5903633718300100444168) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 963886877818667092) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 8264961099116549947444) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 909801899371872264) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7453232285785140805654) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 810731502655930392) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341815) (lf 837769594302578742) (lf 4228341815) (lf 4228341815)) (node (lf 15101304989) (lf 1103472079396962336) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 7305766428382346068006) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 6863008536317934354460) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 112157702963276) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 1130511271360757822) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 954862086377865268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8264961094718503436332) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 8053899354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007253) (lf 7453250292487068925960) (lf 2007253) (lf 2007253))) (node (node (lf 14295474329) (lf 117657073287254) (lf 14295474329) (lf 14295474329)) (node (lf 105015642742935) (lf 8633995059783214399540) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7453232287984164061210) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 837753099614896152) (lf 18143888236557) (lf 18143888236557)) (node (lf 401441) (lf 954863184077553718) (lf 401441) (lf 401441)) (node (lf 123160269340878) (lf 1130534359092019232) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227975) (lf 8781505956480817807402) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 8633913981795782049820) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576194228362) (lf 963886876543598676) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1957999) (lf 1103500669115629636) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 98964099989515) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 7896161321232462676012) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 137997837049864) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 7010456379322219577356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832447049751) (lf 128650377510919) (lf 47832447049751) (lf 47832447049751)) (node (lf 991257) (lf 963869283820683316) (lf 991257) (lf 991257)) (node (lf 123709622509721) (lf 1130488178931875862) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490077) (lf 7453340377673756033056) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 954846691940007960) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1008906380142968886) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 1130496976098770982) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490133) (lf 7969876249829001691198) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 83572212662296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1008892084881145884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1053958868151615572) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 1103503968053215306) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436088337) (lf 100064618807350) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1053936877918961708) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 7986864191) (lf 8191210129628363997196) (lf 7986864191) (lf 7986864191))) (node (node (lf 48930482233367) (lf 7822194189957278826520) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126002723126591642) (lf 98964100382772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765570287955625000986) (lf 1130534358420930582) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938201) (lf 1008889887468552216) (lf 123705863938201) (lf 123705863938201)) (node (lf 954875284410613892) (lf 954865381624414266) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445746397716005191840) (lf 1130534359494672422) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408225) (lf 8781623061066245931070) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 774704905868115996) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 102262635364410) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 1130512369932877872) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 85771236081692) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898341) (lf 7822230229749414133804) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 1053959968602800214) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7305586267904576503816) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 116557293060180) (lf 10403111059) (lf 10403111059)) (node (lf 12148170917) (lf 819754095744565300) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 1103500665089097736) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 6863008534118911098904) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819316918) (lf 8265060179407863906358) (lf 12819316918) (lf 12819316918)) (node (lf 1008927826794610844) (lf 1130500274231050272) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8264961085922410414108) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1008918474770874444) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900334251) (lf 1130514569895690302) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 139271) (lf 1008905281637974068) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 7822257251347178405932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 123153356193888) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 8191210127429340741640) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990661) (lf 9329049690) (lf 12147990661) (lf 12147990661)) (node (lf 1107989974220161174) (lf 954862083089530932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769431) (lf 855760902866583564) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 7969849208440028119066) (lf 3326223) (lf 3326223))) (node (node (lf 10805813403) (lf 837753101091291160) (lf 10805813403) (lf 10805813403)) (node (lf 5033730115) (lf 963870382661222454) (lf 5033730115) (lf 5033730115)) (node (lf 14967029966) (lf 1103486373316771876) (lf 14967029966) (lf 14967029966)) (node (lf 3162443) (lf 7969903260431649685546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 8265060165114212745244) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1053958868151517268) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 1130534361507938372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695879) (lf 918834388870463542) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 954857685848326188) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 137999447662624) (lf 1728595) (lf 1728595)) (node (lf 208914994659388) (lf 7010501415318493364236) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84023517546408279781031942) (lf 6346382606463792283672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 98962892341300) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368537) (lf 1130496975025029142) (lf 14564368537) (lf 14564368537)) (node (lf 3244321) (lf 8781505950983259668512) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 963853889986805784) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 100063612010550) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 1130511269750145062) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490135) (lf 7674737351848366751806) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122437) (lf 1053925885017407512) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 85769960767516) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1053958869091172436) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 1130525566220091472) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 102263910252602) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1008900882584829996) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711230546) (lf 1103472077786349576) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 210014640652350) (lf 7969903243938975268876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214797321) (lf 774702705502683160) (lf 2214797321) (lf 2214797321)) (node (lf 4094124061) (lf 1053941276368257076) (lf 4094124061) (lf 4094124061)) (node (lf 6510321755) (lf 1130496975293464602) (lf 6510321755) (lf 6510321755)) (node (lf 3375405) (lf 7453340379872779288612) (lf 3375405) (lf 3375405))) (node (node (lf 1008894837687255184) (lf 1053925882802782232) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 56630687948871) (lf 963872580879171642) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 1103490771766001706) (lf 1859683) (lf 1859683)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 1777861) (lf 954875278034370636) (lf 1777861) (lf 1777861)) (node (lf 13208400238163494748198) (lf 1130517867491098672) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479126669) (lf 1053936880133685292) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 810742497637990444) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1053965465221333082) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7010456377123196321800) (lf 1859763) (lf 1859763))) (node (node (lf 10537345171) (lf 116557293158484) (lf 10537345171) (lf 10537345171)) (node (lf 4228309031) (lf 8633913994989921583156) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415255) (lf 1103512759717183496) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 8781505945485701529622) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 8264961083723387158552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516157) (lf 918834387058524214) (lf 516157) (lf 516157)) (node (lf 6510338139) (lf 1103490771094913056) (lf 6510338139) (lf 6510338139)) (node (lf 3408193) (lf 8191264187117543702566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 819740902141902876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 112158239932492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498218) (lf 1103503967247908926) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 253963) (lf 98965107032116) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 837764095402262572) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 123153356292192) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974935) (lf 7453376393276635529224) (lf 974935) (lf 974935))) (node (node (lf 810733705035399300) (lf 123154362990688) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 450613) (lf 8634031088580233429044) (lf 450613) (lf 450613)) (node (lf 53332287332377) (lf 1103490769752735756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 7969903251635556663322) (lf 3293463) (lf 3293463))) (node (node (lf 10805813389) (lf 918817894920978456) (lf 10805813389) (lf 10805813389)) (node (lf 5570650179) (lf 100062269751350) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018337) (lf 1130512369127571492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 7969849220534656024624) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 918820093944234012) (lf 96768164659336) (lf 96768164659336)) (node (lf 51132727140421) (lf 1008922871609426004) (lf 51132727140421) (lf 51132727140421)) (node (lf 110620845065368920025317422) (lf 1103500669249847366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 100064886997046) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 963864884297777196) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 138000521404464) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 7453250294686092181516) (lf 2105589) (lf 2105589))) (node (node (lf 819738705199775878) (lf 7822122132363240767512) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576050203) (lf 1008905279289163828) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189259) (lf 1130512368188047382) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227941) (lf 7969903254934091546656) (lf 3227941) (lf 3227941))) (node (node (lf 53328528777241) (lf 83569595334680) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 1053942375879884854) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890961569) (lf 1103492970520854566) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391835) (lf 7674755366246876266558) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 83572212826136) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1008892085954936860) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 117655797973078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 1103512765085892696) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1053944576715079738) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 94565517017132) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 1130496974085505032) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 7453178242589612261398) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 6715425574329711493144) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 7822257256844736544822) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130511268944838682) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 7969903257133114802212) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 83570937692184) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 102261293006906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 1130517867088445482) (lf 15772442819) (lf 15772442819)) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 810733701679185948) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335753) (lf 963882478497087564) (lf 14564335753) (lf 14564335753)) (node (lf 61030076801067) (lf 1130525564072607792) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552835717) (lf 819754091852234763) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 810742498980167724) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7517012058) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7969714090555602108424) (lf 991349) (lf 991349))) (node (node (lf 14295474323) (lf 116557561659476) (lf 14295474323) (lf 14295474323)) (node (lf 34638307680295) (lf 918833286070501428) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 720652914045222924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7453205266386399789082) (lf 3195149) (lf 3195149))) (node (node (lf 102265051635850) (lf 819738702581776408) (lf 102265051635850) (lf 102265051635850)) (node (lf 4228259873) (lf 8265096208204882935862) (lf 4228259873) (lf 4228259873)) (node (lf 6376087583) (lf 1130517866417356832) (lf 6376087583) (lf 6376087583)) (node (lf 3178821) (lf 7969786166841337839658) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 837755298638151708) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 963886875201421396) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726093) (lf 1130534361105285182) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 1053941275965161483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 837764096744439852) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 128650377511014) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 7231799293808627335180) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519273092) (lf 9060679780) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120623129) (lf 8265105214304626065460) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 1103500665357533196) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 8191102054232423186464) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 954846690597830680) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 100063611928630) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 1103503965503078436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375445) (lf 7969903263730184568880) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 83572212580376) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 954848889755303964) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052438445024641036) (lf 116555078467668) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407344681134) (lf 1103512763877933126) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214731785) (lf 100064618659894) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8634040091381441675308) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 138003608412254) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 7674638245168773726220) (lf 2007261) (lf 2007261))) (node (node (lf 963870385950048390) (lf 6641602569237720039448) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 1008905280631341108) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1103500666028621846) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 7453232293481722200100) (lf 3260711) (lf 3260711))) (node (node (lf 6509830169) (lf 1008889886126374936) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 918836585410691130) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 1130522264866586662) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162463) (lf 7969930293024530235454) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1053928081826037788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1008923971792142422) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1130534363252768862) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1008918476045942860) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 7527091336166825705524) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1130507969201946632) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 8191075027137100775446) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394327) (lf 7896017195049270280216) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228341815) (lf 837769592960401462) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1130517866014703642) (lf 6241820701) (lf 6241820701)) (node (lf 3309875) (lf 7453250308979743342630) (lf 3309875) (lf 3309875))) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 102262635184186) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603345245797105732) (lf 1071950177655177258) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424615))))) (node (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 774704904660156444) (lf 11208532131) (lf 11208532131)) (node (lf 1712327) (lf 102262635282490) (lf 1712327) (lf 1712327)) (node (lf 56631493189671) (lf 1103489672657010736) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 24740152582149) (lf 85770967580700) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131685) (lf 6715425585324827770924) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1053959967663243350) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 6124994647185017716744) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 116557561413716) (lf 1269907) (lf 1269907)) (node (lf 1482805) (lf 819754094939258932) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1103492968507588616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7969741119849947774998) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7822338321638029361206) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1130494776672829472) (lf 14832804045) (lf 14832804045)) (node (lf 3211577) (lf 7453340380972290916390) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 7527091322972686172188) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 112158239834188) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545428901930) (lf 1103490773108179006) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 963869285364187188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 819749696892747820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 128650377511002) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 7453277314084833198088) (lf 2007221) (lf 2007221))) (node (node (lf 12147957893) (lf 123154631229530) (lf 12147957893) (lf 12147957893)) (node (lf 135802505322647) (lf 918833287546896436) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 1130496974353940492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7453250302382673575962) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 8264979098121896673304) (lf 51129237069837) (lf 51129237069837)) (node (lf 1441185969645944864) (lf 954863184614424630) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15034212566) (lf 1130494776941264932) (lf 15034212566) (lf 15034212566)) (node (lf 3260743) (lf 7453367404769078444074) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 837755300114546716) (lf 1368229) (lf 1368229)) (node (lf 1053954476615417994) (lf 1008922871206723668) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856929895) (lf 1130522266879852612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 98965375615028) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 954857685043019820) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 137998105485324) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056427) (lf 7453178237092054122508) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 128651921129578) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058061565976) (lf 963869284357554228) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14564384921) (lf 1130491477466808342) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 7674701306558673305632) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 963853889181499416) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 100062404050998) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 1103478676869480486) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539285) (lf 8191237178713918963774) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188959098322862084) (lf 83571944243224) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 85768618590236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 116555749572692) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713584) (lf 1130525565817438282) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436219409) (lf 100063611633675) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 94565516918828) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 1130488177992351752) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986733119) (lf 8781505939988143390732) (lf 7986733119) (lf 7986733119))) (node (node (lf 1677910025) (lf 7895981166252251250712) (lf 1677910025) (lf 1677910025)) (node (lf 499771) (lf 1053941275965571124) (lf 499771) (lf 499771)) (node (lf 12765570287955624935450) (lf 1130491477735243802) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244331) (lf 7453277329477995986980) (lf 3244331) (lf 3244331))) (node (node (lf 123705863938193) (lf 83569729634328) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 1103478677137915946) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440993) (lf 8781650082664010203198) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 6715425576528734748700) (lf 11476983971) (lf 11476983971)) (node (lf 1630345) (lf 954875277229064268) (lf 1630345) (lf 1630345)) (node (lf 13208400242012121219142) (lf 1103492971191943216) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 117655798153302) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 7453160220494521352200) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 116557561495636) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751396) (lf 819754096281436212) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610110881991) (lf 1130522262853320712) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 7453340372176197894166) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 7822239225953552613400) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819316910) (lf 918834386253217846) (lf 12819316910) (lf 12819316910)) (node (lf 1826911) (lf 855771897982861344) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 8781505954281794551846) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 819740900799725596) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 112158239916108) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 1130517868430622782) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 1008905281906409524) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 7896044227642150830124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 123153356210272) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 8781505937789120135176) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474309) (lf 9060679770) (lf 14295474309) (lf 14295474309)) (node (lf 1107986125593821334) (lf 8265096207105371308084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 1103486371706159116) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 8191210137324945391642) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 837753101628162072) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 963870383332311094) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 8191264189316566958122) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 918820092602056732) (lf 1450149) (lf 1450149)) (node (lf 51132727140427) (lf 116555749474388) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584210991) (lf 1103492972668338246) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 137999716098084) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 7453223273088327909388) (lf 2105595) (lf 2105595))) (node (node (lf 100615582834835) (lf 6641530511643681980440) (lf 100615582834835) (lf 100615582834835)) (node (lf 33539064422427) (lf 1053941275965472820) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 1103478675795738646) (lf 15101272217) (lf 15101272217)) (node (lf 3277089) (lf 7453367399271520305184) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 963853890657894424) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1053942375477198902) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 1103490771497566246) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178841) (lf 7969885257028256448574) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10268844169) (lf 83571944325144) (lf 10268844169) (lf 10268844169)) (node (lf 129204361732267) (lf 1008892085149630492) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 116556286525524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 1130534362313244752) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1008908580441292858) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 94564845912108) (lf 3959857203) (lf 3959857203)) (node (lf 12544308438262509879364) (lf 1130493675550572552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 210014640521278) (lf 8191264172823892541452) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48930482233353) (lf 8633850929201975492632) (lf 48930482233353) (lf 48930482233353)) (node (lf 499765) (lf 1053941276905127988) (lf 499765) (lf 499765)) (node (lf 6241869909) (lf 1103478676064174106) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 7674701308757696561188) (lf 3391789) (lf 3391789))) (node (node (lf 123156108116120) (lf 83570400739352) (lf 123156108116120) (lf 123156108116120)) (node (lf 12027664488512300269574) (lf 8265105217603160948794) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 1130512369530224682) (lf 6913040483) (lf 6913040483)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 810733700873879580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 954875278705459276) (lf 14564237449) (lf 14564237449)) (node (lf 13208400242012120989734) (lf 1103500667773452336) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 112711552868493) (lf 94567060668460) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316686594672508964) (lf 810742497772208172) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040730831) (lf 123153356161114) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7453178234893030866952) (lf 1728691) (lf 1728691))) (node (node (lf 12147957907) (lf 116556286296071) (lf 12147957907) (lf 12147957907)) (node (lf 4228309015) (lf 837768494790950964) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 1130534357481406472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 7453367393773962166294) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 819738701776470040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228358193) (lf 918834387595395126) (lf 4228358193) (lf 4228358193)) (node (lf 6510338135) (lf 1130512368859136032) (lf 6510338135) (lf 6510338135)) (node (lf 3473729) (lf 8781559997477323096102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7527109337371195686940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1053954471044661324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1130525565012131902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253959) (lf 98965375467572) (lf 253959) (lf 253959)) (node (lf 4228259887) (lf 837764095536480300) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 8053899364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 7674755336560062316552) (lf 974903) (lf 974903))) (node (node (lf 954848893111255172) (lf 123154631426144) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120623157) (lf 954862084565925940) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 1130512367516958732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 8191264180520473935898) (lf 3162395) (lf 3162395))) (node (node (lf 14832378013) (lf 7896161310237346398232) (lf 14832378013) (lf 14832378013)) (node (lf 6644392003) (lf 100062403969078) (lf 6644392003) (lf 6644392003)) (node (lf 53332689952801) (lf 1130514568150859812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 7453367408067613327408) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 819738704393715736) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 954848888949997596) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8634085149367948017748) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935630) (lf 1130522267014070342) (lf 16040935630) (lf 16040935630))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 138001460928574) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 7969759128750899150860) (lf 2105581) (lf 2105581))) (node (node (lf 963853893275631750) (lf 702645110793535512) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 32439015923739) (lf 1008905279423381556) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189211) (lf 1103492969447112726) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162407) (lf 8191264183819008819232) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 1053925882802683928) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940561512599404548) (lf 1053942376416755766) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709890896033) (lf 1130514568285077542) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440987) (lf 7969903271426765963326) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 810733703893778460) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 1008892086491807772) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854107422429315212) (lf 1008923970986836054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1130534362850115672) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 102263910498362) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 94566053888044) (lf 12550840499) (lf 12550840499)) (node (lf 14832836821) (lf 1103478674856214536) (lf 14832836821) (lf 14832836821)) (node (lf 3187075) (lf 7010483406417541988374) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 6862999526919656341528) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 7896044233139708969014) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130512368456482842) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 7969930278730879074340) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 102261427224634) (lf 13893165251) (lf 13893165251)) (node (lf 15772442787) (lf 1130522265135022122) (lf 15772442787) (lf 15772442787)) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8633886960198017777692) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712265) (lf 1008918473160212556) (lf 1712265) (lf 1712265)) (node (lf 61030076604459) (lf 1103512762401538096) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 819754097556504628) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8053882970) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 8191075019440519381000) (lf 958565) (lf 958565))) (node (node (lf 14295670931) (lf 1008923973335646294) (lf 14295670931) (lf 14295670931)) (node (lf 34638307581975) (lf 8265060178308352278580) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1103469879031496716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 7010501423015074758682) (lf 3244301) (lf 3244301))) (node (node (lf 837755303000948874) (lf 819738703118647320) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 499761) (lf 954863183272247350) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 1130522264463933472) (lf 6376054815) (lf 6376054815)) (node (lf 3195205) (lf 7453340383171314171946) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8264979100320919928860) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 963886875335639124) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 1103490773510832196) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 1053941278180196404) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 918828888023990316) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 128650914381926) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577650871) (lf 7453160222693544607756) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 9329115236) (lf 1237015) (lf 1237015)) (node (lf 434201) (lf 963869283015376948) (lf 434201) (lf 434201)) (node (lf 14564384981) (lf 1103503963892465676) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 7453250305681208459296) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 954846690732048408) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1008906378800791606) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517664) (lf 1130525563267301412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391829) (lf 8191264192615101841456) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 1008889888475185176) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 954848890426392604) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1053958868151599188) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040706222) (lf 1130534361642156102) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288473609) (lf 1053942377691824182) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 963864886311043116) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 138004682154094) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7969786150348663422988) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 6715389545532692463640) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 98962892423220) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 1130522263792844822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7969741127546529169444) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 1008889886260592664) (lf 6509830161) (lf 6509830161)) (node (lf 14295867589) (lf 8633995063081749282874) (lf 14295867589) (lf 14295867589)) (node (lf 141302345375905) (lf 1103503965637296166) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211615) (lf 8191291221909447508030) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 85769423994908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 1008923972329013334) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 7231754255613330292744) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 112159246712908) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 7822239241346715402292) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721043) (lf 1103489669972656136) (lf 52232775721043) (lf 52232775721043)) (node (lf 3252619) (lf 7453223278585886048278) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507017) (lf 810731501850624024) (lf 119307280507017) (lf 119307280507017)) (node (lf 516155) (lf 837769593094619190) (lf 516155) (lf 516155)) (node (lf 6241755165) (lf 1103503964831989786) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 7010555472807673069606) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 7822194192156302082076) (lf 3422871587) (lf 3422871587)) (node (lf 14027382981) (lf 1008908578629353530) (lf 14027382981) (lf 14027382981)) (node (lf 1603345245797105700) (lf 1103512761998884906) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p37707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433e07380df1a1543366b881c31aa1421e03e81b5210d432e417872ea193018c845c0bd21161c3a83ac80d0e7902d683a80b50da21b2485582a9218f0b441c750c58a32055a861c47b01a1430615a80550d9202f439386ff071a1d6c1888234a17f02dc85ac3110719097e12f8756a167068c0f550a18d92428a84bc1c3028d41d68599075212e369436486910d0e05d485050b3a16a425c6d290b3217542f60d7909ca17706d40f55097a16a02d41519096a17320bc3ab50b790621ce285ac0b52156429e36886c90d8e0aac157808105a2429a859c6c920f9429e1048282816b20cc70080b5214e42ac710828b1a8603ac4198e01214e42ac71080b50516350c03e82871b8601140da80a0a03f112c363904708ca118c72f8e4d1cde015c23f83ab215e39f424d85a90b5a16bc27e901ea16320bc3d050af88fe015c0e380bd0e461c9c37b86ff0f6a1e94259859107dd42b64188724a1571b24854c2cb071d429e6d283a5214a0b2c71050a58d920e3a851c2d5071d4276364819d80fe0672844d089034a01f46a150818d221a1c02d805d065e4202848c10502a9224637f871300d51d76399880d0eb9155e0a3806304c31cbc12fc82f0e1d02d605a88331c0201e436486c70aae22445728ab104c2097c1c6838f0622033c16a82cb1bca388411a875b0dfe1c9c83c909d21222b5284ec89109fa16b473e9085017a0b8457350798d9241e2849c4090a3141e61c782d52073224c1c64add90862062419c6c90d8e072e04081ca8c2f118c22245578aae02d430b86c90d8e0dec1c6838f06220c9406380cf05620b2c1688de5211e3884700805503fa08d46c180790eb21d6c37d86ff0eca1c9c13285f1106639f4842855f017a39a407380d9088a39bc2318d429067379402a83a5213a369405e901501ce39ba2abc0b50d9235942ab8e7d071e033c16885ad1c0213f441980fd01fe41e2557c0832071155e6b280b50d9216642ab855f1b0601fc0d0909301fa3804419c0530d920e341c7831105620b540a68de50e6a07f411a870d8e0a1d7a2abc5990b1e185c66f86c90d8e1a3c3438e690106411c84985231c022abc56e85f10c46200438688330aae360c0d0802b0892033c1c745578aae0d3c36650a1871e427e16a832ea13b421421686f10c46426e4228803906e200a84cc75f017a1c143955097874a3882847c6c9211d424e36486c703970b4413f40b58d9202d41c740b980fe423a05bc1fd046902d605c80b7016a1b2406380cf05aa0b440e58de51c0239f40fe85ad071a0c4411a87590df61d9413190931b06425608381a0a127070c0c78d65212305444b4834515d1072e36481cb038e35946c1908f821a0682846c0bd0eea422e4178722a113068c0d28d43210f010c05050858d8e122c24390839cbe411c73450818d92032c1c9507f90922056333870b8e16205283ec0c3071d41ee35586ed1ff33fe436250799b0641de364870980fe068230bd0750e12185c449470995e20dec35586ed10821c3441090771cee1b4c347867f0e1225b429b81731596345c20c84fa91271a44343832e8e1341d4578837b0d561bb4420870d104241dc73b86c9156a2b844498151029e2b640d085291b062b2c0c681251409185e83a8af106f61aac37688410e1a208483b88470e121ff4119832520f20f9c30b8aeea0f3359473b868f0d0e147c72f850515b141de35585250d8941d6364838ca0e71b24838c2d9071d41be35283df0b0e13ea836c151065d41ae0c681a8a0cf1aac377477f906e1dfa3f3c7e70e12419a834c34512d9419e41286c4a0bb1b342e0905d10694196420870d20c720cc36647c18f821c2441cc8390d9941861a08a948f271c343c9505f8d6e1bba82ec8370fc9207640e867a8e871d0c82dc8270f811f4e3e988430e811e363ed87eb0f191ef63de905990861f4a82bc6c906c20d8c181827c8f03209c3c05055805200ac2fc44db8282142a1d7c6cd106620e438687090fa61fe43f885630bfa17fc33883af007a18440fb84daa0a70b3c13e44db89a2136c3cec3d5001e1e7441786f4a0a31bac332904f9082210c407504d8b7a209441387e6a0970d841b2808104120b4413e5049861a042409a452187821482823c08309320f0422443658d920d92822c0c50b51410e24f85170b4941064068732a07f0bdc187503d81920334017503b8d3e180c106c6cd0fe2209c41c420b8416083434c50398936112281bc0f102f607aa81ac4a301a140ce2c18474a0631a24349851ca05f12542d2502d8b2a1702815d01520311f7641787dca05305d4813c105026d40962c18478a04703040f8502181ea0ba280fc3ef096640763d0901b905e1ed22ebc2cd0cbd148604184990885146e290868b0a3517362ef85d70dc117162e685c50dc14066684855f1a25405e1ff851aa02b173c809c4950b5140462c586e0a01f15c4215900d8ac61b343e9900b908620ca804c62b05a609fa803c20f04f5401641187ef906e1fba801c29720031b343b8881710753ffe2b8842b0ad13ff62b685649ff7130426480d09ff320847fbc8431081044e089819a98fb3fdc62c852918f93fde296853318853fd626f84e1005d3fce16f866a9fe30bc41be836706b13f467f38fd10c1a3e327f7c20f059e09027f6c56d0b2213542b14feb85be0a5a362c69d0d89) (ReplayFast.packedGroup 6 0x43a46bd8dd71cce071c0fe848f2182039c06f8e610812342232ac2df0ca9202e86b875a8cab32f487482b915ea122430f865510161bfc3ad89451bc2382602a8892928b1b1c4a28ca71126157c6b54af585160a1403c8cbd0d8e411c87482b91a7235ec6eb8e6700aa224c24781c70eb61bfc39380bd01ce2bd47304cbd893e424a57ac6c7208e43a46bd82b901de124c8498e67091e071c05e80e3210e366a579c723105e1c6a53fc6c90d8e0204168827f21fe429a53cc07d007e02824f7ca07143a087c53c48338d921b1c3248c0288271b246518c05031a29fa056d0a1211e02d405582b9015a429c41984131a4e37146f780d9091a1c1c67a841f1bea198c4f747078066391c03382370e1e003437b87a107e1104e87480ad214e428405a80ab05721b1c2098707197a38241458af30c922bd2704d08f1a4a34dc6718893091a391a383c0e301be03646908ce3202a3822209c41301ce036469d40ada14243a405580b5015a43fc86891050e0e433c20947078e0e185e24886168e0f0ae436391070e0e038c06f8ceb19ce3424815861f1941441e244848d1ca11c1e84786c90d8e1c146e88d771ca2224c30f875b1806328437f818f22011c1638388930ebe391c3828d090f52439a383c6c90d8e35ac6eb861f0762300c65083f1031e1eac05e87070e59391e3ab875f0dee1c1438787a91c8d441685090ff00fa423c87480b501560ae46e28def19ea123406f90fd01de441406786171be60ec41f887a10f521bdc382870f0ebe019c0018236a20b43a46b690d100b61b241c980d10622125411c8dfb0eb6071c881c6ff22031c9c05e50ff80fa1b2436382d104fe0a8412a50fda19e0ae436490d11ada37bc6fa8cf5091a198c6518c05031e434e05e87230e4e1bdc37f870f0f4a391e8698066815b01f485090e9016a02ac0748073015a32f420f8e4713dd43de05e83f10e4e43ce40f87a4a1cb0a8413f49ef80e627bc348867f04a20c3c660834316d1391e847805b05721b24363868f0d0e198c7298df5091a0b442108e47050614640148156997b107c20947798ebe1f8c3d4441380f2423c15c84130ef2224c3ab875b0dee1bfc3ba8727197a198c7298d7d1cda12340e380bc997b1b243638cbd180a0974171477980f20ae436486c71bb235ac6f084830cc6071c65e8c05017a0974395877905c5423e02a80571ba1104e03c82b90d921b1c20984830cc632f46518c0504ba0b8c3ba86f70e461d5c05e8893031e35aa209cdd91ca6224c24690e4815b03a403e90a1016a02ac15c80ad0166038c0738413211e107c6ec8e53112643963af87050f520fc41f983b109fa398424d85aca11f016c7238495202a03441688d889c8f016c3648df51bb2394c168839301a20c4424d82391cc21d7c1d887050f520fc2209c0e7015a01f415c86c90d8e38247238413083e37d46ec82d1046e39ae0fa82829c13039c7048e47883e39b2704c0e7015a0ae42098893083e3762449c1fd046d104e07380b3015a1d7c38287a90826107c729441387e20fcc1d585031126104c20e8e469127390c20b8e6a8157428405a8dc900aa0b0c877889300fa423c83c90f71bd207f4055841f1c2a03946c6817b21ca387487982370ebe1c143d4840f1c1a0fc41f983ab0a06382420b8e18a1e718342078e0ca1cb016c16190e50f521c143af90cd06224242872d0ef00aa439424f849b1c1a384430690e787620fc2055cdc921ee37a40fe90e91ae2034c05582c300aa33e406e80e11b1a385480a82551c3a011487386fb0eb208dc30690eb880e3832873c07d21de1d943d790eb0c2e384430f855f04ca10d4142844b0149185e03e86c70c2d40e63649038a17b0ec428383f4a11f224c03e90a11b9202d487990f71bd24294067908f217a439a847c1fd0586015436390e91ae2423c11b860d1c1a411c708861f2126387487dc55f21f3192c653508fa1d235c487782c300aa1d6c3af86ff0e0a1c9c3d480bd211e071c6c68e1d202a439470a50f780fa43bc6e482c300aa1b2436382d104fe0a841c98283062207d412a82350ebe1c1420c840f0f52382470683ab21eb18341f850f38d921b1c03b80791ae237a483b82d121e300a414150e79aa243bc1618055017a1c9c37f875b0632433602a86c90d8e08d405b81f51bd20b4414150bd80fa423c86690bd1b19224e36488930719423e0de81bf1ae2423c6a850938a2e16b2449d0a1016a439c70a8dc9214e20cc6f481fd0586015418882350eb61bfc3938d2b00ea43bc3488687112602f406b8d8d21260cba877c6c709121234876ce11208e3832849cd2b00ea405470e848f017a035467c817b01ee405402d868f0d0e07cc2ed81052126055a875c48f0922124c7088e0d0c3e0ec42af84369127224c8748d71038e06f470e90151b19439e6e490a7106637a40fe82c300aa0c4411a875b0dfe1c9c695807501b6120c05e889321d235c40e390e71c3943a603f908ea1cf01d4241875f0e0a1ea43ac86fb0f5e439424d849f1c22383430f8451076210ca872c48300aa16b427e85171c1a18341f950e3a08e396a86ac0ff21a943860318001028d1dde38e88310eed437e041849101a1435686a80bca1bb207c39850db874a365a86cc73121af207c39350d58e5241040a347798e0a1de2869c00507e1434603b80791ad9)) (q (ReplayFast.packedGroup 6 0x46761c08b76a30b0e048c2519780a2465a845d08b00d5466e028806aa33313f42d785a6a32f00d4031519582c2037415a8556a327380414e8dc2a3230144032518f857a0acc702518d8c3e399a8c5c2c51c0146262db84b8a30f1b1c330455780a243843f1875f046a00240018556a1c3014438b873521c1421624790849017202c11c51858d920dfc5bc51839b36411c6cb51818dd238028bfc487017945f6702831f1aa145ee07f81c300f20d5418f819122ba437439d50ad801e02f485686f8a2f31f8c3b55173a2e6360a14ec209053945de3d283eea2eb016c2888156a2e70d5470047ab8f221eaa8b8c07d0d8e1b2414f827ea2df0b3432e516d95e602f28b5c47f222545a639280bca2cf02f4259901b0e4545966f483551c09458e040914a853b1b1c3648081053a0a02687c1651a1d458602880d5011e01948afc7130e3d457607f8146a2b715b426a85910ac9456603c8262a2af0b1c141514b8d8e1b248a5478b906e1e2a8aac80d0ed1454e3d283f0a2a31a44343832aa29f1dac3f18720a29b01f407682a30ca9452e10782cf0505367e6b186e91ac9357e3668823106e20d20b2c1651a8e05bc672416582d205946754d0f9abe367c0b08d0ea2931e948a3c3b107dd449e42287d5906e1f52412c8271049444e39580bc8f9b1f343f5884a8f7f20dc3df489586d20bbc1ad4243a226090c44a9126a27b36441d28e04912b22543649094a26f1b1c364837f227944c611f832a912b1b44363808100fa0aac44a51278486451a3c9c0550d8e1b2405b82351cd635b2121d1132252090c893837f1ae51e263c98788a24f43a4121837f0d221a1c1968d53224e093c363867f0d220c3c585834117ad449e18c82491b95090e33f86910d0e1b1c3648ab905ca429489b90e9065a2e041c08d5306320cd46e58b1504860c3a889c6c9224e444a895c81f0eb602da889d113226244ac89b513d87022e0289bcd730d221a1c36386c9070244dc5c0512b8cfe1a4434386c70d9243a41968b810702354c19a8319162a372c123830ea22744c48899147050a44f487486910d0e1b1c364832d17020e048955147a22644d689a8d72a28b1d9c40f875b22870e0405b51418d6a165c377513f9c5a122471e513d80fe1b1c364913ca25738146f5828b225544f6140913b805241da898c37f226144e601b8066a26f09241955135873235c2899c3151ad544ae8958d30a2631b24894912f9ae644b603f9094a25701fc36481070362067a893d127071d44a6852912785b20b2c055512585e20e141ad512381d6421a890c4970cb92106421884120cd447e6b6861f1af5406680c8ce6a23b2ba42cc8adea237125c068511985660ad46e251178006019a88ac4a30b51444e83980aaa22303a453c41bf837e35140de8d46a21f02f48568764a1f720bc3b150f98d8e37cc8238deea18307f486050d781020b4436486c7050607d486050cf8d8e111437d844b0066024285fc055016e08e43068deea11b207c3ad474d8e9a1c4e40f8712a0f31b1c244848d1bae411c6e84af580a602f486c814c94ff039c05e494590861e223bbc319179d1bee3638083208e111469b84631ca506fe0df81c31acd02ae83c86c9218e02aa056cdd70c1a3942055c0ad21d202d485090d114fe2bd464586fb1bae194405546ff8eee024a37bc8310e39096e84682e28157428405586f7016a192c12d46f781ce03646ec86171a49096e05a90a10d8e411c6e8848d211e02ac15c825b05c61dd437b90fb194d096e3639047211e1b241438da704a233cc6538c0904b6443c37b8cc30e1e0d1403546fb816a428487480ad15ea322c53f90d10156251405a860d03fa015405582b90d92394437f86fb0ca202d237fc0b50c1a02ac15c8287051636d469b82510c2e394c86784830cc6194402a86c90d8e329c604818f017a1c9c37f875b217d322e3638d6b1af618348238d7695eb29fc87480ad0156428405a86d30d9e1b1c30f8af51ad618346bb8cbd1b02435c2038ca70b3216546458cb10a26178286bc663080e35f257ac0b514fe02b405590a106f6435c30f8af51bc232f46e8860919a2187c36886c90d8e43e42ac910d05120d3c55c82a904560dbc58a50fb8e461d8c132826703f2063c6d380bd04a2037c67950d7816a29fc30f90e921a202b4055837b0c16183486b90fb051243e42ac910d19b232f466e500b8cf61b348058818a21f1c8c3b180bd031e09aa886d0650ddd442e34e906520cd43e636390f8a2133fdc3f651059ca632f473650ff9a6e32f46a050fb83fa015430f82b90d921bee13287650df61d6485f4add8cf62b743f650d7815a02d453f861f15eb1b1c87d4a7fa1d2434405680b501560ae485086c90d8e37146b680550c1a37bc8238cbd15ea37cc6fd8489038e157c05e87250e4e1bec37f87af0eb629fc85a823494ff1b1c3068def208e37cc244800d0ca210da32ac045014102b687480b501560ae485086c7015a411c65e865514fe37146fd8d6d1be6123c03d8af500aa32f46fd86c9038e02f439386ff071a1d6c188823895eb039c06f8df5081233d253fc40f14fd19560568cbd21d202d405582b9214219544a2861f214e35ac57a8de0a14f01e402a81fd112609943ac902b90621d9257ac0b5214202ac05689450c3e1b1c2af8ca0928b01e465e86c7208e) (q (ReplayFast.packedGroup 6 0x43d46e5515381061b1c067844907520ac48239085038e01dc0289153017a473606a80e10dd2481a8a9c6e90e4e207c3d2908500a2397c2cc83eea15f4754857915301be035407091bf215649428a9c413248242bc71e82bf0d8e47548239085038e01dc02880bd0e461c9c417881f0f6a48dc929875b0f4a020c3638595096e47342488445089200841d480d122a6131c328864b1961494e7148dd12182383291bd241210a01dc0e38413215e38f415f8051017a1c9c40f875b0f4a1c8c41787b50d8e4754823901f246e460636390470d9212dc8c05237a39a394a918c6c924470e3c6e551ed86220e4a80fc0830d8e407a8e6c2bf00a21b246ec8e2f03fa18341c98311047546061c78e28a15f49048ea8413038e01dc1aa86e9215d440e1dd80ed08f142be85780d501c2481a857cde503fa0af43638083210a014405e87230e4a1c9c4178831103e1c3c3da87650f4a098c8578e21249e0a2c1dd8d4308ca111a857c6c7208e397c0419085096e39bc80fc49101f2488c22444b780a2020c36385990b2a0fbc25983a90896111a209c6c9203e104c8b190a31bd5104e920901f1c7a42140e38077215e104c15882d1058e47bc6e58e050c1a037c8694413a15e490480f8e3d23aa1b249028413071e46ca209c6c701061b24141802d088e112c224849104fe0a148239085038e01dc02880bd0e4620bc38d87b5249648c404f8595217e104c25b8dd90c1a394a85fc6c70c92192c419818d14f938f605a8e3ca15f407c36391d5208e490484281c700ee01447008dc51bd60b0c8579205220642fa857d2411c02371416191ed23aa020c36380cf088a112422583a9215e48da85fc75b05861b241c98311217d407e8ea901f019e0ac48c082c7239a037c0709251a472185c70a51cda4821b1c8ea808308920eec84281c700ee01448e680bca49f014489c8e4ca30349048c0501fa3aa4904902901f22c64602902c0830d8e1b2406980df01aa03849028283003e03442488e1522e234ea80fd24106f646cc8ea9085038e01dc02880bd0e4620bc38d86e9203d492e0198092a463349469b920d8c1a434a80fc08300ee1b1c3648e0104fe0a0c142802d0412111c6e1844b203e00d40498d42a3ab157c9209085038e01dc906924b1be6475471682d5059648c492951d5a4824752925d20d2482157c9284321817a1c9c40f875b213208e41008321201548c606f9230a41b49042af8e69241a37cc15f9085038e01dc028924b017a037c70890ab249d492e920855f1cd248346f982bf0d921c9c40f875b23a638b41c98311249642846eb525587323842906d2410abe39a484281c700ee483406f80d51c2245c469c52539bae430470852519cd20b44927c6e91c59493630586052015483602886c70d9202048a582831bae0824161920ca497014405b5249862a375a923c7130ecd491624e9186a487125c91952418d8e48f40678656a1cf11f402890e6a47f01441f8523d8d8e19628d5c0510d8e1b248a582831bc2082416091ab1b7d48ee028848b2206454a91cc0df01aa34aa8a9c05122a548de2af81c700ee014490290f901aa00cc8d6c48b235948d60fe9098a4671b1c32b5231a1563842917c38f1bd548b624b9186a43b1b1c36480810506007c90e522b873a366a90ec6d10d8e1b24040827f05060344104921ca4530fbc032922789fa057c0ab522580a2445a911c02101a14886364921f871e38b290ec0ef055d486e36480810d8e0b4c141802d093a112290cc4a10cc1483e02886c70d9237cc730808122960b4c070920ea42f0ac432e5215892e484e363921185a61972857c07701c242ba907c2831bae0824160920d9b6e46ae05e80352355479e8b191e6a41739f42838d64a413350430b8e6ca40f350c30b8e6ea3ff47fc73451bf9c6e38bc698855f237d48166fd8d271bea157c30b8df2a407397c6cb91070906069437d52019aa635648e491d6a31b1ba48c650899b4a38f48448355050a065c0048262a3cf479c6f551ff8dd2399a8eec57306aa187c2af856104ce09ac66e86e506f247728fecd630abe35628fdce5f0dd2396a8fccd65091235628fbd1f7057a0afc8c38e3ca3ef458c6f5918723151bf640f86fca3eb43e42448e00a3d3462c8f451f384d6000c03251f180a246b2841c6c7210547be3638e291c6e411c2af8e2ca3db43e42af8dfaa3d719445fb51e99bd60afc71e4d9fa1a247a40cb80ff1b3d47a68b98355239d479e8e78e00a3cb112c22251e380a205840a451e1806a019a8efc0510062019a8eec2050406402a8edc243223e360a8eccd391a86157c8ebc61f086d47562af91d38dd239a28e8c34d2015473e3748dfaa3170af48c551cda39a1ba472651cd8e4620bc38780512271472e1bc900aa3930af41aa800b001a065c217826aa38f0e6c6c651c58dd23872869c05121a5470e8238e66a20f441c72f84851cd1470639180bca37f185c71651bd80d61f8c38b51bba31e0adc6f551b9873a38428dbc35517e546d68238e28a36746cc16182c51b9546ce6f282c11c79438e8718e66a3630e746c451af8abe46128d6c0bd23571c8c417870f00cd0c7618e900aa353187c5fc51a78816147284cd099046d46963f1875f046d468e0b38556a3071b1c244848d2305468630f8dea903720dc40d867aa33f07f41aa828504c5) (ReplayFast.packedGroup 6 0x458c02883b1064212541248df51bd2198c25c919907dd0c86028925283ff483c1628077038a014405e8727103e1cc41009251085244a411c81ff1ca232f424f92091ab107fe10081c5058a01dc02880bd0e4e207c39882390ac215640ff423980a2374465e849f1a9616b407f84fd0a1e05240b48ddc83ff02041628051017a1c9c40f875b0e621c8c417877506f61a4434386c70d92493406580cf0b5a13f492c8cbd0a1e0ccc0a58d4905020a141718397226e191c84c823903fe0c7c66483209a931c9c40f875b0e4620bc387805103ea082411a831f23c235220a5c05122fa38646a88169029549660408727103e1d6c391882f0eea1c3c16280510d8e1b247069257050a0a0401481f5041208d46da8311063e465c6aa815f02a9495e16282e3073a198c6cb90151ca5493604086d30d9e1b4436386c904fe0a0c142801f03ea0824157924d093e16b42d480d1243a143c07585eaa49b1c9c40f875b0e4620bc3a882c500a233646da8035044608dc11a82ed06de4932894c081058a01dc0e28051017a1c9c40f875b0f4a1c8c417870f0d8e1b241f384b71bae02b411b823903ea00340018311063e0a0c1fa80631ab2032c27e9128896f01dc02880bd0e4e207c3d283b1096e369c06792538b5a13f41f74da781021c8c417870f00a21b1c3648283041247846d344b78762020402880bd0e4e207c3d286c70d9218341fa84fd0b5a033c14181f5213110a6040807700a202f410086c70d920b1c14e8cdd04fe0a0c142801f03ea12dc86984291ca1434e36986cf093e16b42d480d10a1e03e4691c0f50bd510a639288310df21c8c417871b00ee01446da8d37006a10a225bc07700a202f439288310df21c8c417871b1a4600d46db8dd71a4a0ec425b4db780a2434a691c72510621be4391882f0e3601dc0288db71a460ec401984b7896e023a928c2c500ee071402880bd0e4e207c3d28df31b8a49446f78cbd093e48246a6525180a20ec430683f521ce13f46fa84950b59483e100917106f61a443438e011cd202048a5920f220e10b4908ccbd066644da907ce010102452c6f2837b2366071403b8051017a1c8c393882f103e1c3c3d290e51cbe32f424f8d65241316b407f831f09fa2bd2872c3b10102014436386c907de019c27e8033006a16b46a18dc3019e4392902c727103e1d6c391882f0e1e3804040914b1bca0dec8d980510d8e1b248c982c703ee465c141823502be007c0148311063e05546b251718d8e128c8b891ef85ae19728b8c4a30b5a07148b791bf22e2475465e850f242637146fb8d4d02d2477618f8556a3ab47447288def08fa485472951d1890a11fc6f992151cc146fe15b82c11b9145c625181c500ee014436380bd0e4e207c3d29171230248446f75181894616b427e81c500ee32f49098dc5082635328b8c4a30b5a13f402891471be64854907516f89461816363916e882703fc18f8af48403490420982010c0a23c43058e36a1a7183484c48f1a1a601dc0e2835511e1434e06a80e1241123c673e82bf0d8e411c72d848d0106014405e8723105e1c6c4788e1d21a6454c7368617092243d46a051538d8e1b243318651181123c636390471cfa396c24682bf00a202f4391882f0e1e1c9c40f87a50eb6092473e82bf1cb6123402886c91bc207f4306823b11e20fc41f98311063e001427e8d6300ca44a60af815a8c0b49042098e7d0d8e08048238e5b091a020c03b8dfb22963784161860d22a6181471b81c52251454e2098dfb0402037c90282c71c3944a6363904721a6396a100d241082639f4733820101be035470e8d41215638dc66e8dfb0c3e0d5412480e11cda101c857cde11cfa1b1c3648e5b1b9b18346014cdd858e45c2100c4131cce08048948e368c1742ac05546058d92431a100d241082639f4244807700a2071416280bd0e4a20c439c87650402458c6fd861f06aa477418ec26b00120642100d241082639f42448077038a014416280bd0e4a20c43b28de1040237ec30f835503fa09aa100c4131bc2490473e848900ee071402882c5017a15642b08cdd1b9a387418e86631cda08042038e5a8403122403b81c5058a02f4393881f0eb61e941d8860d21320fd411c883303fe080435e91d0863b020416280bd0e4e207c3ad8cdd0d8e1b2412d8397050a0a040fa9099046a182c302831c9b9b020439288310df21c8c417871b082601dc02886c70d920b1c8b8827f0506350414281f5006610a6925808f085212de0c5800e882749048ea84131b9a42bc25b80d501c242848df44b7882649048ea8dcd215e38f415f8083210a071c03b80510d8e02f43918727105e207c38d87b50f4a46048508e0523de12dc7179153237d43d614590f4a30349048428077038e104c8ea8dcd215e38f415f8051017a1c9c40f87a50e4620bc3da82c9203e46048e6d0ab1c5d42be0e38077215e0b2492850afa39a0af485792518dd248da91dc4c501a148de1cc8e20a2a70a2c24890f5a3ca492a857c6e9203e421402880bd0e4e207c3d28723105e1ed436390471cbe12dc7374dcda3aa490485791531b9a037c06a80e1237e0b2c9284dcda482475420990af22a638f404186c7019e11241dd83a90562411c84281c700ee014405e87230e4e20bc40f870f0f4a43d416592532476183489c8dcca1eb490471e805123de)))) (q (q (ReplayFast.packedGroup 6 0x38f424d847b1be6375c214c2c30851080e01983b108a2024438f871d103e20c43d287b7072d07fe10086910d0e1b1c364837b03fe034c06e80df01aa038466c8cc906aa390c03e8203075e398c37d90bf202a366c6cb8d87197a18141998d471b4a433e18f861f170142fe1d7837b0b1e1a4434386c70d9239848828e191bb20ccc18f86051702187c73743af892a127c7294203840207fc06e80d501c2390c03e80df19b233241aa80d300c21b1c1f382030b52398c1d78617088a367423285cb0845398e02e82c901a1080e100849b0405390e69d90151a410ebe36386c90c0a0ebc80a8d9b1b4a361c30f8dcc875f3984737861f075d33666c690151c29332647990151b12337469048f39a7633746fa47639c0233746a1420383fe038406a80df0166080402886c70d92125437f8e611c2a34ec1d88cdd1bea0d5430f820310621e8c1f884278c963022101c7390eca1ebc10143af8d8e1b246e68dd883ff080436381ff057a0d542138425208e126c2d488f319920ebc66791b90d8e120c8f79082875f020c3638201093611241dd90471c8233641d48445089610942c780771ba2390c32286051c1a07f401b805100ce1c3c388882f10621d5c3b1879f046e09ac13183d507ae17cc144856f075d390e363849b208e10940c386d30d92420c24186fb1ca6021480a9203037642fc5234cc991e60804213849b03fe1b1c246847f199247bc6eec0830d8e126c22483bb0b52111426182bd00a23764721803700ce1c3c41787572285332604186c70402126c2d48445098639ba479c201084e126c2d485af0b5a13f404186c708920eec1d484450896411c0ff82bd038a01dc02880bd0e461c9c417881f0e361ed43d287311992390401b88f30472333c70684b30df60a2c0494ccf81061b1c22483bb0042111436882c9203e0344076902491e7109c04186c70402126c22483bb208e16a4222844b075216b427e81ff057a01dc0e28051017a1c8c41787b50e4e207c3d28cc91c8200dc39288310df21c6c2d781fd001e062c25990ce884f07fc1aa81c5040201dc0288ccf08f616b427e9129084e394402f8cbd0a1e356473180ff02d20524398881f0e76064447991df1cd2120c73090151b3606941ce8d391c2201f416490d291e7356415e91dd1bad109e10081ff199e44a423d85a906aa0af40e280770d8e1b24244847d084e10b45ef88f311ea37748ef91991cde1ccc263880d181203443b482c904ce0b7c7104ddd8d8e1b2423d837b0d221a1c8f08605220e37746f28cbd063e0ccc5c051e186f61a4434392112373394c7069015073a365a894c3e7090a11fc8838e61202a48b46cd82cd2371333e0ff82bd038a080403b8051017a1c943938831103e1ce43b287af0e62333c89482031ca232f424f8d590b5a03fc27e850f029205a47315129999e07fc15e8077038a014405e8727103e1cc41008cd1233244a48efc6c723dd466666885ad09fa014472f8ddd0a1e03fc0a481691ced45f61649186a253080466885ad09fa07fc15e8077038a014405e8727103e1cc436382390826195c6ee4e19a20a356a6eece5f197a3592209c1c500ee104a668c49f0946397a667c1ff057a01dc0e28051017a1c9c40f87a50e4a20c43d787650e720d54100858f1bba080c66d8ccf0b5a13f41f787650e7201dc005800d07660644131857306f24032667c1ff057a01dc0e28051017a1c9441887390eca1ebc6ee820319b63344393881f0f4a1c8c41787b50e1e0d54100858f092a3984912826b04c6092470891530512198c1f884b50766403a101c355057a071403b86c70d9215842ac91c90c3e10cc13588f504ce112c00481f9040a080c14286e50322068c1bc808d2016331c6678045015133466ee83e703fe0af403b81c500a202f439288310eca1ce46688dd7015a48d2668c355057a071403b86c70d9215842ac861f04d6300c133800903fa08141018609032233448e54ddd84021b1c70c8ddd1cd2128c8f74e1983fe0af403b81c500a202f4393881f0eb638648a18dd6a0f316bc25c4ddd83fe0af403b81c500a202f4393881f0f4a1c9441887650e721c8c41787b50e1e0d5410086c70d9247246ee839707de112c215845109fa477c47a82670b5a0a1406284a3014a350a70cc1ff057a01dc0e28051017a1c9c40f87a50e4a20c43b287390e4620bc3da8355040247246ee8051072e0fbc21584fd04d616b40fe84a31bc9377602892530dff12542518e6e872f01441f79199096507fe0e2820100ee1b1c36481ff084a020c823849b088a1124225802d07760e5c6a4921b05060a0416382851bba420c7068e41090600dc37d86ff24ad3776246847f1c9a481c927803722be024a6a4c0830d8e126c2d48445084a43e423f84c31be90e5e24d85ad09fa020c363844907760ea4010802d208e0dec02886c9072e452c90d828323660b1c05e87230e4e20bc40f870f0f4a493c66492591ba1332602883ee872f126c04186c708920ea4212805121f20c843d2881f0e4e02f41589245231507fe0e2820122e2483c0ff848d220e120c24491f500be32f47308081229647e480a9079063e366c8ca8e11058e434a0ffd20f058a0714100807700a202f43918727105e207c3da87a50e6207fc8b18df3072e37bc65e849f1a9a16b407f84fd0a1e05240b48df6872f) (q (ReplayFast.packedGroup 6 0x1840c386c70d92367c90591ab0506141c0fa8db71a95109e393881f0f4a1c9441887390e4620bc3da870f038a0314064847f00c201dc02886c707de0fcc1d480050016111c03281970326112c0af8355034612cc90285af03aa18340f68d8684071a4434382018656056a0ffc0cf247906fe06686910d0e04140b2c32b02b9018610081ff00c2037406f80e1088242ac66c40618d920594851806102ca458c0df820303fe1b1c7148e05208e477c8dd913f084d01860b2860b037e080410185a90b5a07fc0c380610da61b24164908110660e4c1928ccf0b8e03e468781851cc601f442c81bb031a213a667c6d30d9e394c28785ea9067080c0b282c9230e08042d48ccf03fe44fc86c41658c1606fc100858f02ca20cc84590c1202a435c65e9038a1b703fc8f150d7a1b63832860c0770d8e376470a8e531c32411c0e18e610912430486b8df4a11742ac419c1650c8a06fc0ff86c71c52422c823913e82cb07fc71e9073040207fc10185ad0b52182c30281bf0b5e13f403b80610d8e372c7148e2f1c0a20cc2209047197a484c80a911902ca06f47168d531bd6109c21680ff03fa478c3978733105e20343a4876903c20634135460b840607fc30591df1c7a120c87e90a11c0a0ae421350fd8c160b2485581ff0406182c8ef8e3d090643668fb84268e0b150c28f460b83fe1c1471e84830c16422a85fc7b50971422e8d984269c6738a465e850f1aa638cc07f81c302d22f7e05e90d902911c1610186c7242e07fc0df86c720e638a4213904708fa38b2213c1bf0402080c2d681ff00ee01447148cbd0a1e354c71981c302d2422a0dfc201040616b427e85a903fe01dc02881bf084e1c148ef8e3d21421234702883308820ae40de816f017a1c8c393882f103e1c3c3d28065000a0fba382c427037e080c0ff820100ee01443828e3d091a0c843db87a5103e1c9c05e81bd01561102382c203084e2f7c3828485040216a40ff86c7230e031c16c8e2f1c5a390e261844497bf1b1c90b48339c5e171c7194705884e080410185ad09fa01dc02887050f7302f43918727105e207c38787a507de1cb600280668e0b07fc10081bd230e0b64220ce2f202a3642213c1bf0402080c2d485af0b5a13f40ff807700a211fc213916323be38f48508deb1c0a0afc33184b90f721eec40f87910f4a1cb41f980bd031e454a213c47f037e080410185a90b5e16b427e81ff00ee01449198e3d0f6e109c0c780bd214a1102213cbdf0e0906fe1f38201040616a42d681ff00ee014434386c90d1e109c66782c9106642048be8e3d220e42fc15f81bf017a43f47168e431cc106fe0c386c9037a06fc6c88325072543f61d884fd00a21c9c40f9176a17f458c2d485ad0d0e1b243478df51bd6390e2e38393064a147a691c5430bd520ce2138201040616a466781ff1c8607fc0288203040216b427e85a90b5e109c16491871c7a11fc25380770da61b3c36386c907620fbc3d087a5105e207c3da8727097212cc215864f017a063c47a8e630a86348a213c20303fe080403b80510c0a38f4246842710660c843d2881f0e4e02f40de908121563642840d01523990c8624683e70b5a13f4028832107520ec480e80ad07e540763638c0981061122419c2b1057e0b0c8d98dc51bb2020407c8609a1020342190c48d0641109e0ff82030c0a38f4213860d2156372a213c051040608042d684fd0b5216bc0ff86051c7a109c220848d00ee1824382c48d10660fcc80e84b8888312341f386c70e461c9c417881f0f6a1e9425983ef07e6112c1d484410159109e0ff82030c0a38f424682010b5216bc2d684fd00ee01441d883ef0f421e94417881f0f6a1c9c25c84270c13063c05e82b1058648c2213c64b17b9080e0ff8201093e128c1018e290156080424f820303fe42ac714420383fe08042518495040638bc0558203040212540ff91cc840707fc10084a31c7a126c23d858f00ee014436386c904060afc2138705214238b466b8e050ab2187c3318c09031e0d3c05e8727103e1e94873860922194296393881f0f4a1c8c41787b500a20ec487383ef0c1a13f46e485a70cc641e2213c1ff0402126c2138e43a15638b2213ce4303fe08042518e3d04061b1c364861f084e300a721c2010936033c0ff86c9243e11ec03b81ff0402128c71e8203057e01440c780bd0e4e207c3d28723105e1ed41d890e707de13f42d385af0c9612e2382c1ff0402128c71e8203057e126c24f847b00ee061c02880611c8642940568704a14b080425181ff1c7a033c36386c90c3e300c30692229c8707fc10084a31c7a080c15f849b08f6033c03b80510d92063c05e8727103e1e943ad923103fa1834873823b23da38b2101c1ff0406458c8508dea840708042518495040607fc71e849b093e11ec06780c9030e1b1c364871d04fe0a1425b818f17ba2f7e30691531b912f763648833180912de3db807700a212dc708866304b51ede15c82c31b911c7602880611bd2371430690fc8407033c0ff86c90406458c917420383fe08042518e3d093612540678203244210a438e8cdd215637aa38ec1ff215634c2214c6d30da2021422884750d8e1b245ef865117b9080e0ff820108f6033c03b818f031a1c74101842919ba42946f5442983fe08042518e3d093611ec69384291a491c760ff82010946) (ReplayFast.packedGroup 6 0x125c7168e29236638f41d8860d21ed080600280610d221a1c100847b047218142278833084f11ec2d486c7220e109c729444f88f616a436383e7091a441c73784278106390a11cc6c70472421473e848d0912470c8fd423988f61812100c1c5000a01dc0288201084e18148d980bd0e4e207c3d28731089e0c8411c8201000a109c0e2807700a2018430291b3017a1c9c40f87a50e62113c1908723105e1d2438785a90b5e16b427e858f0d221a1c2098e19202a171c3038833997a0ccc8c246079b2e395c0b781e1232e068c0d28db5229a34da227c5ad09fa01444199198884f018436484950dfe0ebc6ec860d06fe2fda100c2010c0a367c0e2807700a200141008605236602f403086c70d92113c1f390470c0e109c1aa918d17f1109e02f86e91cda37ec07c84268c0f071403b8051017a1c9441887af0eca1ce403086c91cde481484180f906aa07f48e4843111da0654131844b011a068c14280a71a85113e8d9800500c21b1c8fd844f0967183465086491945113e39288310eca1ce40e2806100ee1b2473e8cdf1cde481407c835503fa06540cb826317ee1b9c844810302020a141bc86072016069c8918d42840300140ff91b3040247ec24984379cda1ba473742019b3e071403b8051017a1c9c40f875b019e032403086c70d9208043068bf706aa0e143748dfb1cd608ea100c1c500ee014405e872510621ebc3b2873900c21b1c3648e7d19be39bc902849123a60d540bec1fd23922fe40ca819704c6059621886210dce15fc0818101239500860be8200800b05940108dcb000a018403b8051086e16b42d4860509fa16bc8d98e3d1c661b1c0ea860d0f4232844178649217d10de0308077093e128c24d8e291c7a38b430683b121ce39343d188310f5d0086010816588f611fc241847d0c0a420a010c1c5000a129c030807700a21b4c36786c7004216b42d484fd0c0a46cc05e87250e4e20c440f87390eca1ebc3d2873103aa05948cc823900be411c65e850f082648042f5925101ea109e04082c701a105962d684fd0c0a01dc0e28051017a1c9c40f87a503aa1c9441887af0e4620bc3da870f0b5216bc3638e5f0966112c0b28e51072f020c222416580c201dc0b2845123ae34dc66e8dee83ab01444194021838a0014030807700a2127c251849b236602f439187250e4e20bc418881f0f6a1ebc3d280211ba2375c6f283b11a1e0e5a010c077038a014405e872510621ebc3b28723105e1c3c251849f0936033403080211ca207540b28430804301dc0e28051017a1c9c40f87a50e4a20c439c8723105e1c3c03086c900420d540cb8bf701fa002c00080ff0c1a0fbc03292271ac9008603b81c500a202f49069204800b018403b80510d8e0084002844f084e38dc71481c7208e38b430291b31c7a02f439288310f5e10dc726444f8d8e120423e90e2884f00140108605236647ec03b81c500a202f439288310e721c8c417870f038a018403b8051084e113c1aa8e41832e0004033444f8d8e411c39288310f5e018403b92050dd239021f5c051017a1c8c417870f00ce000c84c40058042018403b80510d8e0324067847b07d638dc66b8e29038e411c2508e2d236638f405e87230e4a20bc418871b0e721ebc726800500160ed41db819703260db473b8deb06ae187c21a86e3089e402a73bc6c70d92337413f8d31050a11440494e4da3ae10c46f5845119ba34c221bc6c7208e38b41d684011c490fae23d802100c201dc02881c507d646cc05e843723f539067338dfb086233742288d409b3f3784396c6e91bc910de36390470e4a20c43d784270e5a1ba40e2847b019e03240308077086d1cb639288310f5e1ce40e2847b018a032403080772106481421883550896113422881951c9a350c0d18047014510de8d58e6723ae37ea213c723105e1c3c0b243eb838a11ec06780c900ee1b1c364849d094239446e882c1017a1c8c392882f10621c6c39c87650f5e07542188005239237bc66e827f1a6e0a1404941d5858203140648077089611342288e411a6e33740238def233e02920b2c0510e590086030807700a21b1c23f84270c0a46cc0108e371b9638f40e3860d017a328439187270c9220bc40f87b50f4a12e42cb88328043109c30291b308fe018403b818700a21a4434386c7038a02f439287271062207c39c87a5106613f40ea80f507d6020c22480210056034416381651b3d0fae393881f0f4a1c9441887af07ce11fc030807707d648fc21b80ad0c1a10c4687d1d708a2333e6e28cdd1a4910de23f806107d61c9441887af00ee39f47348503086239dc22684151c990fae1d891fe83ab014423f86050e4e207c3d288330e4a20c43d787390e4620bc3da870f038a1b1c1f581d501061114224844b075212d4325923e83ab129c36786d30bce11fc1f3806100ee075491f80ad0c1a10dc6f08d870c8e46221f5c4a70d9e1b4c2f380610d9239f46d292050b6e46da0eac06100ee0144002800b07620fac03281931b360754649483387ce0fbc1f983a9076240740568e68884f11fc030807700a21b1c2138e371b96071c0ff8e3d2366183405e8ca10e461c9c324882f103e1ed43d284b90b2e0fca305cd3119ba37aa213c47f07ce129c03b8051038a07fc8d984a5017a109c27e81bf00ee071402880bd0e4a20c439c80cf0192))) (q (ReplayFast.packedGroup 6 0x12c6a1832181de02820ffc14b236602d40be806500c201dc02886c70d9207fc6e58deb1c7a02043068ca1213207d4324825b85020a1412d41ff816a052c0be807700a246cc05e8727103e1e940ff8de51b8a12cc1908ca28967033c6d341ff816a052c0be91b300c21b1c259860d03fe1eda259c061016a0ecc03b8051017a1c8c417870f0822493a1d9c6c71bb212cc73743579c520ffc89c8e2482fb07140de84410769052e92180b500c21a443438e2f06564612032c00500ca02ac8398065816a001470a90eb000a38140e2807700a2052c71082c5017a1c9c40f87a5016a05f48b1806482fb388470a861d092a0c820a5c005016a385424b91df016a001470a84971c0a071466a806100ee014436386c9237e372405e87250e4e20c440f87390eca1ebc39883b31c1a0d5c909814b1bd245940be8e1c8767001470281c5016a385490a806580ca37a205ac3b301690ede1aa831f16f10ece23e847f0906420c363847b0cad0d5e36390ec816b001492080ab248202d4030807700a21b241db866106ae458c8f483b3038a02f4393881f0e6212e433186e917f623c41aa892b0b5912e6920835722c647a403b805100c202d41db83b3038a02f439288310e721c8c417870f030e19621abc661076e490405a80610a1e12e40e281c306ae0ed225cd241076e018425c83b700c21b24496866306fe2fea496d241236601dc02880bd0e4620bc3878de50e5b019c001892c8cc30edc92080b500c21cb48b191e90766071433043b38d8e38f47148deb0cc6411c1d9466180ee014405e872510621ce4391882f0e1e458c92080b500c2061c653849f0cc1329e3648e5f1bde198c1aa8bfa8e5b0edc92080b500c2143c24f83b50d8e018405a9241076e143c82391b3019e032403b80510d921cb471e8e2d0cc6329c12d861f050a09fc6f5472d80c202d4920850f093e033c06486c70d921cb414181f5125a367a651c6e91bc124b603b8051017a1c9c40f875b00c208d418891848e5b01dc02880bd0e4a20c439c8723105e1c3c92080b500c2061c330c8f10dd219668b9872c8a1f1c7472f43b7800a490405a806100ee01447028e0d1c420edc0e282c50102452c05e8dc90e4e207c3988659238a052e2d6851709fa143c0a54659800a127c8e24357a126354a0eac0cf0cb102d600280610d8e0d5c0ea90a1016a1c743db8dc90c1a07fe3248ca083ab00141ab806103aa458c1db81ff038a12e638e8e3c83ff0d5c0ea916323d2018400283b703fe01dc02886c7017a1c8c392882f10621ed43d784b91c7a37ac33186e3125a12d48f28e2c89730d5c0ea916323d201dc02880bd0e4a20c439c8723105e1ed43878061000a0edc0ff84b906aa1cb225cce010cc612e437485af0b5237ea0eac00506ae07fc030807700a246cc0ea80bd038a38f438e8e0483ab46cc3918727105e207c38787a50eb6075427e85ad0c3a1c74905805b0cc11c7633187b68cc313f40288de52416019c035800302be08d4188815a8c3b38148e28e20896f0b64330435783fe48ca032c07700a200148c780bd0e4e207c3d2872510621ce4391882f0e1e095c03086c922ca23ac0cb80fd0016000407f83ef00ca489c6a841ff800a018436384b722c607fc85083b706ae07141da8e3d1bd6126c33183b39c5a187c653435780c2001425b916303fe42841db91e900ee014436380bd0e461c94393882f1062207c38787b50e721e9438e872d06aa0d5c1a78e3d19ae198c65384b9096a18743288577247e0fcc35a83b320151cb6030807700a239021dbc6c70d9245941db8e208e3b1b1c6f58de91c02198c65386e90ca237ec873849b1be512de002806103fe1c7425b81c51c7a1edc331872d1c091ede3638ca70ca2328a396c0511b92343c3068e46896f00140ff80ab000a07fc38e84b704ae01dc02880bd07ce1cb43db8de11b96379424d8355214a02b45ee472d84ae001438e87b70e5a372a3dbc07700a202f439288310e721c8c417870f00c2061c1f580670c1a000471e9173032d1c768d987b7016912de36880050d8e033c06486c9030e129c0ff871d04fe0a0c10482af050a00b41f3807700a202f43918727105e207c38787b50f4a36d46fb84a5096e43947344df78d8e111c2258465096a198c927471d87ce1c747004db59b9248347104d0f819e1b241c98311019243346e443af875e343c6da8df70dd223c26fbce2f092638a26dacd0f1cde124c72f4d0f892e12847294cdf8946125c7364bed8b5a1c142d4492b89fa01446f785170a1e35346fb80ff02d20522478c6c70d92396c6fd8e7d208e0d548d48e669067018403b8e7d1bf623c43718e669017114447d46e38762475a303c6c917e6165c5f6444f86aa0ede8f58bf8800b092400243b5838a071c71b4005a156001211cc80b0179080615d80b6800b01843638201000a11ec302913f089e46d2002c005040238bc030807700a208e471b8441092a06f430285ad2366113c27e80bd1c521c9c65e881f1aa61cc486d4239800a080471780f919ae018403b80510d8e1b240e382390c0a46cc71e80bd0e4a20c439c87af089e38a402f90471c5a171c06882c71bd6187c8eb8bf9086a002c1da83b706ae0d3c37181930afe402a2e3c6c701024684495444f9c7a372c36384b2847300141008e2f1b9601dc02884910926) (q (ReplayFast.packedGroup 6 0x351418f8239046a191c0fa825a80c7037c082805f01020014028861d232e018c6b48031006e082401783b91ae9187602f805102be0554188911704690e1e92083870973458c25c84368c1318246b2438780ca49048d984b907ce441c0028d831af635ac306861d070e2f7230ec60d00f600146b880df00a20c5411c44b38ab61554805444f800a1a1c34781c9038201846a385ad0b52109e2e5851e87eb463c8dd8de880cb0014364912f016a1b4c36886c700ca0fd48b182c90972109c21b84a70106111422491031cc50fd603280050d8e1b241fa844f0106411c2248d7700560682227c3f5016a12e422743af8dd20eba227c0051aee360c21b805f01020b1c869844e87eb02d48d98065000a014436386c9096616b427e861d084a020c224802d00560ea483b8d831ad6322c24683f50f521f8c3af9157000a01444498d6c8c3b019425985ad09fa16a41f380b523661a1c347861d21d21c1230ec3e7220e00140288d831ad635ec21b860d07620a741fa8d690f5207dc8d244b3816a12cc25cc6c9225910de00291da80cb09240324427800a090c6be8d83203e447a032c00500ca10dc06486c9084e42546be84931aed10de06780c9000a090c36386c9092a1bfc24d8d7d1cc2068430f8029050637d2213c0b500ca033c213901f086d109e0028061016a46cc06486c9212a11ec06780c9000a090c36386c91b0635ac6bd911f00f633741418d1b03ea03546db4065819e033406480b5000a1b2425c806500c2194c8b1918b084e1872329c0050972019403080b52366194a032c0cf019a0324002824319a2434c24d80650c3e3942329c0c90d92425430ec0e108f6033c06480050486014436386c91aee360c823911f1af60a7466e827f00f635a468d8285017a00d42288af3012512e605a84b90c2f1b2406490948c13187c6a645c79c0218346e244b9849200146c182c501c211ec1218d6b0c1a12e488f850f8936113a25cc00500a233743838d1a896700146c1844f8dd2360221ac6d30da201fc03e80831a3611d44058d7a884f43a40d080290d221a1c196824086af0b046e2432187de05f6858870e8297125c30240b5859a48f2032c0050d8e1b246bb8def21e20682030c1c9039a358c8748d80800b001406980df01c2018403292391c2a01f405582d9092e1822032d0ab00c3001407080df01ba01940be82490296018400280df01aa038403280b5086a34c471e86171c5a187c0ff806500c2001406f80d501c2101c05a41ff9b9638f43638e290c1a32820a5c00501be052c03280e101ba05f666c861c8297001406a80e100ca0374664860b23ce10d205ac6c70d9238547178e6f089e23ca032c0b5092e181400280df00c238148c280b5092e181400280e101be019470283550d920184069923900fa23ac06882d722a102d600280e101aa037c0308e151c5e23cc1aa82490015029e2a785e0801738bc34886870d923764195831516f10016002800b015641cc005c00b000a018436386c9014e052c842817d03fe02d41aa8bf90ca60c8205ac00b0296421405a86c7227e38f471b9047091a109a0a5c35702960b5c916443580c20ece8a8918486af029c005847b016a018434886870d8e1b2471791df06aa37641ab8e53208e39842438e19220a0c7c1998b7886af002c23d91df016a12142458e611bba39b2053c00b016a001436380a7210a05f40ff8357091a12241d79015084e460c823839d1c590ebe36390e286af38f4190ce7d202a0e746d241ff8016421405a86c71cde39b42468489084e411c730417da1de3882053c00b014e37ac0be90f9084a121c8b88dfa82fb122c8e88d491bf5029e23d921280cb38546f482d32439002e002800b015641cc005c065016a0014030807700a21b1c0be81ff22c646ec05e872510621ce43b287af06ae0ecc25c83211c5e38f471490471c5a171c30f91d7086a002c006844b032609940d18285051634c407780a686430ebc8dd817d00ee1b1c364835517f223b40cb81950966002407f81a304c60a1414582870df60c8490086e90c3e23c465e8e5089730ecc1ab80b502fa01dc0288065000a07fc8b191bb017a1c9441887af0e4620bc38d80610d8e12e47178e3d0dc638b40418617092243d469844b987660d5c05a817d00ee0144032800503fe458c8dd80bd0e4e207c3d2872510621ebc3b2873900c21b1c364835517f223b40cb8195001600240d18263050a0a2c14384b309720c84374865110660fd427e85ac8643350c6e18049064112e6364806106aa23b403b80c5092a124441991d90dd202840248dc289671b243638bf923d639ba1d9c06503fe458c1cc8dea86af02d40be807700a2019400281ff22c646ec05e872510621d9439c86c705ae0d5c1d991211c5d0ece16b80b500c201dc364835511da065c0ca80090346098c142828b050e48b469d8db923be012406280a086af0b5c8b186c7224237d20ffc1ff016a05f403b8051029646cc05e8723105e1c3c1d983571c5d0ece0ff80b5076637442038dd8876702d40be814b236601dc02880bd0e4620bc387872c83ff02d40be807700a2052c8d980bd0e4e207c3ad872510621d9439c8723105e1c3c0328061076607fc25983551b9638f430688928967018403b86c70d922fe44768197032a2fdc00481a30ca2098c92782850516) (ReplayFast.packedGroup 6 0x63c601400b801635cc8b78060801745bc1da4007a1a2001c00591db037e01940438005081e33f2043c6910d0e0ccc0d086c70d920d540438dd71ab239a402a81fd01fe0c7c5c086e90ca2399c11d849f0b5a1d7c27e87e30e6a0532043c6910d0e0ccc0d083e706aa075c0798087062a0d2a043c3550d8e1b2446488cb16f22e04216855f0c12187c21780ff1bca39f466881fd0b5a13f4209814d0e661cc4406881f0e021da439d800f04c606440188087050a068c0508d4280cb06fc00586910d0e001c19986c700ca38b46e58e291c7a354c306861f0eed0196343800b037e476c348800706661b241aa80651bae356473480ad063e2dfa032c1bf0016476c3488687000e0ccc0328351092a080a1a8c6870d1e2fb2190c3811449080e1aa81d70d920c841018b7886430c841a5c3171a950c8636386c9063e35546b286091b99080e36986d10d8e1b245c0842b16e6076e20c846e83af001436386c919e633948678d1680cb0d543488687066646142af80651cf906fe00591db0d221a1c00383330342001467a8deb1be637146a68e01063e12240df91cf093e16b427e84130812001467a80590da61b446fa80db1a4e01f486981d7080611ba0ebc03f00fa03cc0eb41bf9c02334c36386c91bde171c5bf8bb7179e0d4c1a685610ab21b9430d900a80171a4434380070666001436986d1059a052c00582431ae635ec6738d6b1ada35146be805901e60c7c0ed84a101a201f40df843483b735ac6a2831f0486188466586870d921a3c8b78d770a4636042838b7717521b9c1a583510965002e16680070d8e002c90c86910d0e0ccc347916f0a46076c1018e2d1b9638a471b8d530a0e157c18c8ba884071a3c343916f0a46052c3648355230a47f41018dd71ca2399c18f850716ed080e34786870a461b4c36886c70d9247f42af8de11cb60c7c5c08b77085614145b98e73082e11ba0edc6910d0e0ccc00286c919e6339467e9019076d002e0a582cd0d221a1c19980050da61b443638cf51bd637cc6e28d4d00b203cc18f800b0942034403e88df11aa06fe23a842b1199002e6a686870d1e45bc6f785231bf6141c2af8ba8800f06fc00391db04a6002a0ebc2e50149059620f84a480cb187c857400b800a1b1c3648cf319fa342468b83550c3e2fe480c8cbd1b9a340a003c605000e03d400286870d1e128c250800b00ca339a005c4a10946001c07a80050d0e1a3c0b2800b00ca344a0b2c0f5000a1a1c3478d0900cb019428c80af82f600862a181f2801711ec00380f5037e0684868855f001620c43d187df004205ec03284fd0b4216bc0f9406582f6016c10140218abe128484784a308f6052c02d80050da61a4434386cf0d9233f46818355076201945f985a10bc213f401040658b2e0fba005c55f0942128c23d80f502961b4c36787af00ca05ec0058e2f1c520ec4218844d1c4a105c2f081f2801711ec25180650f5e1d9439c855f01ea052c36386c906aa472400580af17f2065c0ca8431050a1b9c31081030202068c2bf837908a229e4663900a80cb1ebc3b287390abe00146798cfd198a07f41aa91c904d602bc0cb81650329001e0a581a100ca35f46b380e5000e1812032c605029606fc0d090d108f6128c250800703ae076c0328da301ca337a0edce6101ca366a032c3550642423c36786d30bce1a1c364868f0abe01945f986071062165c28c87a302fe26940ed91471b2d075e71780e51b2101963d787650e72157c3648355239201941318bf304d6065c0ca84310dce188408181010afe0de40eb8ccd20150c860028ceb01ca342a12dcdfb0473157c1d941bf800a094c67a41a183420af415d8dca83430d5c6f540078942423c251847b0296434405e8007034206fc8998d72837f128c00281bf04a633f20dfc311230a49242af83151bc1068623d84a1211e02f4393881f0eb6032416681a10f2635aa0d0c47b0942423c05e8727103e1d6c25186910d0e0cac05b8dcb1bae46bc6f040af84c6019600481fd032e375c2af8de0800f1ca440687e108f637cc6b68df51bf636242af85b70b4213f40df4005800e001405586c920e20012003d0ab000b00143648007225d018e02890c8800f019400280510d8e018c0419047000e01748b183f50472068405780bb0382018424d85ad0b524074222844f09fa0ea422590e91ae235dc6c18d670b9e0fbc6be87a120360e1a0d0c6c7208e020c21280050d92096c8418d77034200ac224849b075d096e04186c90642425412d43878cc612d212dc00500a235c46a290d11b06037c24680bd0e4e207c3d2825b203a0ea41f784fd0a0e16b46c04321800a01448748d7121a2360c06f848d017a1c8c393882f103e1c3c3d2825b203a00ac1d483bb1aea00dc914425b800a143c6c14239893a477a003c6c700c6411c0028051000e02bc05d8061093616b480e844f09fa0ea41dd90e91aea35dc01b832100cd001e3638063208e020c00286c9000e42546bb400780ca018c36380830d92001c0d0802b0c2e1122003d1bf0472109400280511b0635c46b58c8b091a037c1f58e47000e08da11cc6c7093a195a031d24109720e1c92080650d9246cc89680051b0610dc6b88d7b1aee35ac03d848900c607240308cbd1a89018e06f8081000a090c02886c70d9202f43918727105e207c387875b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0af81ea815f03c402c86d30d9e05ec0ad81f3015e17820edc061000e44f20d0c4a32465021e078907903e501860308007246e0e6434886870d9237241958315010d05962b085592015021e89b837f0c922e0a030c00724aa1b4400386c700c2020416986c904fe0a0c10482af010e03ac00f80d109460e640d04087800e076c00380610da21b1c04082d30d9209fc1418209055e007c002816509460344074808682cb059400286d30d9e1b2467c8d8d1c3a03a42af80d1092e179c70a85b706fe2fca0edd22b1c210186003806124a9075e073848101790186003806103ae0e6480a81a083af0e6400391c6837f1ca405e416582ca0eca0d0c2391c3905962af839d1b45021e0b28cf880c3001c03083991b91018600381a100aa018404381d7037e07fc0ed423b88fa29fa0edc03f00fa03c436986d103b602920ffc1fd06aa01548df8077050a451413141bf894616b427e91bf038a01dc6f48df501ce06fa0ebc4a30b5a13f42d485af0b1e01548df86d30da21b1c36482ab08ea075c1aa81ff1c2a34ec1458ab9156210ac55541ff80aa071403b847d03fe34ac07380bd08261c9c68c881f229243fa0ffc47d00aa071403b80db08a2459a0ebc4a30b5a13f48df81c500ee37a46938df501b206fe23e80bd23021c9c6f7881f2291021e02a91bf038a021c12d835503fa08e4736847d00ee387407380bd0e4a20c43b2826301c70a1489140878da61b4436482ab08ea021c1aa81bf01c63854736828b0abe2ac20dfc2391a81038e364845115562f6c145855f1c39021e34886870d92349c6fd8df50abe11445ed838506562e2a030c007034246fc36986cf00c2021c25185a91a4616b2043c0e900aa071403b81bf06aa07f4071872510621ce43b28263050a29e404381a3032a064407f91fc81c7075c70a8d9d1cda038c8bf41d788fa02f407380e51b19021e01f80e900fa016436986870da21a3c052846f020a05dc20b84032189018636780070da61a4434386d108ea06ec04384a30b5216b42f5851106660182043c6d105561b4c36786c90bce06fc1aa80870abe28f45ed8bf3156202340ec8d20837f46c46f441a1a37e071403b800519e6342c67a8cf900aa039c23e835503fa02f439288310eca098c142828b19c6448c0028165873a33aa0a5c05522f501962a785ea80c31b4c36886c908ea06ec0a5835500c2059418f8dd91b0e019469241658d92351c6ad80651a31052e6fa8d891b8a349c6a68451034a0c7c51340878d9235046d18e6d00cb06942288a3680c31b1c3648b8116f210ac5b9400b86fe2dfa003c00500c2339c207800701021b2436382c70506007c002806119ce03cc068800b1b0635ac6bd8d7319ba1b4c34886870da235dc30680650666351418f81a108ea1ba424a8d8080cb1a1c00580611b0635ac6bd8d730d92001c3638081058e0a0c00f8cdd0da61a443688065037e0cac23a831503fd0186002806119fa103c003825700c2182c14e8daf0072372c02a800b227e38f4716807723661b243638081058e0a0c0fa8e29076218340438d5301fe070c00786f910621c943d180bd217a036c06b84411c6d021e343800519fa001c36486c701020b1c1418029003e1a440eb406180ee002c36480070d8e02041638283003e09fc1428cdd053a071404380ad081e00140308d08815b03e424980d080c3001468b848919e601540304087838a01dc00591b30d92001c3638081058e0a0c00f8cdd0da61a4434386d1220e021c199814b0b1e06fc23a816519b6375c6ac8e69015a398469c831f176e2f3c5bf8b9101b60d34209820389aa403a0b2c6d10da6337423a8081058e1b1c364827f050a0a0c84781f504ae05940ff834b063e356c68c8385085107fe66e82570d8e06841018ccf03fe37620d0c6c703422eda101c6c70c1a394c69b81ff88a219445c941a1979e10ac5c8416580ee359473787632326397c07f81a082971b2400386c701020b1c141801f053a337413f8285001601dc0e2814b01e60594068414ba20e423c0028d0900c206fc0a540878d0e002c883908f0d92001c3638081058e0a0c014801f04fe0a1466e829d0d2201940df808703af0cac0bb8154837f03e40bfc49501a1019600586c9000e1b1c04082c7050601940a5c0051a2e1ba4689400b8d92001c3638081058e0a0c66e80050da61a4434386d10d1e052c23a817f094612840058d811aee35cc6bd8ce71ad635f468d806508a20ccc6a28523063e141c5c4400b800e05fc25084a30da21b4c66e814b08ea1b243638081058e0a0c12b80050d0e1a3c0058cfd1c5a38bc3058e371c520194228855f1aa6148c2838c1a82ff1b1c163865c801701dc005814b0d8e001c04082c70d9209fc142828319ba0a7412b908f22de4754043806502fe375c6ac8e511cc234e473382c1063e03fc28380db15e905fe8b786870d220ccc847807719ba052c36486c701020b1c14181f504fe0a1414e817f01fe46bc7368e5b1b7e35040d0c3b10072114406d8093001e1bf438f417f8da21b4c23a86c923fa356c68c845117b60e145c54087800a018468440658052007c34886870d1e0cac0aa815d02fe1462030c00519e6342c6778ce3058200e422880db22da024a003c6c70d92001c00591db038a070c1da8e2d1b9637ac71e8d53197a187c71481ff0c1a) (ReplayFast.packedGroup 6 0x1ae028806a870f0af41c3472f80ae391a13fc2bd04fd1cb603a91608e571b2482540ad80be02b2394c07524951c9e15d90a680cf0144033406980a201a2300c69f0c01064603b8190846b015411a409380ea024a134c07904d1099603c8264832701dc0c943f180ae0fc2047c075011d10ce03d843287df015c1f743f380ae0fca0cac077032908de02a82368293014c0a4409180ea0242185c6a3061513c635084f089df1a8427744ed8d4213b2135c07904d513ae35084ea84cf01e4133472586e23faa301c69f0c0517f634f85fc8bff1a7c2ff4723904e207238ec8270ff91c1e41387ca8e0b209c3f8460b906e182a381c8370f611c0641b876e8dff207c3aa46fd905e47022afc82f0abd1bee41787ac8df31e6c3cc46f58f361e3a373c79b0f091b963cd87728dc71e6c3a346d18fd61fa2366c7eb0fb51a1e3f587c48cf71fac3d946618fd61d1232ec817100d196640b87fe8cab205c3f946079086181a329c843100118ee42187f88c731e443dd46058fc61812179c80d05e518de40687e08c6b20343e84633901a1d3a2b0c8310ac11886418879e8c3b20c43a9461b907e1b3230bc83d0d99182e41a86cc8c1320ec3664607903219ea179c77b05e518163be82f2801f1c0c00745c78e02003a2b0c6f9001d157e37a800e84030154100455981fe014c84b45578102414a288c0492091110e0418442815301f405440a580fa0292223c083088d143e363863484830174120428381020a0a13dc08104f509f6040827c8a0b0204803428181020a021b0c6c906c113ee363863889730204804415580b605520adc05b02b5057602d815c814701f405140a180fa02820acc05b02b1055e02d815689671a9427d44a58d8e18da244c6c70c7511f63638632861f1a9c18743638d920d8a1afc6c906bd044e03f8112833701fc0cd419f80fe067a236c6a7207d113e02e8fee889300146754445800a338a220c00519cd10de0028cfc886b06d40c083b4886311b4370442f832e10b61a4838c88530b6488d434b84a23d720a6c14d06960fa41718fb2882f039c20f8fd486970d2c7948f8108073e6c1fec07706aa0b040fe840286970d2c0ff43eb8bea00ba1d7c8170ee10d2e15b83af029a0fac1db815f0696015420b8e9701be0ff48de875e882f07f403c82b706aa100e1358767103e100a209c0df08130144448876688071d6c1fec05522850fd623685cc87d705341f4c175076f016c84843b581d607aa1d7c14d07323ca41d78f808767016c0bd8154875f3e6c16081fd03b6016c0bd903702aa068c07e827e870f01e41aa826b0ed61f8c390827f0002023a1abc2650ed61f8c39090b3011d0d4e0d19036869b0a2c1438ece84ff01e40e2835504fe06421a5c39d1e750c762db8f9482d301e43a7874b101a20c43b48739063905360b4814d1f0e3ecc7958f9f1e1e02dc171c3a51e8902de0fe8077056a01541718ee1051609943b3881f0eb60c6405b42e383fa0ad402a8319069a02da0a6c3991e523e047cd8f0b00ee07141aa80ff058207f413587670ed6207c3f187310e7e08ec0c8815f03a6068c7a080f103d502f606c805503ee0a5401c82350ebe1d5c3f1882f0e561c0c39087350eea02f40078093029a0b8c1f484ab1f5210247d5424384863bd418f82b706960d461ce8f1c869707f403c805501d202dc3ad881f0ece09941429086848707f403c82b706aa09ac3b3881f0eb6015415b81d7016d08ee0e28055063e45720d0c5cf205d05a60b4823b1e5501ae06f806a82d306841218f811efa3a8c7928f0503ae05a20cbc07900fa09ac13381f9050a19547ae416981fe071406f835500f20adc1a881970322068c1a98f950696058479d80eb02d10d2e0e280df00a20d5415b915d0e5e20bc387805100f243843f1876b23e505a60af816906963e4a1a9c5990b362bd21a8c05100f21cec39e881f101a1cc43b4915d04ce058414291231e75090e0d081d7058201541218e971e523c9c77a807903fa07248ca80b71e3a0d363ad881f0ece448c142826484870b0402a807704860d540fe826b22561d9a121c2431f350d2e2e581ec853b017c1fe42438582071478482431d4909fe135825ba2aa1cf20d0c1a10476075c12d826387323e0212dc1c505820e647538f0b1db6059c06a85568487037c8d1423b9f0e3ecc7548f0f056a037c0b3823983860c642ab41ff87323e6a0edc39907363d020ebc315062e3c120d0cf251e563a5c7948ef505820c7c06f81670392155a057c82f0e6d001e00381a1015e44f40578399238d06860d6909c816b00ac1f240af800e094c0c3824300fe001436386c91a1202d468b861f19ea0b1c89d8282800f001c00280af049633f20c7ca9106822ba2057c007049602bc002839919f102be1248006810f05dc28f4061a21e09aa003c061000e44d2030c007000a01dc0308cfd1c5a372c7028055056a076c0e781a11c7a44fc057844101ce198c0c7823b0e461c9c417881f0f6a1cc4043815f02f6354c18c915c831f38f46e581c31aa632f4714871d0c1a063c5ee40af800a33f47028dcb0d221a1c71b855f0656107c05741a1834238146e586910d0e38dc2af832b248602ba0a3cbbb067632aa057ce37076a001467e80f1056a015403b8e2f03ae1c943938831103e1ce439880af1aa603fc18c8193028e)) (q (ReplayFast.packedGroup 6 0xc441f443f3829a069c79380bd07e63a922acc2d920690fce15a82391e1205d405b40bd834e053479384351daa02f40e181db83b63c221a8c77907e502f60a684351daa069c79380bd03b70fa418881db06a102f603b82b51e1203fc18c80bd06a309447b0414d834e07f415a8351051609943b3908d029a08041d2831106323c741f48ef486a30e940d3814d1d8e07f415a8f1d224602dc142817504ca3bd43b3831906a114062dd919b0e9a0782235c3190ab1098e1478262834f3c940d38f7c882f105c23f805f1f7110b607781b908d6028a20bc47b09060d4e06882d91f81081616c865e8303046c113802e829b0e940d381fd0566053406f8181040a3b24145803304ca1d9c389834f232108160c0814d01be069c159806b040a030c07b835302be0d343879191006605d439a435381be07f415983530e76105c1458033096a099220bc05500f205cc0b38eed1d7e0fa4082831122ea08047778413a11a105a1a9c0df03fa0acc8cd870f217243ec11a826506220a2c1f48734869b07f41a642058302053406f81a703fa0acc1a9815f02ea1cd4145803304090d4e06f81fd00aa0acc03c8353082605cc0b38eed1d7e0fa4082831102ae45d410085131dde1c342808ee8882707f41a980df0e6a0d5e20983e886a7037c1598079051600cc1ab4181829a037c0d382b30e6e06041a7c07902be01540b981671eaa3be4082815502ae45d418885131eae08047a881c70e1a12ea0c0c737029a037c0d381fd056601ac0c080c323361c3c1a6d0b921f608d41a5826a8303037c20981811e7201141a68285014a112c06f81fd05660d3c7a984691e9e00dc8c8870f21f610b4135434f81be0acc8cd870f0e3243ec31c826b06a60d241a78f5888270c44209820084b7064412d826a8e6f05340d380eb0e6e057c85d420b841608c239bc0df03fa0acc891828508120992209c70d0e2e466a1a9c0df06a50d360fe82b3082609920c0c0df05660a1c18d414d834e053439b81fd05660d340c08e80869b09441a6473b83fa0acc7758181851606021a6c1fd05660d340c04737829a069c39b8e9b0e7607f4159828703011cde0a685df82be02da0c0c2650ece423419c8234829b060407380d9029a3bac20f8e80886311ac2ef83b508610fb61da8f1a8303069c0fe82b3029a06047648e9b051609943b3908d046a0c4439b83b5076e3be20c0c1fd00aa0acc03c81811d020a2c39382650ece45e486e908d046a0c441f48e8f038603fc0a4911309fa0fb423d8eb5053a0ea41dc800f00763ac239cc6f90c350606128818103fa0acc153834d04ca1d9c8468235067625ca39ac3b51d7d05360d3806b00861cd474d80e90e6e1ce4052814d0e77094479c414d83fa0acc143826512de1d9c31e908d09f608d434a831102991ce60fe82b3050a09943b3908d046a0944154863f067627ca39bc1770e651cd607581b503d606040ba83b51d1d1cce1da8ef88cc742e487d82350cc609aa390c63d0dc1198e1a490b48a03071c25dc48b222510c66ac8d5708623c6a1dac31904021d742ac434f85b20e2a1a5c31106920e2a193d0590b26158a18dc1f9006a081613292472321069e0d38204862718fc1554263807207e4047914f04c908161d28f3a834f01ac1318ed301b20a2c6e982b306963a8c019832702be05d40c191911e0a3e4c3878711038603fc13090cb21f61bdc189831b0292099c132808f0a020d3c10281a720150c9e01983b51eba03641458dd71baa198c05f80c101861c84782810507d2055c19384bb020a012428881ef205213742c0853d04161a642598731877e00ba390c03302ce1c7e13083110721198e01981eb0977068c04787310e3d07b607b81ec86970ed41a544b5a48e019a1dac0d905160acc01c81f904ca1d9c8bc871321ba1bfc3908223011e068c19f83350ab2464478290371d45098e131831107690fd605183f503e110be1df83bd0d31105e0e384812201100e0e386fc876b0acc8918435016e0a14751815f02ea037c78281c321c215648bc904104ca1c54001919084c34644130855884c710d475180df00d606d405b82630e650d4e331848309690cc616c839084c71c3c87d80eb056610ba0a6c365071901ae0a6826300d63ca47cd8fb303fa0af41aa8311097507fe30b86d10b7901ae03581ff1f3d076e06c82b5007207dc14a82350eb21bdc1a9808e80d7098c15a806b029a0c440fe81db1d8e0a2c198826483b707f415a833103b50d46846820083b709ac132835505163b82035c26300d63ecc2018f2882c305842ac406b80d6105a05bc1b5076901ae13180b7029a0c440ed83511d523d14100870d0e2e05b4035435183fa0ad418882010eb240ac135835506a11cce0af919a85c7055c35f832a83b70c440fe82b501c708043ac902b01c6099205bc0b705c6076c7d942e3816e098c0a6831105c63cfc1ce8f9e85c70b8c1a88f2a85c707f415a82010eb240ac135835505c502de131814d062202dc7d98f291f360af41aa81fd097709ac198c767211a08d2194c3290d1a0cc205bc0b7082f0e647cf424381ce107c7d5417b8ef20fc205bc263029a0c4405b817b073200fc07481fd056a08043ac902b04ca0a14052844b0ec218e420b82df03e616bc26184bb1fa902de13182431e1e02dc79547318e26019a131c2631f0d) (q (ReplayFast.packedGroup 6 0x40e1298e9680c30e6c78e4041811e0aec0fe807900aa003c030814b02c201040bb8d051d523a6c1aa827f070e00240b4826b0002040c148871b03c21da481580910aee41d48b49063064e06520bbc2bb04c6068415d8263049a0e6c79c4041857607f40d181a51d363d14020835504d61d9c86e86ff04763be40828177049a04d479c830700720a3c111414b857607f420b81971d520d540a5826b1d1e1d9c1a583e8832f0aec13181a1057607f41aa827f04d603f43b3908d032e0c741d94417857607f40d184171d520d54135876721ba08ec747817503d5105e20b83b5206e3c3a20bc2bb03fa0d541358767211a40dc0cb4061811e0aec0fe807900aa003c030841702c200c47548e811d360d540a5807d02d209ac74781e10ed240ac02d85af20ea45a40ca847b0b263ae482180d11d6a0b342468eba882f018404780311d523a040a58e8f069b05d485d434ba11a0c761888200834309347b64061811e01840d0831d1d520e6c74d431d857607f418e8ee104d30d54134826a863b01640b081a3057607f403c805500fa444414282652056430c8b442698ece4234133c3150401068603081a3011e0aec0fe807900aa06847548e8106aa071403e826b0ece40ac86e9169047611ec74781bd80b603420d0c08f057607f40d08ee106aa09ac3b390dd047640dc75f41a1857607f4888828504ca1d9c86e908d206e02dc0cbc1d7040102de2358f0e80c3023c00780611d020b9405b4061883e0b3415d81fd00aa065c0308eea832f068c172911082c307140de8f44816f068c057c0430141018603c8ee11de20d540e2848300c1023e0078dd31e4a3df40188ea3016e3b4c01980d502c20b2c0cb82671e7606f40d0808f01f23e448c8872d0e1e1c4438a829104b202bc37b86330322065404881e1020615c42db900c811f0354019808e84cf003c79280311d4602dc7698161032e0b2c06a803301ea023e8c887110dee01ac04741a1801e3df401880b71da6058479281a11d45090e06a8033232106860cb80d504c6093c7ae41978596035401981a3034a3cec07a81a103d505860188ea3016e3b4c06a80331efa3c947c3816100121c3c8c841619e4a3df40188ea3016e3b4c06a8033001e46440d28f3b01ea068c7c381c506aa0af406a805100ee1c3c87d86fd04ce0a1417480f5059a3e5c241848f1f223e542e781f0816f003c076807d00623a8c7928f7d032e3cec06e80b7034e3e1c1658161006a3d7415182e882c303740de805100ee464438787150e26432c057863303c2090c78280ff02c20d2c0c8424380b6034423d9101057e3e5c1f98559063a3e420edc5870dc1069e004870f23220004001827e80130d5415e80af21f6069c004826a816f037407681a3229a3d7402181f9006a02848c882850e1e0c6c87d82b1057a09a405b8f86832f003c0188f7d1e4a065c0a68f86832f06d40cb41a786aa07140c841a182ea1c7c78241979d4645347ae803501da0af41aa81970ece1c4c034414d859604f61c7839101e30bf41b240e5826e04f4084830e817b14fc26e906e81770eac1f740b786920e3a035c28505d100c6129800f80d602ec7c08f291f36015415d80770062057c0078ea702da05cc0b38f411f7a3c2c05b83e9020a3b6c188917502ae03541008fbf0a261c340e384bb1f71003e00780bd04863d0205ec5df034d003e7cd81db1db603947c0815f01e20d34785814d1f0201dc00781fd057601548899179017905360d0814d082e008c0ab434d80ee0aec02a81c302d60c647de8201083a10343868fbb22d63ee20edc5df01cb3d040b884211f7900c605d8f2900ee3e6c7c082bb00aa01ac0728ea7076a3c2c02d80311e8206f406e84291db600cc8c8870f0dfa0d3406380c303b510a603e80dd037a016c03b82bb00aa466c38790b90dfa080418881db01de3eec0a68357820a05720edc41703b63eec2038fb880633e6c1da8f0b06ae034c07080d51f763b6c03e84071f720fcc7e0860d036a00c21f9c05b085100c615d87271c120a1438680a10e2e00c40344357876a0d5c78543538e1e42e40c4c6390401039605d8f811f3607f415d80551e5206247a0841f1f7603940de8077081e10847dc8fbd08fe16ec8b486fd20561d2413281e1050a068c0d291111db5090e07281a083b711ec2468352834f3b6c06d81a1883e3eea0c4c0bb1f363e0479483b51e1610d40d08eda801f09447c081fd00ee0aec02a8f6700720a3c131840f083209940c48fb91f6e45e41d5800e834307f415d83e9062208043ac902b017b099414780bc829b11fc2408fb90a2e3efa05ec2511ecd02ee0d38055056a053479380770176057c05e8ea501be05b40b981671e7e3eb478480b7020a3b540ab91750066144c7d78fa9038e46b205ec1a11e7e05c405e41a1886a3b540ed816b017b10847d640bb829a02ec1d28f3e8177053405d80df04863a9205dc06b034e053479382b5017a3a9411c8f0907e63b540d080bb038e3ebc0ba87348e6f128c10247359d4a00cc8c8870f217242c415a82391e1218e411a800d020a055c27e851707de3ea20d0cea5056a08e4784817500aa0ad403b8ea50066464438786fd08f608e4784873502ae00ac14e8fa908fe122c7d581a11f5d1cd639a8faf0902122c7d584071f511cd623d85171f5212341028fb08c73) (ReplayFast.packedGroup 6 0x55409188e9066a231a3bac723108d1dce13588388ee31f0427542018d3a08023b5c76b11ed1dbe2ca88ec8ed70cec4654769808e02923b3c15109ba12cc200851e86b3194430588450eb5085612e9063128a0d62109c213042a1a623b2c699042a0d923b1c0790566444a3b0c0f90995157e02a81f70abd1c7e07f871e890f01ec24386fc8ebf0b040e691008ebb07dc111475b8d661bb23acc0f501a11d5e104827a8eab2104410475387f200ba39ec05b0e791d3e2f886008e9b199c3a5c70b10511d2682d88048e8f17bc2f98bc88e8b449c2b24741891218f4221473d80be146a0c8c1c301fe064239dc6d10c2d1cd604082d101a11cce31e850e8e4f1584388471f80a62f7a38dc04d005d099615981f9050e099238bc10d02b91bfe312866386f6095c1af46398d9a212c3ec865d0c92188c319c66f0dd5189e12e86491f4917a625185d68bc73fdc37545df8c9641422c9c373147115a618b8f068ab317bc2ff4513899e149c27645018c2212ee31d87ec8907133c24144a98da2212a241c527228213b482d884688f70e0482f445b8b0212ca21ac6490dd910c61688390885303bc26544178bfa104e3828804881319dc30043fd8c121c2c33543f590121b9439243f381de02921f6c56d0b7d0fae17b836487871efc3f785fd0cea13aa1dac2f506a10ece35f832c8727182432e8628870f208c134435590461b121a9c54909650d4635f815106590d3e13a8364869b1924313434b89da1a1c41586c4864f0dec1b0431d8d7e054418dc5470a390aee35f81510a821472152c6e30c350a8e2ca856684ff1f5c135d05b09d909a635586c484cf194c83142638a6613b20bfc56f02fd097e0f380d084b715242f0423b928a1d0211cc2750a1d08066af86c483c309d41af41d786de185a0d3c20904f906864128804832f12bc22d408f811e075c18c8f86831317c4314417f89a215a20a6c2d106ba0e4a081c39718120eec81240f38dee1e8a069c0e101aa037c76e40b387e202c60be8066815b03dc0bf403f807e028a047c1d71e1d00ee32084768043153c007c5e90db2178a004c11105ee067a002c0db0076115c0494001801e000400282531d4a00240b68f3e8013094c752815f02e6059c7d68f09020a055c8ba84fd0a263ebc7d4848b00123b5401980d500ce1c3c85883ef075610547d3400981ea42ea002c00102be003c010808f01a602cc00480dd01c203540028f1d1ea63b2403e816707fa3be47a2810505960fcc0de8f59092605540ab8f51062213f4306835104010016002815f016202b47639123036a010c15282a303de039435285cc815b057c0a680ac8163057c85d8eea811f0004004808f016205b478e40b1811e002401080b1000102de2fb83ea81630aec0b6834e811f0024010800102be003c07a808f01623ccc0f985db02e63cd2058c0b1029a3caa058c0f50576015403c815f03e605cc18a82011e6a1c342e58f3709020734889408f801e053400780010042002404780f502be02b60f985db07fa05cc7eb408f801e00040108009029a03d415d805500f2057c0f983fd1faa05cc0b38fd71e1e172c1f483111fb2104c10040318b121b82004c00f004200c474b814d05760022010c00100623a8c010816d1e7501ae1e283c30d310086000815f00623a8c0b98f9302ce3c14007810502ae03d401040018002034c0358df11be600c475280dd01c2035479f8fab011e3b52035c00101a603cc00280dd01c203540358d791e3a3ccc763808f808606d41fa406b800203cc06a80dd0162023c007806b1d9202b40a68ee0815b07f41aa826b0ece4374846823b03123afa035c00101e6038406e80d3011e003c03e80b70596040c7a9873307e602b47ac806b1ea1040e02181b5069a07c4051843107d902de00080f301ba023c0fe80b1016e09a47a240b783fa448c14282650ece4374846820106220fa40eb80b681e7003c081800f029a03ca0cac1390b1206ea035c60d00d61c9a0bbc7230fae158a0b0c2cb05d103ce007808f000202c4129800983fa09a47544001801e05340048001011e003c7cf82c1062a03cc1278f6081e707dc8cb825f0469018617a830e8013000400782531d490006047800100c20022071c49f0539018615d919b0e1e07f433140098002002404780611e563b1c01991910e1e42e413340619e56018479582bb03fa0c5407140098002023c15d807900aa003c00480ed01ea03e40b080f31dc23d147ea8033034a0ed428091911e1e3f5c387810502f245d437e84811fb101068af809080130004047800f008205dc0e2816100123b840198353232100260e28161057600248914177801e023c0008041057607f403c805502ee102413583551dc200cc8c8870f0e221c5485c86fd0dee18cc100847b06220fa47a281a50122078422585af0952132c7ea4177801e023c00082bb00f20154079800923361c3c37e81691fb6120c2468fd5080e3f2a0b4c2cd05d1052e31e84fa81e70aec0fe8355081209aa020c2bb03fa03cc7878355034e09ac0d187670e26465c8c88eff00660102079c2bb047101068a68ebe80130a14151831b1ed90006007814d011e0aec0fe807900aa003c02080f301da03d407c8e971d523a6c74081611d6e0d540d2816904b609ac00481e1000240ac38d916909520242020c00f0082)))) (q (q (ReplayFast.packedGroup 6 0x13bc6c6c6870fe936261b98a1c9aeb0dbc6ba4d878a8a14626c1c6930d1214626c0c64b20f535f6086819a9af70e045854b0586762c126bcc33b161935de2c887f89aeb0dcc5114d73898617823a4c74909d935c64208c089adb19d41c94d0f9a1e20726b5c3cd09dd35a60c383609acf0a940d54d658d0e13ba6b1c5ef0f5d357e3e084ee9ab7200c6acc8110cc9355e359864b0dd531ae635864b18c93556324865118cd354e324865116d13546268881e9a9b00bc1828d4b89ca1a626a4c4150bc11ef6268817f0f7a13aa63cc59918f135166a28cb29a8f0cd45d14d458b2a32a26a1c335176135061ab818499cb33941a08d3b866a239269cc36f0e731ce41d34d378c922fe2698c37f180123c68a084a911e134ae343882b04d1349e324907a9a4b0d0419a8bcc9a470cd45eb4d2186e6288268dc3411975346634e86a11671345e325875a99d714b46754d1383b21762687c1a1106d104e20985fe9a170dcc50f4d0986de0dcc43b4d058676283a4a7c1dd129d340e083813a99fb0cec5854cf9961a0cec5b849b78a5a26da67ac3e108f133ce4c5833b12e933be2f8839299d7192c2cb8bf899cf14cc2938b4699cb230c671c33b1135337e305838694230dcc1b38a1096ef099c1a648178afa205a0c0c22f03011f2e3598b768f8b1f2c3e2475f80aa1d7a66ec5410ecd2fee1b68bfa976f18fc5db40938072024a3dac56f0f6920c63248830906b1a9441a475d806a1d7266dc2cb0eb10a8e2b682a299b315b481643538b020d4a495c58b1255335e16b82408a2715d4289472981aa1ca266ac2f706bd10b6021842c8a0b0b3c28240b38c1a02ca669c4a305a6034214cd0010531334617e832a999f14fc2594ccd9022332e32486669993151c28d47418e82143a663c697065d196e17b8360846f1274169862f0cb502ce0598236998b059c0344cbd809204ea2c9c3670b2525de1a2834112ed329e1e8874e99470ddc1bc8a9c92ab26e42b98954936727a44d983d11385322e07c80f5001d30c62ac85ff0be230c2101c5990405306e63483d118691cb6019872c9807202c33340e983ee0b0411a403f81d200fa5fdc57320d52fe63558ff90dd52fde2ba8bed8a6608022abc20f0aad2f7e0d6811297bb126c2d44bbb8c7a17d421e847c8caf081c12041d583aa195a5dbc275055114062f785590c961402023c04701412ea6295852f0a62316a5c9cb93121214b44814b938a6614a448f48938c1a224a39dc56f09a213aa2ecc73b0b85174e2e985d90dc11d8e8ac91790ec52e2615a81be97031afc1994093852a024a5bfc1f704692de612e8ff096ef192c30747678d7e1d9a229ceb708a63a0a3d0c56f0f412bd6303882095e71a4c344851e95631a9c8084a7f83b2222a53cc5ef0bf9269601990c8925b1aac375492b8c82027c23c48f386fe419a38fc1c30e3d23c62ba85be8167003400180b291db00dc8c883d70c421c42475c56d2219238e38790b107dd237e26784ea91b3017c02d84dd0a3d23561c08f8c91a31acc2ef48cd82d63a12465c32f05fa0e3a397c05d00b60bd419742378e5e08da464c6930d2e085a44fc2fd06c1224e16182369123256c1a0894e90f71194421c3bb0885210627183c987921a620bac17502ad1cf62a185e10e7a3fea41fc345133920f6304865d0c451f6632e87d89077055c1994817811a0de440b48378d5a1b1241ac4dd0d7e1a62419c5f10bf9179e2c285e69063165441886750ce2188c84d86ea9063165431c881e890715d4241482f8d7e1462413c649082f17c420b8622903f15b42ca8562903b191c2f986229033190404f82aa902f06ac3a184ee816b005405a480d85ba199a405c7051025202618c8f8e8fb7160c3ed48078aea1a841788385042920061e8903a8fff17bc34f900a8ffb1ff4760844d1d791ff622884531e3107fe25781fe8ff31cec2df47f3898617aa3f8cff70dd91f6e041807d0c7a1f6a3f5c68709d51fa62c584748fc7197c24447e180e606123edc4c308e91f462bf857311f51e0e32a87828f970a3c1438ed88f8b3b341458f648f7717c42ff47b78856158a3dac5350f431344276477b8be209742158628832b01f4011801300fe06523bbc58f0ac91dae3d0877b0eee1dac011815511d222343da87b70ae624c23dbc88d06da0bc43db86f506b6063449847b786da186a3dac6a10d46247409588c68f67182438586648f63205430447af8c121eb632a85fc8f4b1974312477b8ef61e861bf876a8f3f099c312479ba0ca1bb210ac36b04291e1611582ac8ef71dac3cd833b0eee21ec1b6856b0d3a185c36686870ed61e6c063838b06761ddc43d877b0ad6008c0aa807d00fe0fa40bc812b11a21e142c1879f119a0634268817f0f423b123c2c78511b207647a447a188a613ba3cdc02302aa1e6c2a3815c8f37031c1c587a10dae1e6a3d0c02302aa1e84095877a8f431e7c1f4869d0eee1dac19d887b11a20db42b9818d09a2185c33086cd035215940ec858f0bca23623cdc79b0f3f0cec46a479b8eee1dac19d80c9018e020c040807f10f6063432f88e3094a0dfc46f86491e611e662ca85648f273cb47a481a51dc51e3e019919122be1ca23bbc02302aa1e3c3bb479187d206ea3c7c1230ef51e16468853311b11df603e807f0b0a07940dd477b86760d0444f47778046) (q (ReplayFast.packedGroup 6 0x415e16f87b0a0a71cac236504da0b21592825c1dd0ff141263eb905b0e75410e2cb8d56a07f313c16f8ac6a07319246cf443186ca10c41b0503786f6345a7acc8111ea91bfe408880f10063fdc37586f10cde1bfa1a6c811101e200c7fb834d0cc63d6281ac5770aea2c62817c6490d6e1baa816c60b108a1baa5eac33717a940ae30588450de11d2e7b2874b106d303e17e8c0f169940a659a8fe31f7614cc736d10b07361fe26b6c2fd0d7e0d942ab906c983f095c7364c0f86b219442f986fe88bb307c60744598856116422e85b3051e35b42b1501f89a23ff25c0c151170130462688ffe981f30442bb856d181d30466088571188d1dc633887708f3313443cc501d86de0dc454e4af58d3a1ab42f98af5106d406e35886ad1741406635b86eca02f0fa480b50158aea15bc64b4cf39f3633ca808c4cf0ee1402602c805b0309006e03f801b1f5d1ef62b787bca00f3e9c1af4ff98ada31427f7c07f004a09f27f5c15706513f8e2ca8b4e9fbf0dc45454a9186e22a427ecc371151d262e0928fb316ba2d1c297898a9fab17cc32386249f971ac43578b009f7f262c19c8b0e9f7b165c2ca8b3a9f770dc454c481f8856207a7dcc34513013ece7d989810a622cf27dbc37115353ece29c852d12f93ebe1b0836301023e9a7d5c9730a5e2b7a7d4c07f01020d8a0cac0bf03e606527a3c19904f916ee574915b15bd16d62da8fdf0b763d2a2dac5b50b663d1a2dbcf491fba16dc7f14fa786060c140174f9f83e606ea7cdc341066a0cfc4cf4f958aee15b45c54dcb9b9611da7c9d06320b23ffa0ffc57703fd3e46324892c999f13742c48cce9f1b10ac4184f8789ba333a7c0c05321a93df609289da9edb17cc32886ff0eb53d9e338837b0c4a3ff4741c2571d053d7635585de96ef10ac2b88b770c12418c12b865d1fee3d741af4f658c961992776c3411c41207e2b6906320b2182432e85950546207c0c386750ce218a488682571dd93d862cb852d17f12e365d985711719374626a8dd09ebb0dec7ac4cd185fa33427acc6490c4619bc3764ee18d463b8441c4f5786f6227a7aac64b0ccd3d4e3258f5185be199a7a7c5750ada31327a2c5ef0ab21fb432a8ff70c7620a46ab87cb0a0620da7a0d0630bc71acc32585970bc53cfe1cd910c9e771c1c3eb4f398aae0ca279bc1ad033529a62bc856d14d13cd61ae832a9ddf1b247774c718b2a31c2799c33f13b53cae1ba8a0c9e530e045de4cd199a20d7a793c59508f53c9664f856d19593c761c890569e33010c07680a09e1f16642ca8c7e9e173c2c64b857314ed3c2e2b6857914d93c2619d834512e926161a289849cdf0bf4737810706c93c1e34e8b4b152a2d5458385950d560dc41c0910c85a30dc454b427d86ca0d84168827c9e0b2d2c2b68b549dff033c1c84ef98d3a337a77acef5143215cc5a44ef58ada15e450b4ef18cf23b82777c2fd10693bb61bd83629dd7166463b4ee98d2a0d7a770c78106153b7613882ac9db70cd45544ed99db229542bb8a769db315fc2bc8c2c9da73b4c58f857f14313b4e2bb857914253b3e590857f14350c9e8338187064d3b261a08b349d8f312c2b88c149c5f1944717909b0eb53b165cd856d17393b06136881894b313545624a5794ae15b42b98a5894af311c2bc8a569d7b41341344ea39c5e426c75147eb8fd61fd275dc4d1099e31d24fbc37306e227da532c57d14c93ae65828b5c984315bc2bd8c209d6f0dd410f903a9d6b0f443b84ea986822d82532c56f0aea2992753c6c920213a960e7800e9d47194435986ea9d370f441e14e9786e2337a747c3710c2d3a162b785751691307e2b7857b0aea307a741c18706c539de2998bbe9ce703ac0504e6f85fa066c1b24e6d85d60d92735c7050ab139a612b81889ccf182441c86550f020c2c33b85fe9c2338443fa4e638b2e1baa730c57b0c1106860d086229cbf0d0451a4e5b87ce183a72bc53316ad23c62cb88f08ee31a843b84e538d7e054428e4e518ca22daa668c55719a139360ec81d31301391e3518e3786ea38da677c0450151329e1e886a10c2e20e4677867b0e0a11741478ca687930f1c1e44e438c1219747174e418a5214cc63b4e37843e3782719c33b150d38be2f986510c451ebe2f887ae949b0f442fe4a4b949a38bc525857714b138be2bc857f182129362bd85750afa2932716c045014538a6530857f183138966cd8df79bee2ce26cdc3411b351e0e3c1830a9beb0d046fa4e21866a2f1270ec0ef014538662fe8e15a00a09a2708c68709e10e1e1e183869c1b0d0467e4e09866a2e5a6afc4cf1abd1f063e084f09c0b165c3fc4e018ca21d6a6fdc33506822e9a6fbc335174d37d619a8a349be70cd45de4df187022e6a6f7c381221537ae35586b3196d31ee2948c7a9bd316548864de5843237862f88ddd841a17fa41ec5f11079376636486e09baf03146044dd583b2074c4ee4dd3883624aa6e8c5990ac5373635a85992219372e604849108f1372619f89ea9b8b0d144eb47e78fce16fa685c36f1a1531c62cb8c709b87201438288329b7f1a7434f8b649b731a7435188c29b6f194464c4db586f61bba6d7c33f13e5369e1b790629b4b138c0174da382a233226cfc6b707021bb26cecb391b370cec57f4b0386762c0a131c8230f7e098a6cbc345130d28461b78a109b23) (ReplayFast.packedGroup 6 0x99e41188210faa3fdc193856482cb095c40190b48203099c2b681650ec61a7c08085390a6619ec22c9029024a261a33dca8d024a257222cc5f102ca040429c852504ce15b43b1869f0fe216244c5812509ba12cc7478371017a0f3433d86cd107225e438284590c011fc60b281010a66099c3b183711ece2cda080c2670ada05943b1869f02022a647f187f88e7f1a7c302c5950ff10e866b6906682030404133856d02ca1d8c34f85950ff238cc35f8d6d2216419c42586d1074216fa080c26702ca1d8c77083110be215b434f8fbd1cda1aac7ec84d502020dec1af83610aae061c3f8813f0651040626a856d03460d2485e9141030e2114423827d10361c1c0fa81010a16181439f81909cdb15b47364ee184ce05943b18e331f9615b48724c0f8a5a14cc562426784ce2a461a0816484cf05943b18267068a04944bf42679dc21d8c34f8b4f152242ac1338c0e9dc305943b18b0282cb104c0b284dd1efa15b435287630d3e3b8435f87651de20dbc30b86cd217e155c79a4ef196de2a741b8881f017a2ca2770c413024a1d8c2ddcf9b1f7d05967be856d0ec61a7c0b2836f1072418c82c85951dc2061c2dd8ffd043e3bc2770c69f0c1621141b0837b1b9a1bbc56f86731dc105962b6869f16de2a745a385f106e23a3c36681651fd93df6209876316a60cfc7be4c4d9e662d4a3b1c13108261d8c62643338aae0cca839c4d521b141b61b88ae89e9f089c117802e8ec714cc135876315ca0dc484247638a661d8a626c4130d561a748368c4d159e3d3c2ca8371221a418c1bd838120b2196c5d1818722b6310435f8cd0a0db41b420949b9868a26e2836c1230ec614e44b289b906e23d9c4e147638d561d8a829c34512c9394619d8f3a9adb0dec66844138826318c3508af1195a15d46b682f716ca0dd4305884505fa2f3423d8595193d35b62098cad18c61a8465c8af10aea0dc4319c60b20c621143298f6d196d104e2098aed0c662d7410f8375196643d434f90151bc11e6617686b70e45104e87a85750c661e6454e8af915d20dbc209865115ed1e6687a86330f320bac17e8d230aea420c34f837109a217c480586b71dc22c3a3ccc69f21ea15d431983711072416c83190590c1621147288b6f19521ed419a879913e62f5c0c383611ada0dec8a08c8c9ca343d431983710d3e15d483190591ca2061c3cc8e3716a5394687a86330be21a7c2ba837120c6194c1b282570c4a182c422836106f63db46528595221a19cc7708e50994f1afc83646338c6632cc57682f721ea1a7c80a8c97194e3a3c2c586cd08da0864395818702fe41cc65a4633a1ea15d4091863312e614d40ee8ae90b2a16fc3f287bf0f6918ce09185750d3e414c654863313e5414e2ba82f70d3e0dc4747860b20c61b3442286531eda414c65250f78c9240bc84d8624a1eb316c569837118da31447b38c6ea1e343c45aac34116a943c6091834513b943be19d8341160d43b61a08b30a1d71a7c6f250b3a1661c92710ce2116b943a61a08e3296070d0458150e79db62a72691cd2316dd38267048b28a10737cc5a94dc387a213c23a4c2f706ca095c3a447639cd24382144c69f0512182c8318de11022194c333828721690a3619c908285130a2440887ef10061eec14690b48567370c85a41fd83fa0acc3b150e586e20802871c3411519438636290050f75329e6598c9715da329c61650dd8a6e14a44e450db90461efc2764ca786e2329a86cc6bd028216443f850d786760ce44e250d585d203b407a81ba9e770d144c747f19e76159231bc7f1101d06fe0df86370b41434e34f90731079434634f90730c9220f285ec6b509aa16643a286ee9e8f00a47a346698be2211442487ef0e02200c385874f0536188c85e8668a19f21143f787ba9bcb379418750cd86e225aa864c2ed0d7a1c8a862c64b1ef5430e85a909b0de143061b88a9482cb15b483190590c16211435a914122b605941bd818705d60d82653c42b194d42fe2ca856d06be0d941bd8187221a429e3388ffca09712bc2ec46338b2a412a209c5950d42182c20988450c65414e82987989ecf15b434f860b20c6211482c86530b2a17c432486f11ece1baa665c3710d3e182c40882df19953a0e10c830e882716542b6860b20c6211482c86530de21e64312837b1d050a262f8866705120a4c20990b48e931d2485a5073884a0b7c1b8869f0c361b9414d80850e4a182432a874f0c3e0f348539072a17b02141e68425214d42ee32490b49dc3087c77049c78b2a165c4e350b58be21892859c7f70f751d96364876504f91fde37287f6a15f15d42b68c48a15715d42b68b2ca14f129c23847a58c1217c43d250a58d9a3a3a850c3f707953cee79d850aa1330dc45705097897a48ea84ac17f21271f643114e69843211b23dec42b07a21cec3de87c3030e19747348364a0230f44808509180d60a72847c69f1bc1422e28e851f093e16a2844c1bb008604e2843c0c50b551e5e3858796a10b1a842ba86170d0e080433884ec8eef061c3bb5083824627ca840c2df06e21ec24f0c12313c141fe27183f9079541e634384eca0ef192c83f8d56a0e70b7c334881106e2182a825c3710a6a412a835c4e30d311f5e248839684d7165426885750a6609ac3eb88470f32419c0c3837b0cb5414e0c390528ff31aac1b88f3f0ff1))) (q (ReplayFast.packedGroup 6 0x366e33481a105ee0bf46cd4ef185960e422aac3411659068633481a10aaa34dc754837106822d44355856f0401155633481a10aaa3b846e2869f06e20d045a7856f19bd3b8669383990e99155676490e30aaa332a754c341153537161a08a989b870dec6934d3786822cda0d0c1a10cd12b966278571182d155613488290e16208c40185f11a6e192433386230aaa40fa0d0c1a115ca15bc6e281231b853a5e7a7830e9b8b15bc0b281231b890596324907b04d20dec411816506bd370e1a289d895cb3aa474b8dc315c93ae686d82689d2f1a7c74b4ea98fb2048c6e1834512d1370e35584d1069506860d08d4782460d144e041a18be2351c6e18ac715a234dc32482690aaa06826e1c12315260b7c3a6c6490e9a09a26a3c69f1a8e2b4466f83951a4d351e0918ccb15270d144e144db89aa136a334ca930cd11fce2a187f295270bf417b869f203a37dc5498ea91be52a4e5b78b71153a311c5a947bd802604e23a4cd47166919a633487490f7a2be465484d116962a4a3dec66916961d2434f8dc30f7a2b0c1b8860b20c621143298f6d1869370e34f906d184e20e482d8dc28e9319a45698c1918da0dc4628869f16ee31ba334c7490cd1356657d821f16e1262e3f78d588e931a7c741874915f2262c6544ea98ade13443b94e3789a215bc2c281870aca05fc2c78425001e06bc23847499d061a7c3a4901d1c6e3a3e574856f0c12182c32e88451eda2bda71bce830e921a7c37f856f199635c671b8b708dff40740808b5319560cd45de86bf09860b7c5a9821f0202150c6b880850dfd35c65a981010b0a1b2442081e51e65210600785eb0b461b5c36a8d7120651d262f88f471fde04042c286c90d4e210444b8ae915f615bc26886490e92061c2a184c3212a109449786bf061e06c47548f4e925f061c5548d9f108a1f542b281ad0b1e003a420c10109861a7c747898b0d7e1a9c7a38fef02021614364892f10813aa621784709d1f1a7c08085851cda262e2b784d1131539b61b88f29177a32ac35b8e6c9d0704042618c5118de2b4c1b88c6d0202161416f86491d062ce410f90d3069b0d343334e8395a631b448c8f471fde04042c286c90d4e3a0c5d386bf10830c3c3958f4f036221041ec84709d070dc435b83811cd937a619f8b38952334ec46146698cd237a45a58a910ff21a7c74187bd15262be2741cac3183a0dc43fb4a91a0da2a426f4c69f188a2b4c1b88b4b0c6631426f0d04d20c5142e35a850b0dd519a634f866918da2be4646837119521fde2b786328dff1eec3fb829a8cd31a7c37f83f50ade19a457d8de9191d19a62b786490cd21ad46f0466985122b7a1fac1010b0a41b45748c7519560b7c35a86491d062d4c10f86690dda0dec1af825707ea42d2741cc750d6a2ba48368f4702021614736837b1e520d7c09185571fd539b632482df0dda3a0c3344e338d6a1adc5d846ff820216146228ad318de1ad41b88c510b3235a410c821f061e2ce21a6c6490dfe15541a64def8b5a12fc2f54de986e218ca6f0c5990e8a1bac0c3884502ca0d923a2c6b50b3213543a286ea9adb03142d64c778702419468b4c5f8c921e6a5d9d0651b3d2d2e5a5856f0ae230625a5cc510af6309a54acadd0ab12a4e6368c3706e23ad2548cc752022309a52cc4c300c9207e2688a588ff3134426a8c448fb30dc487544c78c8e0a22135c4c7097e0342080c10104d643c465646338b322a4a302c9dd0a6231da199c7d91ffd09ae080833319723aa40988101066632e462f8c9b04d63aa2209c52d1ad90cce20981010c66104c0808bb31522104c0808333024a1fe434e86050a7225b44ea8983017a0dd440f89b08ff304c4199ca91082604043fc8de10d7e1a7430285330a722b2c6248b31137a0dd474786ab0b2a0544366910d217e0dec19946058d3a0d0454a8605169537861a08f068ff3378409187f90a6614e44de47f98d3a1fe41a2859513a93786565826b15c12a46209810115222ece5d9813106823c125d9c101215d2a46209810115220d045d9852d167d2a460988a909adb14e44e54a91882604045488d6d06822eca6b6c69d024631c43fc906897671a7454a8b3f0b2e1fe2548ce410ec714b461e463385fa0bdc877441382022bc43b18b6506ea1a8c20982fd179a1adc1c08c9f1e4a37a2209c10115e21d8c5b283750d463c9431941018826040417e8eed02020bf417b84131d711cfe2b78bb28827104c08082fd0e7e04947cd812505fa0bdc784473f9522040420982fd05ee38cc08082f72156104c17e8b030e7e14cc57f859506e237ba548c3410827104c092810105fa3e6c0808413024a0bf417b8fbe93c315c47c9410193c204023f8c33f13c904060808a910fe20cfc09289e490773d1c1af8557107535a632482df0cd21baa549c4d50c2e3734366837b1ad21592548c41313c30d043f8ca91020227843f88345024a2602548c13113c304045488b590fe20d144f04a9182022a445498b2f1d0a332c5ad4c478ade332a548ca910fe2040434f8c47061e048c10c87bb0fda3fdc3298f6d18aa15bc29b90cd1bc1311e54887f10202048c623853713a52a463f886ab061e0864870498ba0f23a3a3f8c1010ec62d723e6c6b5028211ec285c7cd0a151d8e09884128cf719e42b244598676257a193c965067a2a82080ca910201) (q (ReplayFast.packedGroup 6 0x36c17e83f5003e051c29b84591d521afc34f86ab069a063c668856f06f6317a22cc69f024625a44b8856f1bca0d3632486ab073e0e54333904f0869051e871812320a5007e29286bf05fa1a7c08085850d92116429b8481028e130c1b8834113122d440f2801e828f14dc1a0834d0eca25fc2c781e5028d120629b82fd0d3e048c24089d906e215bc6f244818fb20b7c27488330fde333222cc4590aaa34dc17e834c88b3048c549812305fa0d344dc43f5810e036c17e869f08720fd4569901d1d1d0fd61fa80db010e10e4146852505fa1a7c80e86ff0ade35c434f856f0c361be435f82fd0202161436482df098633441bd83a7039e007e007801f10810fd6043828d05fa3a0a146c0db010e0bf434f843907ea3eec2408ec906820a321fac0db010e10e417e83f508b2438c2948341151d116622c85290c6615bc723834d168918ce2948341167511662aa834d1a6d0fd606d808708720bf434f8459203a0fd456987f715bd1166043845901b518a629889c2869b0b7c324834d1995116621c901d05fa1a7c22c848198da32a43fb8c8c88b3149417e8101098610e480e869f0b0a0fd43fc84590ade20e430b861b20b61b3437c848103ca296400786d70b5a126c6b5846e890315bc3fc901d05fa3d1c29281010b0a068416f862909024222314c2fd1e8e073c1d3815706f63ce2240c777001d116659c8c6f188a087c35a85991ad1007e04a858f0b46187c0c3801e88730bf429281010b0a130c187872b035a06c42f5800f0dae040e0819032834331bc4fa852b191d040e0818439155d021e0d08087026206be0928446810f068422c90e908b2068406d80871c19051e2618020810f04040d7877d03ca149426180210b1e12043148147030e10c478e81210d2e1a340658fa707b20fe40438422828f1a7c3b28633028e2c341ba861e8ecb332c7c884e90e9321143f788328c671a7c319861f066e3eda319c33516a118a60808585125e0cdc6ce4481820216140f28a590dae130c010877d0b5a033c24d84811e3906be0d787650e9106be08085850a4a18cc26186290eca06ba314c6970d1a0c1410187bd00be411c1fc8fa7013618a20d7cf47020206bc4c7833512f506be2c281af1382003a0d7c585086205540d788d91383163c19e892f974a2bfc1b8821f0d5635a246cc5e10a361b5c823903288b3048c46c81a101b624bc29b8458925f2a8419c896491b3036c0d0812311b224bc29b833b133524be5d183391381236672885370676264c623899c9077008c3de47998f3214a429b89668f332b1429889648c671d94319834116551d9629b8cf28c6714c41a0897a8343036c0d090e70a4a04042e88d230be2407434f81010b0a37dc319821f1be613442b788390f3243445ec463396e22c3c5a986490ade2eca30fc4d10ade3782146cb430fee2d3a00fc36104fa007c1b241a182620bdc06d85250202130c30f81a1001e3a0c2c784310c660a345eb4633830e0bdc2c2863315d22bec2b784d10c9224ba319c69f1cda15bc26890a50ac918a61f084708c3f0bdc0808585034217ac00786d7086216b424d8481836240ca0d0c2f71fd505965698adf0a5625ca06dc1a101b6059417e81250901080e0aa851e82cb05941a080da82cb3e4c06d8bd503421a7c0b2861f04063eec5a78b250ae2337a101c5f102021614092820309ba12cc1e68e188407187c34f81010b0a080c13488230fde20cc1e684b30d16370c41d420396a23edc5a28203164d187e08085d18b0a0f7c261906f09be174436b847908de06d430f416581b62f5467e80db17aa05946bc461f955e003a2e8c5850bd617840da8aaf08e112065ea8447868a33ca105c2570c51036e7c98bd503421a9408085850d9240747b382fd1fde036c26e86bf106a04bc259876511b210bc2fc81ad0362082c0ea821306be0e240c8844709022be45b78cc3197e087c86244818d3e187c7f68f09043e2ba45bb8afa832309ac42040db9ece0bf45ea901d0d3e37bc3198bd51bde3d9c17e81a10d3e40747f68f750c863e4c35281010b0a049409780db0322061c7df84b3079a1d3c32a8609067e3f2a0c8c58503760fcc05281759ada003a06dc6c90202161437082fd1e8e068c1a485cd0ba206d40d681750e560d841b28f211e023de47bb8ed10712155c03b81c30322014c24080db21aa3d7c83a8b891ed137be0d08125202204042c281a11ece3e4c79981b11bde13d627a906e9e670bf47a383650aae055c7ff44f589be13d46e54def8b0a1b5c6f78f32a02306847b382fd1e8e3e4c0ab82fd035a0d942ab8fff865e1a2c837401f803e1cd27f6cb7116a62ddc5944feb835a10c27b3c1a117aa3d9a7ecc59918393eee1b78fba9f97276c2b889b49f7f0bf431984cd067e276c4f089b49e733ce41af4f9b8d6632227bad01d1ee93e4e0d08549020118a621286289efb030c1c84f7b95ee087c5b54633995232343198c369eeb1a7c784821f15be2ba4319c5710c653d9e09285ba9e6b07942f54f338b0a06b42f2461f9ec63dd430f8f7a9e132b0c782c21f16513b862f8862297ab04c40d04a9b88563072334cbd516d9136e2cc84da84cf163c13341a18cd2068417b82fd153638326cdc56f0af62e2a54dcd9b03420bf417b866906823c147708a9a9e0b0d047828f078ade2c0a782cccb1af1) (ReplayFast.packedGroup 6 0x58c0b681711d21052607f81489cdb084c13d4441a13a11022dbc2f106b502460d2803901210c5e18c83168b6b16d42db4e51a29a0a7c10b449989320f0414e4afd86760d0457e4e4782a206121f6c59107d9195e16b86569c6f045c0174df3899e14a475c4db98d3e08043378ddc9ab71ab432886ea9a77086403047758eea1bba672c6970d1a14723ccc79912d614cc4b247df95a62bb429a89728f3314e429b8ac882cb1e640b241938b42064c85b87de99c7192c601855899933fd42594b9386f608cc1954a9b8cb22122548cd1722121562532c54f0aa9247e2f886550cba37cc2ff49099ab6188a026c04d13b110a623184288f1b1e342b247a58d3e1e9246ac219055d229e5e9833516d5171e13b826d02010eb61d6803d0b8d212e24580ba8f93020416780d0876312141d883ee8a13037c033418f8f92142402e805b0682063c19d832f1135063e065805d0676226c17e818e8f93142402e805b1522339417e832e8a131f2481185090a4a0074008900902691f2628487c91096217c29c852d1726049442d484b90be14243e485390a661afc19d88cf024a21523e4c8c310be1424292805b00b21f248118ce3124614bc0c288728f93142469d885f14ca14bc09288728a1338dc4538cc911860dbc6dc885f0d52212c48489190aea133c284860b0f91212e4538cc91c6e212c06684fd0b56217c060805d123e23542a6887303e6077479e48d59c6e332445380cd09fa16ac48f88d500ba016c42f891909060dec19448d581960174472839111a9247e71b8cc9114e217c48489190d52250430686eb108a1efc2894909914e332471b884b0a9a229c461833f10e5212e06684fd0b56217c060805f00ba247c7f48f991232242442586d10b7e222c092887303e62a6a71bc8a71a7533264538cc91a77230c4918ce38d7e34ea664c59710bd229e1a088a691a7017c02d88d319922152453ce3710be338c35f8597114d38de02e805b06820cec44d832906f61d526fbc48d03ee05ea18bc3171f09247e267857500be017402c8f991fd22424422884b0f7e1b4427585bd079a129c21149098d521bac306894091af017c02e805b1e2a3c0c3068f0c8e5f1afc397485f90be247c48488d70d7e1cbc6fb4e338e16203270cc6950d120cba49ac2ef0c0d051e065805d00b611b40a34909867624d2440c2eb0c0d217e49a888110bd22b62ac9005106d220649a88ad1c32149449a86af024604ac4408909099e15f4276868710561b1449a4e19926a386442fc34510bd386602d8059030a37dc09190229bef24d4456c34111591c9e39380669be742d410c8257055136fe11c82751dd108e631f823894cb13f45c989190a4e24d2280c6b30a0100ee04f803a94af299452b49f786de27da049c0d9012511ce3518dbe88e311cc36f847081d30c54074417b8c1a05ec449471f80ee1c7a6f7c5bd09521bba6f2c69f0c153716115830e93370d144cd4dc386e20b7c1d34d9d845611b23a1c57309a213b43a18bfa8b7f07642bc85be8eab1d541344d798b2a417a5bbc07f00fa2dda6b8c07d010611da6b5c15315e525c646c89709ad3053c1974d5182a2394c34b83b2803701fc04080c7027a006a6a5c875067e231a429c3450682214a672c92f19c9116622c8fb5074a3d226a3c56f0af623ea69cc76b03092cee0f18b3a960b3bb458245bb888e16ea691c6bf0a3d346634a8689065933f611e8216938f1aac4e34cf389a213ba64bc37f1319065609281948273012c09c486b9e1e21ac64b4cdf805e06647d74ccd89c60f2a63ac2fd194d317e35f906a988f41246a8429784ba0a5a544c36715112f562158e2e976701fc040836497132e2462d857718312e262ba857b18592dde05f8f9e96771c240dd49d981062762586cb0d1f3a3b7c1478f68961b2c3414382951dad2c36768828b1ec52bfe1c0837f153d2be61bf835a959f048c0f94ac5858e0b342874a9b83ba3d6a086c10d02a92a4e63a8a9b191927661dd802e93af055c19749d38dde417c24049c98d4634624e3c6b51f35142e57981230236055209fc13f0a150b8e171832893830dfc5f049b98ca61892087c32f021e1a624b8c6bf1a9525be08d802e928f0be417d802e91b30bfc46c492f80ba032c0c7450d8a2a143434c48d9860200ba378c6eb0de21acc1bf8c0690d7165c63a48418d7e139418086988ff3047401747f78de21d6c6528595195d1fa604f87e88fb30cd45c247bd82a20ca23bbc82f0d7e1d9634b832a8dff0dfc8ce46338a662dd22aac1e5001d12063598bd288b30e641cd8f428873271c4e9859913910fd686b8ba6875f0e041bf8b8482130424085869887431aac719434d818a07ca146c1e301a1060e0c181ba8077162c01d419186fe345a0c7c05b028f0e3c19440878b1e178200fc0db0a4a04042e880db003e021c5678af90a6e25bc0918dc4810f036c043801f051a1afc0a3818f03223eec29b85250d3e04041a08b4f130e15bc0f284c320c6003c7fb858f074106460808525031e14dc17e8f471fde1a7c091886b13ae130c1b8856f0c2e1b34187872b1e9e0f6471b418f9a8e3b220a3c01f1986040406d8525010e0a3435f801f08723eec63682fd1fde1a7c2c286c905be251c5b78ca9043e15bc30483af0e4a0a6c12b808506be0dec1c48d39039e064200fc087051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aa6273900a8c2717bc7cc44e58b1e355a146d0b30a66149c56f85af0f3215d43508af7051a1afc85a8aa8851b42cc29985af15ee2bc42f7879900e6149c56f8899112e0b7429290b7155205440c284e50fde15642fe8219079a095411f861307f60a345068da386e63aa2309cda3015a108a272c5af0f3201cc2928151030a226444b82dd0ff620443258665094e30ec309851f08460f84272461380e60f9c1fc86130466329c12a804911b142de2d785330aea1e6435090b598ee40741b98123141916ce2d98d569f3321147cc8846a1672b4c2d78799181e2b4c1a0833b151a2a847b182f5048e0c3a857c5ef0d5a199440888131f331fbc38e8f98a14f21141cf860a91e31c743e5482f8a4e23c23a9d04d105e054c3a9467ba0ce21143c587d50cf60d6a4fdc37106ce27ea759c37906da2af23e0c6a10f813ac675984511d613c5e3fe8f169fe3005c01481369b4b030c0f547498e9240ba471c5210846124422143f187e211fc4714bdf81620ec2272c4e509c600bc34b8151065a329c16a820f17be04f2085c10b1b4938862d1800f0926146a152c36d054a2fea70ec107033503ae0218e1c814703ac02180a2960b2c147104741819e0b34163874090f713ec156849d10f51e261be8ff10f120e9a852c02d04f60a041698bbaa13b18fc13a82ac9b6f12bc3324c9b9b6e326a849c6d908f13d9e3388e9e9ec70bd46534efd83d2008274fc57d0ee51e5e16f8dc30f2e199a639c2f51b8930ee57d8aed095e2b0a5d4cba918e614dc29c8c3a9d273d8c7b34c73975231cc63f4e8389864092639cba90a6a31124ddcc730b2e324a4dbc9b713ca271429389d0936f26dc86e89ba936f14cc4db4d679ace3bf40b38e9e9acf05b40b18e92865b1a2c34b832c9a3b34746b34567885618e42b3480b8bde199440585fc919b3a0c466429986f202342bf8298a11b1a9c3705089879a109401d50858a5241e626783d10af613aa83ac3711bc941ae31f827509f53b761148edc97cb2f942be857918b5405631e864102013fe680a8ff918b541a636c86d708de11dc829c0ef01413cde0838f368c3f1a8430f47e98c821fa264bc6950d120caa14bc6470be60a5a3d8c64b0f611da61c08c9688cb075432f849d09f50c8e2328768863f0c7c11a421184220c8c1204ed18c5e3b42604c0dd02de4642449c3831b010af603c82bd22011c6e217871a87e3038403342c389363022006c60d091a43cc84683f1001a224a059c2c30165109e213852293cf0d144f3504986de2ca277dd049067e0d1459447f78dda1aac3fb4e9d8a6e14e462947e18a8e1f825bec38106fe2df2005c381001523364668e9d02ce3bea466c17311992dee1d7863386fe2dec1c086328fbf33dc1ce8cfa8f331e643ef505191b20eca826c6bf0a39412e2c5846ea09326d41a08978a08f306c65b478f81aa1e3a81fc043027540a6025813a9a270dcc689427f89a209fc2b14b7b86fe0e045bd4c158afa15fc60a502383b22fea76ac341116d228e1a088a29d870d04452488f8682223a490c5772095242e1a088ae920b2414294853312412416482852d1215351e05f81f0924f12bc2e14913899e14a4276490f8c2e19840d448f584ba23d23c2c07d01021e1247ac08300fa020403f808d1daa3b0c215818d11e9241e4348537122523f64328537121d23ee48388fd0ada23ea483c5710aee249a47ccd47120e15c447c501180fa020418950098856424c2b149b980fa020436b82ac907b15c4498476d8d3e20f214bc29704ba26e43b650058cbe1292800c4d50ac903c6040807f01e1344e2bc8d1291d321d419c88e88fc70324063808301021f8a1f5c08100fe0faa7ffc57f0c152fce16580d097cb29842ba8a7694732f942b9856f14712f9651e857d17c928fe51f8bf30af228f251fc5730ada28fa2dcc47908ea0f3421288268b6316c42dc90509fdf12742214fed84ea2edc64ac2ad14e703b40514a6994d229cc2b98c949fd308ac1544fcb8d3a1ec27dfc3790af2182a14dd00105353d563858f549f6f279425789b49f3f0e6467d4f939f262ce27cec2331f37192c3084f998ab2184410c823304a9260e1a2834113053e4e1e88b289f230fec28f4f5b81c2037c7094e6b9cd620e20f3cf5b03ce1cf27c2c8211fee20a432c867d0d061f2c6ab83e70b1e146256ecadd0bf91cf636e86d50e7a03420bec17d00d13de612082549eef17bc2fe8f758fda3fdc6ab4f698cfa1a1489848a9868222a239ec5a30e793d6e7ad86dd0daa3fec2f54f6798aa14e44df4f638a6614dc4ef4f5f8a6614dc4f14f5b8cfa1a0c02d805f0a3d3d2629b89ca9e8f1adc1c2836d0f353d0e86784349e7b0b9c157491f85ba247a018c6a500613ce612e90b298130f1c604410f8d4a0cbc087883502ad3cce175830e852f0dac14b4f2187860d5278ec043015125c64b8802e80a7014402980571d193c3e36f81ba9e131374781c6bf02a2147a664c58919910fce02283f28577137415d4f018b0214f402584b28f6f13543db46258c921892774c95b0676254276fcc8913e214ac63447658d161d92059c48d01653b5e06a80669da30b4c1414ec98b2a3fdc82c90a70dd53ae62f080f70bc93aa6350857d0c15222644688891eba22120bdc48d02f53a4624681f702f70eac0bd4e8f927e226410f88c69d07) (ReplayFast.packedGroup 6 0x15d450c48b99fee1d6a44fccb50a6a31ba448c891113e0d14511489f867e2242254c341164111ee254847a9127027409a485395fa3822425d1a70a451fce1a289888f1f346c5b14451930627ac19f8b64833f11443c741118222067a3e4c119025200ba2dfc37721a5044e2c18112863f1ce42df42c185820c7a3dbc6b51cc509fe2b7827e81af15c43db409181ae02420cac131032917462a485d08f63132477e47a388fe02ea3acc0331dad1bc62a08f0888531244214464d8a06212a2e1c05d0f91006e013801a814706d405145bd89ba3c02275c92d0de1136e83389d289a71ad426d44ad8d46432200dc01300350fbe1b38af88747214c6a542c98b062962149c5830fe5065e2bb819684272c0c84141c385921d620a4c1c30291077e3458cc683a315dc1e885331e41029e5b68b67014e2d6414983ef03a2084c0ef83a28427029c5ac8b6f04262cd4299889287df029c5ac8b6f04262cd42ba8533106e20ac36888290cb21ab4256864d0b7a122c307867504c50a4e5b780a716b2084c59a8533106e208c2ba8293079a0f0c5b043a3917222f488090f307de0f345b780a716b2084c59a8533106e20a438588230aea0a4c0ec8a1f09a62c9444f90d7074637bc49544d3906e20a438586ad095e08041d1866a87df2dbc0538b5904262cd429988371052196441187bf0aea237c275867509a60fbc3e5429396de029c5ac8213166a14cc41b882b0da21ab42ba85c3124e129c5928bed21ae24ac685421384262dbc34e80a716b215ac2c48587143e342c5928b4f03b212bc2ca905c842743744c38b6f05261a740538b590f4614942968d4d168613740928e531a1635ec5b382130f611e8e86e898716de09a441188bb162a0d9c3d1889e91772dbc13488230d3a029c5ac88bb153204047df8a1e91772dbc05386f30d4a37645928de11175249e2bb89269d370b746f7c4a70cd537860538fe316b11dde1f382330eed365e2cb8dee8b7f35cc08044a9895216fa6b9c6411d4d35360538b590ada2d3a5c0c3851b012c2e356820091a3192c31b42938b1e1aac0538293117f13f42d348bb96da029c5ac8577095e3af23d1c0a716b215d42bc8b35024a287a149cb6116da2d9c34f8b43014e2d646ab864b0bde234454d8845108e212425784ad0fde1c743858b250ab217f43088667017a00f405d81f7166a1e8c2ba861d0c160a4c11140a7814e2dba44fcde516c11d9e3508772814f365c03980a68db3152c2c08766814f1aac5b680a70b1e2d9c3258d5710921c2c5b0866705ba184a367c3db0965187e2b9818d1bc1029e30f8b2521b2029c1cc80a716de084e34e8b6d16ce429c68b40a78c3e2c945b788bb117e0d1419d89871616436436c81e504261b3c7dd8367162a0bf405383891ff60082367c6d90c3e2c945b78345130e43645b6869d0a9e1b3c2aa42138db2187c5928b6f21b21aac1ca821304011b6630f8b2516de43645b6869d1a16227a367c4a707f9029e05386d50d9e22ec45f836106be061c1388b4f217a2d0c35f81510a8a147481884e302423532109c0a706fe2c541bd8d7b05fa0d840cc835f16de22ec2928213130e15540928b350a522d0c26484c10f922e02109c37f162a0dec6bd82fd06be2dbc36c88bb117e14dc2988b3504262d0a30fc4c30c3d20561cc88148c3f2dbc30f90db143e29946cb461f8c3e3eec54c8b6f16da0b7c34e889f8f622d9a30fcb6f0d3a2db430f892b143e342c86d860b16ce21143d883991a2d187e5b083cd07be2cd430f856f169d187e5b78345130e00840f28d0b0d3a358c5b340a796de029c6cb45e78af63a6a15dc6a11d3d029e2f380a7164a044e2a78d72814f179c0898b350576029c5a142bb8a960aea053cb4f16da029c2cc8b6f1eba2d9a089d0d90bce029c350854f0bca079468581128bcf029c2c08b350d42161450f856b06e6044e304870b16da3d945b340a796da129c80b85e7143e43940e78d0b014e15ac2c085830baa2cd45928b4f0d42187c8318b431fee0a9458a889f06f635ec72982fd02260d8244fcd1716cd029e25380a7202d187e25390170bce342c86c854f0bc2160459a8b4f0d4216646e6861f06f635ec1bf8187113e2c52872d017094e00822f3c1e50bcd37663208dd8a02f43744c342bb8576137480b845aa1c7151428d50dd868a2dba86dc573169d43662b88b4e902f0f442678816a1af2a641b58379162a040450f50d5a166113c1af507785be41da869c57d035133e667c833506822f62334d0d10cd21924325834116cd19a63348d530ca20cdc5e850d1a1a233043288cc2a1a319243258cbe934b01d402880d513490a6e1bc808d0afe0a6a54dc5ef1aae2a6c3e550cf8c92262c41950cd89f611f4862c2d30cbd18de31b86649ddf192c40547318b0e12ca2b3c5710acd084e35286c90d7e137429e8eef1e0212cc1098730a02f178480b85e4a17f147c0828202a16f09e410b50b585de0da418550b385aa090211dc18d06da074c1be8bfb047616da7ccc5ef149935461bd858f1aa11ce631e8ea6851b0a3439c869d0a661aac5658acd1f32338c1b7836704322a342368aac9f33192c2d887b08e733e6454e85af15a6149c56f85750d421e6414690b30e722aa2859d0b515ed1ce61da812306f628340ec83730e713e6656985750d420a341b787b115ed)) (q (ReplayFast.packedGroup 6 0x342229c0c303e1113606281ea81971ff40b380cb08a6113422b8e8091a73a6c49548cf847a00ba006c00d19a5232e0068e9e9187003472f48b5801a25c2458c00d1a950ee600683b89143003459041c3801a070a44dc00d14e91f2600687c8912f003452c410b801a042a3a9c00d0ea5222e00690de8e37003438d404d801a0132443c00d17e51cf6006873c83cf00340f34883801a332243fc00d200d21f60068e3690f3003466f4877801a27623fcc00d0ff121ce006894684d70034135486f801a2362433c00d212d218e0068f4e90bf00347d3485b801a3eba39ac00d0e6921560068cda84bf003412f40ad801a02b2068c00d01a121460068ffa805f0034017484d801a3fd2417c6412119202605b82388fd717bc35c8a94874b0e9449341d18af60f440e8866f0ce21fac2fe43558bce0d523e3c58b012a2cea3e1c641013e0ab23d6c70b123e199a3bfc37b0f79105e21584168e5f17bc56e46138682029a05bc00d016d102608b83d5801a3a5a0efca4d1b1a41e20c7c00d00fa40fc0178ff5028f0f7439840cd801a04b44b740cb9d6239fa060c3ab07a901de267876680bf191c7a8405da1721c3c284405b8c8a3d4202cc09f0c820aba027c7ad0f8500462be8ebe801b051c060833b0682003444d8011024621e2008c0c1067600340a38341113604ac06086ab067600340a3815f00b2233c2be8df311ba238446d88d30c96163c309892c801b03040a3805d00b60ca40ef837b019a0034292854d0a9e217c0c78123125e11b402785790021013e43f848310f9004610c86ab06e607644268db9105e2432006c05b00ba0ca406588cb028e016402d818500ba077c066832906f6030419d815f0d5224bc0088123025611b4006804f0afa21fc44185291b02221a027c219122224345488914801b073c006887f1be621f2006c69d00be017402d8059009e0dcc885861720c6182c3308ff70f2a06ac0d486ed074e01d406c81c7091e0ae44d2910100ee3a1c0068e8c802301640a3805b030a01740ef80c106821a740c788b50022079483783531a1221dc45083cd0afe358c45840c1828e017402d805912960304461833511ca0ca40ef837b031e153c008818506a6073c2048854819b017c02d85471a4503064a58147019a032c02e80c112463d8c47288d70722250432f88088183252c0a380c10a4a15342a7891910be133c3bf814702461cbc1b9888a8eff017402c82dd05be095411588968183252c0a380c100ba016c02c81850256048c0e78919111607c426788d706e615f447f8dc3074e225c16e822b04a91cbe2ba814711ae048c2768a7f0f8e1be41d3414780ba016c3bf832906f61cbc1a2833f1186051c10c8941127a2a444a5472f8efe21cc1a088510e5e051c42d821910ce218c7a2886e8f5b17bc3d648ff80be01643ca87bf09de0f3421184c311fe0f4449e48d780ba016c1bd832907022392008c05b00b200440c248559a2e2502008c1e500212136481857d04011dfe3bf833b068a21523bfc8e5067221ca204c3cd06de017402c8845109a1fbc3bf86f9074e0b7412a82190616102449e480980ba192c40488d6862f0c5c786425b8b02096a332c6470cc93afe29488de9d7b09e41b24eb984ea0d3c1b1869505fa0cc411c4ea78d3e358a736c36b06da2832607cf2306323bca56bc47d09f60b4c73646238c8e188c3324ac986020d420c0cc0f15ae14a4564401d805600740c080609d3f01fc0684d4d9f7a35345a4407780ee3e02741c5ad001d398e1f5838e9cbf1afc28f8af30d1e1a5c4b84c5f8d3e1a84631497198be25c24dbcba9136d38ce08381a303351ff63fe8f171d7e115c78d4e298c823a0a03cc07900f63eb2089d06f07be130c08984df01c6108a309c8491c66184a708c57b0a522c2a704d06b093a08e26f7c7ef0ab1203e6908def143a192c50889f704ea1a541af837b14362874407866705ba2edc45cc2191521203e1bd88b9101d37be50889f720d608e424e8645143a348450d839f0cce20443f785590432175c5db4de186de0dcc50947f386821fca6bdc9f5067e2dc2615cc7d196a323c2938c6e917b18fc2fb82730a1d0c4e13a8312839714140e5832a8c5314a431440f3917a294c2bc8c2a800b1e8c079800499a70204669440380ee100a6a6c5991679352e2fa85f70f91188e226862283b71a940ed4d1b864a42ca67ece290afa15ec52a4cc795e22bec5488af697db2fb4663899f0a522642663c52b0a6e2ec25f6c98f173214c45d34b6f8dbe1b5c79a417d817600dc0be4b6d8af60f447088a4c921f0dcc487404788ea011c2374b67813e19046e54b6184e617dc67e4b5984e6085a5a7c07308452d0e2708134912713844494b35895e0e9433547af84e617dc10b46ef8d66165437746798d3e1eba1adc78b0faa0d6c33c8ffc964b12bc33543b989ba150437887c9077212ca3f0c1510fc119ee1bf867a9643236401785f710690c762c7831c962b01f41534af98056006409d49878d7e2be2008c011003a04ea4bbc977130d1e362be818d09a216de3c685b68cf706342b9867a95f3147c19682d503bd296606388d914b12a6672f8a0e86430dfc1904a75844a08b40174a598d7e427c8284a1f89ba116a4e9ceb903d617924c4c34512f5261e58b833f135d1fc63f88b5c917b15dc2bf8a749177) (q (ReplayFast.packedGroup 6 0xcec4cd4aa39e76111c75f86c510521c2c411833b0d3a2bd455184cf1f5243842f882191e66206a551cbaf175a017c5514fa997962a9c02f8bc695eb111c79d833b068a37144c8899905d6133c57a4f3b86763ea479d4fed86e60dc44ff4fa99d7e1b14412833b088e04c47b3869d068a0dcc41c8e4d8ae6264a512c37306ce28924fcc37306e227e24a7ce4d129d3e06426827111913d9e1a28ee89dbf3e044fb440985ee102271bc6a31c6d24561f58914926b1a8c49a41d18a66074262fc69d18bd1ee602b87b884c715d4131487b90f6143a393c0510e4d19b63368f66910f01f44434193838e064a5efc03717bd1e261b387889bab15c48044b1d8c7e3fb20f3c54303cd26fe4df8ede875b01ec1d648a79612229a43fcfa910fd082e3e1820b00752ae66ea895903ba29ba4a7c94f143129162b98b1c9413012c072437994120de41b58a4494132ae41b68a0894770d9c51d4fff9ff614dc1b8836712c13fee1b8836715593fd61b88aca9fc70d144c6495386e60d9c4a94f3d86e20d9c55c4e6386e20dcc4a6853114012f8e5f185290a6e268a5f1c9a10a622f8a658c37306ce28da04bc641012e3cf2141c6410456371417c8bff01ca0274157828305592ffe3e1805905070b941414b79885e2a0602583e4948f02fc06382e894673eec1a94a0b948e2a045198b7914152f0e5758cb117862de45ff4d27818e398a436c86d1e86219257fcd270e9a0b7c57f4a678ada15e45334fc59f8a15f42b78a2a9f8b2e6c2b98a289d8b0dfc693473f9d8a15d439f4fbd867a2fb27d6cfad04011ac610086710d623ef2621c87318853efe19d8bec97330cec5cc4c138676304a3b9c69d0c16208c36286710d621dcc79d4fbd861e08646dc8767173d3eee1ed89e89f5f0cec1a289510af226527d6c6af0d620d144c84fa78ad623ec25984df13d13e461b7837115193e060808a889ebf0dbc5a24f4f86de4302583c36f160d29061b3837314812aee55d8a4706d6282a55dc36d06f22aea302c3451331104e20986049c5b2d5c2ba8b3298f32c8c2bd8b32988721f401483d4939f15bc716461f89aa166430f46298c52310c29b89ce982731e42998539131d2e665cc8c1317392e66299852d173134265e18533174930565998529168129c65d085291759297652e85750afa29c252ecc550af22972521ca43182a3422746ce8d142a15ec5094e8d8afa15fc58c4c179d1a305a7a4c5330a522cf25c7cb8f0afe28ba7a2c36d11fd320e630852919053ad65ad8533166d36261b78d8898e304140c24c17982e15fc52f46cf8a9a1b3c3e44b3b98e22cea620ccd50b8e0342610c5330a5a3102609c5291755101620283ca956f0dc41b38ab697e73084609857118912ed65da8b9e949f293c5f94e418ce21ac4356901b1d6a2e423b1ce410ec53ad675a8bc69d7f1ab475f4c79932a14dc5ce49bb9376165463c4bf397e6296a521cc1514b9281e5218a0706da2ada521c37906d6290a584c33b06822c2279ac37306e2281a72bce5716652f065e0853317413a7619d8bc093bb3a744ee4f2387c60f6c4394f21a06a2cbc2bd8b1e9e373c2411380cc9e2f38942ba8b049e1b1a5c17d82029e130c3c0968872953f0dc41b38a9e95130dbc1b88a889e030dbc1b88a869dfb0d14779c33b1dd7263c2be8950949f15f42bd8a4e9daf0e440d3c2f708da069c1af4d058afe3412769ced3170e15fc5144ed38afa15ec5134ebf8d5e1ac45d64eb186762e42649c5710aee324a61fcc3f055120fe19d883e94a73ac4529857114d53ac62bf857318493a7e2a084dd028e1f2274dc57f0ae62e2a74bc36706e22aea746c57d0af6294a743cb9b0ae22e1a740c341160139fe1b383711569397e1a28996976b15bc5da4e4786823b4a45dc8bb142a15e45974e4382a2438a71bc3771ffd1ede2bb90650f6d316617e8f6c93873d7c62c853913852d4659380a708562d42716c57b1849363606180cf099526261a089889ad315cc2bf8c229a9714fc8454d238a8e3e425f3cbe30a5a2f9a68ec49908e130fe71682aa987b03140f84109a0aa04224ecc9d91e9230f2502c37106e628124d8c959136202344b649bf9a3a30fc29889be9a3b14dc29489cc9a1315ec5284cdf8856390a168c36f05a1336e29c852d1399210682a884093bb277429989bc99a70f6c3fc4cc9868a277a4c2c3411309314e1a08b4097e715fc6094b3b9dd632421a1c4390686353251dc37314751d8e3b18c5296430e240684ab386e22aca4f4c13313d12a562c38a7f94ea12cc1ee87c894eb137c3e449fb86e627ea4bec97d12f614c4595497d8a5214dc4be48bb8afa22ea52cc12f10dd228636388a0943f150c03981e51c8d27a608f802e8577133c15d49d98a6214a44de467b86e619ea4b8c57d0ade299a4b7cd6d0f61252e1808d68928f0d144f4494186822cfa49ec341143524be0a98862925b0d045b1492386822d7a48fc107026d246621e9068922b0bdc096834f033220221adc36d070a35e42ca818d06b62112488c53d143d24361b58de49207027c2c581ba91d7165447548ff831a15cc47f47ad8c921eb247fd063128a4492472c583105d23867f28fc51f163dc47488fce91bb07643bdc08d1a390cce0c684d506661dea46dc18d20e5236634b845a91af1b7c15747fd816e190a22bc2e505ce) (ReplayFast.packedGroup 6 0x2da0f6c5cd03d90c562b48319062a3c422b4c5691f1528f675f8200946f2a0c6368c0b0f1a32a21b6c36d0c3d28c60158019026d28be38790b901d128b66478599195528ae34a83ca9453256c4cf8f47135d05066228141174d289e4f281411789097612e8ad2944b15f42b78a6c942703dc2654a0f861e012481349fd8bde2db24fccc4f0ae6297a4e7c9cf15c926566498c230ada30a24c6cd6914a125e64bc857112fd082e03984c3041525c64ca857f1489236646c857f0ae2280a46cc9fd0ae62afa3a8c7510afe15c451e475197b615cc51b47478e8e285c2b78a148e8f15f42b98b2c8e632fd42b78be88c0f25c4624857314b50a0e0a886bf05fa31d41b2823d0b86042c691405f8676017c3348a31050615cc5dc428380be0cec3038bc90d5619a4518837305061a740958ba3179e1d1c41c87050ab229e410c8f33130119a614181230c0f017c70641af8732199a0c4ce9b144e15c4515405f85060cec0c4805f02563f14543805f83120cec141805f035e3c1c71245f39b363a1a0d7c125153215fc05e8afc80bf062402f833b050606bc712857d11b22a620d7c1af06b32a642b98b02831319a419d82830d3a06245e385f30ca21d443cf835904ae0dec66a8b7c83130a0c334818906761cc430349818d3a3aa41004607a11e086423681230cf21a7483189450be20c3c17583ef144a139c361860687df28a45ba8b9b031a0fba398c7310cd12206362898110451cc619d873105051d461b88751154d1cc6091875113f119a687785f10312389402f833b05061a743988afd110215144c686790c160f343fd84c300e62c2421186ad0cd2396a4c6c05f0b0643bc19d8a0f15fe190404f8af519f1220674086af0a52080446c8a0e8e6343bc1e88cf915462c0a0c4c2830256017c141833b21de062457e833b0506017c0d78a0f0b02152c33c83cd1222130c4c680730417108c320849908dd062687781af141e152c34e8679079a244422d8e81099a2c0c2cc900e80bf017c19d8283031204ac39f418980be0cec1418f17160a15e40928a9880bf0cec34e87311102082c30588110312284c2998aa51782017c6844a1391020cec1058a2503130624398833b1102082c34e860b10462e1c41c87050f76086423686090cba2a845ba825d17212206398818906760a0c34e8751142628b45df85f10cf2289483184e70d8622046e24a2d85060cec0c487310ea2284c2998a25840219c43b34a138d3a2e7430b81231b3a19845148b7520462e6a3a8c1231b3a2892398cba50311082e3a889f883131cc45828e25145a1cc450981890676082c411883716111cc60c4833b160a1cc42968a2e8e6343bc0c4833b05062c1c33c8201079a1abc3988e80960f062419d820b10461b143578a2f817a3a02105c8030fde2c1c76f85f110661eec1e682190416283a516cbf70d5a2c220c4c33b0312188e7ca8b8c8313062434e833b05062e7c5168839104a28bc3118b8786760afc41b8bc68c47062419d8a2f0d3a0a0c5cf8a2d0c121c2c32e85f1211e19e410c830f05d62ebc361900b09ce2f046848623170d2ebe7208200945f0a0c0958188945b04ac1b98a2d144e28bc0e88a28973f0624543c12305051d460808a9e857f39dc5cf418986761a745d78a0f0c2e19840c48a9906822c1457e81d9150e02340d5418986761a745d78a0f0c12197430b8661050a2a641a08b0515fa43bc0ec908f0cf200f4581842b03123b8415f81f904461d4487d8bfb22b12ebe0d78b0515fa43bc0e88e24974b04ac1414ba18b1e3a925cac7ef0f7e2e3e2fe867509dd2e0e294835484c7133c1314b73810201f41564447879a111a57fca89003e3d3a398c54109ba1cc257ac4c30b712ace2538a649547192420b4a6f86ce2aca509cb050a663892500c37306e23fb42948a00933732442b98a6e932b284c2b88a16931f3d24595852d165d2636261854b0252049403984230226126483449818f7e244a4bdc499084525d6181827112a338741b248d983ca153c263c0731a81111e10c805885072bd419d8345132e0d1419d84c7131e0a0c4a88eeb06e6368c847884504320d044ba846d131a26640c8899c85070d1419d8283098e2fb442b8525088e3c6c00c8999175a194418782190f761fb47fb86530eb63db43b444c786760d144cb84c7176a25441b9844711b224441e68e4d0cf123664a883730d3a26547d781d9211e08642368993054a2632263c33b068a265c5da895106e6393419d8345088e266414189910a5a265429284c70cf2257c1e688d91b89234e1b7837112b920fe1b983711299131e263883e90ef0f4420b46b192f614cc4c04605925621dc3f4428386760a0c4cd405991a60162141c33b15fe0a0c551860510461fbc3588f3b1dfa24441e68833017a2e3a507c37306de283a57fc33b05061ac47d78f3a8d630dcc7b34605906e1812141c33b0506111c13486b110423fdc57f8b9517051ac609882f701b62ebc55383710d610a0e223813106761aac13488211fee36747d48fe306ce08042bd828316e52e565e8837f1c012e465d28fd517412dce5ca8b7303222e427d4cba5174206445ba4f3b84020d1435689988ddf2e745d086ef17352ed60988446975f036c5da41938f42064a084c109026d2aae1b3837115552eb63468f0d07f221ca551caa315eb)))) (q (q (ReplayFast.packedGroup 6 0x6940ad86c103da2334130884d0482017c43a42618a9216042598a330822032474142418d261f8c42641ed8d4e11340f68fbb017e07aa0f6c54908b61a3c349884d21221f8c0f68422834b152405e84dd122228cc1e68401017e1dac49d90bf15e607ac46686a90fc61da443641898bde2e42079c03f04a203cc01f822f0456089c186811f171a047c0f7838d13f60d6c4f4884d028e0f6c6778fa7033a06240ac85a7119a1da421c84451bca3f1c7978f4b1d5a3c4c42280dd006e417c130418987b612cc36f814707f2108c85f8d8d0d1209ec1e58ae70fad03ce21080f309ee13e4279811f0de614fc01f82270d4e062436483eb0dc227a41f586c9045e08ac353841b0d821a641e480b70c863b5c23880c30141062629f80f309ee13cc08f8525007e0d6c11589fb071a056c37981ef045e086435386c1031211242d3805f132243441d78a451e16331c1448240831333bc21b86e10ffa1a62079c30d007f0c3c08f86970d1a0be40798189007e16041a98a33017e03244dc81eb13a617ac2d683ff040500fe187846d026603cc19e815b03121a5c83781a5007e106412988d7096506960f7869720de0e3417c835b119a3c8c3b489531f4e169c21c8f4b22163ba40ec89e483130c3c17c869703120d4c51980bf018e10645c34189861e03cc0d286970d1a0be40c4433d8d1a1a5c5d6876b211506260f7906f08da27ec1c6840f0832107c85f8fa702b6169c0c485b5067a442c1a28438867b169c63f886b144e3c4a0c4c769075e0624298833d0a722eaa0d2c1ef0d2e41bc09980a908da0e341ad8bad129a06742d384390ed23cbc7a58ee5034a3ba21adc38d06b503ce18785490a7e13dc0ad80f303de11b41c686910de64234417863f00be0ebc76c842103aa43440b68e39145103ce21080f2848307bc55c8cad190a363c70240f38a7e056c27c8549061e0be409985ab017e030c84389e90a4a0be434a869708da102c12083cb04aa109416e80f28b571a9c18784f70a921bcc09980a108da27ec29f815b03de13e4292838d05f21a5434b840b170e031c06789e90b560f2c21280f305ba0954282870702da1f12383c3af03120de6224805e81e707bc1bc887301e61c1a3a8c2f7123e10c20c4c3af1f5a1d441be81888edf26744cc8a91132d1c861c08ed288931b1c39044459362272c4ac89a913aa34b430f423b819608ec52a444188823c440b38eaa888305ac0b98e8886b71dac06481ef0b520d6c0b68d6706fe1dbc477435b90ae218442c884f06b6217221bc38d086e11042248445034a0c8211dcbe1172e08ec613494d876e23323e2c94d08721f147d1416d960605b40b18e8896073bdc0b38e9890e70bdc43990a516052e4634f8ddc8f271e4c774491993d60cec4cb43dd8d8e0f7448c81da971b066c2184b8785d23de25b6c7bb0ab232fa199c9f312b627444ed89af13d626d41998972965b3aec3b34b078c0615641e88c32853b0a742114817902e2bea581c69513c621ca57fccc3211e32ea57ad08f207630c42ac83d118c92bae79b8d7d03092416482891d126e149c4924ae78bea278c27d84a507820eec6c68422957709ec252474398de2a146558743181929a6534800692772aec529903b1275205e61c8c6f150a32ec40b8c8e83db130c32181ec95cb26fc3114481a21a1adc2404aa1874244324abca4f182e2a44521478d9542256c4c989db133e27143c689ae92ab25542be856f12ad2b562a18bac95a3094421148d18d66234255fc7e311691ed63fb87b5108929a636381d5049e02aa505c5f5063240f432f49e3887a052a4efc9e513c636044ef44898bea1222493c425087a249c65a8c6f197630e465583d1188d249e4af827f124e1f943dac7ef0f7e1ed213fcc2704fe30624afcc5b185a32b44fe8cae8f6b188c3da855913d51ed63118559193e32b43da8c62903f11741348baf104620843f787bf1fee207c4af8a0706d61564602453593e231a429a8cae913f227c4fa4a0798c21e8464e481f8d56207a4cacc39197633044fe8c6e91b70f44637481f9b021e2c1a587a10cea17fc64c478b8dde31546bc8c4a8e9b270c4fa4623994a1e8463444d3a1c215644f64327936e1544052845d161a0c9c311437986f22a8478590d1103e134c333437984d20de44118a690f161d345e185791415207e5428c8f13ea2f646068cb511b632aa193cebf064e0d2c267881f15a925a657d8cc3181a32d45ec880718dd258634686971095257e5758ad104fe2b9a4a6c95f129a25844b5835b12d1188e5768ae904fe2b4a1bcca3d15760de46878a0681e703cc76c8623147e2e044ca4707957e2a8452284d30cd63edc4358d6689a720444098de50e0e321464f8bcd09a627aa55fc269147a20a455d8f55140d2a9e31e84a484533c2411480cc954b1a3434b85a90a451d265e28cb519661d24656442787d2109a551c69f054909fe2ca827e954339b47598a48950f29ec64f8c011e8a2f3251bcbd706f2351451b499193222f5a0bcc52302f2146252fc7091e1d210e42190cc919709dc4654a5b81060eec4f44a5188e22e5c065899e932332e45418c0b132232a2522c9f5145a359a4c9c9d10b32276a4c8c69f1e8911de2c384768b9b020c21e8c428ad326442cc899281a7034c8cd44a588ca143a169c2d304f50c6628784a50106) (q (ReplayFast.packedGroup 6 0x1a44379858d211900e60048039015200fc095805f13f6317c86883af05e2085201fc1270b9a1f6c01f8c43044e17d408842f1944a31442b98a60815300240548b7d0256293c4fd8c5f20c63fdc17883ef980232ec0c88cb685e30cec5e38d17179502a6004812b056202a2169c05f0d3e43441d78215a0c63fdc3ad821485633b4c19d8cfc8153002409589fb01520864130c69f0c361bd441c870520762e442ac866f0cee306c10082d3089902a601c80090d3e049c054812b13f60c3c17582f9033a20e4831870520b63fdc0bc826105622e3c169c4e707a20b4c3ff8eb118350b4e3558c1b0d762e5a158c9fb00e605e434f90631fee186c37a88390e0a16bc1c6815f07de136c35b879b0b1e123c3d88b8705620b4c15f8a79067631a2169cecd1e3e3a840e389a4857f1a7c2fd803d201613fc29d87cf0c6a1f7438a80691d2a071c2ae85a084c32ebc3118d17132905e634f88390e0a0ebc00580e50d5617bc4c08a7881cb0dfc1c08b74807f1b1c18781270d2e1a3434a80e4807300fc4fd80390432317c0bc805f17ca0ebc0d288390e0a1eec51b417982f2002401c822f044e173431e81110bea21f408b823b8102031c505421580be43446cf8bd2834b30045e68cb905e206920bcc039007e08640bc89fb18be2a1c52588390e0a40ec108c559183505e601f89fb02f2084419d82be8423292c5d74179807e00e40bc8a4b043227ec1088c5f20c63fdc41c87050ab23a74299878a8423292c6dc4179807e292c01c821913f62df462f88390e0a156400541118c7a052c169847c807300241878127042a084401f89fb071a00e40888be5075e05e44b4421180e63c6489180a104aa0614061821082f3317c3058845061e0be414090d103aa3dcc7d28ee7051e345c57b411180720ebc01f8be50012317c4fd8179047500e601f800918be01cc10a830f0d2a1a3417586910d2e049c4fd815f00be039452580a90222111401c8b9902f301cc18782f90d2a1a3434b81270fc6098462183f902f100e64fd861b0dea20e482d838d1ee23cb47718eab0072014403480d50e1e13cc50386ab22161e6c247864f080513ce22687c10f420f4419d8b8a889b0cec1f744458c66317c3058823106e002a10ac30f0012049c01f85250a8e085221bc8071971085610a83af17ca317c4fd823b90d62a8210ac6950d1a1a4434b89fb00be1aac0728a4b04010696600821515e1039635385cd0c7a2b5a01fc12b001300fc004846d045e1d42036c25111990026004803f034a37141158a0901ca28c462f804300da08ec4a98437135e267c4ad88ff13b510de714805f0c7e10dc7df89531de63be211dc009007e06941158a0901ca010c714806d146237141c68445075e13cc0ad844102da11342ed8443047513ce17d854302aa1102222c009007e06941158a0901ca010c714806d146237141c6805f0c7e10dc0ad84f908822df439084f3088913e600481a51b8a00fc1158a091462039403680431c52017c31f843702b61a441c685ab02da1c8427c45ab8bba175484644f98012069402f863f1b8a149401f822b141228c4072806d008638a421b8b7d088b1114005859313fa32c221bc6950d1a150c78683fb11c643320d2c437034a1da410c82bb85760ffe4fa89f1152227aa15dc33b0edd06960d2803f06723f120d2c03f086e08640d284f918be27ec1ff805f0c1621142da85ab074210d46468a83057631b22dac33917d916ae6478c6f05762a12298c3a10f350ffe01f8009071a10dc0d28219045e13e462f89fb04a20ffc0e783e91ce61104292841508f63be466388170c161e546e144f993f60c845be83af09e636e42b9857d1be113ce1c08bec834b00fc21b822f04320e340048543034a13cc128844089ef017c0ea90d11fca05ac78a44f398be27ec5be83af0016156432a8efd0c1110e627989f2886f00fc21b8955087113ce4d789f50c4e25ca21cc03f086e10e462f876913f61e3451e862917da31dc4df4439886e1da401f830f18be27ec0048543076e33942c789550c16211426d4437807e3fc4072806d086e010c504838d001210e40ad816d13f60ebc02f847b0e42111223dc4c30c7a4092222c3af1f7a28f221cc0e500da3fc42a183b7119a10de6d290211ef1107e6338725159910064b2896b0906259a1ffc3b702d90696507876b020a2eb40ac4009801208bc115803f04a2091c3a881a486b70d1466341a5843206943b4838d12320ffc3b7830d141e0d6c18a43ff8e9a2a441bcce9313e10d6e48c89fb0de61a9c292835b07fe15ac1bc8be487ff2e4477c85ef13e10d6e5258773136a27c44fe89c4834b07bc1868a0f03490a264d389a309062682004c03f01ca0c3c004806d0d2211b462f835b07fe254c144846d12a61bcc02f86ab0c7e42342b58c1304010ffe18782fb03de0554466435b807e0394187806d08da07bc2928551076e25842c7835b0ed2277c3aa899f08f6256a1adc46d03490cf63058839108a416c68b8622801301b4021846d071a1a3434b81ef076e002419e88cd0ed21e4c84589b6867b317c4fd81ef0a4a15444b0858f034a1da43aa828993e2267c5f28c7713e909862d49045019e2e1a0d2c38d02da03ce1a283ae807f00fc113822f01e607b41f581a483db213451941a581e600fc117822b044e09442a48219061a) (ReplayFast.packedGroup 6 0x1c2c5b68667050e048c3cc85511fc906965dd90d11fa642947d28fc90262050c27e81a50452333418781230a16086429287b4834b11842338ff90fee3f847738845000a0a446f2419f98da09745f541739aaa31aa070c0090006001c5dd8669075d02a61158bfe800f00240038131078a067c001838d07f2102c0548669075e43447f28123136d030e62e864b18c102a600c802b005a030a003c2030012001c3348003071a04c41d790d11fa63f6c0d283cd083210542088eaf1fca3f8407081730152466c38790b10762149c2818748834b19a486883af18be2e241c682291f923714187904712d222e40d242298d2e28aa101c3bb0012000c0038669075e04c421283a9071a43447e98fc90406371411581230d1a3dcc01e82291fca3c344db42298842106c2a88eaf1fc213f41f842038cd20ebc62f8b8912d206941698a6f1e7a20c48364007803200ac0168003001217d400380c388fa122436f863f04f6030c0528709159e06ea0fcc1310bea105466681230aa106e619e88eb1955001e00483bb00061bcc098843f084a1b1c1d4838d000e08ac091863f055a423422781b9055e094c3b084230a4a07e41d7899512be09fc2578fcd1f123dbc6fb8fe083f309a441188211fee05e40fc826910461efc35587a104060d5472f8c9d19322e045fa4203984a360461141f986761bba0bcc7bf16fa03942f387a106fe2f6a003c0090246001a079c6ab04d208044118e7f1ff6179c55540078012000c07983bb0262117400c8027071a001c5688423061e092c1758bad136e05e447040f3887e17d4015802d085236342658abb01ee297a003c009000e04c42a88525084a17d436386a7061e143410c80f3103e0c840e78926800f00240988551087e00ac0aa8aa48007002400184a1000e3c6c063865e836f048c5bb4007800600b466b838d0012067c00384a10d4e175c1fc840f0d820954186806a833f020c1e08f1a828730045e68af118c610dc656403b8c7a162c6b8803b016b3c6c2fa8079a14a278a001c0090006162c35386f308920752038cead1dca1cb478981671d59014e86680cf1575012e06180c50cbd000e00481230006371434a8697057e01c4004804b0832094c1e581d5202208a2025c6f30262371434b82fb0d1a080c4db815b050a0e3400383270822075431f908d036e06e44668769033d000e038800903aa000c20c8251061e002e34b869505f20f2c3f180cc8007002415f813118be01c43228327079a02d402583e5077a0efc20883a9001608641278247000626dc5bd82030d52304c5c4889f0a6a1e6c5488e7e800708641c680531f9e3f5c7ee8eab1f6a3e2c15a800309fa056c18a84410edd000e1d883f10f52000c38683b7062a08d2029cb7d075e3854301400b83aa0024098838d000e1a9c18782eb0d1a3c340aa8ad7136e014c25c807900163f3c7888fd71f423f747b88eab088212140fc8035198a0384200828907e21c9c387825902861bf2005cc5f16fa0ebc07286ff00161aac267872e864f108c24b8326857f00241e382bf1e350f1e06380c90cbd0afe038800903aa17d40988551082a3332038c009024601c20bccb7d075e03940bc86ab06aa2aaa038c07100123714348822b046e1bcc156863f03a90ab615681b9211901c600480831e3612743538071057e1b04353849d0012020c78d8071057e0c3c09883c7076e445428d43c78a2a1274212865f018607cc190c52504320e3421080f3103e05b41ff40f381e61da215fc3c90d8e0e5a038c00901063c6c0168321093a1a3415f8f0d00e20c9e6c6865e80e300240418f1b00320eec098842515a2108c0388253064d0c863178280857f445400481310aa21a3400480831e360f1c01581550a450ac6261847084c3130c1ec8ad080df01bc0f48184833b0dc41b98a0c80730b7c14d4009801200e41f5819d0811085616f8ce2833b00ac17b8b8c8153316c63784af183100e601c8dc50d2208ac00481270152067447285831372310c039854f09860f6421183f90415067601c822b050a0e34004815f060e01cc0ce805f075e08520cec009015201cc01c822b0256317c6e286950d1a0bac3488697050a0e3409386a70c7e1e140888c4304ae0674190844f04aa0b7453982b10446098415f83cd0776210c208847d094619146c38021039e11142018a4120ca0fba201ca7908061fd475d8d64888b301c3c48bd2857f113c1d4854f02be108c1e585c5046e361c4708445208e3f44516864b08990986111854f18be0e340af82610776210c208847d094619146c3819f057e14c20cfcee31fba3f5c0cf8eaa84470f041114261889e0ea42a785af071a057c21183cb094e171411b8d8711c20984222cfc31ed63e0c6fb8fc884c30e3415f8c5f088a3f44226848f07fa320c2f78260857f164c2948a3a84c31aac1c6826113020afa226ceaf1fa6140c245817c888b0cec53844038b2614c2190c2eb06422df4390837302f1044664a82a8815300240938039015219043c28c431b8a08ac142838d02be0c1c03983d90806017c0ea83af21a23dcc7e48eaf007a0442201c3d90d2a1a5c2e683cb04470fdc86640a9801200e41158285071a057c18380a900be0ebc0398215a1a207547b98eaf006a044603487110c3a088c3ae81f91f1e113c7d240a9801200e431f812b1b8a))) (q (ReplayFast.packedGroup 6 0xf720aac1d303ba29da0a4ccb9185e32dc5ea8c9e8283387413e410da09e3d4207fc05901f70f3453c40f387a2364452640a981521ce2072d0751599034e4118a051bde3cd2065c09f07b238a2054c2290de502961c8835e811f0b7c0d0406d87d627a2029c371040500ee026800900a5002e0f585ea801317dc003c23b016d000e035903d2121000600180090d4e000436483eb05ee11b478d8dc500161b041e4842f000e1cac0d882b10012000417b8dc508da001c39581b102460864001866900761b2435383eb1e36002c360842f07920edc7f5864304a21b2446685250ba6036c0658c2e800f000436482f70d4e00241f58f1b0006002c360842f079201ac2368feb023608bc10c81231b8a04c405b82290d321334003835f04ae09dc4288ad10a4a01b401d86ab03f209a44d988230e021c944b1896506aa25b2036cad10a4a10841db806d02d9001e7be8331014a001a036c3b706f60d840d880cb00da0d140658a510f9a3072036c3451fb23ca2005c00108da002400182f702460edc7f5821907d6150c71084310362002c334806d007501c61fc854304c100ee1ff8381133d002e1288219119a002c13b835f06f60aea005c85101a2093c07d400180060024000866900163c6c3be88e880170024000866900060ebc098802d071a048c01d815b00e202a400589eb036626d44e2857b05a5002e33490d103aa13dc210800a80e319a41d7838d21a207540ad8f150b5e068c140843909ee002c0b5814102c610742068f4d07421bb47f08fd3035a172c422847f1e623f9c3df80ff0a0e064a01dc009000219a400183af071a07548688019004e00b456a85431b8a3f94140843909ee05c41f48f4c80173c540b38eae80030024005813102360c3c11781231b8a000c000815900763c6c04187db07ca023a01dc1230d8204c41878c5f0432371436386a7085e0f2401d807101e62d2c66383710c2e418c30486871fee19541f780d30ab226fa069c5590c45023e0388219071a0944123808f088209741ff408f80e20e34292841b01a605b40da808e81a701c415d408f81962aac1a28b4b183a01dc60c40018012002c098830f0432048c1c680030b0a000478d807f00fa1dac3ed87e303761a4c34484270a8601c4047840f0881023e438886915222192038c3af0d5601c2000c009001604c408d830f0246371436380030d4e138c2fa86990d52150c1fc822900e2043456883bb0012000c363800b1b8a0c3c091811b021a13f411782190c320e342c2824f04a2091c000847d0dae17ac0aa81b5035a11043b780d3011d000627e858500960294072851b088200343b787090002034e607831707621e9c3d590410e3205240698e88821b161435383f301ca146c2e78a5f0b890396086879080e30ebc07287690a6e05e2005c00902460c3434a80090fc63c6c0f9863f0446000c114813118be08ac1c6807108421064129824b00163fa411b8259075e2d2c47085b5034909661c686ab1f7e05e447040718d2a00243f18f1b03e618fc11186a70d8e000c2c286e1045204c462f82fb045605641c68071075e2d2c0d284410b5605b20d2c3af036609ea038c63f050a056400c87e3071a068c3558fbf02f20964322847d06320eec21f844f04de0954470825f053e17240b681a500e10966355817920f507ce00480030d2a1f8c78d82290262317c17d822b02b20e3412c80f3075e2d2c0f984210832103c129824b11c226fc5f6816503420c5c1b882df20ae18347bf41f3801204c400186950fc63c6c114822b01e62d2c1d78c5f05f605641c681f30a4a0594220837104f7264c24041f38012000c11581310d2a1f8c78d822901e6002409880030d2a1f8c78d822916960fd475d876703e62a7a079cfbf01e60cec2f942598012000c34a87e31e3608a409882fb0456056400c82f9071a1614322804b014a05a412c84210832103c125800b1da21c240dd81cf04ba0ebc13d81650f2e068213dc315161a2aa212ecfbf071a03cc18a85f284b305a45c3823585ae0952115c0090246002400186950fc63c6c00c8ad484530f6431e843d0986412a0fcc6c510461fbc3018bf3137a37cc4e541798d8a05e441141f3867206ce1b389ae834b0cec2b4414d98de15bc65540078bea122423e814d1e1d000e001846d04a2093c00482f71b8a04041f58f1b000e2eec09181310d921a9c0d28551136e1b04217806b084636341c88361035a11620d2c00308da0fac17b80090262048c78d8dc5020217d40038bbb04a2093c1db821907f2138c0d2848903f20f2c2e3851b079a41140f98391119a11641bc874d18263edc77789ea834b1a9c17b86c9020217d427186990d520fe41db843f17ba146c292841b034a0dec0d941b99fea1e8484c41b383660aec1b8835a8367117462f82010372257a0d2c2f707d60d8462081b1035a03ea003c00300120bdc6e2810105ee1b2435386f306620d841af81b30c561b82001c0090006001c78d80810026008c0ca81b70dbe15ac2c58785063219a40098081071a43441d783e5127e317c0d2420386ce2af20d2cfc91f4a306c0cf86b307a22aac3cd41438cf232fa070c5ef0c1e12ec2ff4007800e0f640708007001200b40018bbb01524294334838d0262050c37990d112d238f47d28ab104060fe40d2420387421bb442288490fde) (q (ReplayFast.packedGroup 6 0x24e2055c03f00020bd406180ab0046349c12382e28157030c11782270432016c01f803b0262398c292884d13d2051c05540d39a4e1f8c0ab8d1881573eec292845b1f4e104c5c885ef19b63322038c69d017a23ec41c87050bfa219429c8932807f04ac01dc05b0a4a000417a86a7007602ac01f86bf00e21b241f5846d19a221041ea822f02120e24217806b02c60402038c00100b602ac01f803b05ea056c187812d0432089c069817113ba23f4038417180020bd402d803b015600fc0ad830f044e04b410c80d302e2270c1a2887100e105c6000805b007602ac17a815b061e086401f8227025a034c35f810d120e3a4c038c0711e3504365488b930a01034e7ff852501a623f45f9810b021a163c3a940d381a6273c0f9816782ce2a420adc03b01561a744fd80c30432056c303860b102221140ee415b93f606dc069d08f172217bc1a289ec807f00fc73481a4815700ec00082f5024602ac2368227028102ae00081270076075402d852505ea1a9c06986bf076a3d8c0a881171a4e41f40b0823d118600bc055806a81a7069c06485ad017e020c02d812301a614940ad85830986011c36b85e082b7000402d803b02e227ec69d815a834f016c01d812302e2034c4fd8525018608640ad8127024625bc0d380a109860f6468e8ad082b71a740ad820d15e9069e0938c4282e327ec34e8c830c0e182c408884504b205c42948c808303089c030416390a22b4201dc05b0a4a000417a86a70d8e00ec1f5846d0432089c1178181034a1afc55f810b0bea02dc78d81531ad639bc0b1904d07660cbc1fd86310c5a163c1bd85a9048a17148199123119a20fc4aa910a834b27640b28629042a26fa0b1c00100b60bd401d846d030208645078e6f04ae058c35f8247065d0606353800105ea016c363803b07d611b4113822f0432048c20485f5116a39bc12b81630c7a17340b6cbbb219a012c24b80a107b211c20b1ca010302181c0b1816d042a290a0c0c69d0c1620e430d88450e0a416c372818119062c1c0d941818e4a0604560841f15de421456d41818ab2355c570859915b1059e1cc8ce280771b1c02d800105ea1a9c01d803f0d7e030c10c8227045e2afc2f685f502ce001c78d8d27120e23f447c832b172208cc2808e9682cf1a9c000805b007600fc17a86c70186089c1178abf0bea17b434981670c7a0394004416793f60864000805b007e1afc292815b021a2e442c788fd125e1472086c69d0c16211408688f3068a26aa086c69d0c1621141a288f31aae26b2072c01502a60ecc44b838e819f192c840403f97c6059431489bf0322192c086403b8d8e000417a86a7024e030c113811700760ed455f8d27016d00ee08b80c3044e0864093812300b61494069803f00761b5c36f815b01ca129c2f080cf207a16b2067c5e10b5a033c251843f0eae122201dc2190a4a002401d8abb019e433424c8167094e2b420b3c0e502b728e41bf895681cb27ec34e860b108a20440ad8c8304b203920adc69d10721c142ac80e5160e319a072c69d0c1620441fe8ff307322b8c6e68ada81a71aac4fd869d14ae059c3b18c7d030224341bf88451a2e26ec886405b8002016c09882f501a611b410c8227028239bc0ac82570d561b1441187ef0e02069477c8a530e4a236206dc2f5034e08fc17140d380b600040618227045e039410c80d303f204c412580da81cb086409882f50d8e04ac08f81f901ca20d400480b70c7a02fc0638d2711f607ac174853d08b1039635586c510423fdc414870b10461fbc0ee8603019a15642f680e513d201e452988d902b626320eec9e704b2251a0dcc5490327096c6b6800a81cb22142b9892881b70d144ea857312b1033606685fe81a704ac02d40cd8caa20a40ee86c48187018400040b5821e08f4426405b80020bd4069830f044e0864096811b0d4e064c1f580cd00b6036c134882310521efc3858a0703723be411d8f51016a030a02dc0b70d561b1441188290f7e1c2c0728a0703723be45f9823b00b62eea072c7ef0bfe180c2ac8675079a03942b581f3089210f431e86f308de12fc86640e58f7e13b4072419380020bd4069830f0432048c0c98203000e08ac398826906fe094483d80b58ade326a003c2f5061e089c096811b016a18f43ed800700f2033212cc1910c963d4455a425190423fdc414870b02e23182125c6ab0d8a208c3f7834509a5064e0c98e7f1df108ee565856f15c108ae35586c521c2208c3f78559194215bc632420383f207cc4568bf283f3064c73f82010d5a279a0c9c1930cde1ab455b8b9083271b1410088230fde064a0f9cec70ade15ec61141dd8d5a1abc1a289cc832739fc2ac8ab681a7064c0ee846d043206dc06986ad1e6a3be2069c6c501a608020eec19313f63be40dbc34512a906d62f78610832700040c9846d043239bc12b86ab0d8a208c3f78701034a08040b1872502d906ce2ac8c66834b28142ac8f34832727ec34e819314ae28e40b1816d05be09a4762837f105220b46c087550e161be4521858f1fe60e9c25381cf001e151401f8ca114fa187c643419393f63be20bcd05308dd05c60b98f51155a0644566416d93f215f42b78a6a82c7058c2be8573158d05ae4bd846e816b162c0db80b482cf2f9c294853317dd058e4ff856f1405056e22a8ff282b30fac09989e90c7a) (ReplayFast.packedGroup 6 0x1a7430588230ee21b120a9c36f1a4105366858a1118b236220a4c34112f9050635786ad18a504de1a08e8c824f19247e5411f89ba150435f81512115045e34e86ab0f3503962088d4881c7106420a8c712051030e139887a8157219c23c40a9985e327c2158cb8811f023c536857114a9023e2bf8573184d01e626c879c80ef21442f54027804e30b2036c3d11ac501ae26a87fe80a716441be85b6807f0064071403b98f6315a015cc8d1966149c63640278a4e307200eca671335002e62d83d11859001e2c58b66800300fc00586a7000e1b241f582f7000231cc0308227045e009c35f88b5005604c400e8c5f016e007c66890d115e237ac6318c9f06f60dc42b7879a8057001c1f5800100c208bc11386a705ee1b2401388b502161afc01f802b0bf201ac03680bd146100ae00080610056009e003800118e60fac01f800b0d4e009c09181311e3602a400f8af1190a27ac6318c9f06e214ac2b78076804f001c0008061044e31cc17b8141000e00040058c7300c208bc113821905ee0fac01f863d02b2009c20485cd0bea05b2013cc5f033a247c1b2836104ae0dec1788cc702aa023c801400984ea2542003c00b004e001c0008061043231cc01d8c5f00a600240a6856f0155002641c8aff0e0a2db403c4007801200046398007007d01e66008cb715e201e465c40ab994a2ff45748ca900f30b7c14b403b82ae2faa013c1310013000463989fb05ea002c00481d521a200ec35f81cb00f205240618219004d01e6055803b801600240008c7313f600ec061821918be009e17880268077030c1138219007e04cc09585870016002486881d5000231cc01d86d700f2130c0dc4079a1a207544fd8f0b0b4e21ac73c802680770f7c2c3800b1ae207b437985a710d639f40ed40279072418c3828ff716da0fba004c00105ea00fc31e803b004e0024061822f1462039409b40098d8e0bd441a811f0266002201dc03f0c7a0004639800b0076054c08b812700121f8c03c8c4282a7317c4fd82f102a620e4831905b1fee2b946ab864b2102447201dc03f000231cc095811f0266060401d415795a6318c6378f3918d9054e54281a113ea074c3a140db8ae60a92055c0bd007f00fc0a9811b08da08bc11382f7024637141f58f1b02621b24353800101561afc45a8b7900d617d408080db071221442a18ad0815700fc0a9813108da002c17b8dc50432048c5a58c5f015605940d089bf06e20b7c801860904ae19541b2835f0ab2061c1bd8c9f217a3212055cb4b02aa0dc4055415598be05520a9c03f0002002c0988061043231cc0a941558c122cb432a8c690ab2318a0a9c05316960832069c28d15d900fe01f82f71b8a11b4113814101a600ac00040d3801600fc17b8dc508da06744a882570432054c0aa800b000200fc236815318be33f417b8dc5033a089c0a0895104ee095c117821907d6034c30583cd208e21140ab84090a9e25bc0b88b2107ee058a0abc91f02ae40dc1b0415598be33f406986090c2e411c32a86870ab2080a0a9c00b007e0bdc6e2846d033a254412b8227028233bc117821907d61b24353812b023e07b442680b71db207bc0a986990d52169c43581551b4244340ad8399200505c6236865b1afa2bac122832881a7317c0f58c2f14f60a64578403f81a600fc00082f5194e0ed411f838e807f000406986bf007e05c412380c282e3000417a8a0f065d0526350819f1bf900fe00080d305ea002c26e812b0a7e047c09981b30292244403083d5044e0fe401f8752829300040c08fba81a7000463989fb02e2030c0058cfd01a6052410c81f919fa069a0b8c00b01a6000463981b71e3a27ec09581330186089c19981490d3e07b40b841938b02064a0b8c86b1db2169c0f7815502e23b2c0ad808d138e270488641a793f6052434f81a6829334c40a440d381a6000463989fb001633f40618219041b317c3058609108a19541f7821103d5034e005800118e61a9c17a812b0266047c06980b7041a1aa478e89fb0186089c0f6886b1db2169c0f7815302aa3684765815b221a05c41bf808d17c10836363810f0d3208f41204203990a318c2898cac83f3062482341f391b630e20f5c6170c121a1c32a86010cea17bc2778c6883bb32246348527195d054e0f78152836f252444688f71132240447a89308367223443a88f7120224fc498857f03a62a8a0abc15713e9069e10681a58c021d3c2f78cbe82e305545318a7714da14bc6bb415b95be2ba45768fab1aed055e54281d3102d054e76c8973136a256c46e89e482130dcc1b38a4881572b0c57b8ad313fa2bc2005c00b18e60002038c0c5053901b62a38f0280b7163c6ad402b848e00aa01dc0d3007500ae11782270d8e0bd435386bf157e0cbc19585f502a6349c4314027876a3d8c0138d27047e00ac204838e807702dc03c802e804f049c36382f50d4e0ed47b18d27047a02dc45a400b80020bd401d80ab00b60184113800b00da009c04185f914d220d2036c227023e1afc17a86a713d201b452d8a690e3501b626e86bf0a4a0bd4353891109661b4c41a806b1b0600fe8098ad08017000402d8525007600fc0558061044e086426e811f026604c417a869d0d8e20d42f680090bea02dc36b86df0c7a01b405f84b313f60f34038893b13a6002c2c784a711121f4481d87b30c96))))) (q (q (q (ReplayFast.packedGroup 6 0xd044c7400380121624001864104ba0f7c0a38d7104fa001a001c009000600c2122c081162900c60928001032a1fcc4c28efb0bde1ab40c084af048a149429f86c5019a208c41482190e061c2c01886650c250916097858900020a4417f823d044a1ebc30986470532202c122829685331a2c34484b3042e0f3412b82b2852f00a417f823d13ad0a46669888285132d0c8374227909a1b3a004c001001202f40a0858700061a9434f86f31bb228440b187f3130a0d0c3258bf9205a16c40c041638c82161c1ef8d7100e61534259814702321a4c34b8a75113608f40b182551ca2372a004c001002a091c11682250432000c004853f09ba0a241d187f3130a1d4c113855885131bc43f08ca707f2351c437410f86823eca004c0150432000c000825f002a0864723908f0c26043c17e8008821f1a7c5c888390cee17bc3c089bb06162874589867b1699000e0008003024a0e8c3f98985021a0f3420c83e307b629643fc823d044a09543d782dd0c26191c6018a78821b04941a9868b0d1e1a4c34b84e109be04bc467810e8007000c05ac5490b02000405e83df20de38a41058892800702d42c08001002a059410c8225045a0434001825f82a636241ca8a90821b086435f8cdd0a221fcc08689848007086400183cd2075000e2a486a506a62b44345868f0d2e138400140b58002104426183530d161a3c349869709c2137c12f8125025e0e8c05a425f800200540b28219113603c45088b910bde3b52032c58503ca019209cc63d087a0f6482540958fb6000449587e90876025404f858b027206ea0a5c58b013633d204ac25f08ae09bc40c400d8c7a40cc23e814b012a003213fc43d005d09f60a3906f04fa04bc3e18273109909f608e889a84f7048408a825884ef3a148558b2e8077308401d426184d220a4385865910461fbc35585ef0ab229e47b28d810c96184430780e90ef21e8a09cc1070271097620a8dd284b32eec3998279005d094635885370a722cba122c3cd199d06e60dc8878841b072c5928b1880eb2cf45979085163d0186000833b06b21a7c67c88a70c960d04030406d80da1ffa030c05f0d56018403a879a83f728842be8b36838f161c2a68a7e814b09d405241b984f221fa0d3c4c30b060f7c12d854906a617ac161912308e1056659b8529168901861b9880e802b000400a8159002a01840cbc37306de286a0acc3411d9d01861a0869d0c1621144918b630c9601d468b4019847a329a00ac019002a05640308de082b30064030801506de0dcc4078d0b072a285c2158e2f1b11049e2cc8196822f1abc5c14015802a018400c401582ca0054046c34116462c9c045c64b0113045c03ac3991f9501b61848b90802b005403680011c8d01b600c8061002a00641a0806d1df201d42968b410a5a1a743058245168901d6361834106221a7450c8b5720c6416441c8705167a22ac2f78d630ab22d246a6836d09aa40342b2900b031607ec17983ac80db005400c806d02a21afc106869d10721c143058811002a3be41a08e570372069a036c01900c2005434e860b0fca0d141a08181129e25fc66c84af0fe5005600c80610029018e1e884ee802b059400a869d0c1621143558341014e354c0938b510ed900560b2869d10721c1400c8ef90a4a005412e82fd04c20d0436c8277079a0f6c6b185fd116e17b40ac87c8802b006409b825d002a094417e869d068a0d04036806304b22a3459980cf166d018e039869d0c361b8c305879509fa05443f08351039e2be4540837b074e06ac0d4811722160ae403a808b011202340e3848f0e3e018c54683d11d1509760b2825d04c21a7400c8ef90a4a0d0436c8277079a358c5a08a1d16260db45a6427780e61604259896f0d161a4c34b84df0fc61f2411e816304aa0584195426180321b1c34e860b0ff63be429285810d5626142f78d63079a12cc34586930d2e1fcc7ce810e84bb006409b825d00db1a744c4806d1309097613086970d2a3be4292825d0fc605447818e5300de127c2c780d1221608fc3bf426184ba329c851835084bb0d0434e860b108a09645998b3703222c4212cc69d1072416c03690851681094634e8341142a0f4403689ef2075005617e8b1d069e00540cd40198002017c12889f700322842128c00104a22c1442981d11c4a391c2dd854d04b109461a0800110a6341400085bb04a2152c12cccf916121a7430588110ff617bc6b18f650f960f3425383e7169d094600088531c4a04dc128424b8682092a128c0010d3a01b4584424b86762c02122c845102216cc7b242418c9642ba117c073000209541178b2284771a74490422f846617bc7cd422b9aae140c3e542278b1e3dd210ac2d504a908462fa89e2828f137c0a3420d89ba352a089c54b022507e634f8adc831f010c0c741ed8d3e1faa0edc6b51b2d074e07688868397069c593419789aa3752018c6c70c7e00c44dc8b251b6e0b7432282af010a02640cb842508fa047405b4019963a005400c81cb0d2a066c1a741cba0d6382422141b98bde3d9452684af165d06ce31f82750949069e5ad81d1166d068659183d11665067e6b68c8a83030d047dc417186822cca0b6c20106823c82093c127073210d20b2c34112e1058e11e8b5882b72a2c5938f531645056611e90b682af1b14411882110063fdc0a68ef882ab) (ReplayFast.packedGroup 6 0x358c4c240fb8682016c1a2806f021a0f7c4bc406f80b6060407d88910af207bc00189f700de0d044a7810b06820d144ae88910af227dc05e80151df633bc3bd40fb80b606040018341068a234c4bf856d01f6042e1288b0b130903ee001834100b60d140c0897f0ada234c0378ccf079a0f6c1f1811d0cf22284309406f80b6043c0c082691046000c1a0834512ba41d42b6897e80b7000402d808701f6042c004c1510a8a01bc004823f01a2168c1fd8e42821703ec001805b010e27dc1a082971df2395c0458eb481f7016c066c019011b054435f8547022a0484017810b07f2147a00cc2ff0031021e36c811e80b7000402d403f8986153c2c1816b08461b5c5b7849905921784238803f1ce5016e1a08073019a023400180fb0b06153c261805b02a630540f485ef02261fbc53c83cd09d205ac54686d7010e41da089c64b102205b47a88a8e80b7000c261854f0b060d041348823105220843f787bf0e163fdc0898137014e368c3dd8833079a05ac36b8b6f0bc2016c4f741378986153c2c1863d02d60f3453c873b1699044e1a08171151a3d4c69b40fb819a000c07d800706823e4459790ab1df103ee00383411a9a3a140a78754819b000c09289f7011a161c2a683df00e62a540a3906f02520bfc11e84cd0d261d940a080cd02c2028412a8219041203ec6e586d712a2044c30985f10f76423c3f68ef5126a28fa07dc63d0e660b6405540cd818a131414e408d8002023409b808d0006033407d834103d103ee1348823068207ec77c85e71fbd033604680cd00060d0463c85ef01f6054c32580ff09d22a3459590771ea2140c478881281ff192c53c880b0fda129c7fb84e514c903ee63c8269104620a43f7870b14f208342bd815a819b00040a08003000e0d040ac8f9106aa3f7a046c12b0006049400a821913ee1a7c0b2808d10722e443c086770bde0c2c54b8a1d00722da204ec0bd00290256040807d055502262c0822680eb182c1a08ef480b302741f08e28806310446b8400380b2022400180010062190404f807513121fcc4c280cd0302130c7149033012a0f3421288270c2503362ba8533106e208c41487ef07861c2c223855880eb19042c587e1022a04840d681e300ea00946b884110c0900c60008031143e26243f989851df615ec0454031800200c400087e1024206b40f1807511460d0406688b713fa229203ac54702a201d435f828301a2348c1c7832c819b22bc29988a480eb225c1fc898680b30224001800100b205044c487f3130a05241aa86c50bde033477d8823105208643f7870b01fd016603980890006000403a856b01f6190404f825d00b21df40f284c30196082c8198c710242053202cc141000e1b1441188290fde1c2c1a08e2d0342156453c857504320f3402c8b5a81f701d43658001028202240018159068231e407d86c5104620a43f786590e16156453c8219041a15ec593822f0c962032106cb19166e11543a540fb8a9e01cc0008153041a129c532858f1aae2a6c42283e70fde03ec211420d8efa01cc1208f5d05ca163c4288a6482db1fec422822a82b3001c0b6407580e6022403a854f0b0a1df40f28c710242056400083410282000c0f486c510461efc0fd835512262c6a0fdcb3701162cca0f4c153182a022e325808b03970e7c1ca8667209e345a03ac0010682050404480030d3e001c3628823105220943f7870b00ea06841e183cd1072072c7af826316b5072e49584a7073e19aa0d0cb37166615642238a7880eb050400386c510561b444108ff710521c2c41187bf039601d40d083551636410c59141a183962c641d2820c82b3190404f84c30196082c819814d8c0a2994026886f16c22aba04bc1a1012d02260a6825f000600040ac81a1131222443f989850afa192c1b98088834319043f081e900120924123823f047a0abc154807d013a458c0d0400980e6002463a87bd215209520acc14d09fa097c0018001012e26243f98985030214cc13040978c8200043f08d47187a055c1248247055e0aa404b903f0e6a2b220abc7e100e600243de885504a9054e1a08158829b00040a08003029a09241238153131222440a4857d1df2055c5db8a1082a70004001825f04fa053411985830282153c10583cd03f60a440a0869f068230542f78a791ac61fb40a9863b1f3505360008003029a262444887f3130a05242be8d81029f0e5477c414d8006097c13e84c30b0600040a0854f00e6082c1e683e107b2053412a814f03f71b1441187ef14f236241488200829f0b7400082910d3e0d0460a8a791ac61fbc7ac8152829b0f3400081410c821a7c10c804d0c06252c180814f0fda1c1434483291fee194c68181fb069e053441c829186821d1a0fdc37b0d3e284486390710a1e20e41a081fb1e86029a026c641044a013444d807d206509f600081410006001c36288211fee09f43f989850302410c130427d8002000c00381410d8a208c3f7827d04320a5c0398157052209245db829885230864000829704aa0b9414882fd069e06cc6be8e1885330a4414bc34111750a465088007040109f62ac8d8914ba36e212fc003026d06862a180d10e7a168c1fd87531b061a5c45a4137800204dc00a82190342005410c825e83432e4481d85ef06820682018c9891df607440c040098d7e00044a58cbc800f)) (q (ReplayFast.packedGroup 6 0x31a46378b39122e246c62289c70c96050c2ac8a79044208741e6809d00da01bc03c902d0f36135c26c84b10956167c1c190ac813b153c2b5820b1695008e001814d0046027401f40238282044c011869f07a207cc0678ac2829b05042be856f169600fc1e68ca514f21fbc4088149141a3d4c542414981fe32aa0a0cc6918de2ce40a48ad28227306c042410b8b06082c1e680848013287c00440cd8fde05b2042c69f10721c1482d8b8e80eb01d454e836b162d01d61ba83691579009e17e81e0800b00040018005004e00640468d74804f000c042800500ea0f340138001203a35d4495813d094e271c32583950c6d01d6000811e80df192c3d94005810a009c02d815f0002000c18880cd09fa00643f0808d039e30f45f281570466050403780750226042c0028b5d043e2bb2002c5ef07a60f3c000869f0216001410f821b118a0d1c4608a230f0e243c2b0818b16a5001641c871d0c2e1984506828d035619b468980050c29044e7bd810a80df00045b88d5900dd033602d80010006044c0a680cd16ba32bc63f84cf0d723fe4036c5ef00d9033608980cd0aea1a7c08740cd8aea000c34f8c8903ba03320a6c0030d3e316c6228c691ff23d0203cc5ef0d722e4401e821d06121ffc26b80788293087c0b341438fda1fbc7fb881101d501d60008b3915a631a410f85ef0ab21fb403a8b908227000c65a8c6f191e30ac2ba869f0199043e359864b0c1220543cd40eb8c96043a066c6b50b2e3cfc702408580b6000400180851aea04f453c87f50d0e033409b86cb06de03ac46f8b4681130dbc5ae408580b6009c0448113010a050600c808d012d02160018ea70109044e02d80030112000434f8ea71ef607aa044c0031ff101d662d8be50bc60334622402780b6000400181131f260dbc02d80890006044c60d81f3079a009c5c4807300321f842a3808d014630f40ab8a130386108c12383e7055e0a9c31f825721a21e946a28a9a804f000c0058b8902820f4401380748283000c34f8c19188a192c3db411380060004089811f027a29e43f7881106de0e7c5ae8b25165104f61b78b6a826f0dbc59c411f86de2dc2089c00300b62e240448113023e04dc00c87e1011a028c61e81570386091c33c8b95055e204431f90d1196636dc61b413780062e247538003171202160ee8084823f316c60c8c69095e3bba089c00317121a7c6b18cc0821f06bc68b40eb96ba339c59c40858d3e182441c865520b629e404240898006000480e805b17121a7c04481f31836002c07587e1039e042c08780cf0519043e34f85d912423c1461d40eba03a01d42f7901d0d3e20e43058b9120b6044c10f8ad30a262b7a044c05b0006000480e8b89004502162788c6880eb1a7c03a83d1095e2484622839b03b501d660c8c1d09060e6c7024071809605a202dc08500b604940b1405b80b6000c0428001024a35d4094808905fe089411e807101d601d41a940eb8d3e0f34047811e810b016c075854b152a006404240eb8006016c0948125000240740398089047a043c04780ea821f016c0018129011208f417f802d023204f40928001203a152c34f808f033e18240b082e90caa1d9464b8741058e0d4c10b83cd04320692075c001021e095202dc12500b6058c0018129023204f476c80011aea1a7c07590d120c63fdc43581371cde095c3d28cc31aae32fa09bced90d3e418c7fb90d1026d04f600c86f107f200ba09bc86b09d503ae2a68ed900e6000431f88b1026e137c1ed822308460f2c075843f02161d8446a4137823204a43e4889b10de2d8208fcd63028501d67c0807480e308945b0405b80b6049400089f700061534039906f07be02f40948f0b00e2043e10c810a81f3161c0bc847680e3137c426823d04aa1d940b080f900e1016e0018125000227dc76c869f0c2e1b44304870b0c16008c085805b003203ee37883f90f91016e43580fb00b5042e34f86090caa15640378b6a81f71a7c2fd821f16ba2ca45b58b71022607fa04ec3cd00471a7c0118d6315ed01d611e88c9218e1d9202dcaed158615dc61d8afb166a1702011c69f1d6e358c5b540038006016c00083a28007000c02d8013004a0004118802300ea027476180fb0a5222a450f813a81f7223c0098025046201f40408a470a9e2c3204ec77d002a02f43be8015010b01cc1ef803e80eb000402d890b00ea3b0c299805b0002242c03a8ec30aea0214454808b82a21afc06480c7010201fc09e85a9065a0c6a042c6af110101d602d890b0006004c0128231032a005403a8823011614b4042408b8d8a1abc042c0bd115101d600189f70d3e01d2037c69f1ccd016e000805b000601bc04580fb013a2624087889113ee1a7c1a0834512ba3be4292811f0c2e25fc33084d102160f34042861319961fca042c4c30b0618f4237847b084a02148068ba10355042e34f810a823f26244fb80151df60864400409d8b7a04d401482310139043e448857f0afa3bec05e898881f7000c04589f700b603ec77c814900b601bc001808b13ee03ec77c85250b02000c4fb869f10721c140878015028e0a241ef84c3008611ec6e586d70325043e10c8559130903ee1a2834100b6022c448857312fd022e02d80fb1312043c3f9808b1309043e1a283410ade25fa07dc0fb0006016c1a288d300de1a7c08683cd0217) (q (ReplayFast.packedGroup 6 0x64e1c290188083000c54c403380660102037c4df00dd018e2bd80628317000c584418180062bf20bcc0031a4905d62b78cf282e3000c10940ab9ae202aa079c57b01e5030e1f58c4080bb00d402e80c281af18e406b40af80062c12054c0010269011e1ef80bd0986152402380a9015e448c0ba416d83ca02320b5d0b500062e12004c0091551059e2a6808c819b0f442f78a79019a077a0b2c9430ca225220b1c6e10d0a0d7a004c0091799008e324858b0c82008a0b0c15f011b000404640a19b9602846eb80f8826b000c67c40438086041c0d881348133037c1328035096900ee04c82aa805700ec015415b80062e7419a8001165d056601b8c088083090c06a8040804717c404f85b9094e008a0abc003000238920aac15500060cd439f4155800209da0a9c0031a8105460018001114d053e3208867029618120a6c6b7070a23aa0a4c0a503c20b6448a414383aa0b5c22784a48283000c712413f8006214a09ec00321dd044e001824b1a862d1a086c49501a1042e61a8d57187103fe097884c80b7016c6518a2281f713542cc817680f7015c03d84852201030e15a8b7e81531b5c849407d80fa020c23a409780060182046c0030b75021e001805e80db000c4534059869e1a54835403f8ade2ef201cc6a306ee182200ec57119bd00663508e608013087c0008b0e800b125c32f40038002001400188b3068224fa002c001000a002401c80050006016400c801d0fc202344968b55032e12a407d81cf007e14cc11d401d800a016400c803900063a7c3f0808d003a248c5aa803f039e1ab4299834b0fce133418e4059821600e600180390f1e11cc6568b65185e15dc07f4039800a000c2288019011a000c002845100323a7c04b803880230d9c1b78b16800f32e4054881c800b000c086801100b200fc061878f000e044c3258005095238442948bf906e61d2c2c78ab312790016001878f022600fc2398c2f16ca15ec002405980221604001810d00721e3c0038125022604a41138225002a30bc5b28a7b1c6e01b201fd0ed18c5004600380030f1e030c04381130c963d8401f8cac800f043401c8003000e160c2a780c304160f341ef8059027a24f487680110a5234aa09ec47314f635d4631857d1abd001e086813d024a000c089800301861ae4043878f208621144238825027e001c362413f8f7e080a09ec039021a000c00e81630186044c04386b9027a24f40038373040104f653d8c6303b2149c28987bf0fca0fb464f4113924632da087c4972199030e4a08c84810f2d54656403f9bd630bc6428cb7095e165c2ef4039810e00e4004c009021900e601f810d0186000c4a084a90d5e00e409290ed0a52133c2bd834a8073030c00184a9002a086400180c3127a4184496869d007100fe0868073010e153c0618003098624b44a08f4f007e0f7c08790ed127a14a4267892303ca29940c2858f0c9604fa01fc073007d043e1e683df21da14a42be8154821b030c085c0031305011e261858304b6069c02385ac81d733046558c3919be330a004c019001216041dc40c3800603ac0618b6518c6000c65b8cbb000600142b78c9e81d703ac0018b65024a3722075c00316ca29ec0758473197603fe0028cb681d715cc64f4087810e03ac0018b54810f03ac0018f4f0d562fdc043834116c62cfc6758b5e81d7000c656800316ca03ac0018cbb00062bc41ba86a3196e37ac32580ff0032151c0468a7b0af240b46a8879a81ff000c6e440eb800611cc5b28af1197632141ba8f2500063d0465b40878006260c04390ec81871a843518b3080b3153c2c281e50c82027c2618059019638a481981bb022a1554017810308761c242fb80c30b5a081c63a405b99463caa011d0cf21122422002c36f021d000e00080050746000c0008005004635d480e836712ee036c02d8003000200146bd813d0c8e072a06dc2fd03c20d3c1c481b3019f17d40cc80b71136026484e40c5831a2d4a04ec18d1129022e3c18558810b10ec825406f887e0f6c85040478c7a031421d84bf008d01b6408884501d5008e0018001000a01b40118003000200146bd869f00de31342b7810e80f31ad42cc856f205901b6036807912220f3400280010a7a000c6bd806f0bde1acc3258a790fda3fdc31d8d171aae1f2c0da837b0b1e1dda03cc003000a0214000807900de1ae462685990d3e35ec325902c810b01b40028001000631342b9857111223bec1ef810c80f32d1c19f89d080db000c00080051af61a7c03690630c163fdc40880eb00df27c419f8b6a80db1fc42b68c4c80d7051c09787f880b736bc05340239bd22712002c02300020014001836f118d008e011800500060004463869f01e223dc177805b12621f8450f81cf01b6223202dc9430bde000446389250d72153c02d891d099e01b40f681f90ad620f474783cd0416240202dc6b90002231c0928931111a13542b9806c8047001400189430002231c07888f70116249449b82ef12621ae42b6806a800b00140118001000635d40f287e1000600040118005027a047c6ba858500b604dc80e854f01fe0f341e8820b2091008e037800100b6001403980090046153c001807902161a7c08980850c12418c0f9870b1fee03aa03cc54f0ad615bc6528b4b04160f340a482f080df000402d800500e6002401180030d3e) (ReplayFast.packedGroup 6 0x2fc06480c500fa00c4265407d8d0a2ecc00982450d4a1b6c353807c807b012c00986810d0a1a9436d86a7092a00f40408083048a2ecc27d85a900fb01f40da8015036d00f60258411004a101c01e80890122130c06080df00ce1c4437b80ad01be112c24a8093019a0e746c98d951a3e118c6cc8bdf09fa1692066ce231c4e34bc2318e2b117e2f7a060c01301810246048808881831f7c67440ad9b5a0e746c24091812200dc6c94091806e0e7471140898026106c203804b004a381c7058cf71c2e362c7018dab006e004c70381590e22188437b870f0df642c438981c101ba05bc02b83ab0d4a1a6c353844b098623b406081550bf602442148e0f090a01ec1d88433057a0b14293852901121e7a048c44b002634a404880331c6635ba01ec04b002602b42e78d8d089600f467b80d31a521d648af80e2807b012c01e83991b5900f60258411004a3e7c06f80670e221bdc05685cf1b1a112c2038093007a034c69a403d815a173c6c6844b009610440128f9f01be019c38886f70126034c0664025804a33fc01e8cec81a7034c89140e3815a004c3948165059e0952069c5cf015a027c22940cd8896106c02580130d4a1b6c35382af1a66338469e83ab01be019c388862107ae04446ac82df01a502ae34086db021e11f2025c2190d4e04d40a9804a80ef1a0436d844f0a1e4342034c08721a1012e25386a7026a0254036898b0ab100de35286a7012a05041e8813e804b00dc01a8db080271b6c0258013049e2dca009c6a70096004c01282310385013e73d8ddf01663962025c2490096073c071404b811a057c06680730492093c352804b00ee055407a8525082a106c00183910dba1b6c3538113012a0504036804f02220f4409f847908de03b4068849b015601a20a9c64b00d903d6025815280ef1b7436a854f00ed033604680730492093c353806d026a1a940a080950096044c00180f50dba1a0436d8ef10c9603340bc813f059a001432f846502d2127414f847481d30ebc71d40b98d4e04d2034c6851c6a34446ef8dbd075e00d40fb836100d21c5c3878d6121720b02055c86b02222cea038c6a721cd012e001824903c6038c074804b0722076a025c6810492078c07186db094a02ac0ee824f03861b7433e8683009601c42eb85e903660a7c1fd884b017206bc28c81830359076e0a882530492093c35381db02f337046f18d151c76058401a8a2f00d103a60f182530492093c0ea90d11b82378c68a8161006a01a43878ef1217203a471d40e38d0219f434286db05960b1c56282cd06560d7c1d790d11c7502ae046854703c607740a88253015603d40f840ab811a1a940aa86a71aea1b7436d8c7101c640fc055813f012a05e40a041dd849e070c2a181df03b9078e12781c304921b540e781e303ce005414981df2041078e35381bc839f1a0433e86850db60b2c0e741df85ce0b9439e41dd8dba1b54810807683b7192c09a41cf958a0cac02f41cb99e234043068d1483871b6c5b98a46837f0c0c75e41bd822204f20dac77d107501f62c184c300f9013e02788de827731c409d41afa25a06ea0d6c34d037905260a487b8835305240df41a7829247c20d0c1490abd06560a4875e8317052437e4181829244020bcc3d11d4d059e0b384f482cb059414782951bcd05966d4828b1b5500ae615864700550526001816502920d04000889c82cb0cec0a4c149066a0004462414d800e056a0a4c00311cd046617b81488223000c0888001028202bc299815500be0184046811907a206042c582691be6044c2a3818b0bde04d43798f85089104660008111028202bc2998155070d0446001807f00c103ae7ef8f991f21026e2c5863d209611e404d81aa818f06a43e99000818b020404180c70192401204ac13d02f22d9203fc125011901be0628b16800f02340758f8709ba04ac2398073029a02f429f806f00fe1b7c48881a5024a000c02f8d7502a202541fc907f084617b421682af20c608643298b91000e32ea04ac06f01d63e1c05e800300be137409581251aea11cc36f814d012a0464488853f034a04a43e4889b12ea0594088414d80de03ac7c386df09ba04ac488853f034a04a409280bd000605341fc847300be093c6ba8b7302221f241388164829b0b7403780eb09ba04ac488853f034a0494001814d094e11cc02f8d7507fa02a20a6c53f01d62d3a03fc7d70a422d3a037c0eb122214fc00181a100de01fc0419011032a01641268d3880df02f403781a70f9101be03980eb122214fc05e83f9116201bc0d08f8709ba04ac0d281250006108c21687610626284410c8473029a018409e414d82a206240a641a181d63e1c36f8129024a02f40018b73022222c413782730f920fe483f844f034201cc12a82e71115069e31f85f7035903ae08c80eb07b604a405e81a7116206bc3e441a78c7e009404080c71416069a0d7c0eb0c7e0f6c05e81ad84e6069a0b2c257029a264486887a481d704ac0928165017a0f3407541658232000c0b283db113505365e68cad193e05346004165879a02f402f8165120224fc4988417129106560ca8d468357020c13f41a78a1e3fbc27d41a58ad612cc0aa40f38bde03ca075c473002a05440478d7501d63a9c8318653000d068603985470845067e0cc8211016e18f443f83310a1d065e2b685952055)))) (q (q (ReplayFast.packedGroup 6 0x23ac831867120b23ff2028c0cf20d5013e3518da68097027c13a909d0626036c108822d05ca217c0524049839a06a2002c005063d011e0028d72805b02342c383df0a9a12cc266812b008e01fc0168031000602f450881bd1e16012c0248051009e2e1435e8bf080a328d435e8a62809f063419a8bb1178a16440ec80c680973c2c5088031015e288c58b8b0f168e01bc0294049805a011c0958003037a1f64016807f008e04ac1ef81bd012a3c2c50885870a9a12cc26682ef0ffe0542023c07f016a011a021c1b906620962016c58707be012402190151ae20474097802d00d603fc017804b013e040421e8139016e1012025c0490b0e0f7c0219015005a04bc08e84770356059a016c12f07be40542c38d71000600b40258dcb04f2067c0df404b813e06c40df8100808701241ef81250ba2130c098847b023a026c02181be80930f7c0248549008e0d4c0a386411c5225d4270804b031d012600180490c7a017c04680bd10d63c2c00183a10092190401883df0b0e1534094812b0966051c239805b099a185c83186cd1fee15940c38db510b5012605e803107be161c6b880491e1621ac046854d0252071c2598975099a03e421285630d9a04ac02d84730c2d012e09985871ae227a40128975014101260888022807b000409f4037800204f201ac649014d00ce25e8084806300040b8402b8c960542014c06100450096014819b037d008e0008094802f048c04640138046007a002c08d00e602e40098005002e095410c86a7012a01b41cc8a90800b00940d180050026384c67b801702c21b54353808d04aa019410c8095026a02bc0368111095e00d4019813f203a027c6944025800a004c67b80171b8e3d6c0b080250e1e432c35286a704aa012465e8d03020a35bc2358d4e802f00ac001844f002e004c36d82a9000a023436a86a7012a01c403080650221005e01580030062005a01ac6a502aa1a6c3538e6b0129005e22780130d021b6c0a1850f002d00c636d844f0d02050c287805e8057000c10386810d0a1b6c227865721664354287805f00ee03a2012c1612335005e8688e1f1b820a1c6ff400588361a0433e86db0d0600142498491092e1254260847d0a32021c43590d11cf50016015800500961b7433e86db0d06005c6dd8411080e39140188ddb05aa023401b84c51ae2043428c8024806300d40098e170a121c3c8588e5507561c4c06f80510cfa1a0c15a805d1d2206841888e7501fa1cdc7388519091605740c080bb028a357200bc407000a012c00986a50062005c4db890504aa009616a8025030a03dc0684025864a0d5a00bc0310096001410286810cfa1b6c341851f004a346c1928017041e143a00bc017000a012c00986a50db61a9c01e8d8d1426132c07782af011a0e2c080813a807b1044002804b00261b7436d8d71042a219a018c04b000a081400986810db6132401887350a1e01f410a810c80631324015800500261a0436d87350a1e02fc04380df21a2387a015c005080e00f410284070062104467f8d0d000a1b74340867d0d4a1b6c3418d1503960b540018037089e130c2628d710a1e043428c802a807b340468686810cfa1b6c3418491092e125425e8d0708fa344428c80870a062a4a018c6a700d900960098254800b00f40258031000a1b5433e804b00261b7434184070836130c07285190bca0094027808100ae36f470d8e59056e019c0e481c510a235846bf8f690e2d019e0098e1b01be019c38981a700f612347328e7b046e07540348df880af004c0e680571c0e38fc72280df056e122c28181488103004c701808101be02c202bc013039a015c70b8e5501be0adc24581a680af0734028801300ae019c38790b10c9a382c6d982b70166121c72e8e4f046e07546f680698c32026202bc0a30121013e0098cf719fe33ec6868d011a220adc02b848b0c9a0734879818101b2028c6704005807a013c6c6800500d233ec68886e91a2901a60258411004a101c20d8d8d000a01a4214809100ce1c3c8588081015a0b1405980371c9101a620386830cfa106c28c804b082200946c680050156020c06f80688107004c70d808710d5013e02580130db6013c15782a901de11a421480ab007a07540258013097a101c04185c3017e037c0608e1e809f112c36a803d00961b74342867f0db612f4044816306c243142628411080e106c012804f1196020a027c6830cfa146400986a5009e381c7058e171c36387c2468503175205f2027c0df00ce1c3c38890b10dee020405682b7016636f406f80931a7e013c21480ab0aad02ce0e6848f034d0226340803d097a1b6c04490cd0852117c0258013080e106c05980c9154e08d428740c98026431470f83991c7502ce01286810db6191428785050182032415c80b2819333fc6808ced1d2233c2059c09100ce1c3c38990b1010202cc72c8dcf091e0652059c051091a02cc0c581cd1bbd03060098e071c1636ac7488dc68123004c06f80d51a51022601e801303aa022404882cf050207d42088407010602fc06f8e071c16387c0bd8dc6817f07540258411080e106c012806980ce1c3c8588069015b397473a8e4b0c9a39ea048c1d50d4a129c00982db047e017c4b48151075e2342044c4bd098a012c01880d0810707540348d148103388c7138e310c9a38d2018c6dd0db6) (q (ReplayFast.packedGroup 6 0xe8400f842b0c9210d484d8ee0803f17c401b806300ae211c26a84ad00a500662f882850692006401b80651fee15bc0278052803319242158567212a3f047d88f970b3a166c00c82e103f9002e0068005001e000c778881906f600c402a842b1c5e0542002c07f001607841af825704da09c40028001011500160118005001a00c400f803d030e006c34f89e1009a15bc023404d8be21a7c1c987a5084a01e413587e8808f00340cc801b029e019200fc03d0be21a7c33884d1003e05cc85d865d10921bac2a9855b07260004040400b8016001201bc0791b3e018a019c3a10e461354036903900d50036002816d000a16140dd8005001a002e17b800a801b00141b282a1061e002e0198012800b00c4011869f008e002c0028275069e0d8c34a82f706f608e404180370c8a065a002c03d000a002c01b80550b2a10ac751815080170014023802300b200f4324800d009a10ac0378ee100d22014003905b001605d40ad400d807a192401185f10d3e16547c6805f00ae001c03284d1001a095c87b90c31eae018a006c59506c60d941bd82eb05fa1dd435b800c80bf3e3426a86b500fa2114401881b183e189202cc023008e1a7c13a834f06c600ac17b82fd06f6004c776836f032d011e02380538002004a023c0530de6011c0268067030e3bb40279059011a009c01e4053830e008c34f800300be004c029803d0be2001401e856d0b2a003435b82ed00b23e34324902f0e8a211402b87d5000e407c032405980aa10ac0bb805909a201b4003801e80a7017c009856d030e014c6df8645011d014e02f8013030e008c34f837b06de014a02fc003030e046402f856d0b2a00f40068f27108a1f5480f915b011a0182047cec9009d023621582a31ba230440a6806881170dbc009403b80762022002c6f30009018602b800700c9017e1f58641013e04b408d8edd0c0a12f426280c301a21cd41658818806b0184046805f06ea000c04582ed00c50086010809d006901e6324805480cf15b42b8804c802b04d400989f700b6418c7fb802b0029016635a80fa804f03c406d401d8d4201e2009c013026900560018d9f0091004e018801d0056005401e801308e6182c422802700a3345c0a84015802611cc3048031004619243b6842b002a017a00ec56f0ae2016402140158c821eb2009c0110026017c0188023003a0144021803d002a21da009c02300220144009803c803b017c011801d00a200f400a85f1000e019c0938030803b017c01884730ae2182c42281510c96007468b8027007901be215859901ad004e009807080b300b402f4051826a01c40378091011e1094028805881232114037802b1b3e036c024408f80621b2c3ea8dd100ce001c021817f030e3ae2013c37b06fe367c0258027009102163128663086901f62cb808480b701f40168003011e37ec02d408f80b615f46fa405b80021d1a014c05b0051023602f821f00c100fe19a8034807b000c01e83350002029a006c00d007d00ce006803280b7003402d4089801a2ef2004c00d0011021e006816a810b00340854011801a0042041c00d023d0206006813680170034005407d801a023a03dc00d021101de006819c80eb00341d74073801a4072038c00d1ae901be00688c680db0034647406b801a2ec2034c00d18fd019e0068b4680cb003460c4063801a2e5a030c00d1585017e0068b2880af003460e4055801a30e2026c00d1859012e0068b16809300345874043801a2ce201ec00d17ad00de0068cb4806b00345c24029801a2a72010c00d1469007e0068c6e8033003448b4015806a04d2007c35d218d00360118003011a01840918003001a0184088808d03ca153c0398c71024a04840ab800f007a045c00a8112801f130c065800f009a24aa007c1e50f86027c32084c30042032c8198605155e18bc45e400d812e0444007869d011a04940ab800d007a00641e8857b0caa17f441c867520b6018a006c08d000607942a7805f0b0a007c261863d0fb600840a5807300ae06146388517016e1f1c0d7800d0646108a00fc08d012e0444024801f001f000454489f700361aac088800300be003c362808d0a4a01cc0f2805718e2048400a80b70452010a007c00300be044401b89f71512006c7c886cb104600a431e808d098608a40a580310a9e0794007885f09a2099a014c7ef006e00a400183371e0100de00080368093000c00b8060806f01fc4fb402981d60b4200ac003002a049401440158d56005410c800109fa008c01e8141026a01b40258ce30c962a440e883d10a023bbc07382b501c23ddc02a847f009100560008015024a00c401b804b807a050403684d101e500fe5ec8bd71f1a2e5a019c307011a00cc0928140806702342a78033007e02343be80650096190404f8067097e09ac22b8ec080cf040c2aa4065860e008c09f83d10d3e15ec01881750d0e075a01fc307011a04940a08003075e0dbc019808d00460cd45c2803f03ca0c1c34f90631072251482d8895030e240c09f83d102ea00c202ec56f0061016e0018eda8067016c0468023060e0dbc00fc031024a050409081150efa1a7c268856f1072416c0318175027e0f3400f863d016e08a413d8033040a06e202dc307011a000c011869f00ea0ebc09a8125028200c42b7860b108a345c036405783ca131a029c56d0b2a) (ReplayFast.packedGroup 4 0x2c008830702820044183813500220c1c00680130d460cd400c856f011100668318ff703220542009c03f00230044005800100950046000804300ba012409a800d1392182c422802b03250016001801900263df4002801104ea18fc062801b176e30fc02280250422217c0178107069d006e00c80131dfe074a00cc01300223bc41894013800a004413a835f060a066c1b14011800600f40548019000e008c2f8869f000a016c000801300e237d401c9063107219747fb8011006600c200cc005003200040384019800602a4011803d0be21a7c002805b0c12418c30d865d1fee1b8c324862504ae00040098df51bf600641bd8363030e0e6c2df40198eb6054200bc0010085003e0058003001e0c1c4fb805b066a008c004818902a1004633b82eb0ce60212007c001000e272400a4007800e004448883cd004605440008073001d0046000800700e600b429f84dd00220f340d280af026a0544011807308e6182438580350c9636da008c02302a2003e753807f00b50036008800500e5002e0058371002e008c018800b00fe055c2b78de5102204d47a98150801700140008028800b00340cc8005001e002c01e80270c7e006c77883310075002e0068005001e0dec0188187004618640018eff07223bc425b82d510320e5c0058019000e))) (q (ReplayFast.packedGroup 2 0x2a007c07500410036016800b8152002c006836f0d46016c008800f000a186c19a86e7010d003e0088157001600341b786a3060e016c001833510721e040438089001e00ac00e8112802300340088003066a0022008c00d0d46002c1b7805b000a182c422800300ea0142006c01700021a8400a800b8006) (q (ReplayFast.packedGroup 1 0x4fc1cc80090535001e002807700b600c4011869f0016001c6e680010225001602980030046004402d8335000a01ec34f861b0dea003c018401180fe) (ReplayFast.packedGroup 0 0x2c03f8001000e0e04002800d00461a7c00180290082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37707 : (runProg 6 (evenMask 217) (s37707,get4 s37707 0) p37707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37707 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4928,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5575 u114 114) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2585 u54 54),Z6492,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4094,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z5051 u120 120),Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6725,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4548 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),Z5318,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,Z6002,Z2193,Z2193⟩,⟨Z3323,Z7211,Z3323,Z3323⟩⟩,⟨⟨(R u74 Z583 74),Z4792,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5427,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2386 126),Z6284,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,Z7582,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z4949 u120 120),Z884,Z884⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5726 u109 109) u114 114),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2738,Z6532,Z2738,Z2738⟩⟩,⟨⟨Z294,Z4270,Z294,Z294⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R (R Z5828 u109 109) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6797,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z477 74),Z4596,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1359,(R Z5367 u114 114),Z1359,Z1359⟩,⟨Z2240,Z6044,Z2240,Z2240⟩,⟨Z3378,Z7316,Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4816,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5468 u115 115),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2423,Z6337,Z2423,Z2423⟩,⟨Z3642,Z7656,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3880,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z969 u115 115),(R Z4973 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1918 u109 109),Z5757,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 Z2818 126),Z6604,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4305 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5263 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6912,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z503,(R (R Z4702 u115 115) u124 124),Z503,Z503⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5385 u115 115),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2272,Z6092,Z2272,Z2272⟩,⟨Z3451,Z7438,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4864,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5489 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2478 u64 64),Z6398,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3710,Z7722,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨Z1041,(R Z5019 u124 124),Z1041,Z1041⟩,⟨Z1953,(R (R Z5776 u114 114) u120 120),Z1953,Z1953⟩,⟨(R (R Z2877 u115 115) u127 127),Z6656,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4358 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1202 32),(R (R Z5286 u109 109) u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2119 121),Z5954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7003,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z551,Z4770,Z551,Z551⟩,⟨(R Z1496 u94 94),(R Z5404 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2313,Z6222,Z2313,Z2313⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨Z780,Z4885,Z780,Z780⟩,⟨(R u100 Z1751 100),(R Z5540 u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2501,Z6440,Z2501,Z2501⟩,⟨Z3754,Z7790,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4933,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),(R Z5581 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2630,Z6504,Z2630,Z2630⟩⟩,⟨⟨Z262,(R Z4112 u120 120),Z262,Z262⟩,⟨Z1078,Z5194,Z1078,Z1078⟩,⟨(R u7 Z1993 7),(R (R Z5809 u115 115) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6755,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4562,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u28 Z1290 28),(R Z5322 u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z3333,Z7232,Z3333,Z3333⟩⟩,⟨⟨Z600,(R Z4796 u120 120),Z600,Z600⟩,⟨Z1590,Z5455,Z1590,Z1590⟩,⟨(R u126 Z2393 126),Z6304,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,Z7600,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z4956,Z895,Z895⟩,⟨Z1876,(R Z5733 u115 115),Z1876,Z1876⟩,⟨(R (R Z2744 u54 54) u61 61),Z6576,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4280,Z298,Z298⟩,⟨(R Z1124 u94 94),(R Z5220 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,(R (R Z5833 u109 109) u124 124),Z2032,Z2032⟩,⟨Z3018,Z6850,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4632 u109 109) u115 115),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1388 u92 92),(R Z5371 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,Z6058,Z2245,Z2245⟩,⟨Z3386,Z7347,Z3386,Z3386⟩⟩,⟨⟨(R Z675 u10 10),(R Z4820 u114 114),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1659,(R Z5473 u109 109),Z1659,Z1659⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6354,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3649,Z7667,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3884,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4977 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1923 u109 109),(R (R Z5762 u109 109) u114 114),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u63 Z2827 63),Z6618,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4313,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),Z5886,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6940,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z515,(R Z4716 u124 124),Z515,Z515⟩,⟨Z1447,(R Z5390 u109 109),Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z6180,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3469,Z7457,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),Z4869,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5495 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,Z6408,Z2486,Z2486⟩,⟨Z3718,Z7775,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4032 u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1048,(R Z5032 u109 109),Z1048,Z1048⟩,⟨Z1963,(R (R Z5781 u115 115) u124 124),Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z6672,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5290 u109 109) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2147,Z5970,Z2147,Z2147⟩,⟨(R u63 Z3231 63),Z7016,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z555,(R Z4776 u109 109),Z555,Z555⟩,⟨(R u62 Z1507 62),(R (R Z5409 u115 115) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2320 u61 61),Z6240,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3522,Z7518,Z3522,Z3522⟩⟩,⟨⟨Z802,(R (R Z4891 u114 114) u120 120),Z802,Z802⟩,⟨Z1776,(R Z5545 u114 114),Z1776,Z1776⟩,⟨Z2505,Z6452,Z2505,Z2505⟩,⟨Z3762,Z7827,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4938,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5710,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2635 u52 52),Z6512,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z269,(R Z4221 u109 109),Z269,Z269⟩,⟨Z1084,(R Z5200 u109 109),Z1084,Z1084⟩,⟨(R u71 Z2007 71),(R (R Z5817 u109 109) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6760,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4570 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨Z3352,Z7261,Z3352,Z3352⟩⟩,⟨⟨Z620,Z4804,Z620,Z620⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5459 u115 115),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2402,Z6316,Z2402,Z2402⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z915 u114 114),Z4962,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,(R Z5743 u115 115),Z1893,Z1893⟩,⟨Z2764,Z6586,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R Z4290 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5227 u109 109),Z1129,Z1129⟩,⟨Z2046,(R Z5847 u120 120),Z2046,Z2046⟩,⟨(R u57 Z3022 57),Z6857,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z4644 u109 109) u124 124),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1392 u92 92),(R Z5376 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3425,Z7369,Z3425,Z3425⟩⟩,⟨⟨(R u74 Z683 74),(R Z4853 u114 114),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1672 1),(R Z5479 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z6370,Z2455,Z2455⟩,⟨Z3672,Z7677,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5007 u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1928,(R (R Z5766 u109 109) u124 124),Z1928,Z1928⟩,⟨(R u63 Z2836 63),Z6632,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4332,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),(R Z5274 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5902,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6955,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z529,Z4736,Z529,Z529⟩,⟨Z1458,(R (R Z5394 u109 109) u120 120),Z1458,Z1458⟩,⟨(R Z2291 u124 124),Z6192,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z768 32),(R Z4874 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1729,(R (R Z5500 u115 115) u120 120),Z1729,Z1729⟩,⟨Z2490,Z6424,Z2490,Z2490⟩,⟨Z3729,Z7779,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4040 u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1054,(R Z5037 u115 115),Z1054,Z1054⟩,⟨Z1972,(R (R Z5790 u109 109) u114 114),Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z6690,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4402 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5301 u114 114) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u10 10),Z5978,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7026,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4781 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5415 u120 120) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2356 62),Z6252,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3531,Z7535,Z3531,Z3531⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4896 u115 115) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1788 u36 36),(R Z5557 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2512 57),Z6470,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5715 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2719,Z6520,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4248 u124 124),Z290,Z290⟩,⟨(R Z1101 u54 54),Z5204,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2016 71),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),Z6784,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4582 u124 124),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u28 Z1349 28),Z5363,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4808 u115 115),Z631,Z631⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5464,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2413 63),Z6326,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z4969,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,(R (R Z5750 u120 120) u124 124),Z1898,Z1898⟩,⟨Z2770,Z6597,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z314 7),Z4297,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5231,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),(R (R Z5858 u114 114) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3032 57),Z6871,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4676 u114 114) u115 115),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5380 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2261,Z6080,Z2261,Z2261⟩,⟨Z3443,Z7405,Z3443,Z3443⟩⟩,⟨⟨(R u74 Z696 74),(R Z4860 u109 109),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1689 65),(R Z5484 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z6384,Z2465,Z2465⟩,⟨Z3691,Z7712,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3996,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,Z5014,Z1025,Z1025⟩,⟨(R Z1945 u54 54),(R Z5771 u120 120),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6642,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4344,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5279 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5926,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3202 126),Z6983,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z543,(R Z4745 u114 114),Z543,Z543⟩,⟨(R Z1469 u61 61),Z5399,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨Z3500,Z7478,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4880 u109 109) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1739 100),(R (R Z5506 u120 120) u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2497,Z6432,Z2497,Z2497⟩,⟨Z3738,Z7784,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R (R Z5042 u114 114) u115 115),Z1067,Z1067⟩,⟨Z1976,(R Z5797 u115 115),Z1976,Z1976⟩,⟨(R u57 Z2947 57),Z6705,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5308 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u74 Z2177 74),Z5988,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3319,Z7196,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z576 74),Z4788,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u62 Z1520 62),(R Z5423 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z6270,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,Z7561,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z4922,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1793 100),(R Z5562 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6482,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R Z4929 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1848 100),(R Z5577 u115 115),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6498,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4102 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5052 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1987 7),(R (R Z5804 u114 114) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6726,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4554,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5319 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨Z3325,Z7218,Z3325,Z3325⟩⟩,⟨⟨(R u74 Z585 74),(R Z4793 u114 114),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5428 u120 120),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,Z7597,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z4950 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1866 100),(R (R Z5727 u109 109) u115 115),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6570,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4272,Z295,Z295⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6812,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4614 u124 124),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1381,(R Z5368 u115 115),Z1381,Z1381⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨Z3382,Z7323,Z3382,Z3382⟩⟩,⟨⟨Z652,Z4817,Z652,Z652⟩,⟨(R u32 Z1620 32),Z5469,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2432,Z6340,Z2432,Z2432⟩,⟨Z3644,Z7657,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3881,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z997 84),(R Z4974 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u109 109),(R Z5758 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6612,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4306 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5266 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),(R (R Z5869 u120 120) u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u28 Z3081 28),Z6920,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z506,(R (R Z4704 u115 115) u124 124),Z506,Z506⟩,⟨(R u28 Z1410 28),Z5386,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),Z6100,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3454,Z7440,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),(R Z4865 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5491 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),Z6400,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3712,Z7769,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4026 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,(R Z5027 u124 124),Z1044,Z1044⟩,⟨Z1954,(R (R Z5777 u114 114) u124 124),Z1954,Z1954⟩,⟨Z2888,Z6660,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R Z4360 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R (R Z5287 u109 109) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),Z5956,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3228 63),Z7005,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u28 Z552 28),Z4773,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1497 u94 94),(R (R Z5405 u114 114) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2316 u61 61),Z6224,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3517,Z7508,Z3517,Z3517⟩⟩,⟨⟨Z795,(R Z4886 u120 120),Z795,Z795⟩,⟨(R u100 Z1753 100),Z5542,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2502,Z6446,Z2502,Z2502⟩,⟨Z3756,Z7791,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4934 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5582 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2631,Z6506,Z2631,Z2631⟩⟩,⟨⟨Z265,(R Z4114 u124 124),Z265,Z265⟩,⟨Z1079,Z5197,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5811 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6756,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4564,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1313 u10 10),Z5323,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2212,Z6012,Z2212,Z2212⟩,⟨Z3335,Z7242,Z3335,Z3335⟩⟩,⟨⟨Z606,(R Z4797 u124 124),Z606,Z606⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5456 u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2394 126),Z6306,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4958 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R Z5735 u120 120),Z1879,Z1879⟩,⟨Z2749,Z6578,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z302 7),Z4285,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z5224,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2033,(R (R (R Z5835 u109 109) u120 120) u124 124),Z2033,Z2033⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6852,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u74 Z482 74),(R Z4636 u109 109),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1389 u92 92),Z5373,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,Z6060,Z2246,Z2246⟩,⟨Z3388,Z7364,Z3388,Z3388⟩⟩,⟨⟨(R Z678 u10 10),(R Z4821 u115 115),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u1 Z1663 1),Z5474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6358,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3651,Z7673,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3885,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5002,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1924,(R (R Z5763 u109 109) u115 115),Z1924,Z1924⟩,⟨(R u63 Z2830 63),Z6626,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4316,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5271 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z5890,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3193 62),Z6943,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z518,(R (R Z4722 u120 120) u124 124),Z518,Z518⟩,⟨Z1449,(R (R Z5391 u109 109) u114 114),Z1449,Z1449⟩,⟨Z2281,Z6184,Z2281,Z2281⟩,⟨Z3470,Z7458,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R Z4870 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5496 u114 114) u120 120),Z1706,Z1706⟩,⟨Z2487,Z6416,Z2487,Z2487⟩,⟨Z3719,Z7776,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4034,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1049,(R (R Z5033 u109 109) u120 120),Z1049,Z1049⟩,⟨Z1965,(R Z5783 u120 120),Z1965,Z1965⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6676,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4390 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5295 u120 120),Z1235,Z1235⟩,⟨Z2157,Z5972,Z2157,Z2157⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7022,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),Z4777,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1509 62),(R (R Z5410 u115 115) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨Z3524,Z7531,Z3524,Z3524⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4892 u114 114) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1779,(R Z5549 u124 124),Z1779,Z1779⟩,⟨Z2506,Z6460,Z2506,Z2506⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4941,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),(R Z5711 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2636 u52 52),Z6514,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨Z270,(R Z4232 u114 114),Z270,Z270⟩,⟨Z1087,Z5201,Z1087,Z1087⟩,⟨(R u71 Z2010 71),(R (R Z5818 u109 109) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6761,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4572 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1344 28),(R Z5335 u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2224,Z6020,Z2224,Z2224⟩,⟨Z3353,Z7262,Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4805 u109 109),Z621,Z621⟩,⟨(R (R Z1605 u79 79) u127 127),Z5460,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2403,Z6318,Z2403,Z2403⟩,⟨Z3614,Z7619,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z4963 u120 120),Z917,Z917⟩,⟨Z1894,(R (R Z5744 u115 115) u120 120),Z1894,Z1894⟩,⟨Z2766,Z6588,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z306 7),(R Z4292 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5228,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),(R Z5848 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6858,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4652 u114 114),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1393,(R Z5377 u115 115),Z1393,Z1393⟩,⟨Z2254,Z6070,Z2254,Z2254⟩,⟨Z3427,Z7383,Z3427,Z3427⟩⟩,⟨⟨(R u74 Z685 74),(R Z4856 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1674 1),(R Z5481 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z6374,Z2459,Z2459⟩,⟨Z3677,Z7699,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5009 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R Z5768 u114 114),Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6636,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5275 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z5906,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z6965,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z535,Z4737,Z535,Z535⟩,⟨Z1459,(R (R Z5395 u109 109) u124 124),Z1459,Z1459⟩,⟨Z2296,Z6200,Z2296,Z2296⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩,⟨⟨(R u32 Z770 32),(R Z4876 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1732,(R (R Z5501 u115 115) u124 124),Z1732,Z1732⟩,⟨Z2491,Z6425,Z2491,Z2491⟩,⟨Z3733,Z7781,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4042 u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1056,Z5038,Z1056,Z1056⟩,⟨Z1973,(R (R Z5791 u109 109) u115 115),Z1973,Z1973⟩,⟨(R u57 Z2941 57),Z6692,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4406,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1256,(R Z5303 u115 115),Z1256,Z1256⟩,⟨(R u74 Z2166 74),Z5980,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7179,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4782 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5420,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2358 62),Z6260,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3534,Z7538,Z3534,Z3534⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4899 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1790 u36 36),(R Z5559 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2518 57),Z6472,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z871,(R Z4946 u114 114),Z871,Z871⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5717 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2731,Z6522,Z2731,Z2731⟩⟩,⟨⟨Z291,Z4254,Z291,Z291⟩,⟨(R Z1102 u54 54),(R Z5205 u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5824 u109 109) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6787,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z472 74),(R Z4583 u124 124),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u28 Z1351 28),Z5364,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4809,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5465 u109 109),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2415 63),Z6328,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3620,Z7637,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z4970,Z943,Z943⟩,⟨Z1900,Z5754,Z1900,Z1900⟩,⟨Z2771,Z6598,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z315 7),Z4298,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5232 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u36 36),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3033 57),Z6873,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4684 u114 114) u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5382 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2264 u36 36),Z6084,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3445,Z7417,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),Z4861,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5485 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6386,Z2472,Z2472⟩,⟨Z3696,Z7718,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,(R Z5015 u114 114),Z1028,Z1028⟩,⟨(R Z1948 u54 54),(R Z5772 u124 124),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6644,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4346 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5280 u115 115),Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z5930,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),Z6986,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4749 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1470 u61 61),(R Z5400 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2306,Z6216,Z2306,Z2306⟩,⟨Z3501,Z7483,Z3501,Z3501⟩⟩,⟨⟨Z776,(R (R Z4881 u109 109) u124 124),Z776,Z776⟩,⟨(R u100 Z1740 100),(R Z5534 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2498,Z6434,Z2498,Z2498⟩,⟨Z3739,Z7786,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4064,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5045 u114 114) u124 124),Z1070,Z1070⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),Z6706,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z386,(R Z4524 u109 109),Z386,Z386⟩,⟨(R u121 Z1271 121),(R (R Z5310 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨Z3320,Z7198,Z3320,Z3320⟩⟩,⟨⟨Z577,Z4789,Z577,Z577⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z6272,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3559,Z7563,Z3559,Z3559⟩⟩,⟨⟨(R u1 Z819 1),Z4923,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1796 100),(R (R Z5563 u109 109) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2570,Z6484,Z2570,Z2570⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4931 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1849 100),(R (R Z5578 u115 115) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z4104 u115 115),Z247,Z247⟩,⟨Z1076,(R (R Z5054 u120 120) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6749,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4556,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1280 121),Z5320,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6005,Z2198,Z2198⟩,⟨Z3326,Z7221,Z3326,Z3326⟩⟩,⟨⟨(R Z597 u92 92),(R Z4794 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1566 63),(R Z5429 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2390 126),Z6294,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,Z7598,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z4952,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R (R Z5729 u109 109) u120 120),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6572,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4276,Z296,Z296⟩,⟨Z1118,Z5215,Z1118,Z1118⟩,⟨Z2024,(R (R (R Z5830 u109 109) u115 115) u124 124),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6823,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4616 u124 124),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1384,Z5369,Z1384,Z1384⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4818 u109 109),Z654,Z654⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5470 u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6348,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3645,Z7659,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z4975,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1921 u109 109),(R Z5759 u124 124),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2825,Z6614,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4307 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5268,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z5874,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6923,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4709 u120 120),Z512,Z512⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5387 u120 120),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2275,Z6172,Z2275,Z2275⟩,⟨Z3456,Z7455,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R Z4866 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5492 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,Z6404,Z2482,Z2482⟩,⟨Z3713,Z7772,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4028 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1046,(R Z5029 u109 109),Z1046,Z1046⟩,⟨Z1957,(R Z5779 u115 115),Z1957,Z1957⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6662,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4362 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R Z5288 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2125 121),Z5964,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3229 63),Z7006,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z553,Z4774,Z553,Z553⟩,⟨(R Z1498 u94 94),(R (R Z5406 u114 114) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2318 u61 61),Z6232,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩,⟨⟨Z797,(R Z4887 u124 124),Z797,Z797⟩,⟨(R Z1763 u114 114),(R Z5543 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2503,Z6448,Z2503,Z2503⟩,⟨Z3759,Z7793,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4935 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),(R (R Z5584 u120 120) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z6508,Z2632,Z2632⟩⟩,⟨⟨Z267,(R Z4116 u124 124),Z267,Z267⟩,⟨Z1081,Z5198,Z1081,Z1081⟩,⟨(R u7 Z1996 7),(R Z5812 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6757,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4566 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1322 74),(R Z5324 u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨Z3341,Z7258,Z3341,Z3341⟩⟩,⟨⟨Z609,Z4799,Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5457,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2396 u109 109),Z6308,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4959,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,(R Z5736 u124 124),Z1885,Z1885⟩,⟨Z2752,Z6580,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z303 7),Z4286,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1127 u94 94),Z5225,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,(R (R Z5841 u114 114) u124 124),Z2038,Z2038⟩,⟨(R u57 Z3020 57),Z6853,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4640 u109 109) u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1390 u92 92),(R Z5374 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2248,Z6065,Z2248,Z2248⟩,⟨Z3390,Z7366,Z3390,Z3390⟩⟩,⟨⟨(R u74 Z679 74),(R Z4823 u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u1 Z1666 1),(R Z5476 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6366,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3661,Z7674,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5005,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R Z5764 u109 109),Z1925,Z1925⟩,⟨Z2831,Z6628,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z329 71),Z4328,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5272 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5894,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z6950,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,Z4734,Z519,Z519⟩,⟨Z1450,(R (R Z5392 u109 109) u115 115),Z1450,Z1450⟩,⟨(R u100 Z2283 100),Z6188,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3471,Z7460,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R Z4871 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5497 u114 114) u124 124),Z1712,Z1712⟩,⟨Z2488,Z6420,Z2488,Z2488⟩,⟨Z3722,Z7777,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4036,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1051,(R (R Z5034 u109 109) u124 124),Z1051,Z1051⟩,⟨Z1966,(R Z5784 u124 124),Z1966,Z1966⟩,⟨(R u57 Z2933 57),Z6680,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4392 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z5296 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u10 10),Z5974,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7023,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4778 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1510 62),(R Z5412 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2351 62),Z6248,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3527,Z7533,Z3527,Z3527⟩⟩,⟨⟨(R Z806 u79 79),(R Z4894 u115 115),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1782,(R Z5551 u109 109),Z1782,Z1782⟩,⟨Z2507,Z6466,Z2507,Z2507⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5712 u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2637 u52 52),Z6516,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z288,Z4240,Z288,Z288⟩,⟨Z1088,(R Z5202 u114 114),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5819 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4578 u120 120),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u28 Z1346 28),Z5336,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2225,Z6026,Z2225,Z2225⟩,⟨Z3355,Z7264,Z3355,Z3355⟩⟩,⟨⟨Z623,Z4806,Z623,Z623⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5461 u120 120),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u63 Z2404 63),Z6322,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3615,Z7620,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z4964 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R (R Z5745 u115 115) u124 124),Z1895,Z1895⟩,⟨Z2767,Z6590,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z308 7),(R Z4294 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5229 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),(R (R Z5850 u120 120) u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6863,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u74 Z487 74),(R Z4666 u124 124),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5378,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨Z3428,Z7384,Z3428,Z3428⟩⟩,⟨⟨(R u74 Z689 74),(R Z4857 u124 124),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1677 1),(R (R Z5482 u109 109) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2461,Z6376,Z2461,Z2461⟩,⟨Z3689,Z7701,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5010 u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1935,(R Z5769 u115 115),Z1935,Z1935⟩,⟨Z2848,Z6638,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4340 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5277 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),Z6976,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4741,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1461,(R Z5397 u114 114),Z1461,Z1461⟩,⟨Z2297,Z6208,Z2297,Z2297⟩,⟨Z3491,Z7475,Z3491,Z3491⟩⟩,⟨⟨Z771,(R (R Z4877 u109 109) u114 114),Z771,Z771⟩,⟨(R Z1734 u36 36),(R Z5503 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2493,Z6426,Z2493,Z2493⟩,⟨Z3735,Z7782,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4044 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5039 u120 120),Z1058,Z1058⟩,⟨Z1974,(R (R Z5794 u109 109) u124 124),Z1974,Z1974⟩,⟨(R u57 Z2945 57),Z6698,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4408,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R (R Z5304 u115 115) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u74 Z2171 74),Z5984,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3317,Z7182,Z3317,Z3317⟩⟩,⟨⟨(R u74 Z573 74),Z4784,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u62 Z1518 62),Z5421,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2360 62),Z6264,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,Z7553,Z3545,Z3545⟩⟩,⟨⟨Z811,(R (R Z4901 u120 120) u124 124),Z811,Z811⟩,⟨Z1791,(R (R Z5560 u109 109) u114 114),Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z6476,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4947 u115 115),Z873,Z873⟩,⟨(R u100 Z1862 100),(R Z5723 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2732,Z6524,Z2732,Z2732⟩⟩,⟨⟨Z292,Z4255,Z292,Z292⟩,⟨Z1103,(R Z5206 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R (R Z5825 u109 109) u114 114) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6789,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4584 u124 124),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1352,(R Z5365 u109 109),Z1352,Z1352⟩,⟨Z2238,Z6041,Z2238,Z2238⟩,⟨Z3373,Z7301,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4810 u120 120),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u32 Z1614 32),Z5466,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u63 Z2417 63),Z6332,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3632,Z7639,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R Z4971 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,(R Z5755 u114 114),Z1903,Z1903⟩,⟨(R u126 Z2806 126),Z6600,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4299,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5233 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),(R (R Z5863 u115 115) u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3034 57),Z6909,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4686 u114 114) u124 124),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u28 Z1404 28),Z5383,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,Z6086,Z2269,Z2269⟩,⟨Z3446,Z7420,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4862 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5486 u109 109) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),Z6390,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3707,Z7719,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4020 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5016 u115 115),Z1032,Z1032⟩,⟨(R Z1949 u54 54),(R (R Z5774 u114 114) u115 115),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6650,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4350 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5281,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5942,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z6987,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4768,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1487,(R Z5401 u124 124),Z1487,Z1487⟩,⟨Z2308,Z6218,Z2308,Z2308⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩,⟨⟨(R u32 Z777 32),(R Z4883 u114 114),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,(R Z5537 u115 115),Z1743,Z1743⟩,⟨Z2499,Z6436,Z2499,Z2499⟩,⟨Z3750,Z7787,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5047 u115 115),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z5799 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6708,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4528,Z387,Z387⟩,⟨(R u121 Z1274 121),Z5316,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨Z3321,Z7199,Z3321,Z3321⟩⟩,⟨⟨Z579,Z4790,Z579,Z579⟩,⟨(R u32 Z1554 32),(R Z5425 u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2367 62),Z6276,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3560,Z7572,Z3560,Z3560⟩⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u115 115),(R (R Z5564 u109 109) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6489,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4932 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5579 u115 115) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2629,Z6502,Z2629,Z2629⟩⟩,⟨⟨Z259,(R Z4110 u120 120),Z259,Z259⟩,⟨Z1077,Z5193,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5807 u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6751,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4560 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1288,(R Z5321 u114 114),Z1288,Z1288⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨Z3328,Z7223,Z3328,Z3328⟩⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨(R u63 Z1569 63),Z5454,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),Z6300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3582,Z7599,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z4955,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,(R (R Z5730 u109 109) u124 124),Z1873,Z1873⟩,⟨(R (R Z2743 u54 54) u61 61),Z6574,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4278,Z297,Z297⟩,⟨(R Z1123 u94 94),(R Z5216 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R (R Z5832 u109 109) u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6833,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4624 u109 109),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1386,(R Z5370 u120 120),Z1386,Z1386⟩,⟨Z2243,Z6056,Z2243,Z2243⟩,⟨Z3385,Z7337,Z3385,Z3385⟩⟩,⟨⟨Z661,Z4819,Z661,Z661⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5471 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6352,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4976 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1922 u109 109),(R Z5761 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2826,Z6616,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R Z4308 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5269 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z5878,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6926,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,(R Z4714 u124 124),Z514,Z514⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5388 u124 124),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u100 Z2277 100),Z6176,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3458,Z7456,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R Z4868 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5494 u114 114) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6406,Z2485,Z2485⟩,⟨Z3715,Z7773,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4030 u115 115),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1047,(R (R Z5030 u109 109) u114 114),Z1047,Z1047⟩,⟨Z1960,(R (R Z5780 u115 115) u120 120),Z1960,Z1960⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6664,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4363 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R Z5289 u109 109) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2138,Z5968,Z2138,Z2138⟩,⟨(R u63 Z3230 63),Z7008,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u28 Z554 28),Z4775,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5408 u115 115),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2319 u61 61),Z6236,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3521,Z7516,Z3521,Z3521⟩⟩,⟨⟨Z799,(R (R Z4889 u114 114) u115 115),Z799,Z799⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨Z2504,Z6450,Z2504,Z2504⟩,⟨Z3760,Z7795,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4937,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5709 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2634 u52 52),Z6510,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z268,Z4192,Z268,Z268⟩,⟨Z1082,Z5199,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6758,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4568 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5325 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2220,Z6016,Z2220,Z2220⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4803,Z615,Z615⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5458 u114 114),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2401,Z6313,Z2401,Z2401⟩,⟨Z3596,Z7604,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R Z4960 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,(R (R Z5741 u114 114) u124 124),Z1888,Z1888⟩,⟨Z2761,Z6584,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),Z4288,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5226,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R (R Z5845 u115 115) u124 124),Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z6855,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4642 u109 109) u124 124),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1391 u92 92),Z5375,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,Z6066,Z2249,Z2249⟩,⟨Z3422,Z7367,Z3422,Z3422⟩⟩,⟨⟨Z680,(R Z4824 u124 124),Z680,Z680⟩,⟨(R u1 Z1668 1),(R Z5478 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3663,Z7675,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5006 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1926,(R (R Z5765 u109 109) u120 120),Z1926,Z1926⟩,⟨(R u63 Z2834 63),Z6630,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),Z6953,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z522,Z4735,Z522,Z522⟩,⟨Z1455,(R Z5393 u109 109),Z1455,Z1455⟩,⟨(R u100 Z2286 100),Z6190,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3472,Z7462,Z3472,Z3472⟩⟩,⟨⟨Z758,(R Z4873 u120 120),Z758,Z758⟩,⟨Z1720,(R Z5499 u115 115),Z1720,Z1720⟩,⟨Z2489,Z6422,Z2489,Z2489⟩,⟨Z3725,Z7778,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4038 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1053,(R Z5036 u114 114),Z1053,Z1053⟩,⟨Z1971,(R (R Z5786 u120 120) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z6688,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4396,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5298 u114 114) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u10 10),Z5976,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7024,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z564,Z4780,Z564,Z564⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5413 u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u62 Z2354 62),Z6250,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,Z7534,Z3528,Z3528⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4895 u115 115) u120 120),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1787 u36 36),Z5552,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),Z6468,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z4944 u109 109),Z859,Z859⟩,⟨(R u100 Z1859 100),(R Z5714 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2638 u52 52),Z6518,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z289,(R Z4246 u124 124),Z289,Z289⟩,⟨(R Z1098 u54 54),(R Z5203 u115 115),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z5821 u109 109) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6773,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4581 u124 124),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u28 Z1347 28),(R Z5338 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z6028,Z2233,Z2233⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4807 u114 114),Z625,Z625⟩,⟨(R u32 Z1608 32),(R Z5462 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u63 Z2407 63),Z6324,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3617,Z7622,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4968,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5748 u124 124),Z1897,Z1897⟩,⟨Z2769,Z6592,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z311 7),(R Z4296 u115 115),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1137 7),(R Z5230 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2054,Z2054⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6869,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4668 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u28 Z1398 28),(R Z5379 u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,Z6076,Z2258,Z2258⟩,⟨Z3441,Z7385,Z3441,Z3441⟩⟩,⟨⟨(R u74 Z691 74),Z4859,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u1 Z1678 1),(R (R Z5483 u109 109) u115 115),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2463,Z6380,Z2463,Z2463⟩,⟨Z3690,Z7706,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5013 u109 109),Z1023,Z1023⟩,⟨Z1937,Z5770,Z1937,Z1937⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6640,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z5918,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),Z6978,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4743 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1464,(R Z5398 u115 115),Z1464,Z1464⟩,⟨Z2299,Z6210,Z2299,Z2299⟩,⟨Z3498,Z7476,Z3498,Z3498⟩⟩,⟨⟨Z773,(R Z4879 u109 109),Z773,Z773⟩,⟨(R Z1735 u36 36),(R Z5504 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2495,Z6428,Z2495,Z2495⟩,⟨Z3737,Z7783,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4058,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z5040 u124 124),Z1064,Z1064⟩,⟨Z1975,(R Z5796 u114 114),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6700,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4416 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R (R Z5305 u115 115) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u74 Z2175 74),Z5986,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3318,Z7193,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z574 74),Z4785,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u62 Z1519 62),Z5422,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2362 62),Z6268,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3546,Z7557,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z4921,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1792 100),(R (R Z5561 u109 109) u115 115),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2551 121),Z6480,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4948,Z882,Z882⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5725 u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2735,Z6530,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4256,Z293,Z293⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6790,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z476 74),Z4594,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1358,Z5366,Z1358,Z1358⟩,⟨Z2239,Z6042,Z2239,Z2239⟩,⟨Z3375,Z7311,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u109 109),(R Z4811 u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5467 u114 114),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u63 Z2420 63),Z6336,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3633,Z7654,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4972,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z5756 u115 115),Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z6602,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4300,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5260 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R (R Z5864 u115 115) u124 124),Z2058,Z2058⟩,⟨(R u121 Z3060 121),Z6911,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,(R (R Z4688 u114 114) u124 124),Z493,Z493⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5384 u114 114),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2270 100),Z6090,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3447,Z7428,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R Z4863 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5488 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2477 u64 64),Z6392,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3708,Z7720,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R Z5018 u120 120),Z1038,Z1038⟩,⟨Z1951,(R Z5775 u114 114),Z1951,Z1951⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6652,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4356,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1197 32),(R Z5283 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2117 121),Z5950,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6988,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,Z4769,Z546,Z546⟩,⟨(R Z1495 u94 94),(R (R Z5403 u114 114) u115 115),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,Z6220,Z2310,Z2310⟩,⟨Z3505,Z7497,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z778 32),(R Z4884 u115 115),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1749 100),Z5538,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2500,Z6438,Z2500,Z2500⟩,⟨Z3752,Z7788,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R (R Z5048 u115 115) u120 120),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R Z5800 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6723,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4546 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5317,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2190,Z5998,Z2190,Z2190⟩,⟨Z3322,Z7209,Z3322,Z3322⟩⟩,⟨⟨Z581,(R Z4791 u109 109),Z581,Z581⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5426 u115 115),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2368 62),Z6282,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3564,Z7579,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),Z4927,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1845 100),(R Z5569 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6490,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37707 ok37707)
