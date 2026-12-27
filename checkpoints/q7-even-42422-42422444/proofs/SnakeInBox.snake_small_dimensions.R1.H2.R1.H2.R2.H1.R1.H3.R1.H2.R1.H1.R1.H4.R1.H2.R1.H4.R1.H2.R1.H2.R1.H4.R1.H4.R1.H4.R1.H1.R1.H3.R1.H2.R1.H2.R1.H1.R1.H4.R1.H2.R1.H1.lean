import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39629 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359063) (lf 7453250307880231714852) (lf 548869)) (node (lf 1026919682631049348) (lf 819749696221659180) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023109831) (lf 918844282260521032) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764496) (lf 1130522265135022122) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155211) (lf 94565113888779) (lf 909823886718599216) (lf 1155211)) (node (lf 1062944631225090188) (lf 864790092957876276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 9150548947436481200212) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 6124949611188743929864) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 954873081494143048) (lf 5570256915) (lf 5570256915)) (node (lf 34638441930775) (lf 7896125297933001785398) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107603027) (lf 1035951068054077536) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7305766411889671651336) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361549) (lf 123154631475296) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299327646) (lf 9150503897146556252218) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 5973385289) (lf 1130522263121756172) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 7231862349700968775702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3424613) (lf 7305793448880598712356) (lf 1335435)) (node (lf 3288653833) (lf 864785694911365164) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852041) (lf 1008916274136957000) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603336999258325028) (lf 1130534360165761072) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 837769590141796359) (lf 891820483057057848) (lf 95118293049477)) (node (lf 16040468655) (lf 963869284760207412) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898083468) (lf 1117009263874359380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040706222) (lf 8191029983444245594120) (lf 16040706222) (lf 16040706222))) (node (node (lf 98966516678788) (lf 954875280517398604) (lf 98966516678788) (lf 98966516678788)) (node (lf 1107986125593821334) (lf 8265105215404137693238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14295916741) (lf 1117019159479009382) (lf 14295916741) (lf 14295916741)) (node (lf 69826438225983) (lf 8781623031379431981064) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 7517061131) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1008908578629353530) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454570708) (lf 1130534358420930582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178801) (lf 8781415873493153955862) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8781442903887011250214) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1008900880974168108) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 109959619362888) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400242012121219142) (lf 1130511271360757822) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 999917870841004088) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 98964503134260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893198023) (lf 9150611998930776129622) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 6272640657369000624136) (lf 2007267) (lf 2007267))) (node (node (lf 963870385950048390) (lf 116557561593940) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120705081) (lf 9150611981338590085174) (lf 8120705081) (lf 8120705081)) (node (lf 119311441748167) (lf 1103478674856214536) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675))) (node (node (lf 123158188507280) (lf 7527046286976412385308) (lf 123158188507280) (lf 123158188507280)) (node (lf 112713432342723) (lf 900825486107148352) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008927826794610844) (lf 1130496975964553252) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309887) (lf 7674728322658879438870) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7969876236634862157862) (lf 1122313)) (node (lf 1351106279510458380) (lf 1116987274044571692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504023753) (lf 1130522267014070342) (lf 15504023753) (lf 15504023753))) (node (node (lf 3288473609) (lf 102263910383674) (lf 8191291226307494019142) (lf 3288473609)) (node (lf 12550856883) (lf 7822284278442500816950) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 123153758814298) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 792708304966385672) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 7516930059) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 8412580091001303466042) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798001593970114710) (lf 1103512759717183496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 1071933684510556172) (lf 3293455) (lf 3293455))) (node (node (lf 3557138469) (lf 1035913683316555804) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 9150593972437638709312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160269340830) (lf 137999849816102) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293515) (lf 792718200571035674) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 792723698129174564) (lf 548899)) (node (lf 100617059360931) (lf 819749698637578284) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466157489772093574) (lf 7896161336625625464904) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913024067) (lf 138000520904752) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 94566456066059) (lf 1071953475719856176) (lf 1155085)) (node (lf 3288719399) (lf 9150503893848021368884) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1117009263874228308) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 7231754255613330292744) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1728659) (lf 1008916276754251848) (lf 1728659) (lf 1728659)) (node (lf 65425170161703) (lf 918834386655871030) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916739) (lf 1117015860944175200) (lf 14295916739) (lf 14295916739)) (node (lf 16712130777) (lf 7453367386077380771848) (lf 16712130777) (lf 16712130777))) (node (node (lf 14832345229) (lf 1117018061242564708) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 9150539925943575281722) (lf 1581121) (lf 1581121)) (node (lf 8120901705) (lf 1130493676490096662) (lf 8120901705) (lf 8120901705)) (node (lf 3408169) (lf 6272640665065582018582) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3359079) (lf 8781541981979301953572) (lf 1597603)) (node (lf 3825508361) (lf 900814491930394668) (lf 3825508361) (lf 3825508361)) (node (lf 119310502125765) (lf 1008916274808094792) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789605) (lf 138001863180344) (lf 15369789605) (lf 15369789605))) (node (node (lf 6346382602072256233604) (lf 900819985864507403) (lf 999906875724562488) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1008905279691817012) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 1008923970718351446) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 693629113164054536) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519223940) (lf 1026932874555457612) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 3825655861) (lf 963870384271835190) (lf 3825655861) (lf 3825655861)) (node (lf 14832804037) (lf 1117019159881777254) (lf 14832804037) (lf 14832804037)) (node (lf 1040449) (lf 675616913677795340) (lf 1040449) (lf 1040449))) (node (node (lf 14966579351) (lf 8456585227) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1026922978078392378) (lf 14161633475) (lf 14161633475)) (node (lf 52232909905947) (lf 1130500273828397082) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424565) (lf 891795194289520662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3391859) (lf 909818389160460326) (lf 1351813)) (node (lf 102816082649251) (lf 1008900882047959084) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399305) (lf 7896161338824648720460) (lf 14027399305) (lf 14027399305)) (node (lf 15504007335) (lf 1130522266477199422) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695883) (lf 900822184887795723) (lf 7969885257028256448574) (lf 1695883)) (node (lf 105564995961004) (lf 7822257256844736544822) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 1035945570495938646) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 5972877321) (lf 1008923970718318603) (lf 5972877321) (lf 5972877321)) (node (lf 1414164371814629418) (lf 1035927978309894198) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804250415303) (lf 1103486371437723656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 7231889365801174908940) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 954868681635692608) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701911) (lf 137999715598372) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195205) (lf 8191246163922941165590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899086345) (lf 900805696709787676) (lf 8191327237512327004198) (lf 4899086345)) (node (lf 97318390292621) (lf 8412535051706494795828) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263389532298) (lf 1035940071998275660) (lf 113263389532298) (lf 113263389532298)) (node (lf 16644882660) (lf 1130517869235929162) (lf 16644882660) (lf 16644882660))) (node (node (lf 1187981) (lf 1116994971498381370) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 8486367065097252634678) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 126451354222682) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 7674638242969750470664) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 9060728922) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 864793391492759610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499043) (lf 85770363551772) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1026926276613275712) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 936833390257569818) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 855774093315080228) (lf 1204357)) (node (lf 1035923583015338118) (lf 837764094731173932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 1103490772168654896) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 963869282075574283) (lf 7969930285327948841008) (lf 42334217805837)) (node (lf 4228243499) (lf 954862084565925940) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 9150593983432754987092) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 8781280757807751200776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 954863182601158710) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1035953266137808996) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 7674737322161552801800) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 126452897808486) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 9150548933142830039098) (lf 12953567408) (lf 12953567408)) (node (lf 123709622509769) (lf 134700241190934) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260715) (lf 7231871356900223533078) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 8781650068370359042084) (lf 2483101701)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1026930673317609544) (lf 14027399367) (lf 14027399367)) (node (lf 15906676901) (lf 134704133701688) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 100061598367755) (lf 972886377069330488) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1026919678603984948) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 117656200626262) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 738665109437841416) (lf 974931) (lf 974931))) (node (node (lf 3691241495) (lf 112159515082828) (lf 3691241495) (lf 3691241495)) (node (lf 8120639543) (lf 100064014581814) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 136347898544240) (lf 48934106587159) (lf 48934106587159)) (node (lf 925793) (lf 7969669056758351577100) (lf 925793) (lf 925793))) (node (node (lf 15101075615) (lf 136348770959472) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 1035930177333149754) (lf 46734412161093) (lf 46734412161093)) (node (lf 1558297154224209946) (lf 1130512368456482842) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 999881586957025302) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3375481) (lf 1071947978161717286) (lf 73735)) (node (lf 837764100167843978) (lf 1026915280557473836) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50032947060803) (lf 8265105227498765598796) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781959) (lf 1130514570298343492) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433759) (lf 963872580610506763) (lf 8191246189211708604484) (lf 1433759)) (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1117010363386036310) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403))) (node (node (lf 1261056277933637640) (lf 117655261069323) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015911211163) (lf 1116992771199991862) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 1103490769484300296) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7969759128750899150860) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 900805693421453340) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 963875881829974080) (lf 112713432342661) (lf 112713432342661)) (node (lf 105784551419033653416149022) (lf 1130514568150859812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211591) (lf 8191291199919214952470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900799099506311300) (lf 85769423388683) (lf 882798990016839722) (lf 900799099506311300)) (node (lf 130303739125901) (lf 837768494254080052) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 1117004865827897420) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 1130522267685158992) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 105562176880704) (lf 11879456905) (lf 11879456905)) (node (lf 169328549208114) (lf 864791192469504054) (lf 169328549208114) (lf 169328549208114)) (node (lf 1008921229322191048) (lf 136347495825498) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800631) (lf 855758700152291336) (lf 8523800631) (lf 8523800631))) (node (node (lf 837756402579759242) (lf 123154362925152) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405495) (lf 8486403096093294919738) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288983) (lf 1130500272888872972) (lf 6510288983) (lf 6510288983)) (node (lf 3490073) (lf 693636809745448982) (lf 3490073) (lf 3490073))) (node (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 105560633327680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 1130534359494672422) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244369) (lf 6272640672762163413028) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 936838887815708708) (lf 1204359)) (node (lf 3288653861) (lf 837764097147093036) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 963880278534307912) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1130517867491098672) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 98963563118603) (lf 936853181466918968) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 8265105214304626065460) (lf 7449600047) (lf 7449600047)) (node (lf 8117504253868195217548) (lf 1035944469642133588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361574202983892762670) (lf 7010438362724686807048) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12147990661) (lf 109960491827272) (lf 12147990661) (lf 12147990661)) (node (lf 135801968320663) (lf 954863184077553718) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922882998340) (lf 1117018059967430756) (lf 186922882998340) (lf 186922882998340)) (node (lf 137455329968348) (lf 7969930263337716285448) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302683) (lf 126452897923174) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 102261695660090) (lf 5033746499) (lf 5033746499)) (node (lf 136904298930389) (lf 1130512368188047382) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440941) (lf 8781397859094644441110) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 8781415882289246978086) (lf 4630814725)) (node (lf 58827831894059) (lf 963864884297777196) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512009) (lf 1035937872975020104) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 134705073340472) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 999910174259494968) (lf 81605370723245044590002182)) (node (lf 7583703085) (lf 1035926878798266420) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7674584199774221926408) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 116554273030155) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 1008906379606097974) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 1130493675550572552) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 15101075601) (lf 9329164400) (lf 15101075601) (lf 15101075601)) (node (lf 55531042021381) (lf 102263038017594) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304989) (lf 1130525562596212762) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3539321) (lf 8191210143922015158310) (lf 1122439)) (node (lf 26941055131661) (lf 1035922480751755308) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 963882478899740748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 1130525565414785092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 102263910252602) (lf 7674755370644922777670) (lf 1187857)) (node (lf 12282405043) (lf 9150422830154240180278) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 1035951066443415642) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 765686707202113544) (lf 1728691) (lf 1728691))) (node (node (lf 50029725442067) (lf 117657073336406) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 7527136375461634375738) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8191327264458147414166) (lf 1103500665089097736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 855760899175546892) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 105561572720704) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025162959) (lf 1130496976098770982) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 6493992588950267789338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 837764092583575559) (lf 1071950177184972842) (lf 106507)) (node (lf 130303739076749) (lf 8265006135112823734324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104516) (lf 8265105231896812109908) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545428901930) (lf 1130534362850115672) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027202705) (lf 105561572507659) (lf 14027202705) (lf 14027202705)) (node (lf 12148170917) (lf 900819988549009462) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322158224) (lf 9150612004428334268512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 936823494652919816) (lf 16712130791) (lf 16712130791))) (node (node (lf 19059154970) (lf 1117015860944044043) (lf 19059154970) (lf 19059154970)) (node (lf 106115691372703) (lf 918836584605384762) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287332425) (lf 1130511268005314572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083))) (node (node (lf 1026919682631049378) (lf 810742499382820908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497987) (lf 105561572900928) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101321425) (lf 1130511270018580522) (lf 15101321425) (lf 15101321425)) (node (lf 3424597) (lf 7453232293481722200100) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 7674611236765148987428) (lf 548871)) (node (lf 3691307043) (lf 8412535047308448284716) (lf 3691307043) (lf 3691307043)) (node (lf 7896134315035445444742) (lf 918844282663174216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 94567328989228) (lf 936845484885475376) (lf 1269899)) (node (lf 1062946280693858444) (lf 900818889037381684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301387) (lf 963886876946251860) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307430383788) (lf 6272523563778688778248) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237139) (lf 963880280480464968) (lf 1237139) (lf 1237139)) (node (lf 31339772698647) (lf 8265060179407863906358) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 123152819372128) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 7674701293364533772296) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361549) (lf 125351439925259) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299262110) (lf 918836587021303866) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901717) (lf 1130525561656688652) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 7674584207470803320854) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3457381) (lf 8781532974780047196196) (lf 1597579)) (node (lf 3825524745) (lf 7822320301741961707564) (lf 3825524745) (lf 3825524745)) (node (lf 12101460473106039095364) (lf 109958277054536) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 195719848296484) (lf 134702925594680) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112710479093893) (lf 837769590141796363) (lf 909834881834975288) (lf 112710479093893)) (node (lf 11745452199) (lf 1008905279020679220) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 1117009263874408532) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 8781325793804024987656) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 116558702723204) (lf 112156226453515) (lf 116558702723204) (lf 116558702723204)) (node (lf 1107989974220062870) (lf 8486466144289054965814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510599237829) (lf 126452293779558) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040505) (lf 6051207673089068548108) (lf 1040505) (lf 1040505))) (node (node (lf 12819095707) (lf 9329049706) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1008908579568877626) (lf 13624729795) (lf 13624729795)) (node (lf 1117012018962530504) (lf 1130493676758532122) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309873) (lf 792716001547780118) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3309935) (lf 855775192826708006) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 1035922479141044268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 1117002666804641864) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219110) (lf 1130512370872401982) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695889) (lf 100064618856502) (lf 1071975465952673848) (lf 1695889)) (node (lf 106114751783085) (lf 1116991672091082804) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 1026938371241181270) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 6494001586253917896712) (lf 2007251) (lf 2007251))) (node (node (lf 963870386419851398) (lf 116556688949259) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 991289) (lf 1026920779055136822) (lf 991289) (lf 991289)) (node (lf 119311441748119) (lf 1130500272620437512) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 8781388846397831544844) (lf 3293443) (lf 3293443))) (node (node (lf 123158188490896) (lf 810733702350274588) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111478853827) (lf 900825487046672448) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7969876227838769135638) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 109960223064075) (lf 7674737338654227218470) (lf 73733)) (node (lf 1351104630041640972) (lf 7084369478396991160372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263389532354) (lf 1008918475173527628) (lf 113263389532354) (lf 113263389532354)) (node (lf 16711999689) (lf 1103503967784779846) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957257) (lf 102262098051079) (lf 8191327255104513048646) (lf 5435957257)) (node (lf 12282388643) (lf 7896071254737473241142) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 1035953265466703962) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 7231916385199915925512) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 9329049690) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 8486367067296275890234) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7453340366678639755276) (lf 3326223) (lf 3326223))) (node (node (lf 6778363941) (lf 1035913683719208988) (lf 6778363941) (lf 6778363941)) (node (lf 8412670170696942895236) (lf 1008911878103760960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342667) (lf 855768595756941338) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7969786163542802956324) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7084387488397454164012) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 8265096218100487585864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024035) (lf 1130507971886301232) (lf 6913024035) (lf 6913024035))) (node (node (lf 24740152582149) (lf 819754097288069172) (lf 7674728336952530599984) (lf 24740152582149)) (node (lf 4228259887) (lf 7896161325630509187124) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 116556688998484) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 7453115184498247565320) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 1008916277022687304) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 918834387058524214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 123153758945376) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437720) (lf 7674728314962298044424) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302559) (lf 125353386295396) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 954865384040333370) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622509781) (lf 1130494776001740822) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457321) (lf 6494001593950499291158) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 7822338316140471222316) (lf 3825606665) (lf 3825606665)) (node (lf 13490512069) (lf 1008916275210747976) (lf 13490512069) (lf 13490512069)) (node (lf 130307497681061) (lf 134703462531128) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7526974222789667537028) (lf 918834388870463542) (lf 1071964470836232248) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 1008905280094470196) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 117654858448982) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 6125057697579801018376) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 116560313417860) (lf 112157300195339) (lf 116560313417860) (lf 116560313417860)) (node (lf 66524279136309) (lf 1008906378532306998) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 136347495825514) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991345) (lf 7231799293808627335180) (lf 991345) (lf 991345))) (node (node (lf 14966841503) (lf 9329164394) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1035930175990972474) (lf 15235375299) (lf 15235375299)) (node (lf 52232909840411) (lf 137999044509722) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 909809593067438102) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1613957) (lf 3473779) (lf 936839987327336486) (lf 1613957)) (node (lf 6862972516324592599178) (lf 9150593961442522431532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270217) (lf 954875278302806092) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 1130525565012131902) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302663) (lf 900822189384204346) (lf 7969930293024530235454) (lf 1302663)) (node (lf 97318457409680) (lf 7896044233139708969014) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 117655261233238) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 5973155863) (lf 1035945571099918422) (lf 5973155863) (lf 5973155863)) (node (lf 1414164371814629402) (lf 100063075188790) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441649815) (lf 1130507969201946632) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 819740902544556060) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690001951) (lf 1130507971080994852) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227973) (lf 7674755344256643710998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598025) (lf 954848888546885643) (lf 8781650069469870669862) (lf 598025)) (node (lf 130304007577771) (lf 819754095744565300) (lf 130304007577771) (lf 130304007577771)) (node (lf 112163810721930) (lf 1035940072937799756) (lf 112163810721930) (lf 112163810721930)) (node (lf 15436906696) (lf 1130522267282505802) (lf 15436906696) (lf 15436906696))) (node (node (lf 11879456909) (lf 102263642112058) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 864791191127326774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 126452293746778) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 7969786148149640167432) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 9329164378) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 7527172404258653405242) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 5973401685) (lf 1130494775330652172) (lf 5973401685) (lf 5973401685)) (node (lf 3326231) (lf 8781650055176219508748) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565667) (lf 1116978477548830748) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1035933474525855808) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 1130517866820010022) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 999883785980280858) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 882795691481956388) (lf 1335429)) (node (lf 1035927981061849222) (lf 837764095804915756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 954873080621727816) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 1130512369932877872) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 98962086723595) (lf 882809985133166648) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1008922873220038740) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 6051207670890045292552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147990675) (lf 109960491778120) (lf 12147990675) (lf 12147990675)) (node (lf 105015642841239) (lf 8412670160794827784246) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522516036) (lf 1035953267077333092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 7969885227341442498568) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 126451354222603) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 963872583295090746) (lf 1597507) (lf 1597507)) (node (lf 136904298930391) (lf 137998776074262) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 6494019617145101828134) (lf 4630585349)) (node (lf 58826892337187) (lf 918828890439909420) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455614601) (lf 1026930673720262728) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 138002668585016) (lf 15369543845) (lf 15369543845))) (node (node (lf 253969) (lf 100064886997046) (lf 999907975236206648) (lf 253969)) (node (lf 3288719405) (lf 9150611980239078457396) (lf 3288719405) (lf 3288719405)) (node (lf 6375989319) (lf 8412724221582542372950) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7231862342004387381256) (lf 974899) (lf 974899))) (node (node (lf 5838725143) (lf 1117004867103031372) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 8412724203990356328502) (lf 4362543157) (lf 4362543157)) (node (lf 52232775721031) (lf 1130480481410842632) (lf 52232775721031) (lf 52232775721031)) (node (lf 925761) (lf 8781325796003048243212) (lf 925761) (lf 925761))) (node (node (lf 12953297041) (lf 8456634375) (lf 12953297041) (lf 12953297041)) (node (lf 55530505183301) (lf 102262098444346) (lf 55530505183301) (lf 55530505183301)) (node (lf 1558295504352788506) (lf 1130514567479771162) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 1071939182068695062) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3408249) (lf 7305766428382346068006) (lf 188423)) (node (lf 837765199679471754) (lf 9150611975841031946284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 8486466156383682871372) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 1130517868833275972) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695903) (lf 963872584167505978) (lf 7969930296323065118788) (lf 1695903)) (node (lf 3691421747) (lf 8486340043499488362550) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 117656200806486) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 8191102041038283653128) (lf 2056371) (lf 2056371))) (node (node (lf 153937533927432) (lf 1117010364661170262) (lf 153937533927432) (lf 153937533927432)) (node (lf 1126004372998078634) (lf 100064014762038) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 792710503989641228) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 1026926274868363328) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658228184424664121374) (lf 1130517866685792292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109960357789828) (lf 1116978478823964700) (lf 891806189405798442) (lf 109960357789828)) (node (lf 97318390243469) (lf 837768495193604148) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 112158642667596) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 1130525566220091472) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 105560632983563) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869924) (lf 7527172402059630149686) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8265082710607389065360) (lf 8456634458) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798679) (lf 882780298319167496) (lf 7986798679) (lf 7986798679))) (node (node (lf 837755303000948874) (lf 123152819290123) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405487) (lf 900822187169611834) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426882121) (lf 134699570102284) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 7010456384819777716246) (lf 3522841) (lf 3522841))) (node (node (lf 125905692565637) (lf 7896017206044386557996) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 1116998268758081600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321437) (lf 1130500274902138922) (lf 15101321437) (lf 15101321437)) (node (lf 3342673) (lf 6494001601647080685604) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 972867685371543588) (lf 1335431)) (node (lf 3825524773) (lf 7896071249239915102252) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 963880278936961096) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848542276) (lf 1103500667773452336) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 95118293082253) (lf 98965375549492) (lf 972881979022753848) (lf 95118293082253)) (node (lf 11879702699) (lf 8412679166894570913844) (lf 11879702699) (lf 11879702699)) (node (lf 8707800064226900869260) (lf 1035944470044786772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 7231799291609604079624) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295474309) (lf 1117002668079775816) (lf 14295474309) (lf 14295474309)) (node (lf 855784546461073558) (lf 9150539923744552026166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311307530437) (lf 125352782200932) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 8191291192222633558024) (lf 8523735135) (lf 8523735135))) (node (node (lf 1302679) (lf 126452293746699) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 102262098313274) (lf 13356277955) (lf 13356277955)) (node (lf 136903762026697) (lf 1130514567211335702) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 6494019608349008805910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 792724797640802342) (lf 9463472261)) (node (lf 58827831861283) (lf 8412679162496524402732) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399365) (lf 1035937873914544200) (lf 14027399365) (lf 14027399365)) (node (lf 61029808365639) (lf 138003608223800) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187979) (lf 100064618741814) (lf 972891874627551288) (lf 1187979)) (node (lf 62126769446957) (lf 98963563561012) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 1008923972731666518) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 7969732104954111623176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782210711) (lf 1008922873824018516) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 1008906380545622070) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 1103473177297993736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7969687071156861091852) (lf 3195139) (lf 3195139))) (node (node (lf 105563720745104) (lf 136348502573176) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926090784102505085681668) (lf 1116994970625966138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 8781505945485701529622) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8781505954281794551846) (lf 1237127)) (node (lf 24741897609229) (lf 94565517049900) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1117004865827717196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 1130534361507938372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 8191264204709729747014) (lf 1140957193)) (node (lf 12550840499) (lf 837769594705231926) (lf 12550840499) (lf 12550840499)) (node (lf 53331750363153) (lf 123152416637018) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056518695862450) (lf 7674611221371986198536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 123151745499147) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 1130522262853320712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 882782497342423052) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025162911) (lf 1103478676869480486) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408201) (lf 747682204297248794) (lf 3408201) (lf 3408201)))) (node (node (node (lf 221195) (lf 900814492802809900) (lf 855780690384846896) (lf 221195)) (node (lf 792728653582860428) (lf 8486367063997741006900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12248998395249496195084) (lf 8412679184486756958292) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630361895557480490) (lf 1130534363252768862) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 918844284475113544) (lf 1204243) (lf 1204243)) (node (lf 134152566751396) (lf 9150485880549023481910) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008921229187940496) (lf 1026943868799320160) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130775) (lf 972852292208754696) (lf 16712130775) (lf 16712130775))) (node (node (lf 156132597514252) (lf 1117015862219309152) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911309487) (lf 8486421110491804434490) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 6493992586751244533782) (lf 3326235) (lf 3326235))) (node (node (lf 1026915284114751620) (lf 6863008545114027376684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393167559) (lf 1116998269160849472) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101305049) (lf 1130512369530224682) (lf 15101305049) (lf 15101305049)) (node (lf 3473749) (lf 7674593222366639472676) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286739) (lf 3490135) (lf 7969759141945038684196) (lf 286739)) (node (lf 6912663591) (lf 819749697698054188) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 94565516541963) (lf 972874282441310256) (lf 1400971)) (node (lf 1433647) (lf 900818889976905780) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1008922871206723668) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 109957203165195) (lf 1269907) (lf 1269907)) (node (lf 34638307680295) (lf 8412634131997808754742) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 1117015860944126048) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 1286285) (lf 125351842578443) (lf 1286285) (lf 1286285)) (node (lf 864796144030826654) (lf 7896161328929044070458) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288969) (lf 1130534357749841932) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 8191093041535610290198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3506533) (lf 7674737337554715590692) (lf 1335443)) (node (lf 3825606693) (lf 900814490990870572) (lf 3825606693) (lf 3825606693)) (node (lf 12101460473106039078920) (lf 109959619231816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676963) (lf 138001460478008) (lf 15906676963) (lf 15906676963))) (node (node (lf 112711552835717) (lf 837769595577647158) (lf 936856480001851448) (lf 112711552835717)) (node (lf 12819226795) (lf 98963563429940) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 116556689178708) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 6051225685288554807304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 116560313417874) (lf 112159514902604) (lf 116560313417874) (lf 116560313417874)) (node (lf 9076653868811560468630) (lf 963870383332311094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832836821) (lf 1117019159479058534) (lf 14832836821) (lf 14832836821)) (node (lf 1040497) (lf 6272568601973985820684) (lf 1040497) (lf 1040497))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1026922977138868282) (lf 14161600707) (lf 14161600707)) (node (lf 1117015867454570696) (lf 1130494776270176282) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3375413) (lf 855766396733685782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 882796790993584166) (lf 11074117765)) (node (lf 102816082665643) (lf 94565516918828) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564335817) (lf 109959619412040) (lf 14564335817) (lf 14564335817)) (node (lf 16040911075) (lf 1130514569895690302) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302667) (lf 100064014286859) (lf 1071978764487606328) (lf 1302667)) (node (lf 106114751766673) (lf 7379535399074901999670) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 1035945569153761366) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 747672308692598792) (lf 2007219) (lf 2007219))) (node (node (lf 7896026205551422750854) (lf 117653784674315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576115739) (lf 1035927976967716918) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881991) (lf 134699301666824) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 747674507715854348) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 810733703289798684) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 9150503900445091135552) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034775) (lf 1130500274499485732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139273) (lf 819740897712504843) (lf 8191246172719034187814) (lf 139273)) (node (lf 1351106279510409228) (lf 7379517383576880857140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 927853687049044106) (lf 8486529206778466173004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711983305) (lf 1130525565549002822) (lf 16711983305) (lf 16711983305))) (node (node (lf 5436219409) (lf 102262098051083) (lf 8781650087062056714310) (lf 5436219409)) (node (lf 12282388627) (lf 864791190053584950) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 125352782102618) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 7305703361494888349704) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897477251082) (lf 136348770959450) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 864793390150582330) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287348821) (lf 1130485979237498892) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 8781532961585907662860) (lf 3227927) (lf 3227927))) (node (node (lf 6778429477) (lf 1035913684658733084) (lf 6778429477) (lf 6778429477)) (node (lf 8412670172895966150788) (lf 1026926275673751616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926440472734) (lf 1130511269750145062) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375437) (lf 882790193923817498) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 8191147092427720228900) (lf 1106053)) (node (lf 127005875364007) (lf 7379535393577343860780) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 954873079279550536) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 1103489672657010736) (lf 15504023779) (lf 15504023779))) (node (node (lf 42333143965709) (lf 864790093830291508) (lf 7674737344151785357360) (lf 42333143965709)) (node (lf 7449485359) (lf 954862083089530932) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301381) (lf 8412724220483030745172) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 7674476113383164837896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150503894947532996662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 1117015861346893920) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 7969876220142187741192) (lf 2056379) (lf 2056379))) (node (node (lf 2080595991) (lf 125352782102539) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 963872580879171642) (lf 4362592305) (lf 4362592305)) (node (lf 119311441764553) (lf 1130496975025029142) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162411) (lf 747680005273993238) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3424615) (lf 8781587017975575740452) (lf 1089541)) (node (lf 1333096279248781348) (lf 918828888023990316) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 125909316706469) (lf 138001997414456) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 954863182198259723) (lf 909835981346619448) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 9150593965840568942644) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 117655261102166) (lf 5302214727) (lf 5302214727)) (node (lf 7583965233) (lf 6272631650169745866760) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 112159515033676) (lf 1237015) (lf 1237015)) (node (lf 466999) (lf 100062672404534) (lf 466999) (lf 466999)) (node (lf 1761367) (lf 8456634474) (lf 1761367) (lf 1761367)) (node (lf 991329) (lf 7453160222693544607756) (lf 991329) (lf 991329))) (node (node (lf 12953313437) (lf 136348502524016) (lf 12953313437) (lf 12953313437)) (node (lf 8338874188302428700867) (lf 1035930176393625658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558297154224275530) (lf 1130507970409906202) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 936831191234314262) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 972868784883171366) (lf 13221798021)) (node (lf 783720904639398026) (lf 1008900882987483180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7969930299079227113608) (lf 954875278705459276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1130534361105285182) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433735) (lf 918836587893719098) (lf 7674737355146901635140) (lf 1433735)) (node (lf 105564995960976) (lf 837769592289312822) (lf 105564995960976) (lf 105564995960976)) (node (lf 8781650092566125297862) (lf 1117010363385987158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 7453232278088559411208) (lf 2023603) (lf 2023603))) (node (node (lf 5973155849) (lf 117657073172566) (lf 5973155849) (lf 5973155849)) (node (lf 1414162721943142426) (lf 1116992771199942710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804250415255) (lf 1103489669972656136) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 9150422815860589019164) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 954868682575216704) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825364451415) (lf 1130511269615927332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 8191264178321450680342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79174032212100) (lf 963856087935844363) (lf 792726996664057898) (lf 79174032212100)) (node (lf 95119232770189) (lf 819754096684089396) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263322349706) (lf 1117004865827848268) (lf 113263322349706) (lf 113263322349706)) (node (lf 16644882632) (lf 1130525565817438282) (lf 16644882632) (lf 16644882632))) (node (node (lf 14026940557) (lf 102263910547514) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 864791191529979958) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 7517061210) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 8191147077034557440008) (lf 8523800679) (lf 8523800679))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608588390430) (lf 900822186095870010) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287348809) (lf 1130496974353940492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408153) (lf 6125012669280108625942) (lf 3408153) (lf 3408153))) (node (node (lf 125906229436579) (lf 85770363600924) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 1035933474928508992) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510338129) (lf 1130522264866586662) (lf 6510338129) (lf 6510338129)) (node (lf 3178833) (lf 8191210137324945391642) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 891802890870915108) (lf 1597573)) (node (lf 1035927981531652230) (lf 837764096207568940) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 963880277460566088) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 1130514568956166192) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 1026919680415924276) (lf 891817184522125368) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 954862085505450036) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 9150611997831264501844) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567638062) (lf 6124994647185017716744) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295474323) (lf 109960223391816) (lf 14295474323) (lf 14295474323)) (node (lf 105015642742935) (lf 8486457137089800208438) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922882998354) (lf 125351842627684) (lf 186922882998354) (lf 186922882998354)) (node (lf 2007261) (lf 8191246156226359771144) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 126453166243942) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1008908577555562554) (lf 4765294659) (lf 4765294659)) (node (lf 136903762043081) (lf 1130507970141470742) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375405) (lf 7969741119849947774998) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 765703199876530214) (lf 2483134469)) (node (lf 58827831877675) (lf 7896161321232462676012) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 1026930674659786824) (lf 14564270279) (lf 14564270279)) (node (lf 130307497435301) (lf 134704670638136) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385041) (lf 1008906381149601846) (lf 1071965570347876408) (lf 385041)) (node (lf 7583703087) (lf 1026919679543509044) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 1008923971389489238) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 112158642372619) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 8486511180285328752694) (lf 4362543157) (lf 4362543157)) (node (lf 52232775720983) (lf 1130485978969063432) (lf 52232775720983) (lf 52232775720983)) (node (lf 794689) (lf 6051225687487578062860) (lf 794689) (lf 794689))) (node (node (lf 15100780689) (lf 9060728944) (lf 15100780689) (lf 15100780689)) (node (lf 55531042054213) (lf 102263037968442) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 1130517866014703642) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 7453340372176197894166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3449251) (lf 7453340380972290916390) (lf 319495)) (node (lf 1417261) (lf 1026915281496997932) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 963882477557563468) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1103500669115629636) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695919) (lf 102263641817146) (lf 8191291225207982391364) (lf 1695919)) (node (lf 3959857203) (lf 837769593363054646) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 1117010363788755030) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 8781397851398063046664) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 117656804900950) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1116992771602710582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804653068439) (lf 1130514566271811592) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 7969786150348663422988) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 900805694495195164) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 105560633196608) (lf 125907571875973) (lf 125907571875973)) (node (lf 105785658228184424395685918) (lf 1130525563267301412) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260743) (lf 8781623039076013375510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960827576454) (lf 85770967695388) (lf 936842186350592042) (lf 109960827576454)) (node (lf 130304007577765) (lf 7379562419573154644020) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 1117004866230616140) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 1130534362313244752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1450129) (lf 1116998270033264704) (lf 1450129) (lf 1450129)) (node (lf 169328347856932) (lf 7822320307239519846454) (lf 169328347856932) (lf 169328347856932)) (node (lf 941365585509941392) (lf 136347898544218) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 891787497708126216) (lf 7986798647) (lf 7986798647))) (node (node (lf 837756402512576650) (lf 123154631360608) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 900822187572265018) (lf 106115691405471) (lf 106115691405471)) (node (lf 5973401673) (lf 137998104985612) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 8191048005539336503318) (lf 3195163) (lf 3195163))) (node (node (lf 125906229436549) (lf 810742498443296812) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 105561572851776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179345) (lf 138000118251562) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 747687701855387684) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 999889283538419748) (lf 1597575)) (node (lf 2617548809) (lf 8486367059599694495788) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 9150548940839411433544) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542244) (lf 1130522265537675312) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112710479126669) (lf 1116991672963498036) (lf 999903577189630008) (lf 112710479126669)) (node (lf 11879702695) (lf 963869283820683316) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132620) (lf 1035944470984310868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 7305586267904576503816) (lf 16040902830) (lf 16040902830))) (node (node (lf 14295670941) (lf 109960223506504) (lf 14295670941) (lf 14295670941)) (node (lf 1107989974220161190) (lf 954863185017077814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368595) (lf 1117018060370149476) (lf 14564368595) (lf 14564368595)) (node (lf 8523735103) (lf 8781587002582412951560) (lf 8523735103) (lf 8523735103))) (node (node (lf 1564831) (lf 126453166358630) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 102263037837370) (lf 13624713411) (lf 13624713411)) (node (lf 136904298930377) (lf 1130517865746268182) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506477) (lf 765694403783507990) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122437) (lf 3539307) (lf 7453277330577507614758) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 963864885774172204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 109958679838792) (lf 114912455598217) (lf 114912455598217)) (node (lf 65428391780423) (lf 134706147213368) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187975) (lf 100063074762763) (lf 999913472794427448) (lf 1187975)) (node (lf 4362477585) (lf 98964503085108) (lf 4362477585) (lf 4362477585)) (node (lf 14966989007) (lf 1026938369899003990) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 8191093033839028895752) (lf 2023669) (lf 2023669))) (node (node (lf 819742003734659206) (lf 1026937269984591883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532537) (lf 8486529194683838267446) (lf 532537) (lf 532537)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 738667308461096972) (lf 3227907) (lf 3227907))) (node (node (lf 123155906789520) (lf 136347898544139) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926681079912863791333380) (lf 8412616123096857378880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 1103473179177041956) (lf 14832803997) (lf 14832803997)) (node (lf 3211583) (lf 7305793441184017317910) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3219847) (lf 7305793449980110340134) (lf 1368199)) (node (lf 26941055082509) (lf 1116987273641852972) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 1008918473831350348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 1130514570432561222) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 8781560015069509140550) (lf 3288473613)) (node (lf 12148170915) (lf 7379562420672666271798) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 123152819290202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 7969759126551875895304) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 123154631229530) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 7896071256936496496698) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076770979996205891734) (lf 1103503963624030216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 909804095509299212) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 85769021243420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 1008911876761583680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123160269340878) (lf 1130500274633703462) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162443) (lf 7305658335394219212826) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 882802288551723056) (lf 352267)) (node (lf 1062946280693907620) (lf 864790092018352180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495239061920104460) (lf 963886875604074580) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 5534653800828964536328) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 900819989488533558) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1035951066711900256) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 999873890375630856) (lf 16712130743) (lf 16712130743))) (node (node (lf 19059154956) (lf 123154363039840) (lf 19059154956) (lf 19059154956)) (node (lf 105015911309471) (lf 918836585679126586) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288981) (lf 1130514566540247052) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 738672806019235862) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682161262724) (lf 7084369473998944649260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 7896125307828606435400) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305041) (lf 1130514568553513002) (lf 15101305041) (lf 15101305041)) (node (lf 3490133) (lf 8781397866791225835556) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 8781415881189735350308) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 918844283602698312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181492323) (lf 134701986021424) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 999895880608186416) (lf 1663115)) (node (lf 3288719403) (lf 918833287546896436) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 116555749474388) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 630578718380752904) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1466515) (lf 109960491647048) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 123153758896224) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264353848) (lf 7305793433487435923464) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1810589) (lf 125353654616164) (lf 1810589) (lf 1810589)) (node (lf 860289795624386718) (lf 954865383100809274) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120967257) (lf 1130488178931875862) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 8781388851895389683734) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3539301) (lf 7969885242734605287460) (lf 1597587)) (node (lf 3288637449) (lf 9150485875051465343020) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614661) (lf 8486511190180933402696) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789637) (lf 134703328297016) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552966797) (lf 900819990092513334) (lf 972885277557686328) (lf 112711552966797)) (node (lf 16040452267) (lf 98964502954036) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 1117009264277127252) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 6125012661583527231496) (lf 7584211025) (lf 7584211025))) (node (node (lf 116560313335940) (lf 1026932871938015243) (lf 116560313335940) (lf 116560313335940)) (node (lf 3825655861) (lf 9150548930943806783542) (lf 3825655861) (lf 3825655861)) (node (lf 14564368581) (lf 126452293828710) (lf 14564368581) (lf 14564368581)) (node (lf 1040481) (lf 6493929530858903093260) (lf 1040481) (lf 1040481))) (node (node (lf 12819095703) (lf 9060728938) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 1117015867454554312) (lf 1130496975293464602) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391797) (lf 882787994900561942) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 891803990382542886) (lf 13221601413)) (node (lf 102815948431523) (lf 1008900881645305900) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013001) (lf 1117002667207360584) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007367) (lf 1130517868430622782) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433739) (lf 100064887291958) (lf 7674737351848366751806) (lf 1433739)) (node (lf 864788446912544912) (lf 7527109351664846848054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 1035945569556414550) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 3825393673) (lf 1008923973335646294) (lf 3825393673) (lf 3825393673)) (node (lf 34638576050203) (lf 1035927977370370102) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881943) (lf 137997836550152) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 819740901605031964) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 8412670166292385923136) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 134701180715044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 7969885235038023893014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 837755296490422283) (lf 7969930279830390702118) (lf 4899086345)) (node (lf 97318390292645) (lf 819754094268170292) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 1026932872340865100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136354878750920) (lf 1130534361642156102) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 9731940489) (lf 102263910432826) (lf 8191291228506517274698) (lf 9731940489)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 126450951569498) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 8456454151) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672799) (lf 9150449853951027707962) (lf 69823216672799) (lf 69823216672799)) (node (lf 48934106603593) (lf 1130488178260787212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 8781541968785162420236) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 85769424027676) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 9150611986836148224064) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122609909481630) (lf 1130512369261789222) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440973) (lf 891797393312776218) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 8781442902787499622436) (lf 1138821)) (node (lf 819750800901554310) (lf 7527109346167288709164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 954873079682203720) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 1130511270421233712) (lf 15369789635) (lf 15369789635))) (node (node (lf 42333143932933) (lf 954862082686615563) (lf 7969885249331675054128) (lf 42333143932933)) (node (lf 3154468903) (lf 8265096207105371308084) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 1008922872280514644) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 7969624018563054534664) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 1026930675532202056) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 918834387998048310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 1035953265735155812) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 8191237149027105013768) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 126453166194790) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 963872582355566650) (lf 12953575601) (lf 12953575601)) (node (lf 136903762043093) (lf 1130500273559961622) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195179) (lf 7010510428015306260502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3457383) (lf 8781623046772594769956) (lf 872488965)) (node (lf 1333096279248764936) (lf 8265060173910305767468) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 119311039013063) (lf 1008916276150272072) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 138002265882680) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582794) (lf 963870384875814966) (lf 936857579513495608) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 1008905281033994292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989323) (lf 1117010363385856086) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 3691175955) (lf 112157702848523) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 100063075057718) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 136347898544234) (lf 48934106587207) (lf 48934106587207)) (node (lf 991297) (lf 7674521151578461880332) (lf 991297) (lf 991297))) (node (node (lf 15100797085) (lf 136347495825419) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 1558297154224275482) (lf 1130511268944838682) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 972859988790149142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3252619) (lf 999890383050047526) (lf 1105927)) (node (lf 837765199746654346) (lf 8486529189186280128556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1130512371275055172) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695879) (lf 954865381221548043) (lf 7969885260326791331908) (lf 1695879)) (node (lf 105564995944592) (lf 8264979114614571089974) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 117656200757334) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 7674593206973476683784) (lf 2056419) (lf 2056419))) (node (node (lf 153937533927446) (lf 117656804786262) (lf 153937533927446) (lf 153937533927446)) (node (lf 105015911276715) (lf 100064014712886) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 1130511267736879112) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 7674611223571009454092) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 7527172387765978988572) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 963875880890449984) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364451407) (lf 1130512369127571492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 7969930271034297679894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 85767946993675) (lf 7969786166841337839658) (lf 900799099506311300)) (node (lf 130303739125925) (lf 7084387492795500675124) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 112158642618444) (lf 1679437) (lf 1679437)) (node (lf 16644866248) (lf 1130534361910591562) (lf 16644866248) (lf 16644866248))) (node (node (lf 1187977) (lf 1026926277485690944) (lf 1187977) (lf 1187977)) (node (lf 1387139475112869924) (lf 9150449851752004452406) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709085524113) (lf 8456585306) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800663) (lf 8781442887394336833544) (lf 8523800663) (lf 8523800663))) (node (node (lf 711654513434574986) (lf 1035951068658057312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251522628260181950494) (lf 8265042167208377647162) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526963769431) (lf 1103478675124649996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3424537) (lf 6272586621870053474326) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 1116978477951549468) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1035933475868033088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315920) (lf 1130525563401519142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 7969903251635556663322) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 909817289648832548) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9150422824656682041388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 1035953273856082082) (lf 1103496269726875696) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 81000834017446539126980612) (lf 98965375500340) (lf 909831583300042808) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 963869282344288308) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132676) (lf 1026937271729553492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332299202606) (lf 675614714654539784) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295670931) (lf 109958679560203) (lf 14295670931) (lf 14295670931)) (node (lf 135802505322647) (lf 954863183674900534) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647172) (lf 125352782151780) (lf 186922681647172) (lf 186922681647172)) (node (lf 1941725) (lf 7674755336560062316552) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1035930175722438714) (lf 5033730115) (lf 5033730115)) (node (lf 123709622493385) (lf 1130511268676403222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 7010528451209908797478) (lf 4630618117)) (node (lf 32438747488291) (lf 9150539918246993887276) (lf 32438747488291) (lf 32438747488291)) (node (lf 119310502125705) (lf 1035937872572366920) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074083391570215076) (lf 138003205521464) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 1008906378532012043) (lf 936859778536783928) (lf 647199)) (node (lf 4362477613) (lf 1035926877858742324) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 1008923971792142422) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 963886874261880843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 466997) (lf 1008906379203444790) (lf 466997) (lf 466997)) (node (lf 48934106488855) (lf 1130488177992351752) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 15101075613) (lf 8456634379) (lf 15101075613) (lf 15101075613)) (node (lf 55531042086981) (lf 1116994970223247418) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 1130522264061280282) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3506553) (lf 7969849215037097885734) (lf 581639)) (node (lf 26941055131685) (lf 1035922479812231212) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 9150548943038434689100) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1130522266879852612) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 102260621656075) (lf 8191327254005001420868) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 837769593765707830) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1026943867054456922) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 32437673631771) (lf 117656200593419) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998013082) (lf 7379562422871689527354) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 8781442889593360089100) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 900805695837372444) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1116998268757950528) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658223678075989245982) (lf 1130534359360454692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293511) (lf 6272631660065350516762) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960827576452) (lf 810742499986800684) (lf 999892582073303082) (lf 109960827576452)) (node (lf 130304007577741) (lf 7896071253637961613364) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 963886874530332756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 1130525566756962392) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1712273) (lf 105562176995392) (lf 1712273) (lf 1712273)) (node (lf 169328549208100) (lf 8265042165009354391606) (lf 169328549208100) (lf 169328549208100)) (node (lf 1008921229322190992) (lf 1026943867859796064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986667575) (lf 909801896486043656) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 900822188511789114) (lf 106115691372719) (lf 106115691372719)) (node (lf 8120901719) (lf 1130507969470382092) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 6125057705276382412822) (lf 3244315) (lf 3244315))) (node (node (lf 810742502000967812) (lf 9150395803058917769260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1116998268758130752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321433) (lf 1130507971483648042) (lf 15101321433) (lf 15101321433)) (node (lf 3391829) (lf 7010510435711887654948) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1071946878650089508) (lf 1204363)) (node (lf 3825606695) (lf 9150449846254446313516) (lf 3825606695) (lf 3825606695)) (node (lf 48933166948361) (lf 963880279876485192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603336999258325028) (lf 1130525564072607792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552868493) (lf 98964502642699) (lf 1071961172301299768) (lf 112711552868493)) (node (lf 12819243183) (lf 9150548929844295155764) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 116555749605460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 7969669054559328321544) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295670917) (lf 954875276826345483) (lf 14295670917) (lf 14295670917)) (node (lf 1107989974220161174) (lf 963870381855916086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510330785989) (lf 126451354255462) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523604031) (lf 8191327221019652587528) (lf 8523604031) (lf 8523604031))) (node (node (lf 1826975) (lf 9060614250) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 8412724206189379584058) (lf 14161584323) (lf 14161584323)) (node (lf 1008925627905638600) (lf 1130525562327777302) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522861) (lf 7969759134248457289750) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 7969786164642314584102) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 9150548925446248644652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 1117002666804592712) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 138004682096696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 100064887177270) (lf 1071971067906097208) (lf 1302673)) (node (lf 7583834161) (lf 1116991671688364084) (lf 7583834161) (lf 7583834161)) (node (lf 16040730831) (lf 1026938370301657174) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 8781388844198808289288) (lf 2056437) (lf 2056437))) (node (node (lf 963857191810515078) (lf 116555749425163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705081) (lf 1026920778115612726) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038939215151126) (lf 1130496974085505032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 7453223273088327909388) (lf 3252619) (lf 3252619))) (node (node (lf 123158188507292) (lf 136348771008632) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 900825485704495168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 1130494776941264932) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7674728331454972461094) (lf 1630343)) (node (lf 1351106279510458404) (lf 94566456623148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 1008918474234003532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999717) (lf 1130517868967493702) (lf 16711999717) (lf 16711999717))) (node (node (lf 5435957261) (lf 1035930178205564986) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 12148170899) (lf 7527136373262611120182) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 1117015860944044122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 8781415865796572561416) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 9329000538) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 864793389076840506) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798002144061472918) (lf 1130525561388253192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 936825693676175372) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 8486529180390187106332) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1008911877164236864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008928926440472734) (lf 134701314932774) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 8781415875692177211418) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 891809487940681776) (lf 614411)) (node (lf 1062946280693907596) (lf 9150449850652492824628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1495237412451287052) (lf 963886876006727764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 6051162634893771505672) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422773267) (lf 954873077803057163) (lf 3422773267) (lf 3422773267)) (node (lf 34638441930791) (lf 7822338321638029361206) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 1035951067114553440) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1071931485487300616) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 123153758814219) (lf 1286299) (lf 1286299)) (node (lf 864796144299327662) (lf 918836586081779770) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526426865737) (lf 1130517865075179532) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 7010501420816051503126) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113556504708) (lf 7822239236948668891180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 918844281186779208) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272273) (lf 1130517867088445482) (lf 15101272273) (lf 15101272273)) (node (lf 3539285) (lf 765702100364902436) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p39629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17742fb8e1ca42b363c704829300fa387c25b9215238236a290ac19500a603f490a87650e7e1d7405c80d901b6350c90bc03d00d948560ca8053026e14ec29a81471c2638746a18437242300f48a1520b810e12e406b51d9833a4762902cbf917e21a3c5f651ff8eca213c3ae51d9855203a490281cb008a02048ec805d00e61c341c1838701ae0e2417e8315030247fc12a92090422484490992151b1e482c7045215851a128c02e865500da483c02980fd223e038411580b91c5a1d643ae87390e7e1e843b282c1026e1aac29d8e33097a38ea88fc05309461b443638d531a7e1e8c25c84bd223e35542b08d5f0ce214ec65547a3851a481c6ab874581721aac3b082c10e8a1e8a909cdab1b5208ac0368d36a4234804036920f031a36ac1158d36a41f364c1158d34a41b06340c88d9ea41701b40a38d42a41301ec03e8da6a40f03940708d56a40b0aa404091d90e1e09f4901c0e923fd48066d4818d1b1d47fe0408185237147f66d582251b5147ee02e806ca3f314ec09b477990821de28fbc06d1aa947be0ce80d69b9b373469c84131b9d476638691f680e71c3c386807323de02048ec91e70552476c13e91f783a6094a8f9c63907ed479e8ec8dd723de479c6f8821d1ac600ec89051f185520c828ecd1ef00e609cc71091f123e6358a0c0c18123b147d60c281baa3e708ac71f51f1a3de011402c91e700d947be03991eda3b647a28f5c85d0ee947a6387870d04fe0a0c04282a522cd479e039870f0e1a02ec05f80c107060b14074827f23cb0a0c8b3c1cd04a501ce8e68e0500e6476c71082591b0a03a48e68e0523b6388403982591b0a020412b91671bad4436237914d0912121c7338e5b1cea015c2538395081e478473d84c30bc6179c2f4852d2219478e42d87cea3c3129c02b819101721d643ae87390e7e1fb43e984dd0b8a0fba8efc77523bb21743ad51db833a1c3414f838f070547663868171810605c28d9c6d30d8e016c02e83212365475e073806ca3ab068c8c95199820604f28b3c045030a02a243bc70d0d7f06741c1407380e6459c71f86bf03f2375c0f28229044a21dc6b18e2123aa466235fce3f00e61b4c35f82fb009207ec0e58df1043e088c6b191571c41475606082a9053e37c471082210432358c6eb91d3807e01b28e8c14300de10cc2ab51cf90c2211a8e6c70d238b02148e251cb890e11a2897c087225d47263a28786a38f00ec036483590be20d28ddc70d23754716152824ea387441473d42018092465a0fcc1f9002608028e0c70d237f020c8dec10502e946ee0858174a373010c05451b7896612bc8dace67229a39ba8d9c70d019603341c351b1833a0e1a8d7d1a51bad46b638680bf235703041c351a980ba0aa48d2c1cb041d1c2e0d3813c80e71c2c8d48d6300b2469403951a9a342197c71f8223045237c46eb91a780ba0aa40e58210a34b1c3c36786bf007e010431b470ba3421b1c35f870aa347005401481f6a3430e048ce519f808210f28ceca6123371c9452e519981e20b2a8cac7110da21afc8ca519781de01b28cac3d30a55464e3869191810605d21c0c7230e56297a1bfc38101a20dfa8c7c0d307051ed637083cd0b7614aa3a5c74b0f6945fe8bf87b6a31b1b842c7870a83af07540eb86da813b0274250518b82b605e28c4c8530f4f217c3d3453d8de60fac29e518781aa17928c2c6fd23071b743855181a26a00aa3d8c8610f6145fe43087a4a2fb140428a517b826a0c328bcc77f0ff321543fc4807900e21843be47719de23b641a38ea88e931d243b8517780d615d474f5175809207ea8b9c7f522e3218440348018fea2184400516f8e1a0d541ab82e7049945b6178916b8efe1ea642a87a8a2d314142d7516794aa1c945285165804a009c30b51638dee15c409a853ea2c30a9412544fb85460932278c4f1018613ea8afc56722bb13fc289515b8022009c1ef515986aa0d6404281cd054a09328abc05901e201b28a8c5b522a1455602c8073889601ca8a9c5b722a306fc0de819d0721453e17c8107024111961d18464a29b021c26083a308d9452e0818120a293048401281fc86b31c341ac51478186034c0de514580be101437f8402a2870164077806ea2831f5489fc8410ecd44f6202913b8c8e194436d513985b60bea89bc0c9019e00aa89ac1cf03a21b6a899c05f0982100a898c0871abe44be261846ca25b1bec2ee512b80b203dc223806ea253132c06b51278b6e1272892c6c90daa156a891c0ef22430164036444181de0164220806ea23f4414880511d8206048a0e1c5b7094106fe0e180bf037d446e02c844900e144663408718a22f12f427c51158e1a2ed2889c66f0cd61be4385511180b2443e2218070a21b0fbc26e910b8f9e442642d87ec8abf0a843514465810e130423245598abe1b2c2ac51078bfa1c62880cd550b56357a2f9c19f037a17cc38c45e1810e0e7488044278976017c213839b080917762f080d30bb944160cf85f9220712f42f1443d80b203cc21e806ea203120425c8464a1ff143428786d90d860bec87ec1f503da00aa87dc6810da21b0c87cc5bf0e3143de153824ea1eb074c12550f390a6207e42f881ea1e31b44361868121df16dc38c50ed88a616ca277c4e909de035a088c11102dd43ae284850b005543a62e285050b59318626a84d918c1) (ReplayFast.packedGroup 6 0x2cc41af8acca5eb1c841b652f38ebe4bc642087bea5cb02fc06882cc9c530e2412a82c69c1312bc2598d9b229a3662031c06b00ca018c1a192e5044208746e48e0925a637d414781c900a21b4c36391db1c4a0c749528d93060e052471b8e29250e36aa714c19300fa1c3407e8347158a10fc22284351c5238cc7168395094e477600580b923ba1cea977c761047a1e4e40b8792a5db476c6fb51678e1a37146f9808522cd4b9e9738dbaa5a7073496952eb85361a82974c7d307dd4b9e1a38e048f97213c3e552e586863782971c29b1bb14b863e187d8a5bf02043868269049d4b7615086a0a5b748b405c52d98eb602e28efc3470172477c0b052d79be60d1c70552d5810a4aca969c70d010a099c12852d18e46346a385c10300b61c2a967c34704794b3628285c50b5d4b2e02e929e99c7338c2298c64a59301f411e52c7a50e1a62962c70f0e1a0a0c14092c38536094a959c70d25651a6695586991b5208ac6d552978c9e0aac34e46998d3220fe02c92968d3334dc8ed92a90da61b1c18f92a90da61b1c34c829d06391a6695486d30d8e0c74035810300b636b40288dab045205340cd8da31b6e04fc0e5852d0a8e152c1088db91b6218e432784b307ea36ec3e982990e42213c41f8698a5830a7407a82cca57f1fcc95ec7c30ead4aee1c180bf05991d563c988170ea94ae60758273058d4ade3928bf4a46b0204075827324694ad601f9122a567074c1518252a56336941108da88e871e4c00588170e854abe6cf87211b414ab614e820e845b08b43d5878b908a1e2a941d2831a5d4aa638692a9250b020c94252a9a54a361c95492aba4ce34da954c1471b554a9e05f80cb242d4a9602d81032547066c09e52a18d42368294fc29d23491ede1138da286970b541a587b710c21e94178529d8caa0852404c85f10112aee3928abaa51b4a34697529b8ec202e23fbc85f0fed4a6616a82f0a52f03c490b529184a637da575c3890e1a2bac9489114a52b1aac5d94aeb95d60d741b28bf495d72d3c1af8aeaa5271ccc696529186c22b52947c6390d354a363958d2ca5170b5417752899c8a12c4726528781061c34942c19923794a0e3968d06a23f068488f528181061c34082818302e549fe1569277897e1a828d9cda70ce236ca88dc2b124ee0b0403991b30d9e1b1c93f821f044a08ac6df8d3d007e03bc3d18071223637aa93fc2b124ee0b0403991b31bc208641108dc91a8e03bc01f86cf0d8e1e8c0388e33223710e4355865d223549de156927f2502378410c82211b9249dc6a35281843e08941158dbf1a7a49de01f9276a203440469b527f855a49f6327869ca4f70a1c1448dd8a3f3132c2f1473980a6380c6fd8739032a47e2934d269070d498625984af24c148ae073922aa4f30ab435051b9817e03148dc527780b201b406186a0a4d3034c35051978022465a3c6c85b0f19493e934924f1ad9455601f9154a4eb0164079844900e949ce6fe914d1bf549c6234925508de00bc04a526f839218fc103526d81c20374699526b8432088469c526984ba09646e0526780b2220a932cd55229a354a931c6711bd149866f4914d1bcd497e25584b71bd644146f751ff80a602e48ff8136a4bb039405c525b90c21eda92cc0e101ba481c8e58d32a4af034c1c35255810e45342348d7b090e397a929c4eb038147060d191c0a4a314d4655524f84ae35a2926c70d0da61b1c0ce8321070d492e6f4863f1cb9492642e874ea48f37ac8e58d6aa48b36946d9863f229a36c2921c54b0c01490607291051bd548fe72f92331ce548f66bd92331b0548ee30e91cf8d76473c40e52398e3633ba91bc0ed246b01140545233898e4762918c68919d548be0ae8baca45b1d6442d874ca457020401d80a8a4531c345d886891755489e3868ce9175a056c4f1522580b600f403751cb8972472a911c4b1096a39723a3c7d901721d1c3b1473f8e7e1d7405c522181720fc43ae921f909e1f4a90ec787102e1f5a90dc05500ae379a90cc1c504a5472e04091caa42b08d45d65213873214ec1fb520f804a094a8fec3031c1147de0db85e2a3b3154c2f351d5896212d48e9ce15229a384a8ddc671073216ac22f511f810646ea88dca5714b61a3c52f4d75a29a3992160d1d923d24734154805d0e1a0b046fa819d070e0c546c68147148b34fc441c0ef242d1ce607d80fd23aa369a160d21500e647648f491cd05520174386819d07060e1c17e8315058235d46b2873904ae35a4100822b1a651ce60298389052601f439c87451afe03dc1158d33044a35a43d1c03f22351d1607284ab0e891ce60c691c11acd0b061608d9300ba483c11280ef23a63622160c259071201f402e805323fa063407e82c104561ce407b80ef0f431e8c2558d568e7309641c4807d0e72035c0078087110619c48fb4739831a014c2519217223e12ec3d142c180a6037412c8389052601f49098a4501ae128c05c87590eba1ce439f87a10eca0b0409b86ab1c6612f425d8e3b0a7638b2522c0c301ee06e471985e30d5638ec52f8a450b8e2922909c087110619c471751fda3fa47046d551fd80ba470411591fd1a6e368c077803f2425485603991d9055201743868d71033a0e1c17e8315242a363c0298e09052601f48828e1901be12ac8e08da9240203f405c875d0e7e1d9409b852d0296)) (q (ReplayFast.packedGroup 6 0x4da405f870f01120a0499581b1058d4cae06580d1159e1edc1f4933906b6066496a92092686062c982819b26d21c3c0448281017e067c9b58e290da21b1c2b08d972656103420c84171ce2394c293859ea657066456792d524124d0c0c5805126724c1405c875f10821efc3ae884f0fa61edc05f80d1019606fc9ab83890c720dac1fa85cd26554dae36886c707d215843868e051b1a370470153698da61b1c18f929ea6cf4d0c99c8acf0332034c06880cb018a4d3c2369347073a36ba9b2c46f08d14d8e23784dca64f36346b28d892372071c993536181a602fc0628469015635f42d58d82a6bf2b3c96a9339260a4d0c3db81992412062c05f80d10196012c0218d6d1c5235e29aec39d08d9365e0cc8acf25aa48249a1818b00a24ce498280b90ebe210440a8d97269e4d7470293071bf94d7699c8d97269e066456792d524124d0c0c58051260a02e43ad885d0f1e0d1c9af823d04aa4d729afd3391b2e4d3c1a38199159e4b5490493430316014498280b90ebe21043df87b7017e034406581c525aa4c1410782fd25fe0da29aec7b726b702fc9acc0d105954d5e10a82c705fa0e241b44e2980a202e43af88410f7e1d7442787d30eb621743c78413072a0fc431c8211042a071417e823d1c520da29aac01304214d4e36885c30d8e0fa42b0870d173a2e4c2d593518a76366a9a7cacf25aa06649a6d2c7236636ea9a5cd7d1b0a16ac985c67108bd4c1e0c5819b033e3634701853b0e4216ac2eb530585224c2a6cbd3432672066456792d52412062c06980d101960314028844f08d211b42408d971c0a37e414c93470171365e01493432672066456792d52412062c06880cb00a20a4405c9305268e396c6d78721068e066c2e183e90d8e1c343688561260e365a9a3c75d109e1f4c1c9802900a2104c98183f0a60b066456792d524124d0c0c58051052202e43ae884f0fa60344065819f26064c129a1d339096a12cc0cf8e7aa65701441fa83f10a5a0e642ee9304a5fb11b46fe51a5833e067472547b7959e1edc8d28e0b25fa0b028d2cacf25aa1edc6f981991b520d1c06980d10e1a4694709914d1c2a196471091f38ce21c745da51b785220d1c003800902ce115c12151a583321edc6d48acf25aa37cc1a392fd234a38828d7c029041d46961f486c70e1a1b440cd819f1b1e158470f8dc18a761c845c947b7959e4bf40cc8acf25aa482402882c1266e1edc0cf8dad1c9a37dc725819b1b2a03f499591f28f6f4d0c56792d505824cdc8d787b709624d1a3dbc19f159e0b0496a9337268646bc0cc92090316014405c875f10821efc3db8721264a380c1a3836905fa46941138dd48f6f066456792d524120b0499b818b00a202e43af88410f7e4d0c1b682fd06d61edc1138dc08f6f06645678347234a1eda8d7c199159e4b54904818b00a24b9c0cf8e7b236e02e43af88410f7e0da411391aea68701440cc8acf05824b5499b838d26854c1606980c500a239b48a6846d1cca0e4c1ce9304a68f12dc9a3534984ae28629a3c4b5033e35d29a2d14d1cd94d0e96a9209033e36b47268df71c96066c6ca80fd23e619c42d5872919dd47ce0c5933301721d7442787d31c8a47cc8a682fd1c864d0629d91fea447488c73384ad1cdd4cfe72581a91b294cf63ac80b8a677472c7225339a5fa2b3a99bd311051637da99ac64d1c254cce25784b31c8a45347215331a6620a5c14c8de2a66337c414a8e4c9aeb35d47365305a60a396298fcdf71bfa1c842d58ceaa54318fc9824e098ce22e62567c19b159e0344062870d1b1638246c68253039a08746c44e09959e034c06892a1159e362c147819f1b3e38240cc8d87263e366c995c5ab247319c491c531f8332361c03d818b01a60314028914d08d211b46cc846f004e00541c9839d0c7e365c019841307e21f3c3e9885b109e1f1c3ae83bb0172144406d8d65030a048a567c6d30d8e04b498f932b06b60c9456752f3a5e602e2567c199044636ac10e822104460c1c14a819f1c760344567834722ce37266fa92d31b912b3e3868acf15994cae98f932b04463892997c6711bed4cb642f884990921aea995c12d01a24932994c1c9068e4c9e12a823ca64b067c6dc53238bfe10bc27c4acf81fa01ec2e1812d03161b1c38686d115b6173c2e385cd23fe2b3c565855b0b22019c56252f78e1a4bdc1ae836117394c7e06880d326464c7a572c70d15ca2f641b28b5ea647067c6f780d1025a49346f186d30d8e0c940cc8da50e1a1b4439093231bb20d1c56d8b9d0b5637a409a914d0ac22e4a991c19f1bde0344096924d1bc61c8436986c7064a06646d280d3018a1c34129802908da37a42d58b3126430c046f0531f8d4237c298ecb490d122d1a98dc34706d14c6606980d10d414a4606880c50e1a07140e49290a62f14b42f485dca62b18e435253139c0a4b4c6eb531185220a1c705530f81a6034425684b11cca39ec32cc6590d494c363388e6ca6170a6470253099bee0c046fa4dcd81a6031402880611ba245342368dcf07260e7429d8dcd07dd370696a91a51b8147ce06980d101960314722914d08da390c01483930a7647cc10b53078a762e4a8d2c0d1019646928d7c2fd01a2032c8d7530588260fc2981c63904214c061b692ff87120b3297ec0d301a24bee32786a4a5f312dc8db52f78e1a) (q (ReplayFast.packedGroup 6 0x2e29bdc5ab00b64c8c388870f26ea021c262846908da11bc1c9839d094202249bc8285055a365c98453798b564dd49bbc4c50d414dd6033870d1c8a0ab41c38e2f062a088c6f45371a6e212fc92892791bed4dc602d80670e221c3c9b88087098a11a49a7846d1bee0e7415684a126e703a406b53719bfa0214959936f9bd24da61118e2ea673476c70a53238b561c341a393232376021495982a704a607349a79338a6a703b4141534f8e1a4cee04282a704a600a4262846ca67302d46f45323868e16ac0ad815d00f6019c02884b3085e133c07b84bf24a237f48d7808708d2036c01780d708de025414292da885f16ac03387110e1e4c1c04384c508d211b4237802907260e74250842f01d2365c06b82a71bfd4c1e3868dfd010a4acc153812ca4a312fc15386a09b2f01ec567c0e3082e4782217c70d050a0a2c06b825301d637ca096c2531bd2073405ac21d1ba1019e06880d3033204b406d80e300ce359c6da91cb0d424d3a033c12d01c6036c06980d10e1a06740cf80b524aa4c1c3508acf00ce392c7368e7b068e3822033cacf260e04b406d80e301a602d492a819d0e1a49445cc8b9d00ce1c846cb4067a60e1c349288b9d01a2034c09680e30d42066c6d08e7500ce2e3429a85c91cf217fc5ca4067a60e066c06880d3025a038c05a86a11cea399c0cf86c70e1a1b442ad842f00ce2db2928cacf01a2034c09680e3016a1a8498380db24aa067c0ce819b0d8e1b441a38d951c9a391433893230ab649447245323833a034c09680e3016a2b3c1a38e472646390a567c0d101a62b3c09680e3016a1a84983819f033a066c96a80cb1bee37ec6c68e031c0a37fc3909339196214d4700842f0caa102299cc0d101a62b3c09680e3016a1a8496a8e05033a37dc0cf8e030e42066c6ff8dfb260e1b1c368855b085e019c6125307825a036c07180d3016a49540cf819d03362b3c96a80d10d8e1c3436892af23764c1c1a386a1267e4ce473687212676156c735853517254cee05a80d3025a036c0719255267239a49918e5ca67302d40cf812d01b6038c0cd93070b56399499c81491ced4ce609680e3033e39cc0699323817e4c8a6e0c5ff09f102d60cf819d033604b407180db159e4b54363870d0da20fa42b09339016a4cec9a9834717322e345ce93670ce21c843a18dc11b3d4d9e73d853b1b414d4e36886c707d215847258d951c9a391c6bb853b2396365c655533b8da21b1c1f485611bee36347018e050a761c8465840b5a6721b440cf86c703360fa42b0819d025a038c06d80e1159e4b548d7930726120d1c6e087430b5602d470f4dc1a5723704993cd83239639ca6e0c70d1b814ae66c291cb1ce91d0e7378e6d0e424d4a05acacf25aa04b406d80e3033e46bc0ce9309068e066c98380fd267202d40cc920901a20e642d58e7b1b0619c43a18dd5246a06b495c53099c96391c6bb85ab26754c1e9a18d65239636728d7ce031ada37fc2d591cb1bf91d0e0288031038e1d0c121412d959e066406980d1025a46bc6d8914d0cb24d3a8d7c12d03322b3c96a92090316034c0688051235e066c0ce819f264e4c1c05c875b0ebe217442087750f1e1f7c3df881526d219649b4914d26124d9c9af80fd02ce0d1c9b6ce4b26d748e472253679b424d9c72653099bee36347018e050e42174c39a930906d94da66cc8dfb1c864d9e07e9361868e059a9afcd951b3646dc985530d8e424c329aec763017146be0968199159e4b54904818b01a6034406580c500a206740cf92af264e46ec98380b90ebe1d8442088170f7e210c99c91af229a4cfc1a391f31cda1c841b5836f05fa1ccc10a86390d2d47ce1a3870d23e54d0e6cf85ab1b354cfe73d85ab236946be96a91bb068e399c73285ab0e4239741b7846d05fa46ba995cda10962366a987d2d51bf619649875327a64e0a441498e430cb23932993d2d51bee37ec32c9304a61f49cc2588e04a3734c148dc530781a6034435092f91cca4c3c9a252af9c86392c8a685ab1c8946ee93985ab1c0504b60cc8acf25aa48240c5805126724d0c0968dbb1b4e4d9c14980b89b2f19c472247b78d122e6a096c12d0f6e4ce41f48acf25aa1b1c368819d033e46946fb8e4d1b2e36542b0853b1c8a19c42d58caaa37337dc1498e4c825b1edc9a1933903322b3c96a92090316014409681a7267e37dc726829301721d6c42e87df1b2e46ec7224d9783322b3c96a92092686062c02887b7267239346fb82930172034c06880cb018a35e62369347073a39023dbd34326721edc0cc8acf25aa48240c580cb00a20d6c98280b90eb61d743af885d109e21043ba878f0fa620546cb93670336067c6e68d79237205849b5800501fa08f412a93692406362412d8d64a373067c0cd8acf25aa066406980c500a24b9c1a393071bfe36347018dfd082e14ec236839307dd3736904870d1b9a2e740b380fd255d373697383471b1a380c390853b0bad35e60bb8199159e4b5490493430316014499c930501724d9c0ad80cb01a202fc0c58acf03324b5490487b726864ce4982805101724d9c0cd819f26d638a46cb875d109e1f4c3ad885d0f1e0d6c06980c50e221c3c9b4932b26be4c9c9b08dcd04aa46e46bc935d093937360cc8acf25aa482411e8241038e375c6ea86711b994cae06580d1159e1edc1ad92d50336) (ReplayFast.packedGroup 6 0x4c1405c875f10821efc70287210e1a0d1431d929d1be518ee96a930525fe0daa1a2d2d51bfe4be403d819100a24c1405c8761102e210c3af88410f7e38143908345273a18e431d863d0d76212c4228839273e37cc355867b1a594e7e02e821505fa4c029cec6a70d2d4bf604380670e1a036407080db01c646bc129801b01ae12e470c92df1afd0e360af835b26621b1c096914d0d9e197404392f9032201ec028870d01721d6442d874d071a1c84475824f04a600a40e6846b25fa4e6e0ad9371976a2ec43438bb8a6d300bc04b52fd88de095402880b90eb2216c3a686c70d9e197404c910d014e490e4f689e90d0e2792886cd6b043a35a2475c72102be4be403d819106b64cc402880b90ec2205c421875910b61d34363812d229a1b3c32e80870e1a46ec6ec863f17621a5c0ad86a71bfe46bc25c802f26ca02521c6c08700f6019c3868e05049e094c12a8029039a11ac6eb846f221a00c404b8d84825b16ac09692fd0b5623ac6fe812d050a057c73792f9032201ec02883470e42490c14e8e1501c202e43af88410f7e0e341b5524382be16ac73788eb1bfa04b414280cd25f2064403d806700a2490c03280b8a48716ac6f48721068e06443af88410f7e20541b7836b05fa0c1c9a187350baa14b40a148eb825a16ac9b8474381721d8440b88430d521a5a096c12d02be16ac737806724861d0c9b48dfd0e1a0d1c39088ed11d638be07b80d68e87057c2d58e6f248637f414992f9032201ec02880c30e8602e407080db1c2a35f471782cb04e608a46e8474382be16ac9218dfd025a019c3a193699c8a4da49cb8de88e871d7c42087bf0976397406180cf1cde0a4c0c886c70da20d1c390836f06d61d0c17e8389028607042ff8556a733030c16652438b561cf2096c15f0b564be40c8807b00ce014473480e3025a0a1405c875f10821efc9b88dfd24864bf672282a9053e4cca921c0c1019a16ac7348e6f0e1a0d1c3909243053a4bf2921c5ab1cde1c841a386cf0d8e1c34921865d24962ec29b8c0c725660a6c999412d8b56057c033812d0e7a37f49b7805d26e239149cbd1db05814dc67348e6f0e1a0d1c39088ed01ae03d497ece15253b1aac5dc473d8e1a1cf2096c5ab1cd2038c0af8e6f25f2064403d806700a21c3406780c3099a0fa40968dfd052602e43af88410f7e4a74957838726d237a418a92fca53b16ac737829303220d1c390836f05fa4a74921c34703220a4c390836f05fa0dac1c485ab0e2237a418393430286490c0e0412d819216ac386812c82bf057c9b8939726ed4dc60af939724ee057c9b8939785420aac9cace1f272308846f75371a6e21a829bcc4a500a20e649bc538b80a24de620b83f0a6e3057c7368e7300ce1c3406484c91cca4e447258387046e380c9b8937924194dc620b815f1cda0e642528051271639b425280e300f601443e9884f0eba02e41439370a723057c2648e65082e0e6406484a501c601ec028818f046e380c14880b90eba213c3e9938b87e24dd631c869c846f1c34959823682bf4dd40af82ab05420a1406a80c70b56064403d938b229a11a48e5848108da0e4c9c9869b0c724d4c39fc05109661cfc9c8539381c2036c6b8539180a21f4c1f884131bca0884707538f9be64e361108dd8a7170aac1509332a71311a4236846f0726365a9bac15f05560a8414280d5018e16ac999914d08d211b4237839326e94e1e3f684dea6eb4dd49c1cdeb26fb088470c53759b2e4d4e6f393398442384a999ce15044237a20afd2770d42057c99985ab032201ec033870d094613242628e5d1c8a4dd473483872686038c17e80fd0a7647fc1439338a66716ac350870d019213140968dfc82bf49dc0af442f8e1a0214129801b26a5057e9bb842f05224e0c2d5819102be01ec02893431cd203f407184a901721d643ad875d10b6217442787ed0eea1e3c3e981610d4239a425480e30192033c06184c91cba105c981937d047910be2d59333085e021c262801d08d94e0e93b9382a6a71c3c3868085049e094c06b81cd26a54e0e02d815f085e0a449bb93830d414e1625480e300a2105c27185c507e94e0e03d85ab1cd2038c0c88051095202e43ae884f0fa61d6c42e878f0eea1d6442d87ed00b6019c06480c30992397420b9303047a4df40b080fb000e4e061f7937f8a5a04fa981c051038a00240e483f1260637a29bec1770e221c3c12a937d015202bc0238496a6fb39a425487110e1e1c3424e8d7d01222e0c2e384dc885f16ac999934f085e49ca999c70d1bfa1cf6042812da56604b20afc15f0e7a2b3e6cf81471c751cf60ad815d00f6014439e8acf099e4df414282a1055a0a9c9848df72666382c06d802f04b24b6c0495323803a035a567c73d00f61c443879323010e1314234846d08de0e4c1ce84a101124df414282ad26122b3c957537da6ee4c8a9bdc25722354c8e2d5815f25fb4d0c0a38e2e8e7b16ac38683472646006c00b801d019a033c12992fc82bf019c386815f0e7a392c156838726f30c546f782231c754dc68ed8e1e8e7b1c341a38e03010a4acc153823784a637bc0e6821d1ba9057e02d932302be4abc156937882bf016c99185ab02be056c0ae807b00a212cc9b8937b099e12fc93f93091c8a036c017808708d211b42378393012a1d443a7884f10ba1cf43ad800b046e)))) (q (q (ReplayFast.packedGroup 6 0x17847394451810e0a6c11b406982be026473d8e6d08a2036407080db1c3e360c8ed8e4b11d6380c338834700d20a741658e3b045209cc6ea406981c639cc034929ea5431a2c5d940698e1a01a42188b72a53f37bc73d86cf0d8e1c3473292478cba490e31f8baa91d70a6c96f445182be026473684511c9623ac717d3971bdd23ae04c8743a3b61cfa228c15f013239ec22892d523e6380a228c15f013239ec258807b031e014414c80b90eb621743c78def08a2380c33883470392090a228c0991bde057c73d84b100f6063c02882990172114439fc2211c3d1146042875b10ba1cec3ac885b0e9a026403d80510e1a0a6c96f824f04a6360c12a81c5005e0aee9b4809308a204b60ac800a8133057c09680990e7e0aec3a180db01c64e5c98447438132057c096873f057616a4149808725f2064403d805101721d643ae876110b6213c40b874d0fda1f4c42187430582382c957838d1c8e38bc984469584b223aa1c6c38d0d560dac34a474382be4be404c812d0e7e0aec3a185a886d7021c0288417244e1a1c1b55227882e021c02892468e87019c14e8e4d00f606441498743221b476c7234743a29a4a7402880b90eb2216c3f6875d109e1f4c04384170d4e0dae27184df0b8a11bc1f7839308d50aee0c8807b068e1d0c14e9243010e1d0c06a846d073a0e4c014829d052208c48a692f900a21c3c38680b9221a1d643ae875f0ec21c8442d884f1082205c3f687d30f7e210c94f836f06d6489c8e5827f14324bf434b92a10576384a97ec2fd00ba18e410952a180a21a5c1f882bb0826383a3a1c06505220174118914d010e4be403380510e1e1c3405c87590eba1d7c42d884f10821fb43e987bf0e864434390836b253e489c8e585e1097209fc23480d71772286427682bb1c1e2ddc2098e12a44f1c349138e18a53f1c345da914d010e4be40288bb90d0e1aac7098417248f4e2c1fa83930b8a4d8c235510da5f20a4402880b90ebe21043df875d109e1f4c3ac885b0fda1d348a6870d1cce3884886838d06d6489e15f8bb8a21b021c95c8e751c5f096425c88eba6ca4da23a1d2f900a202e43af88410f7e1d0c390836f06d60bf41c4805d0e1e0b34075929f05020b223a1c0671c9a4be402880b90ebe21043df875d109e1f4c3ac885b0fda01748a68e671cea0e341b7836b05fa0e243a1863904291d0e02880b90eba213c3e9808727160e4c9cc846c8e7f0264096815f1c5e23ac39f80e101b6038c984829f0e851cfe0af812d013238bc47585a9010e0354236839d07260a148a692f9032201ec02880b90eba213c3e9910d053e4d4c39f863f268d44360af85a900a24abc6f192a11c8123ae04380d508da0e741c982850d8e4534367865d25f2064403d80510e1a0d1c47580b901b6038c92a92b90e422ec431f924691d70a1436386cf0cba064438692270ebe21043df875d109e1f4c36386cf0cba4be40288df11cce396c47584130b9a0fba717c12d221a38bc07080db01c64c248ed87429c5f02640af910d0b520a4c096914d010e4be40c8807b00ce014405c875d109e1e1497f935326e24bf425c846d003a38ba9b8d2f900f606442d4829300a202e43ae884f0fa61d6442d87ed268e18fc3539384a68f37741158de0a5ff057c97c807b0322026488685a90526014405c875d109e1e143e9875910b61fb4096914d00ce39349a3937125fd4e2631f9322a5ff01ec0c8829300a202e497f9322a6e345341c6929ca68f4bf472f52ffa5fe4a72991d1db1bc54bfe3b0881710860a4c31f939c9c9b021c72652fd8526019c028870d1bd6391c0e4863f070e0bf4103529da3b6390a886c15f0d8e04b48a686cf0cba02640c8807b0e1a0d1c88692278e424dc28d7c39d01d61282886d10d01b6038c95c510d9be20a44363914d0d9e197497c805101721d643ae875f10b6213c42087ed0fa61efc425914d1cce021c97c806711d60e3473a8e4d897203e4991846c871b014420b838c91d71c345d8820506dd0e3604385cd0b8e0fbc26e839308de11aa04cc15f01320e3496a93971bed0e3604c838d11d60a9414d8d979bc6088470548eb871a057c04c85a9025a4bf44759331051a0a5c8ed8ddc91d7021c3868253005211ac237846d0972073412782550d8e4534367865d25f2064403d805101721d6442d874d0fda4da48868489014e23ac2e389e1244e13846f5863f1cbd2786344868b2452056c4f045a980e639321c6cdd9044637d204cc12d010e057c97c819100f60144387838d01aa0a14234846d08de00a400a8393073a026496a829d237637e46f98d970066104c07091af017202243ac827f10b61d343e38097077a493c30c81fa813304b4043838d01aa11b401482850e1a16a414d82510132490e07080e30e874e4c8e58e18813309540af86c7025a4534367865d010e11b41ce846925f20644386884b0e4223ac26791cb26e201ec02880b90eb2216c3a6808708d211bc0ad809924e235ac6b8863f0e8523ae388870f0e1a1284053939b2485212e6f8863d844238822d4c12d010e0e3406a846d072611a4237828502be46ec7028d9711d6036c8d7438d825a021c0af92f9032201ec02892fd071a017496a91bb260a02e42d485e1097237e49a3846c8b534b5498280870b5216ac6ff834501864e221a2d2d51bfe4be403d819100a2) (q (ReplayFast.packedGroup 6 0x47cc72e9233098e366c2f385451cd7052473553aba51e01a498193ad25be4eaa9d6c0672606179c73393ad0a8a052473c53b3853a1a829d5c06900ce4c0c2f3852d08a20a441a3939d01324eb49d593b1a66a1a6a9d7d23f1b394cd61109334a7570a849d553ad9cce48cc6d04099831e01ec04c53aba6060d6c03386d30d8e1c343508e6700be48cc99383251b420c1c4525303898e132c733528f88a20a4403d818f00a202e43ae884f0fa61d6c42e878f0eb2216c3f6834700d2019c386928f23e64c0c2f385e30a5a17a49d083ef07ea00241ca82431ca21c743438b7709c610ec73453a18832105c73585f51cd14c0e228829100f6063c02880b90eb621743c7928f23e64e8402e875d109e1f4c1a380690e1a035425e8e69082e4c0c11e825527523854355871d17714ea606180d505954e962f484e2a7434a3c34283e908a20d1c36786c70e1a19748f99355a4962eb69148baca51f01a494793551cde4df626592dea6ab1144148807b031e014405c875d109e1f4c3ad885d0f1e1dd40348067236e4d5406a82ab0bce178c29683ef0832105c9be528fa74a4ccc228829100f6063c02880b90eba213c3e9875b10ba1e3c3ba875910b61fb41a3823106b601a403391b727424c5c9cf85e7055e14b494783f6a74b01a49d2829d26aa39bc9d3c4cb0d414d5602e8451052201ec0c7805101721d7442787d30eb621743c787750eb2216c3f6834700d2019c38691b7273e105c9bc863d07de18e4237845308e614b49aa88e10482179c12a80c3099602b46c253a580d24e940af8e6ea74b1144148807b031e014405c875d109e1f4c3ad885d0f1e1dd43ac885b0fda0d1c0348067236e4e8498b939f0bce178c150852d1cea0fbc2fa93a3883239e29d0c06700a2105c31e83ef08a614b412185e70392132c6f8539f80ce014498b85e70bc614b41f783f7083218e4352937d9cea17d473c5317897a132c73a463d80a2105c1f7931709b911460c7806900f61c3431e8087229a130c236802908a23794959934f04a60a6c9a984b5109537962279273094e44146ff445180ce130c2f3852d010e11b41ce8393005245341ad80510e1a1144959934f04a64cc414d80b90eba213c3e9884b26a601441f783f7082618fc6f244518986021c2368393089e014493984510fa6213c3ae80b9050a4ddc982463d80d218f49be84ab09624e168828e68a6fb18f414c818f00d201ec033805101721d643ae875f10b6213c42087ed0fa61efc9be92d51bfa4c046fd9233098e36342f3854502923802980d2d500a20e6422884bd260237fc6f986ab082e138c98b83ee88a3019c02885e70bc614b41f78419082e1142980c29d07324b5402e829900a2030c25e8dff082e4de41f786390a5a17742f4821509c60bf43459300a6fb18f414c818f00d24c24096937d00d24e149cec0671bce48cc2638d8b0bce15140a48deca70b019c9c280d50bce4ce4919854504424e6e70e81491b1d4e4e8828e5ea70b0214033870f0e1a093c129801b039a0a0c99c84c726e54df614c818f038b4ccc03d805101721d7442787d300ce0e640e28ddd26c603542f385e30a5a0fbc20c841726e337b42fa8deaa6c702143868253039a0aee1138dbe838b0e6402880b90eba213c3e980670c7e4de41fb852d0bce12f49be412d810a01ec02880b900d2019c386829b25a623ac127825304aa006c0e2812d264e0aec72e5327898e35a607a80d685771d6c42e873b0eb2216c3a6807b00a2373c6bd8031057504b603d805101721d6c42e873b0eb2216c3a68d69006208746f48d6b073204b26b4c75b10ba1cec3ac885b0e9a01ec0288dd11ad20e64017812d825a024a984c29900f6063c02880b90eba213c3e980671bfa37649938dfb2466131c9848d8ca64f019c02883990c7e0fdc9bc852d1bfe12f42f3463d80d218ec31e5313a20a39d231ece05010a4acc6f892fd0c794c262f380fd060e14b48ff52ff897a17d42f152fd9c0a02149598df1043a4c4a31dc4cb0c764b7e15592fa8c77019c26585e702be38bc31d8e59246615143a192af9c0205246c64e599c7639746fd84a524a2397a71dc4ad094e37f49288e689c5f0a2c14a8ddc8c77019c0af818f00f6014405c875d109e1f4c31d93531bab132c2f3852d031e01ec91987431bb202646c64743854e1cfe32686a48c77019c26585e70a5a178c028930707320fdc1f786390832105c35282a708a337fc2fa8e0082bf132c96e409981fa0c1c8ff406982be0264034845106de392c3a18e2e86df18ec03d818f068e0dba31dc0db01c64c9a1b7ce7b052638ec8a68e65096a021c02880b90eb21d7442d884f0e9a1f4c3c2873f06de387c31d88dd1ce6472c25c86951b05237638686ab17721a3c5d9463b80a202e43ae884f0fa61d6c42e878f07e2089c00483951baa08f472c81cb0c66013412a81fa86df453471d8e7b1cca12d4149805101721d6442d875d109e1f4c3c2873f00ba1d7c42087bf0eb621743c787ed00ce0a747268e730c764e2c31c8211042a071417e82430d1e0dba31dc29d0526021c1c9800908da11ac12180c308de18ec34484de8e7f39ec1498e65096a019c02886cf0d8e1c346f7865d039218fc10388dd07ea0bf4183852d0286367a228c09900d2380c04392b31bde114439f4e3ba29a399420984171cb2) (ReplayFast.packedGroup 6 0xfba0acc4c501aa129c3ad875d10ba213c3ba87d3025a4dd49c5412d831e01a403d80070732059c1a3930680d301a40ac812d01c2038c5c191db270504b60968e4908c601a48fe8e5688c704b42318e49a5be47f41608e48a3fb476c724446388c601a4033812d0bce14b40ac92290b5212ac72491db0e9e4d4c91991fd04424e728fec07b02aa37749008d8f01fa47f48ff5229825a49e4724c46300d2019c09685e702b21a3672192330a8a36540a48e4888c701a409681590d1a118c91492df05822e0a914c4630d1a04b40ac806900f6014491485a9096a4d543a787d3109e1d7405c815d220a1b1c1f486cf0cba37ac31f8b7ca453118c096815900d21a841568b83a20a391a231c68d00d2019c09685e30bd2179c296815900f60144253841708c64b5496f85a9058237dc70582930d56138c3f887f3109e1f0c3e9876307ea02e40ae88dc88c7105c253868d00d2019c09685e30bd2179c296815900f601446cb85a90e9e2e0c0ae80b9175a118a5c1c6c707d21b3c32e8b832451365e35082ad1b2d1a3603481590d1a4432976c315070d1a36991806700d204b42f18e7102b24bb40ac8051025a01a403385e70a5a178c2f49323053a105c35085a9094e01ec386839907de1f3c3e9885b109e1fb43ae84e309ba11cc229868d0172057447080f527551a3696a82930d1a35b44d580eb2755442e31c910aa64705640349323221b44148865355896a0fa403385e70a5a178c028935507260e649b8924b27420fd29b8c08708d94d5625a80670bce14b42f1805107de0fdc20c863f26e14c8e0ac812d25ba16a49c48051025a01a403385e70a5a178c2f4815907d24b742d4841726aa118c25a86c70d9e197403d9323245312d4914910b87ea442c2714463896a0fa43ac875d10b6213c3f687d309ba0fbc1fa846f0726118c9255355882e05641f4812d25ba16a425a86c70d9e197403480670bc617a42f3852d00f601441cc83ef0f9e1f4c42d884f0fda1d7427184dd08a60904991c15d01720a5c99142418e1a2ed43458b7c825b056403484c7099604b472182411c260b0494ec2211bcd09060ac8069098e4a74096c15900d2132c25e812d1c8e090470c82c1254308846f5424182b201a425e910d025b056403484cb0b52130c251807b00a21c3420b812d0526090495082c11c8a382c33886ab176634b40ae80b90eb2216c3f693138e4e138a950c069099609040ac85a9025a0a4c26184c7094601ec02886cf0d8e1c3432e93330ce22eb405c815d1cd72df49508bb4975b1d7442787d30eb2216c3f6841700a20e649bc83ef0c7e14b46ee85dd0d564e92120c15900d2130c9768e6b02b201a426585a9025a0a4c06180d500f61c343388bb5175a18e49bc87d10596217412a878f048139ae03484c302b239ac976d1db1c8939ae251807b02b201a426585a9025a0a4c028815d01721d7442787d30eb2216c3f6841707320fbc29685dd0bd21a9c2714bada5422eaa096c069099605640968bad25aa0b046fb4bad80d2132c09681590b52130c26384a30d9e1b1c32e938f038a05745be8b838c7e23746ee4b7d8e1a2eb20e2c1c50e9f0a3414b8ddc825b056409692d525d904b60ac8069099616a426184c7097a1b3c363865d025a2dec3a78e6b02b2476c6bb474f8e221c3c0448473093a1d3a5bdc70d26a91d3e3868b7d17061a3c5bd412d82b201a4251807b02ba056c3a78451025a39ae47592ec825b056403484cb0b52130c2518d6d025a35aa3a7c15900d2132c2d484c3094637f46f4812d852e04b2228c02f073211cc04a87510e9e213c42e87d30fde18f20acc06900ce056406c80e101b6038c9c19313068e4e14040845116e24eac92a91051cd54ae6183867115a939ae5b8835b0b861b4c363870d1cd248fc9d78deb064a0c1c96e8ad50ce239d25b8c4bd098e397a228c06902b2036c0719385010203849c19313068e036403380610d9e1b1c38683e91cd6178c9d592dd08a24ae432e91cb08d237ac24485f70c7e394c2268b70a757017414e80d69cd701a42618e6aa70b44146bf4451a5ba44147348e750ce211429c1d1051c314c4e88292479afe23ac6ff4e6b82b2038c06d80e100d212f498b8e691c3235fc47591f31bfd11461f486cf0d8e1c349238dea82b301a4735844f229a130c0ac845126264e4c99cc4ab25be46d2989c069098645346f3931325ba4ce2989d14d089e46d4255939288a305640348e6b098612d4253845125be4a3e26192dd1caf44149c14e538832104c72b4451a62601a20acc06900ce39ac26185e30bd2179c296808708da0e741c9846908de45342288291031e01ec02880b90eb21d7442d884f0e9a1fb43e98e531c9e00cc0ac939d1ce2384c938925504b2025a938c41d09b939c6043846d073a0074234870f053a393406b80eb03850566735808700d2130c236839d229a019c2f1846908de0e4c2f3852d08a20a4403d818f00a202e43ac885b0fda1d7442787d31ca6393c019875b10ba1cec3a685e9039202640058d9902b2151c9388e6108421372729c0510c7a0fbc20c84131cae17d47294e6b80d2019c94784a30bce4e147388e5d246615147358d9a8cb30aac32c4e7180d24a3c9c284a500ce128c2f385c300ce4e4c2a29105275e05247385385895a129c9c2528f88a201a4033928f2756))) (q (ReplayFast.packedGroup 6 0x205403486cf0d8e0fa432e8e611bde37ac6f88ded8e4248a4675853307d637b42228c249cc3063c03d805101721d74427878501aa0324034870d1c9e18fc5cb8ceb068e0d943908e032432081a727c0690e1a39ec97e87d9868e1a3638f8b9c8c7b0354067818f016a01ec03380510da61b1c26284bf099239a47398deb1cbe0e6414a80b90eba213c3e9937524260fdc6ce81598a5a1f6205ac63d016a378c0ac806900ce393c2f385e325ba14b42f485a90d1a1b3c36383e9082e08dc31f865d0f9e33ac673885b0d121fb42714e4f80d201ec26384cb0986390c2d48e450c7e0e649bc93851b9f1f446e6c85d0fbd02d605a863d8946129c25584a525ba46d205ac18f02b201a403d806700a202d42f3852d25ba4cc405c875b0eba217442787750f1e1f7c3e982370c7a4eb49ce805f229a48cc04c935f261203d46e4c0850536035a31ec0670bce14b496e807b031e014405c875d109e1f4c11b875b10ba1f7c3c787750eb2216c3f685e30bd2379c73380991b32151c730842109ba11bc31e8e5d1af7021c234463d80d201ec6e68473261635ec4758dfa846f014420b8d88816b063c0ac806900f6014426384cb09864cc405c87590eb61d7442d885d109e1fb43ef87d3016a379c6f48df1073247f431e40b580f6063c02880b90eb621743ef878f0eb2216c3a684c3098e035406480690e1a02d420b93031cba373c22e84590ce2000472740b580f6063c02880b90eb621743ef878f0eea1b1c26586cf098e197426180cf00d202d472e8dcf1b9a116205ac07b031e014405c875d109e1f4c3ad885d0eea01a4033870d016a0d1c0b38b9701f6001c07e863f07de4dfc6d040b580f6063c02880b90eba213c3e992fd261218fc969937901690566267806900f601440ac82371bf237247258de31c8606448a68e4525ba4cc42d480b90eb621743ba87df27064e126fcc4a9094a35d26e4c23702b201a4033870d25ba4cc49da805f1b9237bc6f88721173a25ac1a38dd9053635a26e4c07b031e014405c806b229a1d6c42e87df00d201ec3868dc91bf20d1c5ce82231c7e4c2c9944df9a29a1d7c42088150eb621743ef818f00d201ec97e8e790e42174c61285eb1bf20a6c39e845909ae33ca6fcd2731c02116421484711bf14ed636786c71cca399c32e872119d64e96677868719e54e2607a81bc846f0564034807b00a2032406a84a3046e392c7218191229a132472293310b5202e43ac875b10b621743a687df270a00049c49239a47237da9c4c70d11d6093c6bb825508e6025a9c2d30b08b237dc23988eb1aed4e0e8a68e4500d201ec388870f0726001c1cb81631c8208740bb8dcb085618cc0269235093a0f82994c7211cd939e67368e0308b223ac2398d82846f056402880691cf2128c03d818f266202e41f6875f1082205411b9328a57b1d6c42e878f0eea063c03d91b525fa46dc95e5329831e128c6f793231be108de8a6875f108220543ad885d0fbe063c25180691b924af411b93238e424c1e2f685d2846f128c06a80c900d201ec11b52bd8eb621743ef8775031e128c06180c900d201ec8da92fd08b20d1c237847108e6059472d8d8502ee011c0554237846e39b49858e02a4531c842eb4dc98eb621743ba818f00d201ec0038167044608741a38dc887db01a43868e651bce399c3908b9d068e0fb273cc18f09460354064807b0e1a13142648e5d1bce0a5405c87590eb6216c42e874d0eea1e3c3ef8dcf08b200048db8e4f9bf623ac1278d7b04aa025a6e7c2950186032403d846f08e211cc7278d7b11d6011c6fd9329015937360c7807b236e0fb66fd821d25a6373a0acc06900f6014436786c707d2129c20b815925ba4cc432e83ed1c96378c2d481910c7e02e46758ce70eb21d74344885b109e1fb43e984e30b9236221f6c15925ba4cc420b84a700d201ec0aa806700a2063c05c875b0eba1d7c42e884f10821dd43e988151b1214b407a83ed010e11b400e802701ae0a6c09f8dcc87db1d7442787d30eb621743ef86c707d21b3c32e84a700d201ec1f6938b1cf2492c31f845923fb4c2c2398dd911d635aa73cc4a700d21b1c1f486cf0cba0fb43ad885d0fbe105c03d870d1cf639bc97e853308b20d1c73c847116da10fc72d43ed87320fb47368e6f1caf1c846754d8987d20fbc1fa839307324dc49258e6e82b3105c25383e900d201ec02886cf0d8e05647258de3032236242d493310cba18fc05c8ceb19ce1d643ae868910b6213c3f687d309c617241fa4d8981aa129c034807b00a2131472283991b1239269ba93789b131f443e9885d109e1f7c3ae8459017211cc14784639aee23ac6fb4159894e0fa4267807b00ce01440c781592662133405c84630a5a392403d818f00a202e43af8841102a1d6c42e877501aa032403481551b9a08dc969853b1b1208746c544638eba213c3e9875b10ba1dd43ac885b0fda063c06180c9082e129c034807b00ce01441f78393000e11ac0b1846f02ee13742f481bc82b3063c06a80cf0192129c03d806700a21c34231852d02b202e414882951bde376429d82531b16009409f4e49819e1b4c36387d9863a050a231c4c5031e03540648417094e01ec028870d08c602e41488295260e37641cc88eb049e0fbc6b582550fb211cc95e936888c701443ad875d10ba213c3ba87d3025a) (q (ReplayFast.packedGroup 6 0x476c886873c868b476c1a28157016a0a7496a805d00d2019c5b886a11c9e39045b68e289c9f391c2d480f91c9a396c06b4b6d8e1a2db2714ce051bee37fc39080f912d6035a5b8cb710a7238a47278e791cc2382273cce470976390a730c70d068e1c845ce4e4f8a7239d425d8e669c5337fc25d8dfa8a7312fc2648e5e868b476c1a24451817237343ad434582ae02d414e92d500d201ec0338051068a1a848dc80b90eb61d7442e884f0fbe1f4c71484511c9e0dbc2f18e710a724e841cc89dd273d114603d8051016a4b5414e8157068a1a848dc80b900ba01a4033870d08a22db61a38b9d11b21c8406b80f91ce90d160ab80b525aa01ec02883451af246e405c8b6d1c8e12f47254b6d8eb621743ef81571af202d496a806900f62db41b784bd09864c5c4ee8e689af3132c25f8e72868b055c05a829d25aa01a403d806700a20d148dc80b90eb621743ef8d791c5337dc72385a91c9a27747224d7980f6014405c80690e1a1f64228c75f1082205403492fd0e42174c3988cf2868b1c3425f8e470fb237fa0abc0b5053a0174034807b00ce1c341a28d79031e06348ed80f50e7a365406b85e70aa6020404388d91c8635dc722815708a135e68ed8345016a0a7402e806900ce35e471492df1c8216a47258e43229a4c9c72dcb2d1c89390614e92d500ba01a4033870d1c12179c2f193ad1ce238b41a38b9911b219c49938e5c9c5b37ec2a98545255d38263868e651c0639ec8a683471c1239b2714c0b51af24b540348e291c5a37dc2d48e43229a4daa6bcc345016a4b54034807b00ce014420b8d791c8246e405c875b10ba1f7c7278df70b52392c4ee85e31ce23912727c75d109e1f4c3ad885d0fbe1dd405a92d500d201ec033805106de179c2f1852d1ce20fbc29c800726c10dbe034807b1cf6380c1b789dd1cd939069d980b49af30d1405a829d25aa0174034807b00a238a48dc80b90eb621743ef8e2d1bee16a44ee8e45010e35e2716c345016a0a7496a805d00d20554033870d01ea035c46c896b0e424b9a492c473124938a605a829d0d420d168ed8344972b13246cc81471c5927761cc930a8f7f0fbc0038399026e366a2fac70d173a2e542e48b8c868b0d142fa818f0e7a131c72145f5868a02d496a85f500d21efc6fb8e430b524534263936c8f7f02d496a85f5237201ec02880b90ebe210440a834500d21c3495e93230f7e0d1c5cc8b9d0ce21a3c5cb86551cca130c72e47bf9c06131c6fd43458bea02d496a806900f61c341a2818f0e7a37dc2d484c31c8a19c45cc815708a227740c28d76868b02d496a85f5237201a403d805101720d143ad885d0fbe1efc72585a9098639141cc93848f7f02d496a85f5237201ec02880b90ebe21043df875d109e1f4c3ad885d0f1e1dd41a280c3053a01740348b6d068e059c0038005271608f431c825526ad2db696a8e03098614e63af88410f7e1d7442787d30eb2216c3f692d525fa4c046fe4345882e17d406480b5053a0174034807b00a202e43ae884f0fa60d142d485391c4a2db431c8211039608a46e54b6d80a202e43ae884f0fa601749c5822907260e546e58e4103960134081802a8a73170c1f486c70da215846ca853b19560fd43478cb0868b01ec02880b90eb621743ba84cf07d2170c26684170186032405a829d00ba01a43868345068e2e747148b6d02ca059c3908e5b02ee03ec1ce846b00960f3409143458ebe210440a844f099e02d414e806925fa48a429c83449b13390c6fd87d91cc91cf60c781911c9517d605a83ed853a49f2096c75d109e1f4c3ad885d0eea4de49c5812d1c8902d68ed80b507da17d45c18e4a8beb02d41f68e4701f201a403385f525ba16a439e8e4300be45347228b2d01ae0a6c91c4b2d810a4cbc4af473d8b52378c36786c707d21cf22fac0b507da391c6f180690d9e1b1c25d84bf1c86197431e85a887db02d403480670da61b1c1f684a31b124b742fa9393229a48cc192932b275a497c1838b310d222cb22fac4a300ce178c03481550e1a0fa425a92231cea021c2348e4d0bc217d4275829b1ca64b9c5b64d899b124be473d84b509624d149da4d8989464b721f6c18f016a01ec02883ed1c9e4b7499880b90eba213c3e98d8926aa4e741f680b51c9e063c03d805100ce4b7499880b90eba213c3e98d8926aa179c29685c3013244149d74d8980ce179c29685e300a239d49d685f527463622727c0690d9e1b1c25e84c709964c5c5b88deb0e7b197431e43ed816a01a4033870d07da4b7439e8def1bd637c439080f9173a25a44b580d7068e4b8a39ec18f00f6014405a83ed25ba4cc405c875f108220543ad885d0fbe01a43868e4f07d24534730873d068e2e649868b9c8e7b45341f4805f00ce46dc73c927305361cf28dbce731c0603e46e44e7980be063c03480670e4248a44b585d30bd203d406b829b1bfe39e420684f89cf317a4296806900f6018c22c846f09ed018e612805f0726102c331806319e939860c7807b00a202e43ad885d0fbe1e3c3ba80690e1a39d497e91b501f20d1c0e491b708b223640b2823d08de02440bb8255015e3612727c0690d9e1b1c32e93b51c9e18f631f8ce719d61a2467443ed816a01a4386863d266239841f684bb1ce637ac73a8721173a0d1c6ff92d3043a374a730c18f00f6014405c875f1082) (ReplayFast.packedGroup 6 0xd1c1838acc80c702d407f806305820404096c22b04423782080c12d016a03fc03182c123ce4d4c3a7807b02aa019c0288ddd020202e40c892012466387a080c75b10ba1f7c0808df3054a2db2080d14d1c2a01a403d867126161174676839709aa383c2158c2280c703fc096806900ce1c3403181010cb24b5433983450d5608dc5cd8e09068e38b42f3434581fe196496a91b900f60144034812d00c619cc0c780b90eb621743c7877502aa0d1232cc0630512018c09680690cb208dc110939d1bdd196607f8e5b00c5040603180ff025a01a408092d5237219cc0c786588ce716a47218df70d5645343b5465980f6014405c875f108220543ad885d0f1e1dd496a80ff025a01a40aa8659098e382499183448cb31c347338dfb0d560d1c5cd410180c60a24034812d01fe040426382211be208dc6f743459c0a4b9c39c42378d561c8467941018d9e1b1c733865d12bd018e05a80ff025a01a47058e131c420d148a680852566385408081571c3e1c849d2806282af019c2f385530a8a4e6a031c18f00f6014414c80b90ec2205c421875f108220543ad885d0fbe01a491487210a5a174c34b84d909ae018c22c4101816a02149598ddd046203545b640ff825a019c38680ff055a0e1c08092df062a2e52080c0b5020208dc93c41019c26132493c40ff825a01a438680ff25aa4b7c26584c91b1103fe096815700ce08dc07f818f031a1cf472191d91b2903fe0968157046e02d407f93b11bc503fe09681570d0a02d4034807b00a21c3414580b90eb621743ba8659068e2e645ce8167020203fc3398b970c0e1bb43208849a65a20aa339c64d266a379a32cc0b5025a055c11b938d0e864d4a11bc4c92539055e34280b500d201ec028870d1c16384c0c7914d09921d0c70a86591be64b5c6ee8e2f17322e7499a80b90ce62e5c3ad86ed10ba19043ba882b02ce217c08080ff109104b605a80690d9e1b1c1f4812d02ae0b048f3865d12be1e146ee863f2462339a0abc0b5025a055c20b806900ce014411b92d5068a258c0c7873d0b52179c2f186ab12be14b42f4910a92c704b411b92d5237201a405a834502ae105c03d805101721d643ad885b10ba1fb43ef8acf0b5237dc35589dd12c6137c9b28e44959f04b411b92d5237201ec02880b90eb621743c787750eb2216c3f68069016a0d140ab841700ce2b3c1a38738959f38143558cf309c61c842f485e31c0508de05a812d02ae0fa4034807b00a21b3c36393310cba08dc05c818f0b52257c705423787d21b1c367865d00ce1d7442787d3046e14b42f388d51cb6257e355878491ab0fa436386cf0cba382c6ee8e211c3e1efe390863f19d504b60ab9279016a055c96f812d031e365a096c417016a01ec028812d262202e43ad885d0eea1e3c0e2873905770d1c144c2211bc5071603d8051016a4c4405c875d109e1f4c3ad885d0eea08c403480670e1a4b5c46a816701f6001c07e83ef26fe363a096c0b5038a04b471782891bc504b60e2815700f6014405c938d269e0a9c98a812c838b02d47058df3269e0a9c4af4157816a01a40e292d502ae0b041a282bb031e1cf42d48df709861aac3b5ce450ce233b215dc069016a071496a815705820d148dc841700f6014405c87590eb61d7442d885d109e1fb43ba878f0fa60aec39c83470b521aac9898cf28e7301a403d870d02ce2e6c00282b904790d1638692d71c422e643db8b9c857737dc6f98e050d5633cc67687210d1e380c9bc84c31bf9055e0e280d500ce1c3426581570e7a4bb49064157898a132c0e292d501aa105c1f480b500d2019c02886c70e1a1b440ab838705fa0c542b082bb0e720a1c1a28cab04722e3239cc41700f6014405c875d109e1f4c3b287bf159e39249a843459c3e14ec6c742bb87d2380c6fe8d8d07321ce429d876b25c20fba0abc4c501aa02d403d8051068a13140e292d501aa02d403d80511bee37cc1458156838b0fa405a80690d9e1b1c15d865d038a063c0c885a90f0a1aac6ee8e1f1c8218fc2618ce70ce24cca3c2ccf319da1a3c67441c5816a0aec3a780d500f6019c028870d017207143ae884f0f0a2dec1c391e705fa49bc9a34b7b816a0aec3a781c5046201ec02880b907d21b1c367865d00d2393c73882211bde378c6f884c3068e2eb45bd4e7187d21b1c367865d0e1a377496b8e210c7e2e5a727c0b500d238a41108de31cc237c2714ce0b1cc238823a7d3310e9e479a0e2c0b501aa032438684cf05764e3c129802907d201ec02880b90eb2216c3f68e291c9e13340e28e5b844237c2727c41708d611bc26f86ab10950aee05a84cb057606449ca42bb816a0aec1188e4f24f60a3c6ee4e4f81aa13149b78e4980f6014405c875d109e1f4c72442bb8e1a035406480b500f64e3c12981cd1c9e396c14482ba9cb7035405a8e289c9f0354262805101721d7442787d31c821a7431c822126f237a2720c0d51c5337745b6c21d22cd257e05a807b00a238bc0ab4345a622055e05c9375025902d60348067016a017496a829d02ae128c1a28e29261e1a8497c8e410b5212c45b680f901ae25ac348895e9c834be403480670e1a38241a3939311b24c9a714c34509460a741f484ad09662db472692dd24452db67398e691ce2178a1a2c4a3094e12ac2528df9236a178c32c8e711cb9055e0ab8345031e))))) (q (q (q (ReplayFast.packedGroup 6 0x19660038dbb07d24b1c36786c70cba369431f868d2366130c6dc86591cad1a360038673a5a608746d14659800e36ec6d2863f07d21b1c367865d0532038c26784a300a202d42668db90e42266c05c87590eba216c42787ed0fa6489a31ec7110e1e020c04080871ace12744928db28c770a546ec412d825a001c29cc2bb1b5910be0418175003235a2096c15706de04b496e436f800e019c06d80e31afe06046da412d800e132c05a84c9098a128c064812d0522055c15080670e1a10bc1b791bd1b6910be00380670e1a46f46d8436f800e019c3868069237a36ca096c157025a4b540038da705771c34041816580ce46f20abc4bf25b904b696e82bb0542001c06484c5099613240ab8101025a02d414a81648577036c071924682cb01fc25182a1000e014405c875d109e1f4c0348db51af24dd488f92131b39040600380670e1a36c40808dfa82af001c033870d1b4a04046ec412d800e019c3868db31bfa04069078174816b064c0cb8d9f223e36e2034d37500cb014403f874726f1018e6f185a90d9e1b1c32e8e430c7e339a003c065016a001c034806300e60b04096822124bd018e034927f016a018c00384a31c324b7c9504069800e01a4386810102ca4be40ab82bb068e2e645ce869123850aee003816525f2018c94485a91c96453425a939282cb0aec0b282ab24ed059615d910506de4e440b2436f800e05941109260868b096450842bb8202001c251806300d2019c36986c70e1a391c96f83471bd60aec72f914d1cd212bc9d7923f060e0c9456642bb800e128c96f8063095a12cc734928f1ce5059600384a325be02d40318e19000e05948e984af220a387a144d2f715c905960038063016a12b42598e15251e387a080c00702024be40ab91c3096a12c48828d7482af001c97c80631cea39cc25a84b127264534734412da3aa3882080c007020237dc0969273089e12bc31d8e02825b12cc71d8de51c050406251934f0e863962003c0b50202001c0ab82c10259055e003810100c6019c38682ad070e055c143865924fe0bf403d8deb062a4b7c6ce85391af203f40c6934082af001c080806324fe37fc04292b32541001e0808063016a01a403d806700a207140ab92d5266e02e43ad885d0eea1e3c3ef828905760dbc0b28e470b52390c8a68e45165a19c4985845d000e00242378163047e05dc12a82591aee03b4057416596e24cdc0e2807b0e1a0d1c5cc88d902ce05941a2800501fa05dc11e825504b2095c92a863d26be39843388e09246639721b7c2bb0512018c0e2807b00a2040405a815725aa4cdc05c875b10ba1f7c3ac885b0e9a01a41b78e470b5227747228087239612e434a8d7686df0aec1448063038a01ec0288101016a055c96a933701721d7442787d30eb621743ef878f0eea01a4033870d068e2e645ce88d902ce0594003800502ee08f412a825904ae0d14217863d1cc21a3c1b783f70a5a179a31ecd85246e375a217c70d00d20d1c46c8b9d00f6030c25e84b906de4d2c39080a90092375a1a2c70d173a2e643db8e74857704040ab92d5045637d2144c063038a01ec0288101016a055c96a933701721d6c42e878f0eea0aac15d83450512391a1a2c2ab00c601a403d870d068e23640b38165000a05dc11e825504b2095c93b8d7f1ba64b7c02480c301510aee15592d51bfe0a2625f92fa82af018c0e2810100f601440ab933101721d6c42e87750f1e0aec1a2828900d2018c1188b712662071403d870d068e2e640b38005047a096492a822124c637c21a2c10105120aec03181c500f601440ab933101721d7c4208815016a01a403386591be2379c6ec939d1bd612ec6f7842f0e420d142e942bb82ae04041f4863d05761b1c367865d016a01a43868b99173a2e5c347884a8c7b0404144806900c6055c31e86c70d9e0fa432e81c500f6014499880b90ebe210440a875d109e1f4c08086591be2376433993551bda37ba339c0d526c5196611081008c7b1b1c36783e90cba37ac31e8e7482af018c0ab81c5831e2e0c39e4157838a055c05a9311020201a403d80510e1a02e43ad885d0eea1e3c1108de3068e23640b38165000a05dc11e825504b2095c6b592371b7d0716080815724a24e320abc10100c64a82080c063016a01a40338e190202055c71081c51c26474c25d86591be619c4218806b18451966152842e838b0b046ee8e210d9e1b1c387870d07d218fc32e8ce7172e08740e282310ce208d470a8a43239609fa0e2cdf3054a459a0abc10100c602d493f8e188203018c05a8e1900f60144705818f0202388414c80b90ebe210440a81c51c2612ec7058e21031e01a403381571c3e38a43908df30ba610bc1a2c5e9018212ec21884f8838b02d4705818f00f601440808e21053202e43ae884f0fa61d6c42e87df00c638640348067068a4b546f981c51c5210641b792ff1c390d167108e1911aa12f49aa4101816a018c70c84bf25be018c05a8e19097e382c0c7806900f601443868e2f01721d6c42e87750202384c3a1815725ae1a3470f4101816a382c0c780631c3201a403d92511be64b5c0e2816702ca106420980fb02ee3874707804b0a4e048a031c0b500d2019c36986c70e1a018c25184a7095612946fc91b5267249e48e98345229a48cc7228de9020218ea1a2c4a7253904061928d9b01ff) (q (ReplayFast.packedGroup 6 0xc0c71244378da21b1c0af856102ae1c341a38469268610dc6f48e5d1cda0c1c29d8aca88d31c345668b8d026a362c17f8d92886f1b4436385610e221c3c38693430b5637bc732830715aa2b2c2298537158e39dc24e84970076110207fc6d30d8e0c94003870d1a7a34d46a5910101fd05960ab82a10da61b1c19280070e221c3c69f8df71bfa37646c6805901e20c1c0b284c901ae020445c88b3085f127422988aa82cb363436386d102be37ec2b08e030a7616ac58f415982ca05649a6812d046d0e366f882ff1c7d0c16338929e846f001c36786c70e1a34f46a58d551ac60d1c3388b99220248cc32e92431aa5056696e805b000e1b4c3638159046e34da0acc4cb00b6001c36986c7060a056411b8d5e860b016c00386d30d8e355411bc31d02eb465c09e41598992486c251816500b60194904817510ba1d6c3e888130172220c2d584c92436128c0ab805b000e1b4c363870d1a96355c6a9834707322e7411b81590ba108de2e4823682eb16ac26484a302ae016c3ef82bb02ea391c721839908b211cc0338d76857716ac003870d0fb2352a11bc4db07dd05d62d5870d0fb105960038d3f025b016c44140b39bfa38142588dd900aa1d743af884f10821f4c40a812d0166380a096c0071a7e37f470284b11b4e37dc39085ab016e174c2eb85711c0210dc91240b79c0a1b3c3638dfb0cba1a3498f40b3a466179c6fd852d07321a341fb4077808201da033c03b23ad01960328291051e378a032c63b1bed00c615082cc800b08f400281c902ce37a42d58dee800f00c48e0803100ca019c38682a9070e0c540038dab028e361a032c2bb025a476c018c0070a7200c4003806700a20194043914d02ca017496a8069061205d405980b7016a130c2f385e326e211a4182852d07260e74237911f0a8e36a46d88dbb1ca617e41f78db50f9e442432c4175a29a021c227800700ce0144363870d0da20e348da91d31b6249cc070911f02ea01f4013846d08d6128c25c84c308de02e472f8d750ac21d6435582370e42216c66987ed0b8a13821c6c08700ce1c3421791bd0719196620b85038d56137a1c6c00700ce01446d48d87241236ec07084b501721d643ae876110b6213c40b87ed0fa6210c1c6937107260e746d7841307de14b429d85e71b7110be003806700a2447c6d492091b76038425a80b90eb21d743b0885b109e205c3f687d310860e349b8802707260e746d7841327010e360038dbb096a36a407084b9098636d46dc838d046d0c2626292de82cb00c4032808700ce1c340968175004e0594236406580ca0c2496a82bb0cb10dbe3488da086d738546f986711c410c2601882bb0259019615d8064860b001c03386c70da202d42f381810bc5019603292df006204b600392b080cb00c4033870d019246f403241018c9e0842034d311266e37ca032c007099602d425f836f0992128c06a8da91b6636d46d8828b00d100c600380670e1a00c48df8dac806304b403387110e1e00c403292d5053a10bc39c8659099e021c234846d235e4eaa032c031000e019c38680650202021c8a6846d1b62009c0ba4101825a0aec0804065825a4cc4018800700ce014438680650bce14b41b5844f010e11a4236846f0052009c1c9839d232636bc6dd8da5248a00cc20984b507ee1f3c3e887d710b6217440b87c70e761e1c1de83bb2586001c963860500a248246d381c924de002c10e8309060a140c91d436b8062019c03285e70bc60fa409686c70da2040488f81818bee1572032c6c7025a1b3c1f4865d266200c4003806700a202d4032844f010e11b40138393073a464c6d78dbb1b72491420984b50e420fc44cd87d3109e1d7405c80db06de472c6b340658d8e04b436783e90cba4cc40188007258e019c36986d12446019434a911f085e0c942b0829b06d601f40c08671249639b46cd87210ce50606386808300ce05d407d911f000e02d46d093671be20c1c8ff80db03011a5636386cf07d2197400380671b6a36ec6d28db90cb203e4390863f010a0a6c4cc80d680cb04b400380b52662019c38691bf01c60fa491180071b7636946d9863f00c910be386842e8cb3001c9a640318062196406a80cf025a4b5439c911f0e1a03240338175004a1b4c36386948e73001c96380671b6a36ec72691b28cb3001c01887390192019c3868659237a36d425d8db08e7303540648007258e019c38684bd262e130c6da8e6902ea19c401282531bfd1966363812d0d9e0fa432e803101aa001c03386d10cb2393473a8db51bd639cc31f911f0e4236742b086738a76332232cc12d0192019c38691bd02010dae36386cf07d21974701868d0cb1040600392c71b76369433991b280630324096800700ce1c341b58101016a1ce496a930500611ce6003836b020202d409693310e71040606a80cf0192001c963806726064c9c26181010ce2397239cc0c900ce1c34018d1bd01c6128c06a80c9000e4b1c028870d1b6236ec8a691b31b664b4c475824f00fe368c6b38255017200c4239922d012d0dae096816506d51a5618f92ac82cb1c3406481648d2319c46c6418183023612346ce050c7e376232cce051bb23634390830716910dae07184a3000e4b1c0288dbb0532196496a92092366130c05a8db901721c843ac875d0ebe216c42788410fda1f4c40a836b260d) (ReplayFast.packedGroup 6 0xe2498d82fd23a20582217d105095a39942199210800b01ec3ba878f085e001215dd105000e0aec6af438d868e018c717818f00f61c3c386827f068a0e3412c80dd142221e450985ab08aa37bc05c81c925dd0d16003870d22020d14699446d868e4414003870f0e1a350c70f85ab256a09f46e28a1104b6480c6b84463800e499c69f40998ebe02e2032c06300ca02646ec8347060a37746ec8deb0e221c3c386827f093a35ac2398259141d02660318065086e0c1404c4457894a497204cc4cb0bce14b42f185f70bd2170c02a8e2f0e221c3c386827f093a115c1a380991c3235fc12c8a13142210f62298a0e813301540c7807b094a118c6b88d8101ca02e404c875d1aca213c21e923c88c712941a380ef00aa01640c7807b0e1a037c23980b9141e1d6412c825b10b637143f6803f09ba103403744578996179c2968e2f031e01ec6f98d6d1bfe380406e84a5017237543ae8dfb109e10f61cc841525d110de182815e885f09549014305807601648eb415f8e221c3c386827f093a057c1a3838d060a386473982590b5628421c6c70f04fe1c346b88d830b5602dc50843058e1a11cc5078b7904b216ac70f415f8e1e09fc6f98d6d1c0637fc2d58473145a02de95a924e80cb38bc0c7807b000e34f46ab8d3f1a86015407284a5068e072405c875b10ba1e3c11e825504b2480c6994063800e1b4c363870d0da2019406280d10316018c6d68db31a6e369403f8055052a4c649a68dbb25a623ac12782530962368c6b38255002600d405b815901be36d499285c30e42066c89583251b0e36dc2ad83070a6a2ca205bc0071a6e11d42398daf087a36d2031c06300ca001c9538d4a811700fc8ab406380c6019406880c5000e1b4c363870d02be0c146aa8de9016e0c946cd8307071a37f40458252871b39bc386834715b62b543448ad6860b01940cf86d30d8e02dc192815f00c60fa403280d1018a1c34182825301160dbe0038d3d1a6a358c8808d5f060e10da182c38d068e0dbc182438d9c0a37646c6830708d90c163868ad5159a19c499f415fa6320192031c07b00ca034c90d92dd2446057c7228de30b52390c94883990c7e066c6ca80fd00c619c46fb846325a6372c01a800b0e7621743e892132349018e06992dd00c616ac0cf8e4a82bf1b1c03280d325ba1b3c32e86d302be01940cf80b700ca034c96e80bf01a2032c062870d060a115c05a816504a5057e6f48e6f2496066c1928d9b060e4c745a240b78336019205ac0b71c0501960328007071a34da032c065000e0e346a5406580f602d43868065010a0a6c129801b049e095447592d3031e10bc270838d02bd022e078801b0026022a0afc00702be3552270c0f90976035a1c6c065010a1c3414d838d04a5057e0038d63096234f402a815e885f01ec0c7842e88d31cac679442f816a488c90d870d00ca021414d82530036093c12a88eb25a611a4270838d085d138607c84db897a035a234c0b50e1a0194042829b04a6115c1c6c0f10719115e36386cf0cba001c69e8d631aa644043df8d5e816b1c3403280850536094c00392eb018602d41c68d36816b019497584c901861c34042829b04a6001c05a838d1a9502d603d80b502ae0194042829b0e1a093c12a88eb25a608c490d8e59085e4b74061870d010a0a6c1c68252885f001c0af8d54871b006c0b2c01300d9057e0038d3d1aae34e46998295006a11cc06f8159a5b6025a032c6cf0d8e1c3403280b5269a063c0c6873d1c8a378c6fb85a91b2a48cc338865d1c86018c31f815d175502d60ac8dad02be02d20acc15f0e790196904800702b205949a6842f09b601946a580f1000e352c02f803d011710e403840658da61b1c19280650e1a0d1c0458de91b3639bc02a81c901fa0c1c56d8ad50e421a3c7368207098e179c3c3852d102e1da409b408b8da61b1c192806507d20d1c23480f10116138418391f31b410dbe0b08e091cc20e320b0c5ab26860c1c6f7408b868e1c3445088a5159a2b5422a85ab06de19c422b80fd1be239ec98181c90bce14b404c81370ece1d94420884f0e821e443bb800b047a0584016808b04aa05dc0548d8489b7001c26d883f1a95136e36381650d9e1974217934d0da60564192870d068e136c6f48d9b1cde492c1838ad289b710bc0b2934d068e1b4c3638159064a0c142348539097a136a29cc0f100b21b1c36885e30bce15742c8807489b70d1c234870d0a72136c56645398d8e1b3c32e85392642362a29cc70d060e36646d0836f248513868f98df089b7030c06787110e1e1c3456a8453158e127424b803b221d11a6003870d1a7a34d495c8d62860b0d1c36986c7064a1b442b084690b560c1473d442f82ca4d3436986c702b20c940328df71bfa37646c68e05060e12c421783e908da131c2f3852d013244140038d3f01e20164388870f1bfe037c6b6803b09b6125c216807089b700ec04080f1030a02aa236ce03237610de3908b30885f381436786c71bf61974346871d1691059636986c702b20c9400387110e1e0a840ab81650d3236b46d98d371b4a361c6da805901e20c1c21b84c901ae0204217863c886f36946c383070d8e1b440af8db10ac236e429d871f16510596150815902ca10dc264873e886f1b4c36383250da2057c2b080ff086e39146f18e431c96365429d85ab163e))) (q (ReplayFast.packedGroup 6 0x2aa054c081015102be04080ae8283016c0a0413f80b604fa31bc6df0c6d14ae370852a80e3016403842fb8dc60bea1abc70d06ad0d4e38683528223020c088416f810605ba0b6c08302d905ce0418172880f017c203440980be1022201c05f08051a562278164816702140594691894e37e2346c00724c919ce37191388cb30e8c899463d81e61e8a220c041088118ee0038d628baf001c6af45d3800e356a2e7c0071aad16a60038d548a73001c6a944e1800e353a268c0071a8d11b60038d4288c7001c69f4457800e34f222ac0071a7110f60038d34886f001c6994433800e34da217c0071a9510b6422879a8817016c8cc43ed80b64a8a1c6c68104f905d602d819b02e90dbe340849686d7067c2fb81bc868b017c20542bd833e179a157c0f709e90a2640b87c08483087c1118ee6847b42041108ef6840308047c983012091080618382ff1f5505968ed80048203172451c40ff81fe05940ad810082cb1c34735410193d227844f340ff99de1e143458ce6816f1f0c3f140b5804e0f92059c70d25850016943800480cf0414015403d80a601546c54005800a4b5401e9297269900f601e8005000e352c0778066807b00f4077800500cf017490b403d80ce0d1c01e800525aa001c387870d1a8602dc05980ff16be0adc508827d039602d207fc00726fa4402059c005016a004c05940b7800e350c6aa8d63085e441405b40b3a5aa02cc0748081000e350c02e870f0e1a0aac05a81cb1a7209f412b80a9142206b48949100816b0aac02e81008167001c6a18d550e221c3c386827f1a660d1412c91051426284424e843c80cf001402e92d5000e291201ec00525aa017438780f501fe00f405980b500ce058607a829d059502ce0038d5523e6358a01ec00525aa001c69f803d016503fe1f680048173066c06b40b580ba0802059c0f523f501be0e581fa80db0ff42ae4067a38e0a02002c005000e4aaa031c08521ed001603180051bc6382c0038d4b256a08646e5406580b200fc038400580c600146f48e15000e10b46aa400580c60194002819f220a019c05980ff016a12c4717818f00f6001c386806d017234f49208deb00b203bc35581c1007a17a4037840d09c61fcc3e1876308ae238c1af89b2817301ec0c780631c5e0194002910500ce02cc07f80b500da499c02a84b1220a001c36986c70e1a481c6ab80b90d561d7442787d302c203a40b283251a6a0c1c11bcad706be2d4a0b2c007220a355c02a84b1033e48cc6a981c1073218fc1f885f7082a356a0b0c0071aae1c44387870d1a6612742398b7f06be31ca036c06d046d03fe0318065000a03fc88280b324ce02da059ce2f031e01ec7108df11cea015425280e501721d6c42e878f0166001c0368d62816701ec70292e7039208f412a825924063612033d105031e01ec1c48161016602d411b805900ce4ad40778059010a1c3c3868164846f0214003870d1a7a01543d0825504a2073493540b39c5e058438791050e1a02cc05b92b504fa08dc6ec8dbf1bd60d1c12b86ab142908de88280b7256a01641c4818f00f6019c02a924f0e8a08646e940b7800e1c3469f8d57068e19c494a40b3855e067c00386cf0d8e1c346a1836b25ae016407788e11766035c12084c70cb900160328063000e00146aa8e6f1cda1c8403680071aaa4ad41b74005846e0194031800702c20af400280b31abe01b60778059010a1c3495a80b700d902ce2588e2f031e1b4c36385ab0e420a244b483250336220c03d80b3057703a48fa40b392ce057c93680c1017207043af85e9108220542e9400580c6019415e823702c21b4c363870d085e02cc7018437068e19c41c682bb17322bac21980048167018c032823702c21b4c36385ab1cc20a246ec80b30867066c192442f800e34fc8808e611abd0af605a82bc82c3001c6b181611c4110b695a82191ba10dbe6e88e150e1e1c346fe827d068e4d2211bc06307210596141816504a1058695a8160816b0214003870d1a8603bc95a80b5016f004c01d92c504a102d600391211a8502ce0318065057a10b425886d30d8e02cc05a8325060a0dba05ac4b1016603a4040806500c60abc386805b01ae02d411b83470ce210dc0028b98816b001c69f80b5097610da059c05500c60af40328e2f031e01ec00380b7071a35b469f80b501ba03bc21b84bb016602e2216c0070e1e1c346b18e0525ce39ec95a85ab04fa375c12b8a10857b001c6a18df308da10da0b0c1611be10aee3868b5f16ca16ac3388e7a82c308646eb415f810a1c3c38691e5049d03fe6f991f31c410196387806300ca0214153870d049e094c0e682830036004c07f91d70e1a0a9c0428253039a001c9358d3c81ff001c8eb8d4280cb4c6403240b780c602dc1c680ff08da057a05bc70f04fe1b4c3638325000e34fc6f98dd91c0636342d58307016e2802032c0631c5e063c03d800700ca35546f48dfd00aa07241a383051bfa38540038d550e221c3c386827f1afa096406e8a11047a28643c7885d0eb602e42e78e6d220a39a424e84a7141e39742688477141a10b4728406580c60194882846308da0e3418282ba800b00ec2368347220a38bc0c7807b0b5637bc02a800510ba1d6c3de842f0172058415e8059068e03dc3868b6508a62d64929806e82c344ac02c80f7220a38bc0c786c70da2) (q (ReplayFast.packedGroup 6 0x26044ae85c912d526062e285cd130137a60638de78042083a6f2c5931b0d378e3b58512893b16fc24e4d8b9b161eb26eec72b0e4626e26ecc5970a55375e30e8dd58ebe1eaa6e9c2d305e101b637f806c8d2f1a5c3a2929a9ba3160c3834dcb826a25326e2c72b134536fe0f18d949b73031c0628087070e001242bc5150ed6215c3834db788a619d26d7c4530b5936b606280bb037936a637b917a9b4713fc2b585149b431bdc09a856b0a7e200428a4d9f8a0215f46cec5151b370bc46ccc7850ffd365e040808501063cd47eb82591fb1217e062885e959b191436d49ab959a0a024bdc7650f71217642e897a917322e41b289aa9b2b181430e4d93818e02ec1654d8f804207ea6c6c6e30e31362e3b585149b1313e424e4d878df6460a6c2c72b11cd360e15181d30421360614e845e83b707640ed86da9aff01f4143929a88bf072c10843f7895a0e641fb8dcf08bd35f62fb85e490c30e6c4304d7983460d440b64d7781ea35d60cf80d69ae3429c20e90ba9adb13242044d6b839a092a6b4c0271aa643ac0914d678e461cac6934d658e561c8c6224d639abe358c392872917ed358e698873317f5357e39587230e5e2fe23c6c05b0f19356e302862096db0134417478d80be156222ec02f08e60252121c5ab08b10576210841d1f8500260248126800712c4338829301be11cc04a874d0f1a1e3c22d845d000600245b6815d0485355e04282a501ad3556026802a9aa7184c6a7c7010db5352e31b867d0cfe02c20a2c1a1021605121f3c4c708110b3e26083e685930b3c06082c89a8f061c38c4d4386e20b841a94d3fa09a0c047ca4d3d8c06187269cc4ff0aca145269bc75b103934d640f861c9a6716d438c412b8b6a14aa092c12b00220492676c2a507090f9e1d1840487bb0f7400a83e699d31e14177499b8dae18da4c9c99b0e4a264a673c2db06b132ae3fb881f0c361ad42894bb38e060c7a5d6c3d70c6d2eae8bf929897331a2433c4b978b8e16c25cac07b00fe2dc42808b8d90161fe428a4b838e821fba5bdc6110c1e00aa0d7c1b5035e035a5bcc2d5069929160e6824c948701fc03e8b78840329141008a4320a92de6302867a96e314042d94b6d80fe12c43c84b6581024dca5afc01103ed2d661cd8429080521264248642965b011c0554aeb9af64dc41ce81c295cb2bac0c68ae495d72bac7b981951fd92bae0c9818f032e3dd2572c191031e3ee256ad2490fa1136e0cf80f709b52b3e029853b0f82450409b4acd8dc61b7c0fe4ac7807602aa522c2011f690fb608583ec94870c1c181909694731a0424f46a1818603043504a1581e2284e0209110942306648c84a0d81be00dc23b8096940300fc225807093cf0b2c4f0c0d509e927760cd838f0381111e2238074936703e41654969888a13e24b3c967095212cc86c4967a1ce129c86d46178c2e1b6a4b1c0f524060614021827704e602ac41f89258b761b8438c48eb8b7a1c62471c3a7074a1b6a46cc07d0522477a46ac4bb080922ce283852a91570a7c07a838f058d228616c82fa910703e41664879898e0d12430c42b0809217e00f813c90bb1cc44d8485b81d60b3242ac0250241213e0d4813c908b0e0c4228384909b0a8416540b980b602e2425c0d10375210e1c780f51085211e07a84f4908b0b841ac4843853e0b32420c37501ad20fe091812b020e0bea41cc58d0a0e1ed2419c39507dd20be3f183e2905b0c5c18986da905311dc04a482381e64482410c4bb0805206e25d84f2902f44d40fd48158dba1c62409c791270d203e15686a2900b0e6c1a24803873610123fec73b0f491fce1ca83f08fd70e6c21583e28eeb1fb426e46bb8eea1aea3f4c39b07c51f8e1d0839f0db51f7e0c88790892b125438c47dd8f621e9213cc2790e311f66191813e8fa700fc89043238e060c7218dc31b0d9a0c8a3e7c07b23c1056603c81588f9b017c89e47c980fa4b3a3e2c0e324e11f0e02b926e8f8312bc90947bf8b7e454a3dec5bd22a11eee02491488f6f1c348ac47af80f24da23d1c0072201025e03c8096847f01f411f416380f6058a0b3c07b02cd0fce02b83f287e3015c1f8409380f2024a22dc07f08b50fbe02b83ee87ef015c1fb43f580ae0fd2103c055040d04de029813688b301fc22c445d80fe117204ac0790129090e03e824288bf01fc22f47a190aa20b23cfc85510051dbe42a876e8f372154410479790be1e5a3c8c85b26791cde42d87368f1f216c3ee47878f8a1eea3c2c7c50f5d1e0e3e2879e8f031f143c147738f8a1dca3bbc81b101d1dd640d88048ed7206c3fe476990361faa3b3c81b0f011d9642288388ec721144174761908a1fa23afc84510451cee430873a8ebb2184419475b90c220a23acc7c30fe51d3e3e187cc8e8b205c421474390822052005c85d00151d0642e87c88d77213435d473b908e1aea005c73b00151cde39b800a86d30d1c0c7829106d11cfe02e92ac8e7b1bec8c644fb810a13ea39cc08522c11c76024914e8163020405840ad810202b2107c05d041d119e043846688d7021c235421780ba085a109c05d0425084602e8210842b017410a4253810a094a125c08504950936042824c849f02141274699810a43d2128c08504a10d563868354880b017c202413d80b604f20a1c05b0285051602d814480eb016403a40ab8102) (ReplayFast.packedGroup 6 0x3bd2101c2051f19013e20b841d2141002e00c800d0016383c0278126825f1cc44da404f9c5e22bc06780cb0b1e166c2f28e291c92016420b840f0a4e3c3a005ce2f115e017c02d800b009e04bc20b841d0406051c2938fbc8407017c29390a0825f38bc005859b0b1e033c065805b114e240c09a8e4b0bbe3ec2027ce2f0016166c2c7804f114e3854481404f9c5e002c2c788af009e13644a78e151175013e45a8e15128d002e457805b00b200740068e3b1222222c4a583e3001622d4484893b009e25b2005ce2f1296167c296800b115d013e1da8ef306063a6a005c9110cd618e400588a709b222ea005c01d001a0f8c02f805b00b2013c19682031d2e3bcc77a812f094e0e5420783f510c623f448687d10772002a70ac05b00b204d41968e96911738ec717888b0b3e252e331894b0e62390a445c8af1c762444717801d001a16541f1888b1c5104c6098812f23b9222e02f8417083a42840038e511c2a222a728c14700be016c7de84171c95385600e800d07c638541ef4e3b9c5e22bc36e805d00b6016400e8019001a115c71d852d0b2a39447298e57028e3e4409183df1c9a43e272bc05d00b2115c00e8019001a41141f183df1c2a049a729c0e3019602f402f805d083a00cc453832d208e129c1ca83ef037a06143e881771e8a49244144e5180ba016422b805f0032003476584a7024e048c0c28177030e3a046c680df1c9a3b242078395006e11dc1f78e4f95aa0252726c01d001a18bc1f14e4b865a229a71dce3b019e032c2ef4e4980be016c02c90b31e2a051c7e44e478cfe1c62722c76b0a31383e37e8e0e9223197c488894b09b2390e45d82051321255637d89549c831ff417749118cbe199448848e791ce34f2716c2d303ca180c69e86f5239d25be4b789470b0a240a4b7c5710aea24224aac05f00b6141c2ae494b916a08144b748af9c5a017c02e805b00b239042ac894b1e3e3bf47508ed31e2a0c0c29b9185115d252e71691831c5a390472186f900b6017c2ac80cf019a0174351822320d241947cb906b0a6e252c4aa868b129d390e02d805f0ab2017486090b31f62413c29b91830df21bf44a58205115d390606780cb1c8138be06780cb00b638bc7218e45029239047d84e459c86033c0658e412181390e71780cf0196016c0a3814d1fa639066c385e49c5f033c065805b00b2361c2f28f1f1dfa052c7504e2d9c5a033c06585e29c5b0164717805b1a7238b2717c0cf019616542f28e2e9c77017402d80591da63e5c0a3904e9c5f016c02c84451c5b42f47e881471e3538a648e8727121138863d382f0858f099c1634e1fa5321eb43b58da29c3b088410e90089223229c10289109c3319fc0f8899b93360bea70ac019001a19f4709cd8d0b7e048a445c32d066e222a707c05d00b60b641904e0b80be016477a8e09844241fa702c6f30d7614f269cc0cf017a13e2400c4ff1a7220048b14e03889601d2700c39508220fba6ffc127024228062de852a807700ec5004dfda26e10126fdc4c9080937e606980c3038137de1ce84669bd3075c10741678b56059a09bc18d01fa04da6e5c053032a4a6a6cec50d1b0b0eac36d4d3f820e004c16e8120840f0a3c1034a0181ce01c24d1c3db009218da4cec5910c021e3427749958eca20324c3c05b027e007c06b495980ba084401080d6847b024411e494d8e1a1c624a0c50712631c0c36d49198b361ed2310c3b50a321fec3ff875f0f0a1884179c6b705e5231e1da88c18c0a186a358c6b10d66367245fc19d1aad22e603982ad0d39226e3818556912f1a1c303867490931a04053827e8d4b0f141ea802a847b05f48bc8516816b004405a4047808e02c2116cdf10d4a2304116823d0e4a231a11ecdf10d4a2304116823d0e4a267211ec6a505ae37c4460822d0dba031c010820f1b72032405d80810046007c04286f5040a08f433f88db11360a0417591830c6628043328629080a1b6c27e88970d0e181c4244897912e244c1938ec5208a104c823423d840a23040638021041e217c11e889b9be20324063869f0d4a23041168021041e217c0628023010a1bec1a283870e1222fc45c889b0d0e40e245fcf8f20b6414c82b86870a6e253244dc08306ca0d1c69f89591eda14dc7ee423d8192031c34f8205010e02148c1866b0b2a112c196823d206a3e3482886711b9508b645f8995040a08b44c38995010202144d186071b0a207469e861b03be0794140889b0d020bec49886cd076e0ecc8c189410b3624626c2c9951346181c37a82050eb6190c34789b8845b0204042867f11b609fc140889b0562077c193822d251523060638021041e37c40648087010a19a446d869f118222fc4ca89b113460cbc1028997a06a412433890509183031c010820f0e56265c46089a5113a0814343832720a133a6302861d11cf33a4413423da09208041c7823c91b70204042867f03e20a02352c8e70e5623a4352873111b523b66c288e891bf3e8c81d830720f5234e3389040914b0c047fb46a5803e003c0db86a50b32048a352cde511a637a4452885f0192031c06291830df2237c352838711da238434781351beb3eec7d982ff1f3137ce6f6866a9be3031c06280bb070e37be16583909bdb16546c34deb9bd63cbc2388f2a9bd711cc23a8fc0930321341c8496ba13a3ee4181905892bb)))) (q (q (ReplayFast.packedGroup 6 0x45346bd846b0b662dc47a584b9073a0ea4282893f1e9e3d242958951081e163448b417b80f601e40bd45b19af60354126802908d509c644c86790b6203a4138879908de010c05642718e2e1c4c387807f00fa19fc13c8271130a079480045b1913219e433d80e90f3211bc23f80ad002a11aa23fc9a10f3201fc03c867f130a290c41d876908fe11f41db83b3099e24fc48b88bd12e601fc03c867f130a290c41d876908fa17b42d848f980f601f45bc48bd8e2e1ab233dc6791342226433c867a90e3132c15380d68fcb18fc32e89928cf71e642e185b108de19ec341477780f201f421681e104c519ee03f807d0eee26bc43887e50eba19ec303865f13252226263854516b121c63bb89af00f601fc03c847f08fa222447c8973136e1ca44799185036e22f4438892785a60ca48b6817a91f3134c47c4889911224fc1d888f98cca245a444c59b0b32245c26989728eef1c8c4db45b180f601fc33f8985148620ec3bb85b112c119e644c86790e4a26a243fc7250e6623e23f3c51102491e761d8847d0fce1fe428c46ad8b2e180233cc7990cf201fc03e86ad14862e643ce487d8396083a3cec8890cfe2632356c7990cf220dc3cd8725111219fc4c686a98c0a39e233cc07f00f201f43548679107a20ec3c187690d5a0982354c07900fa1e7435482608f3b01fc03c879d0ed21a9c23e479980fe01f43cc867f0cfa24ac497887d10fe2e6449a487f80f201f441e87831d191e663cc807900fa249c340887f130a260c73d8e8d8572098273dc07f00fa1e543ae8b9913192206170831c8f331e644404e758e2e39d2440c8810d0239ec4954881910239ee5218605106e1e6c73cc1e50c391e6603c807d03ce098c3cc87a90f36187435b82f49cef16648c14e758a56227e36591829133227c44c46ad8d5a11f2739c89b254939c639888989cdf1634295489f8e4a227a736c29d042939ae012801103f939a60e582129ccb1b641904e6385b60d52730c1ab0bc5081e0e482069ab70edc6ad4e5f8e061c042034e5d986e30ec3438c40986f1a2c3448c36958f039c5634e5b839a07ea72cc0df0956056272bc6db0fc6395630a802a9ca70e5c23884589ca30d641c34dfb8c9a37ea27dc1d309f5392e0778e028577066c15d4e498986178a721c015073a367416c8dfe8d3b069c1c2469b8d36035434e4b838d921b0436786d503ae0a741084741883611dc01b80df094e0e545c18e010fa2487c3a087f1077615f426e4b83883611dc01b80df0ad615c41dd8b8309b938ee2b585710aee32423a3c07b00ae14cc0c887471c0138be1ca84a708ee00dc50681590ea204cc90f83ee9c2b03c47014e0b80ea450c0618015080535fe2078f1a92ef1404289496fa5921e4c6bf48b58b3219ba2efc4d10e3102f686290b90ce241da02cc0cf0bbe02f420684f900d622d402f80591dea3bcc2078ef8928f18c433745df80d622d42ef805f00b23bd4779840f0bfe3be224ac25d012d124e2498494916b177c293805909a2177c206801d001a22d41ef478d8f1a3bd420f90a08f1b10642088ef28edf104c85345df8ede177c4a3805d0f1a240e826822121091e3602f805d0832382c82345df8bbe170c3c6840d00be01642688ef51df635142088ef31206441c206896e928f25dc20680cf017a017c02c876f1c2a3bd477d8d450822251c7794e158ede25dc20680cf017a017c02d84f91c2a42c40a48fa89c2b1dbc2068413083238bc8538903220d1dbe02f8e3b0ede106469cc41721751dbe85885f1884242ba2efc40d0bbe1dbc69c8e15082e104c20c85f11c9642ec2068417082610642f880071c5e033c06680bd1c9213d22f8ce4321ae17c48694e4b9a7238542ef876f1c9539366ea86229c97103420984191c5e39347254e2f9c5e3952726c4190826001c2068719120617e486b4e4b8832105c02e90670442424270ac76f1a72017c02d8e151c9610840a48fc49c97017c8584903819e02f44814e159a72177c3b785f91c29392688c82ca9c2b001c20680cf017a017c8718e63083e108486890e1128f38544a34d398ede34e471d4e43803a003429485b707bd38ee02f80591dea3bec20a8ef89a73177c3b785f91a7138be00e800d0dc21b7c1f14d39881a017c02c8f1f1e2a10542088f1b1e1e34e470ac01d001a123429483de9a73016402f8f151e3e104478784151e36175c6ae840d019e02f44a3c7191207123c27a476f8bbe17fc3b748b58a4e240a3b7c8b5081a016400e800d128e34e42eb8f1b081e1dbc7874d398bee177a481cd391205384e9bd84629a73149c7264977819e016400e896da6e21a5634a85a892973c5c23a8e8c928f016445a805f0bbe17dc78a48b58bbe22d4209841d0bfe017c2fb90e0916b22d42ef476f8a4e1dba49dc67d0cdd22d6003840d003a006400688b50a4e0f8c1ef812312231b7c486c67d21f122d602f88b5082e17dc86848b58bfe17dc86a4819843a40623b7c3e307be19f448145df8bbe002c4bb872b12e117be383873b10a1177e2f488b50bbe16142f788190ede054a484c6d50d921572481c019001a384c09348fd8cde19b43068636916b177c2068585116a34e485d48b5881a002c02f85a70a4e34e485788af88264292453c681014e12822efc4d90016177a445c39908b1218e0f2928a8bbf1cb44d643b9809e) (q (ReplayFast.packedGroup 6 0x15824b9cfbb093d16c614d824c803b00742d88f75003a16c439287271f1d16c62ee85bd00ce0f6c1e585dd0a0e170c896800b022a16c40159137018a178a2d8c6df0e1a0b9c30886da803b00740b589a1135225d47ba910912e60f4c2788da10e6226e44da8cf318e631142d8845309a6334c2e290e69b430f4c6d049739eea16f4033866509e236843988cf318e6334c62284530b8a25ca6d0cc6319c22cec22983291a16318c61784f109aa42da4bac6df0e1a16f438c816b0e4a1c9c3918cdd1a12317c229862f22122ce44ba89710b7a019c65b85cd026a3f340a1814101a202fc069802505d244f24b9c4d321cd25a634d90be917b078417745b187b60f4c1e586df0e1a141c79c811504921bec01582e70db50926308860d1bf9019e283858f0a550076043801d098622f42f180d1035645ba00ec01d229a113c2de89a1135205ac0338d7b08d6131401480151fa6158c1248f730e4e1cc479c865f0b3633cc5a98cd31a4e381462242498492342c59d8f7505a60ca432f82f11a0225cc3d542498e4a1c8c66e8d091e72197c2cd8cb71bb233fc73c8c2a82d71b7c33e911e80cf350c2d883d70cfa00742de90011a8605ac6d080c101aa09249b880150752019c4b491609f9314147e44e578e1a00ac1738e56a043350c1b890d89f0740847c1841d081e3ad27c1cf830a764092810d0210a763e027c2c1f91f0943861ce846a9e73141c79c50d58f3e202a78dd0d521c2104c78d51998b8a2ca2702c5c50a0a181c1698e049e73163c79c5197804e0054090518d8e02185436d517f808603ac054517b8b9a171c65c516d80d6054a8b3c4fb06a5454e36a86cb22a545862dd8087023600ac1ce8183094145661ac8355054a09328abc2211df1454e105865ca2a3012c1f0514f8dfe1b6a8a4cdd705ed450636e870d05c21bf436d4da19b42093289ec0d7049a0dd41a94de3876a231c6f18824a2731404899c4ff195d02762df809ca2631cb467d512b876e0ed46004da18c223682894c32705dd447e38690f899570edc6555111876e415682a87fb0a253fb694187231fd9443e07480a8a21b04f42b0510b8b0218826cdcd9b0a3139167228824a2130b846a183710dfa13ec18e51018dfa0c7230dc3b70c3543de3d5875f1a7943d616982eea1c71c041904d8b9b16374a86cc4fb1101435e6cd8da2a0ef1ffc3b98152a0d71b744a65065826a41663ff8773029d415e37f83fd0aad41563af88c0a0a70114058471b8e3619d26c2c3a91b0932ce2b4857b1965260e3968982a08334743938cf8a0030b841b883549fef01140554fed8e4e34124d5c72d13553f7638682e11aa539ce73985589fb31be432e4fd78dfe19727e9c08721d614ac1ce8fd1822a00aa7e4c5cd0b593eee9b884b909413ee6069838480cf021c295839d00cd3ed6082812097af26d44b885c9129d1cbe39787290e462f5a397cbd90e5e33d27d5cf990e4a1c8c6514f99994a1cac6534c9399261c943938c8e992732943988c929f273dcc7c8cf750e4a3e3e3918d089eeb3dcc685872b1a193dce39387310e5a34c27b6c0d3027926867b189a09ed31c946834f638e4e1cc46964be397c62aac3928aae97c71c9c3988ac097c32f84396872f0e462f8a5f0cbe10e521cd46864be197f61c9c5f04f4f8536094a7a5c027002a049a79fc01503f913b627680d6803b007479f4f498a1a00aa79fc0cf26e13ce637d85569e6b145c797c76b10493cae18f8f1f8342042c0b74ed390a63a863d387f705e23a3635c85149cf703dc27c4e798b9a0fac8724e538d121a3c61c4e1d8b9a24ba6ecc6890d1e33fa6ddc6890d1e326a6dcc6890d1e2ada6d9c50f0db5204e07288129ae335c477d4db1858a0a0a6d3c0d103812de65bc917f25152f266d38bcd0e4a2f226d3c7290e6632926d2c68719392f7e1f5864093532f7c399873513512f7e6d287270e4a2f7a6d2cbf90e622f8a6d0c1cd0c6d35f61da915e986f30dc3998735155530de53c873114f92fc632e866308052e665cc872925252f7661b8c3c97334adc5f843d187a212825c1c32b1ba52b3e1ec89bb83e618da4d6d28d0e4a1c8c69549a7934e1c9439589ba934f26d439189ac933f267c39289a6953f1c8c3958ac094872614392872b1585277667d872519ed26ae3978bdc9353342c3948bde9343341c3928d02931b074c1518252930b2b043918abe93071c8c55749738eca225a4b0c57b0aca2a7a46cc18f11b11d1e259874692ab1c4c4d54951832a2b3a4a0c0f513b9125601a8494927f088c70e41678322059a49ac6e1128120a606f8828925f13fc6d0492b833e35f23e4c2910f911f0e14987c28f83015c3e049178b6a3762472c4a51ca522f60d28e48914f06940b748858b7e229a41dc19b027d1ebe06d87ae8fcb001c89847b980f601fc6d9914d1b6201f46d392d51b4a4d3c6dd86cf0d8e1f923ccc70d02e6009c0b880d326e2068c0024777819a016c00e80cf26e2017492680048ed30b6c1a946998c922e0a33dc58f12a919e60d281108bdb0a8c34c447f8e1a36e2138c679113201ec03f807900fa19ec138847f1ed23d3479c85ed110a1ddc3dc88f911ca0d447b1871f136d17b603c807d00fe3d3433f826f130a079479f447f84e2226433c867b0f3211bc38b807b00fe01e403e847f110a1ddc40685b112c2) (ReplayFast.packedGroup 6 0x1c848614c899c8244cc644526d822643f2921c701236e1b6a577d24315dd2b161af8ac4a48b1d7433b4bf5873649725b4cb69046a2fd249fd2451d6224fc7fa49b98b0e26e2935c32124cb043c36d5263818202fc1c152619a5e08d45dd5255a4aa42f26d9c7031b65497e089802aa4bb0b7416f802aa36f0b8c8db454d8a9a494e2a186daa48b494c92251b785ca00aa5b3c5830b0e302a577cb6706ca2bba657c5c9195d3dd6826901b043a3bea648cf75236e324292ad0bf0e424262929c22704323b12928c7030a1e0b9436d524f814e1272925c89b0e06491e36c831c95970d7c1b08acaa37715f48dd5245a07624fc7704a7f866e29fa5adc33d065a2bba570cb5b06ca2b82921c36106be2b6291dc6fd247549062dc8814a47f041c08486daa2df1b948b7523d9d2e0c1c778523b85ca0c7291cc19f0bc948de2df8a38a4630d944b5457989a615e2916c5db02761582537c7231771298e531836514dd15e61d8857921a521061b98840a45316e438c5219a452160490c5229990615d460952198ad6307a514ca290e4a289290bd219242d304660885810ad63072913cca30ad63342511c5830b12288a912c5830b123032911c4850e3148662c0856b1831485e63e85751819484e60d8fc18e4a307a608cc810aea30427deca450ed1393672682ee9d373f0474d84171f79213e2ae884f0aad483e37286e919a5482637286eb16a548061e684eb0f6a14242dc8601030a44bc24c51ff8e0a19ba80bc0c1017e0e127ffcfff203e19c480b51fd8736101a8fdc70513591aee0f186bb0e0d47d609a8faea3e70a7c1c251d385a6474a72ac8530e0d2af61db8e5495772aec55e51e7988a1ca45e051e58b3a460a5efc68717bd311e6238725188547868b98cf4a39f06dc6b151738e4a33c28b7c6ef0de22c9a8b1cdcd0fdd44268858a848a7f1734282853ea1e745cc2d74f739ee63e463948f858e6633ca7b9cbd91ec71c945ea4e578dc6473a72ac3b51809390628085051901367e19c833114d136662b78c7a92eb46bc4ba4d5b8dfe1b6c683c6131ca9336e8c6802a955300a40fd4a7f867a29fa00ec01d1f2200747b94a478a1a184c8a74a41876e39146ad49dd8a1a354a4d0d2bf09b925de797897692df1e3c3a646f7850e25ba195c2d30656390235dd0f31b2914fe37b853e85eb1aec4ee401d85ea00744ee82f5003a1aee39387311a350bd64d482f51cae26a417a811d0d76442400e91630bba26845238cb515522cdc66d8d0703ce04d42e68f8493430bd44d49109023a1aec3028be3237e29040f38a490a0a2684642cb3b0e4a2ce24d0c2d3065226847204a499b3e32ea520ca4d0e4a29224d0c6f10dee32ea473cd990a2d0bd617a89a08ffb45843d242f5935245bc35d91090c0a29046498be30a02239c3928a491672079c37882d30ffa0bd2473ca4d167641540f3832905a630bc47386631a0129066428a408a7f04d429f4d9f8e4a32da35dc9a91b3e395c4d48d9f023a4424398872717c63d8c6698b5319e6181437b85c50a0a0b4c35d4d9f935244248b787310e4e2f8c6528b531b3e33ca8b3cc8b22170b4c19490d68ba33cbc6ad453f8a7e16ba04cc0990e861742642caa3165632140f382d30652239c3318cd8990b2a8c5958c21190a079c194910aa1db0b848b38880a0ab0ed42c090549f93114c7e44dd99bb243b46854e57a2121b7400e85bd0cf6253472b8682a3bf0b4c19482f09caf16fc36e86fb1072141c2c7806702360f1c33581151cae031495291c2a2df05fc8b75163828a050401282e922b11aee35d916293f307944fc51d98b8e172465641018b8e04028ebc6050ced4756731819d19d9474e0f38ce894cb0cb453251d18f4e1db286ac6070dea1a1c6c2c2050c852dc609a86f70a0a1714966853fa1aa14fa276c4c51b0a4dc2272c4e509d926565b88675932a19d2460c5171e5e23026cfc2d30652367a8e7c6830e31471e3f183e096272c4c09a8c7aa37b0edc4bb8fd39e5e188a00ed1bd1f2200747e98c92a1cf158c28a4fd3a1ce055433291bd02d626848df8fd30a02202c3fc85150a2e16047e687251855439e8de89a9221245bc5f1801d0cca324c8df8501066e47048ac86d905a21b3417490e705e21eb40d6876b027a14542b191c38ab6157426385e2a1cf1b342cf91829fa746fc8738fd30e4a317a8e0c013004a049a8dfcce10e4a33728b7c2db22dd46f600e8c9302d63e4c33287310e4e11e66398cf31ec611e462251bb8b0a15c460451b98b0215ac60b51b78b0a30428dac50d21f946ce86a90e8a35f130c6bd51a58a1a1b6a8b7c7b705f545868b885aea2530b4c0f09128a27b14142e2916299db0d646768354a1db1a1c68050e798c63f4c67050d98986119a2d8c1cd0b61144e39b87c7077911e628084530af20ec4269851308f21d843fd4fd38a0243b21efc01300520f7a6a7c6df0c1a353a7e6cc63076230ba7ddd14d0aad3e3e2df867d002a028c1ec89729eeb15f42c08c2c9b13020404380bb0192362200bc083002e37f2400c5c91001381670284a09edb1b9437586e716913ce609f831a9cf3181c3438676803b047400e8be2954339e455385c5154139e62e485c7152d381623084f89bfb0d541ab808505cd3686041808506ad26e62bb8589182d0b9e17382e9005525d68a68d7b1eda))) (q (ReplayFast.packedGroup 6 0xd7c56949fd8a92150436d49fb93f627f45058365144127ee4fd8a0906ba2862577caef17f53c9e7bd825b04ae3c9a7bdcf2304b23dea9b3d1b717654d9609d87030ab54d8e2828674a6c316fc24b535f9a0a15f465053578dbe1b8c0e581fca6ab01341f253418dba1b8c9a053538dba1b8c53f8d72a68329fc713533d8dba1b8c53f8dc68acb1b7437086e326824cf42b2856f15254cf69a086dd0dc64d4c99e53418dbe1b749a0933d0ad2079467c53418dbe1b7437085650ade4d029a9c56915594d4636e86e314fe35127cbcf9712d52e361ac81a306a516b62808b8d0b5949161088324979b03cc03a4ac586c22b125c5cb1d17160d745e650f997262ca41ae8bd09e9b03c403b4f3781e201d2742c01300520f8a6dbc6071b6d3a0e283914e86571bac195495189fe15a428a47d18cfa1f42470c235111b021c0408085010602447a68f3708a6056c47047d18b760f5c24f47c187a639ba1a0c33b068222323cac00f004207f233ac4530cea16b21fbc68121f108ee94a8235248a1e5211cc67d1b120f3c24f41679d06059c73f82571d09059e12c825b1d5d04c676086711da9023e29383e2811b063407e8399095a14ec2d589510f820fdc3e891eb1b9a059c0b18459047208ec046808f0261339e042808319cd3a0e7418ead04ba3b5a748ce911dde097475f42eb8052009c17549bb8cfe0f6c4dd534f85024d3607580aaa5671b7c959534b8e5a1cac59c48318dbe1b8c418534981de01929a3c6df0dba19ba9a2c72315814d0e0bb932e92ab1b140108085001e020483789551be14d060f28c94906309cc0fc474b8e9620c299fce310e8238aa99ec6df0dc21b8c64681e5151d4ce638a932b01ad4cde36e8f92a66b1c946415333a3c61f1a248c49116594cbe06f92c308e6393a996c6df0dc21fa2995c5d913392cce5998cfaa6531c04192434d85aa08d41a653279fae0ff43374d858dea3612992c199271123ae37088ea99d3079419382d319d10c4632e932106221b6a991c2a92352083c0ea82faa6430aa46f4531f87524dc298ec6e1063a0c840d3926b126a04fa98dc24706b14c5e0f48682a04b3ae420c9024a62b010c058531385ba0bea956c0ef03793d462dd83d70a5536ce6d9802a97d7132c95641a5834a3d42185c20505ae0c2a5b1ca1d17d608d45b14e9d80a2014c02b8e9ca62316e40b7530f8e2e09fa969c5bd25a54c3693e839d00094c2e295804b22954c262da858b260f012c2955305899649e2737c5071cdd491e365924695d32fbc5b1836515d14c0e154820ea6030a9c12952ff846205541a3835717114bf625d8408a5f703dc3004a69802a01c2501c1e103c62aca4f8c9f114d2078450149f183ca078c4f84de79bce035a97ccb5f02414bde01183e0a5df1c8c39589eca31348fc09048bd81fa058a2b9c5730dd20ce43839189117907fe31981fea2070f840138120a0b71e642195037852a1e424ebc011004e0f824e9c029004e0bac3f142ff9efa0bfc7bb49d1a06e19c482d474f8e9e1d5a223c0f3088d0a8e4eb89d30b8e27420d4c1a92205074e0e982a3041d4bb610a80d10285068608581a0a5d713041d18344a5d3012403752e785424e642af52e38d32360431b50d9873a4362970c10302814b7e1558214a5bb069c0a1529790821da46e4839083ff01340ff4fa1a0ee1462799c6e3252d2e7e7d0825b1e652cce5cf836516654b5e2dd84a0a5a743ac29552cf8a1e15727ddd12f1f754b360269004a593016c6fe810b0055136e26d84bb0aad4b1e122801c8a07039428152c583ae084a700c4b31c014b0e256839907dd229e08588a68fb71fdc3ed412f92e204bc3938970a57b427c31f90949f2f0c0417f8f96a5733b1431f8ef492fb147436d497192e21c944be5237814e48da567c681159d2eb633e8bac892b037424a4e67820620ea721ce6700e645340024d69805235a2717c3a91c85126e0298e2e8263014c098449989361c5c24c52b7858a0b0c06b52b38cfe2532958c04b22b6048a2d7c15b0b5d4abe8c5916b253145e6280851522f2462a956c2a11aed36c614182810586094a04dc09b1b61127e0408087093d4aae09c855d24de156a953c139064136ce8db8db2a5471b348e140178106021406280c7108a005a19ac8f5066a2272485c5870b12242a8bdc6d70d920c7a6d3c0c11b4d4236025812699bf0b948c84cafa2f632bc66f4bfba11a2fea950d043253f0874778529d8a1a0eb28d2c703234929fe1a18a7ea52f0b646a95295846a097a88dc46d223610da944c7212021498e0ce9263038141be041808506b1402e84990a90e4242aa802c08725113d5627f8c149ea306ac1aa4f419e8241bc7aa825b20153d067a0825704ba3d427a0cf4104b240124fdc36106be27ea949c46d000a384c22a529186ba29b2947c29b049d092e14d824aa39b01048a141a1834204fa88dd1cd223609642314829806e20a2946c1cd04a14a2e23b8c0696f308d45bc4b5f804a2d7a944c39d00554a1e235860f073a18da941c2a504a5384e8e28e12a4fb4dc4002527b8752119a93bc321063a069c09f51b58dbe24c436f8db32369240e4818efaa4e70aa410852718b4e174a937c4c7080949869308a60a11b2eec1ae8b54a1170b643ec493185b224c23ecc7d906353ba6774908b08264232899d09b2182) (q (ReplayFast.packedGroup 6 0x8fa2f6c5ed238a0c72a0ac4c508cd2b564198ad5141921c604288708fbf01ec3ef5413817e034c27c461f8c06079430f4aaf955e173454c4c1f8b8e171460f48a5860622929ffd3ff224927e60f189f8a82327bc39289ea925f24bc6684d0d99a21c9466a48138956204a653cca70afa34326e7c0f909f134be29689b90ae230b2690cd211a5d222e4458dcf2585503e1db8e450c3530764dc8c1d0b0a32e28afc02726e143de053868112e50cce0f290f70665108e2b3915f0fb6108aa06c0c301a606eaa05d3c50cb95026285812090c73d4436a8bac86670ccc4315161879e19b23bed1610ef9474619b91d0a80f1cc494951d1a53245b68e8858522d950165628b76a5ef003c97b5365a036421410c904c8bb7176c9b25403855a0e0aa00c125092204829ffd26f121139969c282a91cc947c606391b723e14d9e02686330fd5026603d85ab095e02628f8c70323e24d9a9f4c50702553e467c88bd8a76f191c4305291a52229ca9cfc6d727a94c26684857d19454bd606e8158a5270cf419b8a7c943310ac31b4291852a0a4481a4a0b94162862935c6cd0d8a1b4c36c8dc08dcb1bac3728b28a45b32bc67a520181ee4fa2783c1971e0d47a6172939e9d071b8474145038956140a8c6c5972401222e256888a992311c46484833894e20ca495c4c71255446e8f4911a9c0314cc70040178046005a8c0c185276d1246283930881db03b42484d69804635a2717c7031c5d126e207849aa1bf0b949354bf18df22fc2709c70d2525005e007801692631b8c49843418e1a384a19ac34106693046381922c9813302460842498c1e0922610c2e32319305660a8c250b923082867c0e91659433602491809e170a746bb4f0785324bd2153c2a7148939963658e648d2f065c390869697533c1c5d48419082a10447854f07a19e3c1c20f841b1e213c1e86684211e0d433e86f90ce87730ee485753fd8b6a166430053fb8236045468353f985520852305c01d0d02447a289c6030c16144a185c6f506154fde21a8dfaa7eb16f4737442d885a09929c3c19f270d19e633c855c83bb082c0ee53f385ae36a29f8c103027d4fbe3068baca7db0ff437f85070aad4fae340894ca7d312fc24453e78aee47d29f2c7b10fe9494e3708d32847b0edc27f823ca1bf494c86f53e3a5f613d430053e199e6056c4f64f61a0f23d8412c90889a433484692868f1a553486344868b1a4134be6948d310d0e34ba8ddc6ff0ab946e63ec813c990707840f18ab098f3160c6414c098b1215dc2c18c08981746ec8dc8c0b0aea31e27bcc5bb0a553c9e2938f78811f012c047408981123c9c79253df8c1a453a9eec0f503814f6e2ae8103109d4f661028135061d4ec609a93b0a2b7012c293915b024d4f5e87b82f6a7ab0c7c19082a903ad4f4e317866aa7a304d47d253cf85f61b348c145af8b9a16ba8dac2d923694f361158ecea797207c3d382f385e618729bccff520220c1c7be4fbf8e0a3e4a5fac44509e1130e261939280bf017c5fa4f099e1611cc7844f9b9bd63efa7bcc04b1e960f8a044c0891e4e3de412e8f9a9c9f037c0178e4f26f14f2619e832d15b94f1e0178035006e3aca9e2c8e308054f0e00980250245212e060884aa78304640898d06a77f012c41753bda6e212627a4c35d06ca2f0a799c4b908cd090e25782429cf308d473c48c1876e23024bdc1091e911d2e185874b1b090d2633b897b0691336e16c8f3319b54eee5bd81f126f94ee6082816ea76f03a4055c04301554ed665d93b38e62334a9d8c329029e47446e9514983ca45229d7c5b51f254eb6371925d24fa1b6a571cacb15c54e966578d0c9bab07946ea82f6a7473b84841841d20f94e86012801103f50eae1d5846aa73f40046a183710216360c192539d809222826eacdd50c3d4e6e3728468a72b1a04141416185b20e440b0831ca7270e749b8538f89f64ca271dce3b271e160c2c38c789aeb021c2618d74a71f38ec9c78cb8a72313ac0e1538f9c7615f4640538d8b8a334a9c5ccdd23b233ca66fc2e119bd4e1e8a385e4a70b1b2c36c831e9c8f1b7c723538381a20842929cba9083a3c4a34cc6dd0dfa4614880831f07221a6492981a0a7031a0427a536da60a01ca02ec05d26d94dfe2838f50a6fb19fc31b537b85a6435a9bac5770e0d4dce0d585e4a49f1c3447551ef8d02493a3bcc6d70d920c7211dc6870c0e08ea0c4c2fb020e010c0c480ab0b76048a3a9c4a9032e1e42244c2ad23dd058e24490e0800312a406f84730b56058c3bd8779016e1d4c22c800101294dbe8a68498a6db072c5fd536b8736100a9b4c64d1ad94c7e27a90d322310b1e14d82c6a4cb0a6c16651538c3219aa0ebc1d704211fce253840f0fe5355607b84bf1aa92ec61cd8bb0a1a713d42db84f88cb7195c32d86da9ef70b8c8a9918c9067103c4194dc183b6094a3a1c655042117562998e010baa1d0c3ea4d55888a370205cc0f501713246252839708b524ae2a2892a90271aac409410d821a49925fdc7e31aa901060209122959b130c98f418183021582325c64b15992ec62158dfa97532ea4786841721a52ea620784131e312d9e6488b618b122d9a574c2fb15cf01240914ad38b06161c6464ad195d22ec41ae8b4894332d0c5f4835d1751282e5058ae706ca2d82505c36106be2b42504cae906c2) (ReplayFast.packedGroup 6 0xff42c694758a0e4f6a5b4cb69144151ce36c82df109d51c617d81191b9151be0d581a70ab11a5e25b869695cf0bec9d08ae6a8db034412683750ed12c8e37486eb16455116a22827ca8d74d24268546981d209faa33c681124951969f08bb8a8c70f2c16e93aca4db1b8493653c1a7820ffc9ed4fbd81a20dd47de54618e5a2ceaa2fc72917c9513e16c81ed03ea513aa28cd8328a1517691f8122a8b7143c955544d879651327efc7051f55323e11a815b1fbd161e2c18587191d5166084908ca8af183c30893aca8ab03541a254538a962ecaa28c211053a09f2a27c9a71a9d513630683db1919512e88d800489ef03dc27b54498e0a29fa2edc5070b16176aa23cd9900094aae38192aaa88b3fdc13f544397be183c70754418b8a34029ffc60f27fd50fe09f831ea2cb459491f4ce399c6343aa1ec3c31bf950ee014801503f539ce733831a884f16342838e6f084e39caa1bc2d911424ba418e540f85b20c7aa05d2e915434fc4190433b86762a82a02c0bf0186178a9c7c2e106e240046a18f1f271d366634a911a991b1b844d38fd086fb3664646437b86f60df406b4d2f802a34ba9d6c11f27592666170899906a94fee13e804504fd4fa636a86570ac14f0624883e127d131e62bb8c78a77706e406b53b1820a05ca795c2e106e23cac800490995d24f0c09c89088ffb1ff494c53ad822e00aa43cc50910f14de639592d0a673040c19052d3a1be49da966cd770db53ca60488f28a29f25ec8a751ab8a1a356a7a4c105024535960ce91ab0379311e2c593e8914b078c4524c17982a171c2e68c1696af1c9c6154af58b6e264256ecd65188d2b162c18af486bb0d7456e835d1e922d5a1aed40506ba2b1457e4045808a07f295bc1db04a14a5e47187cc8f6f4ee43db52958ae24ec28ebc0890292059a5b8c15b16e1245648a8af8903b4a6428287fd82b61ff23aec81d0eba475a936c5071ab5499636c812aa4bf1c5c14149e1818227827afc64f0c8a4c727aecf291efa096c7ce488b8b56222a7adcdeb0cf6051c745cf5f1297252c23984711eb5252e85184771eb919ee33d894b08e211dc7454f5f9ebe42dc23a90a4a4bb3e8c7be82271d2d490e166827aa41709f442d82808fbb1b5436c940a815f03ac057400b80161f72438c00b10e1242600589089a3b002c68e50cd80164332785c00b1e1547c600591f0a403002c9fd51b7801648028dac00b277535d60058d7492f7002c4bd4d078016341a6adc00b1ab543fe00593c0a1fb002c9d64cdb8016336a875c00b24152fee0058bfaa1cf002c966448980161222802c00b26713f46005924296f7002c5bd4f2f80164b4a6f3c00b1bcd3c2600592b689b7002c26d4e8980164a5a5f5c00b17d5395600590049c53002c9364e0f801646d2420c00b108137f60058fd09b93002c92e4d77801646da272c00b09c90b9e00582e69ad3002c6fe46a580161a9245fc00b117d355e0058dc89a5f002c6b44cab801635da60ec00b1aad2d960058b64835f002c0d74bdf801643f25ebc00b21fd035e00580d689df002c277402b801600aa4d3c00b21d5267e41a882a9333068418f49918d0236324c5c731182d25c66558e54929f1a0440a491d9e5e368a48ac73115ed22964528d949187439c8c248bb8d02029c14048a5a52a209a3e4c72b187d1d566978c1c838719f40e141c7833205fc0dd417186a205c2049c03504b6071c04987550f9121d629d8ad48f37002c08c925e8eef03d4932476781f24eaa086c10d027d19ee7848e888c13104c82f42ff8c0e2f7a101d379114a0bfc7bf4155872a0eea097c67d019f16dc6c640cda162413431f90c28197160ca0740198b3a4612005c00b025d003641280910ece05f2005c019001a002c4d380cb230a383c2cc8126819750dc461400b865a002a02cc09104c9002e4d38059001637946f68e28803704d4101400b8036182400c800d001606dc091401b8cf6006c005c97100161cc45eb401b819a166c331867b0b6a199400d80ca819b016448a40cb93221c944cc405b836e048200dc639019a033c3518609230a1ddc065805b0032003400d91830d9a06dc0908d8d279e077c0fd827504de0e444cf8e5102aa1e6c392868f11763ecc09a894e8f3721d44c581791a7a1e6c3bf4915922a1c9448e54398cfe23aa9cac0a7272926d633f924091ef23dc80a46098c121ca43048733136950de39288ba9d5f087c75754358cde50ce33594318df2460a47bc63f203d1ab62da86ac91e316d4300460991e223da289c6090a2523c639288f0a85f1cb4615542d854a49aaa15c0d5070d2dfe5bf8b6b09ae2dd25bfc4d309b22dfa3eec6e1247e1484866430f8fba0c3aa14c4730f5d44c63919130955f19c48404aa195422abc55140dd81ba3d7c0728f5281bb037406f9082a84f02ec03852958f064a52a12c7231885508e23b8037081e0e543f993330779337e66f8353232150860628ce70705507e52f82b717f1488625a83f492131c0c2ae89090da21b6468e51a5856e0afc52e46e58dd21b927cdc4a508e6137495f80969b670e547cd4d1da34a36ca68ccd1d0e4a34627e5c53715a93e6e02b84b524413cb6391872b18e537ae6f58f9b1e5a11dc7e5541d8d024e42a0dd07f0a6e3e8aa0cc4a70956129486e44e389561aac2715417833e180211fc1c9051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c5c28c7b146a0ae44524b8f962a04d43928b1c93ff19ac5c78c191e9227fc99a4c0b8e4a2d0a4ffc13513fd2e3e34d8ccb1b4a3eca583d0591b452c0662a8b00884b01ac2128ec5040a314a17fcda30ff61d8c17f8c55160d1d6e3ad87f4962b01ac74b49ff962a2b244ff82ff133e39e251eccfd147a2be460d8cc5181d28f667e8ccf181601ac51e88c7197d28f69e18c191e9228f41288b8f037208d403a8ed8918f0ed472288c6981733f46058cce99fb45548c24ccf98fe4b8458c813500d6484474b4ccb8d3636ec7d94cc5a0ca368a605c06b20ee368a3b7ccc51f26302c2cf9183279e1be434d876f1cba430a662cf931816167c8c193cf0df21a6c3b790c31933394c6224c7d89a631c261fc41f083242ac8fe90b48fd701343f54c31996e342c2e6938a973347649c6938a809f013c2078ef2968b1c9c6224b3781aa495a37ac6070d0e1bd258bd3050621006e5cc801b187d263e17d80492239195e32b83208037006c4d648018b924e1c862401b8cc637b44008563230a4f3c8c1866525c239a436586c7131e2c5c5a5801b19952c5e3318ded1002158c9e7866523061b2c3638049230a39a49708b170f6a045c6188571166e16d40958d8d078610ec341941703d206e49f391371d1208b258bd2e1162e15ac618498f8ac633144c7856b0ae2326467e87b5122e16d49f393171b1920066f6866310023da48c292e10d363ebc8618b450d162d3c09a8cce968b2d1409a8cc4900337b42cd859d22aa31f46818b4b1996327c4008d2c98fb16745ee4423826a108a58bcb171afa31f47c64d7d962e081464c4d059df6104c8584ccda85613e2650c3b51fa635f261fcfa722a630fc2c085750b0a32846668d05134a311c33786332935454e2b19185279e361c8c1921725c21b1c37c87730cd6460c08f86f90d96361c31981f11ea24d2427880b12257451c2048d7b175230067ad8c009f4f03fc4d6442589aa10927d1c6310c5e499417d4c4198ce19ba07fcc4101fd3da68c28d8725c22d2c8fa8cca9c7f18c433540ff81fe340c3938d2c997b451c73d4cb58c663d449a484f11ae12cde59b8cfd003632d2633c5271c31312e371870d05b619cc314897c988303fc5ee4c199c3207c4a484bdd8e623da207fcde501fe4f3c71b91830df21a6c86187730ede2ed65ee8c408ee7460c37c86cb0b6a04ac9e98d8c8edf01240918027080e42c4908866b1df618cc3b740ff9bca16648aa80ff1696327c6658c3d09fe04d428a84478ffe1dcc0a8c06b02a1108e7d98fad0d563e8a07fcde50b3245549708c1901fe108c6258b17181a31f426a806b1f5a111c74b44239832379407f859922a6108c2fd8e4b09a2391c7a48bb498631c94667442398ce32f461893ff09aa0ec421140ff8b3245542db866b0cfa363434d92a901fe38fa60ccde50b3245549708c19162e303463e806b1c963a5a60cc65f272a30646338c3118ab135403584249833197c2cc939507ba37948aa92e122563e9c895865f0b320f746f285ff0bee392c85290a91de6457462a84d5183145768ae853b0ff642843af86550c46087482253958b6e197c2cc8e4b09a2264457382db176b1c944f48bb522f233ba8aac6e311420b6437e8ae922aa4f0c084810309a2503c19086db0fb719249394425876210943ed85189fa32dec6bb89349b93354c6838fd091774e5445d829b1b812a3e042808105012a2e77b8eff0ce23b622b7c03b142a0a0a2b4c569151615bc54743d583e2236c70c82fb078a0f546e454a986b22e349dc54a78cfa23f2a52c5b50f81528e1e991b497872f043928bc2a9430dfc71250f583ca43d2359c2ef0d661c1aa4fcdc905f552763068e82a937518c17d5499856e28f2a4bc3ff292b169c4274a1b8572286aa39c5a728e51dde9ca87771175524e0358efa9e9f0a047a782829e934f0c16d867322b207d47a453d985ae4f62a2ccbad28af046c08a8b7aa85b088483d4e55910a39548f753c18dfe141c2c593c0a7ff343c1f58c30a7d32eb43e89456a36b045c08f91b4874b0e9429552b38b7a4aca26dc0d509b544c630693fe89c71b249f440e581ca138a820d1312081068e290945882e3068c0b8434f869e50b23a5c1870a4a0492059c70f050602cc14046f58dea1d2a717c0271c5d0ce619c914899b71b8c66d4ae985b22ba2409c28d1025023603f808ca5ff0d6c97f44db8192136a744cce71d11126e06f849a9c9f11cc72745d589661752000c19100014b266d092c8a36b236c8da42ff8de60bfa714ce2928e15246025883e98931b2c3ee4aff876a0ecc57f81351891520e37f86d729063722a47c6d70d9a1b641d693770cb90f963f1804b07c9471e371811f238d523637f83fd0a0e1634427432f8e560cbaa45d3e7122d52261da8afea90f1b8c2838491022e356aa42cce705b6045c9365421818e5082a01d4030cb9520e1ff865c898745342618560a9030d949f94c7d826a31f29f3c3c327594e9e29585092759443698c93a722190cc619893e6a7db16349f6547f8b062c62197c33f065e2bb254cc5770b0631fa2b4c57b0ad22a62a3ec6891a2551ee1698ad6a58f3e940a48ef099670f3425041699cc61da40b492c701ad2b462ee90c094132824568437d99660df2591c6e7164536be2808daea8f3160c64b47b78ce60b6c3db54778dfe) (ReplayFast.packedGroup 6 0x20fc021804b005a005445092e1279e167c17d82dd0dae1b3436986d90ce61b8c60b839101ea17fc2fb92850e7e2b9432e8bf10cb20354251926b0596095460f813116e219ec629805501be056410d82971d7d307e45082fb05ba0e4439f8c14982f4c84682408d9d263a9475a8eb71cfe3ab40468ebc982b08a41118ffd1fe219c47fc4b13982e305460f8c2e8c8b1b8c58986f90cbe33f41c88ccf03de32e4322864f055a399c091924d247d32e617f8b1319fa07bc37c83911a06460c2cf85fb05f2399c0918321004e32e438686cf1a0b2cdc5f84cb983de048c1c88d031cce1b8c6c6923f15ea09bc1d58cb9044608ac0a38f8a9a071b8c8d48649058248fc5744cfd96261be48c1859f19fa0a8407a85fb26ee213434a82751b1933f637c91830b3e197c1c785fb1996363413a8ccf85f22b9a665c6f90d9e1b4c002898f0cb2503c9658fd8986b304c61a8c07237a3092662cb0119871c943988c2e997f3b242078eca997304c410f82418482326677786711dad2c4e17f86e30cd618cc0f8863103ea2c4c91a838f01ea213416580d101aa06f42048cb5230a460c97086c7220e326265ac5ff0bf61c64575800496273d24371839116264b7405491830d8e1a6c6b28b37220e102464ccba918b232640a681471fa93266790814b1d4502a62cf81b90bf602a488d871898f7088c304c609083a105c82e46098c12418a469d03311a640f262cce5d193104c60988ecc98ab3b5414c8ec69807300c3928c0698a3051c6288e9a98a739fc10d8e8098a310742098fc49863446c1c84c0b9aca0e425b8cf1d1e2e19c476d49ff947e27fc50349e781f2279a1c3c2ff05460e1a5a2c5cf09c2103c29c49918e4a31d24c5c9eb19a229745a88c7100d6024409a8e7c915f29740358166870f0e1c457921109a216d46c6866f0bfe3e8a457c3870b6a48442688d8d0cda19bc0978e470c5e18c402782fb114219cc32c864d05ba4b84128811f118e02c44a58c5714622c3409a8f5c8773231c77f841d2155013e1dc804f115e3be21c3c387124b16142ba8cb8918f42fc85b867120e917c62f88ef9082a3bd22f8c4190be10e1e2d2838690030f5c27847738cfa2492151c2a30ac646149e7918325c21b2c36386f90ee61a6c908876f10023974463476fa42219ac3198f5109e22ea48a38408854726443b782a323061be434d90c31cba2002151c99116022c3c151898a961f1a8498c81bc85472644587921109a21be44be86e3168a0e448a3938701ea06f406280d103361854a078c3f0fba3f646e08659017a305c60a82a3185e2bf45b88b76968b302c587c69b100239744c58b0f0722451c9c380f5081243140de90b5033614ec7d94b0f96262c3a400cc2b188a306c7298800961f4b847d99147270e43142048b038a7642d2580cb45185526462cc8e370ee51dbe371876f279e460c3658cb522251dbe3b78b010df248442688b0318620e448a3938701ea373c0de80c501a24c640cd86150596503c61f8fd90cb22d64292896313223d6c6288c5909b24952581cb010df24844268897d0dc630c41c89147270e03d46e781bd018a034498c819b0c2a0b2ca078c3f0fba3f646e0865916b202f458a81350a4a258c4c88f5b161e17245814c3fa5961cfc69f82fa98632c04605c6f9242213444be865f0f6e302c6b2497d8dc625f2605c6e311424e7416c83791a5e4fc419081e90a3a045c7af9137080619241884b858e622cea580cb01072203d40de80d1171e0b2a580cb8512bb2c4c6b2476f92ba1dbc580495d8722451c9c380f51b9e06f403a93190332398c5cc8feb1dfa42f4a328417083a42cc5ac900a8edf1b8c3b786f9242213444ae897d99ce0b6c30a897c92bb1be432f87b70dc63594450939d05b20ddc1bc8d2f03d2045c7af9137275a094c2f2808712ba02f25cccb9918611ede6058d650ce63ef43db4c0b91420b641bc940a8edf1dbc5c7cc670cd51dbe589876f170b1c3433985251c7e2052589c8a105b21bf41bb837908be2a82580ccb70e4e334a3b7d1c525c22cdc204876e95ff1b5c1d646158c2618549d6476f95fe04d47ce8fa907d61dba57fcad7168e28141f5823520e51dbe90a8a5685ff0bfc2b18c09230a4b848c186f924321a6c908876f1ca6231e7d981491dfd1dbe3b78c3f1dfd1dbe3448dbb0d1e159c66342ff8ede0bfc4638adc947b2ba4380923e946b320409a8b1a93ff04d48bb803b239a382c93a8f311f863f1ca118fce91bf341485348c78ede0bfc2d18387a422524a17fc2ff147a3f0451e82ff13fe197c9088a3509a213fc1c382db11be2b9a1c3ccfd147a0bfc4638cfd25c228f417f89ff0cbe1be49088a3509fe134409a8e97070e237e57a8725180e444461a438780a2460c67e85e90dc62b9c36c82df037206c42fd85ff0bee4adc0b988151f5a3ec47ce8f710d0612a4071819100fa11bc26e87ed0f220a141438387059637a446f4a358e4a304a4ffc2ff147a33f4970869b1cba3ecc46381351f81231e3928afc884b09bc2fd8d8c85ff33f451e89ff05fe197c97084250e4a231c6614425a42213fc58a813520aa302a17fca3d13fe33f433593c3042606e403a84d1025e0bfc2128b0085ff2c1c09a82fe93ff33f497089ff0cbe48442688aff15ea2b9c16d8a3495ff0f7458a8b1315fe01ac7794a35a5c2)) (q (ReplayFast.packedGroup 6 0xf861f081f10cd5185662c8bb487c302341f0861503de07a404393ad073a269c095897d8b32310230ac3e1011a07a404393ad073a25f491a861492fb02340f481ef010e4eb41ce89a7160a25f43878391033a1c5c5fe4b059ef2451c6bd4615858a09d40f4808703e21b8c9d6861509e2444c22785a50a4a205434684e10b9e46bc2078b130bad18562dd8e0487c307c404683e1116a2daa1f0c1f116d62c145f88b730d02023438781ef03e2275c0f492f7134e336c4d983e1073618542d28b0f1fb12dce0f4808d0dc62dcc699839123da020486783c727592fc658281f1011a2fc43878717072206745fe8bff1cea19ba5ffc8b501192ff60f781e90dc606f405d8615134e0be429586db0df216925f8cb0503d202343718bf10b6a34cc1c8894d0da247b40749283025651142ff849697e32c145b9c1e912fa07c45b5d4310cdd25f604685a50df20e446979147033a2d9413f91ed12fa4a0a492c9b912492c16046827503e219bc37c91830d2a149440a4387870e006a557caaf209a05247c64aaf829a051c7ca4aa995e6301c5b59231180e2ffc2e68bfc95432a84767841f20bd2a86210841b1d912a2e00a840694973f64188873f072127fe7ad8c0293ab42c469c8efa93a3411c20b904a92d73c3478c8f1328463a3a483cf0f1afe3c52481d4891609238675d902b082e409a465c04b07c521ee8a393bd0b811f263e48ed090d3012489a86db219a183c0fd47eb922623ec465887b10d2238448347c9a0c2107483346098c66292a2d1cff51e8a096c81a42418482087c1108a8a848309048368aaf211109061118240860327441808df50ce23e22212c903084a087c1118eea884b3b44115903e81ff3e5c4b58fb1060e413a046d211011902a63048cbe811b023405480ff279e26b217fc0d501862cdc6f740ff811a26b407f80a9011a485c2e986e323061be48898049024607c431886331e92009c88384071752109207fc08d05fe02a407f866f0c6607d4091802713fd0bfe054808d0dc6460c55086f9222601240918c190c66009c8a38cbd24064ef489540ff8f9230f2054c08d0ac6168c2cf80ff154202a4450949105f61b4c41f801500861fac17f89d48fd72aa405485a3107e005417d86d71142167c3f58391037230fc5f84aa98b4602a441f8043002a0bec369949111422a842b1808d01fe167c57a89d58bfe11ac58b47eb8152168c41f801505f61b3436b86d30db219cc45086e31972305a212cc2313aa30348bc8b72815310942cf86e30fd607d431880a9072206e491a82cb01aa32d2054c6e3071e02a23f5c5a31542109438487eb1366167c573866b0dae0b740fd801515520e440dc8bf18596213406a8bf095530b6c36b86d30db2168c3718c1f182d1fae9ce82d906420c7c9e181fb0cbe49ca212c1ef0b4630642cf86e30e1219ac55489b3181210941ee83e30fd616dc9f583a1183e1972604c5a30b3e1b8c1c885fb246a09d438c8cb5199613140b244258b463064384866b155207bc2cf8c090e1a0b6c1ba8373024604142128e509813167c2ff85fb0b46158c04680ff18321c243358aa9136607bc55086e30246009c60f8b3717e24dc43678af504f22c5e1968b099eb62c22554caa105b215e418f864f071e340a525caa907c5283e2508d7a93674b2c8d48390811b48440464645804e005409143318e561c8c5a9833119a5023604691ff0e0a19b430685a31812174c3718c1913663d2432282fb107e283c36c86cd002a012c47e87171a7e505c0dc860114960e4459b8403162d34fe17d86cd0db2174c3718a3d07224c841a189029a5f030406881bc95434b8416c898e8b63099c2d84a278976373a4ffd147197a100c5d4457985b21c0418e837905b21c04550408da422023433786190cda18e4371864505f6228433986d90da61b34507883f0b46302460c92e10096010c95b899b294e1c5c2bc8601282e06e45258f4113fe289a525c2cb01aa179a2bcc83f0086012c60485a30af228f607a8a2da6b206f22bccf41144e28dc52585791461283e17d86cd0da61b6430686e3107e3064007801500962084a5389e7072246dc1884645811a19b4337860d0dc618cc0f8863103ea19142d18c091e92174c4d98a2d07222cdc5074a2da20e32f2515c65111c644dc9e24645811a19bc0f881f50c6619147c986e303720b2c06a8a0f8b4630242e9866d0cde18340918027247e2b748a28ba893671b8c51e46458cde07c44d989e701aa373c09785a31812174a046d21101190bfe097866a811b1914046866b0d360bfa4e0ca0f145a27048bc8a2a986b08ac11482231fe50bfe30c82ff05f60b744508213279e1b3436986d90ce61b8c697839112c603d460c859f107e0b2c95b85ff002a012c06a8407186934be30c82ff05f60b744508213279e19cc1a7859f107e00540258043080e17fc59b8c35a6e2305461a8d05843604c267ec21b1d82096c7404c359d6a3afc73f8eab1d723acc31f942296e33adc75f86711d59273e75a8eb9081e3aca046c645279e158c17f82fb05ba19cc45086390cbe167c970883f0096010c5b8864f0c9a4c0465c83910bfe17dc94282a126ee12640468c350452086c33d8ea7139e2dac0ad8bfe986b080c61a8ccf8e4a2be2046cc7b011a086c65fccbf1d9d32e633988a1183f0ab49344b7185fe) (q (ReplayFast.packedGroup 6 0x34bc952869f12fa3004348893e97ff00f439e94910cd6386451e4b7385f61b5c36c873d278619cc37d86e31496302c17d82df0db21bec150910c96d7102c2b0498b8b4e20fc00a926f080a262c2ad47c98cda2dac01e86e30cde18343e4804905f207b40f88d93229d1f26371803d0dfe2dac17d86d915f62dcc3e44bfd9d72086c76747c989e2169c5b392b10f920a8c7ba47c98f9235c410d82231d752dce5b9866c97e302c4a414b7396d600f408f948516e62ed617c8b8fa93a19ba5b9c66f05f60b7401e8b7307fe4eb446d8df096e70bec36b8117007a1bfc61f8507109e197463380b092fb25f40274b6b8cda00f437f8b6b0dc6169c5b392b10cde38643068485247e2f5c427865508492dae8a38dad16d60b7408b803d275a19b436b86cd0a0e0ffc42785271af64a725b5c2fb16d62dc60f8866e96d7045c08f803d090a49b4336490985b21b8c2d3890895431bfc683865c80bf012c02f47c995421f2258bc11d16ce174a27ac4bd09e92c3e8a6884f004e3eea4bac975004e11aa57ec52725612bee14e8de89553191c4fe49d58dfe048c4bd945d0206191c2b049d183da18348a749cf896612a4788498b81a6102a4aec52b0e2e18da2f8c1b70b3d00f601e81b7007a17c408e859e8be300f42f893cf23061b1c4ae863112d7061c40a495da86617c20aecfcf02ba3a7a45ac6e324523e4a2f8c03d0af306dc7c944d789e2118473d43c7a5d215e21c3cc43180a135c616420f9a5e083a01ed21100790c0e0d0831a831317c44ea40b181ea2132046c4d715ed00f601e88a1011a062424282fb070e518c05885b50da6363416e93ad078e1a0a180c4990ede22bc1008303060122be24c8f5b16191a4660a896b0d210e1e04680b1007a0bec36c812b070e25742cc88a1115e0a8c49f48af807a22840588387072219cc04682fb0db204ac0c485990cde4fa49428b371af6307c90182dd04a217fc4ae92e1127e22d41a188ae92d708945b94387831202c401e88a10ce606e416582a101aa023417d86d9025617dc1c786d312c625742ff859905ba0944970866f27d235ec1c38c0115520a8c4a588c6870f0624058803d114206e416580d5011a0bec36c812b0b3219bc9f48d7b0da6258c2ff92e1070e262c3918f5b18e50e1e0c480b1007a228433981b90596035404682fb0db204ac94285990cde4fa46bd82a10da6258c4ae85ff05ba094497088b50e560e1a45acb17116a34145b848b58e5622d24aec03d05f61b6436986cd1142251e3718c3f26420e42492c9d11d8922d60a3876f9bd627645c08a3118b608d40ad8f6e8d23326477345a59eb631b201ec189011a00f42d2848512d6023401e85270dc6444a2d2c03d0c66023401e852707c34614337403d811a02c401e83e0890b339c6f843e182561b2c8c185b50da2251c6c642a386860cb457d428fa34e36041c8403d811a02c42cc81890b6a480c08b86e30bfe0a8c97088b503da18c44d9894d1b1a4a346f881730f7210cc27085cf086e10f401e845708c64eb42fb920d006e037c34880fd051e07241c991dc854719bc30c86310cda363431c857909c2173c21b94230caa14e2058c08d07c20bec16e8189114219cc6f893ad0da602c4a318529078e395a058c3e105f61b6404680b1279e14ac38b88fc81630f8417d86d90dae023416e811f031222843398df1275a169437186d30a4a1c6424282a304a24b848a3876f0d0602c432f8409042602a45148a3d0112051c0b340a98152314410d89ce8edf0f8417d86d90dae023416e8189114219cc6f893ad0dc61b4c2928719090a1dbc32c87eba40612623b7c3e1011a16949f4866b05f60b7445086d90dae1b8c36986cd161e292a242c4f11cf6121425d83ac87c31dbc1f0866c8edf24941f0808d23061b2c8c2876f0fd60a8a492c08d0a4e24941f0808d031216948a384091cf62572515cce7045925760fa81ed228e1c243188629189628ac4ae8390945748d46c993ad134e0eb496b8d7a924b0f8433547eb865a1ede6678afc87c30f843db863316d51d5649287548f6f0f840c487b716d607b4046811f171e02c417c811728621b8c65e87eb14562ea43aa842494571964a258a2a971f3de43e889a68fd7183437186550ca62ea43aa85d30db6269c67387d10fd51ede1f09431031202346c987b70cde25ae0f6893b87964eb23dbc3e1011a0624a189235023e1edc4f3866f03da186417c81170c721b8c49d8b8f17521d544b585dd162643041119068971f196434a8a2a927707b4965829d0e860b2c5d480bb0eaa174ca2747b78b763de4284893b12e50f860c485a50df2197c1f087b7072125f6054821f18f63b94774840f1dc50f8651e8189811a0f840c48b8f279e19b20c4c08d07c20bec36981890b6a391c4be8bf0831302341f082fb031219fc3408bf1176a0e448c0834f04f52fc69e7866e976b0f8417d82dd1142023439f82c30a4e2ed40438659291e4eb25dac3e1011a16941518527031209ac08f8681269a0bec16e88a10e7e0b1427892e104aa0e3c0de8b0f031619ea151c705011a0a8c00d467b9612086c1148ecf1d023a5462a8ecd0cf612949e380df00a60562584c20316122dce60a8b7083130bec16e86cd0da61b6433986e31b62062413e8d2f1b81062617d811f0dae1b4c162934d03122eb4582c94f0cdd) (ReplayFast.packedGroup 6 0x4a944b1838f02fe351c31780a90a8a11941208615180202344cb8fff043a3bfa120cae509e20ee41208307132e3ffc463821d0ee22dfa120c161048213644c543b9844637641dc83079612305467e867a84473d6c62e40a989e23314054804e811b13c40468222860330a46158b6f15ee309c19686f48483347c5a58a5b065a08142d14181890a017c0588e29007a2f5c08e866d004e1bfca4b41619eb631ba058c05f003a017c0b08119023a044c17d80b1090a00f4371866f0df6361c1c8882f035a06cc0c38185199a20540c090cd0cd626cc2a08c1f154106066ce84990d05058616d80b1090a017c01e866b072206cc9918b3709120464a4140b1890a02c4965805f007a1b8c0c08113023207ec0e8866f1b0e27f433581611541060617c80b082c306cc42640b180be0bec36686d90232121401e86e315f62fc4335405f807a02c46f2805f0da60bec5b8805f0da60bec02480b1007a37949018c310cde07b46c9830102c2453434a41618d8e1b4488e818080bf02c401e805f11424e740b0870305b21b8c57a81f104822ba44c7850f0302195c9ea4241a38e311a0b0c0b102c20e4401e805f0e060b649ce88a10dc6090419081cb060e49cc3068e8328b90c1e02f88a1007a1c0c16c80b104824ba41904241807a228438182d9273a1b8c4c78507188e24d489a862d03f5058601e805f0e060b6445080b1071e06c41208161188e2bd40f891c684831c0c16c939d11421b8c574945d131e007c1908d810c1a138c34885d91e11017e058803d1bca017c5b88240860324ec623424180be012417c8485016200f412087e905473794336405f80be0a8c7238c190a5246d2151c0b1007a09066f2866e80bf0bec16e86cd0db219cc058803d1bca017c1c889470e724a940c0866f025e1194336864d0262090202fc38f22fe19cc17d82dd04961b8c36686d915f64ea424286d7016200f46f292a5250a03d40c082cb00be0a84623914d28ba00542029327025e279c3b785a50602288c2c482a3158a265c7ff83071eb9169691285a48edf0bec058803d0ce64a1436686d9254a06048a6848500be311c6f282410f920c0645783010ede080c4cb8307860e4a7a3e4cadd0686265c4638fff129627043e49071083a3b623e4c25b043a3a1a120c03d016237944d640b1807a02c436386d304821f2439e93c3131e2ecc19092730c9e0e3c16047c981621b4c17d866f03e2480c8a38e7b08ce476c88d44678e221c3c002930d141d090605886d305f60124386803d18161a54120873d228e457c091424181621b4c17d8b7101621c3446940b1807a1b8c23386fb0e7a02c49ce82d9278651744c7917b0fb60c82058c03d08ce1cf43e48c190162012c30494908163119c3e4803d0e7a30641208a2b17ae02c433e86fb0dc6266c31489030db51f263358241807a119c37d873d1b0e02c4371865f12121a0448a82fb277e4f0c0f787c9229e2754309912f197a09041b549158162119c01e89090d020b6c16e891503de02946d8498b8446495248ac03d0df61b5c39e86e328b9242632f873d15ce240e16d88d3947a302a3e4c0810f923622233c46711422dc401e8467273a2284058870305b21b8c4698691131e240ca2e48d38dc6141c08b913510d21f440fd47c9810e02ec06490d309311a4616c8ae6848303a424c41318482234c4cb822b0261119e33680b108ce1f24042808119ce37c498786908f9300f43e480b1122a012417c866f0fd31b8c4e844678162119c3e48a270fd22424167898b246a01244ff84988fd3003c040808719ce37c424c88db0fd127fe1cd87e9080a07c49d4498b807a0bec36c86cd131524263e48467016200f437186ff0802373c48a923500920be448481f1105e4dba484c2f90dfe2424573491585f6017ca53866e92130be43718bd710d21b6c08189038b4e44c243dd3a91b9d1f2643d87c90cd921ee6738df111b619ba3e4c03d08ce21ec17d804927861f2243dc03d0dfe51ca3e4c6ff12f6169c9ed469199ce1a446f8469f85f2238a233c0b10cda00f45da84668d231a046c44467a7d219ba058c03d0dc602c4450939d05b21c0c233873d28ba263c1908649051d119e01e80b10e060b649ce86e308ce238c348869f24de169ca2e898f22491a7e01e80b1273a119c34887030caf0b64371945d131e195a348c2d9126a045c124866e88cf19b401e80b1273a119c16c8b8e88cf048c00f8908816300f437187c90df61cf405884670d2219ac0fa862928b91a4601e8d870e7a13c4371865f15520ffc1ee82db1aca0e4491a8a3d04ea21ec40a4467807a361c2a2854b0e7a19cc41f80151bf6451c202865f0caa302c01e873d107e010ca4884f1071e083c48a8203065a119c348821d24791a4682890431e8a411482787212515119e7d69099060e412a107c4f1041e01ac58a8ef11d8a0c1c233420f844601ac1968c53041e3b2410d8eb284472ff411482231ff502361968af9011a2bca233cef31d0e3be4107c477120502c63e4803d0e7a13c410789b301620e448a38d2f033a4a945b280492562048c013846712fa27fa058c03d0e7a02c413a8690816300f439e80b10cd618c4348c5c1102902c64d986fb0e7a197c57386d701621972107c7c9007a1cf42788673278620fca4880150086083c5b9866b1c32451c128846717fe)))) (q (q (ReplayFast.packedGroup 6 0x6c0238d63007a231c33440479ac61cac3918b530e561c8c639801b008e248401e93c304264c5439587231f563e4c6938a5f13da16442c18808847b51dc9e04047807a163426182fa80370bec16882dd05be1a944ea801b0fd2011c1d6832d164e27245038b0d047a2c6a023c047060e0504392916f0fb609941868a07161a1d6c0f183b71fa50c361868a3f1166078c7e988ae861b0c343fa8da2861b1ec426b830c84cb276c6278a37146a27440f180910f663dfc7918797260648ac1328f7704423a4a3edcc9519821f6c9f28da2860f1c9438f8306808f2b645d38b891722285c5c081e3076e05044d98135008e3e023adc91516350eb61968b4080371a941d689d505f60b7c16e8141138200f4330821300360944392875b0ee2112c42843ad8d4a0bec1d689c093ab1a9417d82dd04a24c5497089d4939b4a8480846a58d4a1fa44e649ff8e5632944b88f2c939b0d0c4e647e985f6358c01e86d905ba522c7c946a585f6357c01e86610fd20eb636b82df05ba00f435286d912ba19ec9d68435228e35ec1d649d593de31d4530875524c2024479249d19902520458d49cd8e461b9463c8fab0e563cb44b892d093830dfc164892915de2d6c83d49b395b227345d38b91142e2e0409a81e301223c8a4cfc06b1d0d1d6e690869b0eb6267c93082352335267e81c9007043a3b7a4cdcd2f049d262e2bb8cd292fb1f8c30b496d89ca12824a8c64928b9252e04280810176031c92149478dc6205a481c67d120524be182808b04fd24a68d28bf7234a24a23aec75d1b2924b616d94a88c2f44d430b45ef85ae17ba42bc50110ad225e229889692530ae450f48b391663202490c6610079006e00d8b4c922b368c5934897912e267c86a475b975e2b645c88b89176e43543ad8da280370cb400d4913842639a4989490f8e562c62484c2fb03d24eb2481d1610c6d1fa61a187e891670edc62b485191662eda404c091040a3d1a3f4c7e90e561dc23f4cb230e0e214c42887f710121ec439587e9120645f464f845318991fa659189030fd245f463f47e98a0a1fa42d9815b138e4f644f14903995a2544643423b857208ea480c4eb1e65236e08f926c91a716fc87b48c7822e5232459ca5d09ae34ac11a8f9e915f44e428b4735915e1ccc39a8cf6915f2f6c3988be490d300ac4bd81030ab50c0e1818354909b110c295482f8c06190a3f4c515170d17be2c185010bdd09368ac93b901a209345c6461b876e3cd430d47db974e2d049f98cc08783029c1e0941c8f930d4c5c683848ee32a64913476f8a4e1bd210bc0d5042d1a0e24786828eab335409a8b548deb191446546918ac622cc3aa467b823e138a32bc0d51f71185669b861c8b4f1b6457f45a58182030c35145a3a1f22b8c1b28acb16b915ee9a7827c8a531c94a2f44fd97160d86570835f06c22b221c3c887046a23a20a5cc61070d051e0a3814b258d138e4d3948a89b31ccc3948c4489af2d4409a8cd0829b2bc43928aec828f3edc78281472135052e0a5814d1d31130e36b86d928c625721f0c3ed0e160d521dccca50af6342a183cca3125e2d42180ccf90afa3252120c68728f9088e3858b371cc21582107c727167105861ba8e62816332bc9d2922d0b8a3352044c6cd0db2156c21a8560807b484401e405f91c6157201ec05f036e0224450803d00be04740b080b1041e044c38182d9273a088c32f828f071e0c72111c66b044609540f48273048244dc8ed927c848310dc1ff8241073a0592120c5390d9e14b4270929d15aa135c2e74223a75250ec4b6420f830a30c20b0c0891142077c01e870300be047416c939d0dc605840f8882f041e021c05d80c9246e4c7c3378d870ac619ac11188fb121e2404520891284471b8c16c8aa9010e020411186491262153427e8f5b125a248482a892884471c0c18e838f12f9083e04482d9007a017c37188a102c207c405489dd0cd5058602f808911421b8c0b086311a8d0586044939d1142363c044939d05b200f4381805f0dc6044c450886900de1b54190854d07c1022602f81b701121b4c17d820f03e20582107c03d00be022436982fb08fe058405489b30cd61b3c36386d107fe3f5c98c91f916d5058601e805f01121c44363870f0da24a940c294471862130c4ba887b094102c62d38b168113017c01e8089016204740f881130cfe386446d8bd705f651c41cd86cd12d65252058c08900be00f4371866f023a361c1fb84f107ba02c404280810176031406380c919ce08b442f8de70302058413d897d05f22aa20b0c05f01121b8c1fb84f1023a0f74058885f030202ec06280c9018e379c040838f02c209d46a34181810e02047ad88fa82c30f7410740b180be00f4337811d01121b8c1fb83dd0df602a40148027002a14343358d0707fe292c94e84c5035a06cc2448f09072102a6a38808d83d21e6a044c0b1090a017c714860f002a009c01e8bd70dc6022416d91ab0db61bec3364089890a017c0588e29002a0604488808d036602b401483910e720d6c01e92a509e21b8c32f8bd70df64b1430786db05f2061c40a862f166e203c054808912fa1194098872702c1022630a8a291d2202240a38f60815313c4180897d08ca04c4111408d816206049d4848500be38a4014824b122213c401e8d870dc6197c5eb86fb258a183c36d82f90abe) (q (ReplayFast.packedGroup 6 0xf40b991fb0d5a142c35d46ad89d60f343568917159a1faa35dc7051f560e042c186ba8aef2c74598858310ad0dae8fd836b0aee33a49a5457793060dae0b9836b0b761b8439185770d0234cc9f588e70f3227145398aa702b636aa2bbca9f23f61c8c3958b5323a6297a1b5d1fb153e33a4487836b0e5651fa168c7192552056c677423da1e2245a0b9c6191f7e3cb46af8343120600f442c82d1009205cc0f48ddd09c505ce1688903007a21642cb80490e461cac38290532742396c4f68381012224b4a3281731e7619a42bb823d19a5240e39188e7153d23c616a947a91cf1cac3828b5319d226b20eec1dd1e9d22ce2e693628a2f0edc28b48598e0a358c1a1833890a31c8c395898a90134c1c881852a8fbb0c9c87a475b804e516a34bd105000a059488d92810f451a468a681648bbf1c047af4099832202622e9c2990d2d109e9f684268b43168471a43398bbe174c38289ad0c0a0ce22efcfbf153e22842ef811d05a2174a2efca9f007a228439180470e0a177c08b85970ce605cc3958f2d135a377467994650cf6114c014846b1fde19a42bb88c719a5177e54f85d311420b46382872b24120b422e9c04726f115fe0f289f48a171cac90444d787fa16448dd42dd876e188a132c57f1f55094e09c93d484130824a28425181be3e6a0eec04304a504463678636819703548c740479abe0b7402340af8daa1b3c9cf40a19a8640046c188b2808f011c7df40778e060c0a023c0cb0ac601dc057804707a6465448b86cb0daa1b649be80a127524d6c6c993bb053a4c72050c077008e0f4c48b86d526fa142c36580cb0b6a460433087c1015e006c05081211cce499c00982510e561c8c8eb8a5e808f011c065c077015e006c36f875b07a616d42cb87c1232a245c33086cb0daa1b6428580cb0242004c93992d2819701dc3ad83d3122e1b549be80af07224ea49ad8d9327760a7492340a1a00247a40d8816e80ef032c0578705022209940db81dd0cfe23f45b392b307b60f2c03b808104d237f401280a083bb032c08882650e0a06dc057801d251e2d842de890b0d220f6c1e581151bfa2dec0ee42658222135c16287050cfe23f459680af00ee099226bc0cb09ae177a2b9c3db07963f4228fd1fd21c2133226bc265022216d40658563015e006c6c989e7275223c4785838f0636491c985411184ca044426b867f030a0a0a26bc5bd019602bc38281b7121626e434883db079604547e8870f250e47347094111822219fc8c08282822309940658563015e1c14088890b1372239c283866d0c1a21644ae41118196006c05782650ac6044426b8491188e2024090801f10b104462da9001036204449838fb484cb099406540a1814200ac0eec1dd0cd901de33f88fd058a01dc28f866c81971c147c981b70fba02bc065860d0ae60b149be8b2d00ee1d6c28fc67f05020214306937d0e021b7c4dd83cb10a236c4943869503b6147c38c45738e0a3e4c3ad80af019618343ee938f251e077400d938f1b263cdc2b98c470b16174ca2648e78e1a0b841b890ed11ce1b2449a48e785c20dc46a184fb060522ce78f831a915f066c18d47dd85ba1f7242cd1cd0c1a1b7c8708e13289a018c0ee47dd819618343ee867f0506433c9be48518e1a091c64647dd8e0a3e4c36f80af01964e3c3ad801b0fba1c3c0318851188e15ce38287230e56290c1c08add19a62ee416a857290a302bc30681dd0e1e3774a2647dd8b6a183431b91cd0dbe1c649438e1283bb0b8c0ee41d9a29e00ac36c83ff0ac1018e38091c509f609441278063256e076406a8f7b265215443ee47f78a0e4c1c3fb48098922141c2c587f7a32e4aac09047e986e24a0a3adc34300361a963828a4306d63eaa329c43b087e18022efc72b0d49130ea2b937c815f02bc7df40a18cfe18445bd80a11b610ee639583b8815f0c1c057442d954a1cc455140af868602ba1eac20519390dae3588ed30e0d02be057801b0e560dac535920928fe1c1c42987a70fee1d6a1b5c0af1fbe006c39593450dd6374c3c288591ba10cc64738dd2854b10b43d540af9f7e16d405785970f824b8419840af8b6a02bc33f8e470d9e4a1c4d1937d000a15ec2b791ad054a2cb434a815e815f0d0c395801b0dbe0dac0578f370196183490484d107aa1e1442c87070986124437f918887ab0f542ef81e105ed177e4e18a87150602444cf436b86d61cac0659211127e1f6c329865528ea130a1b5c01b0e56032c90485b51abe1b7c2b1858b0e0e214c90887a707aa177c1c8862f25ba06e42ff836b0fd224fc89481e10caa2be45928f8320391fa65358a9d026a49723edd01b1df6089c842475b9ba60bc47468b188d4b1624a1744d5985e135463144d78e56130e2c4857718350d762d1835d07d6282214bc2971cb10f564fa8b83140908266c182092415094e2bd80ab0182094a023c723008d006e00d83ad9abe0f5401e40478b06011a186c03d1abd0c1e0db8d5e85bf183c308879a8037006c6af82dd8e0a15e2132c7230b12160c60940cb8e0a19b200dc8a10035011e3958ca4803719cc02387050036357c01e866112061b3c0978f92808f12146af401b8686011c3958723003631cc132872305ba2c7406585830d5e25c216ec6eb05a31c8c7d5858313fd09963918b43192e1baca3c870710a61fdc8be8ce48037) (ReplayFast.packedGroup 6 0x4321a0c58b26fd08ee4c88c70844b06bc68c410d868604344bb8731044908ae19b8ac2844b04344e141ef866e2aca086c9e7021a197c0f7410d821a2d7c0048127851e07e43188b5f230a1b742c788af10760ddc92689c8821b04340b3822b03de19940d686dd0366049c9d488ab27564404369890d0449049e08681b3045607bc0d6839106ee035c33286dd230a392c1c8823b121a2fd434d859f0dfa0d040579251024e004c939821a8683151c2a585430756133211dc34108a908ae08691850b1e27140d6839106ee06cc06b8391230a392c1bb869b0b3619ac2c781ad0dfa1b742ee93f1015e2eb45fa851f0c6e1c3c28e81d70435043651e810c844b146411d410d824a46147258479228e0ddc1bc8b652236146c3328e7b02ce1dcc2c7846108124dcc4cd8d7b021a04041158229044a3bb2086d1851c960ddc1bc8b652236163c37e86dd021a18944e4451b9372461223cca3d072108ee5f18c93047611e4685423b97ba1cc45268ba31a02078411d45198e4e1c944ff43d987920f646bb4461a30a189c37e86dd07b6146c1e592cc87831a2c68b41ef85ea06be0d783430a3226fc39289b0835f288c4e582d90a321b8c1a18619146a1c041e081ef023a228408990ff023202a40f4850d13ba0ffc7ee870f182206dc3f59191125e118c21981af041a0c74156865c835f16e41c181af000a10bc2ec8461073a4bfc4ce8abd09c1046687f81190226228438082d90dc650ec72d81fb00de438c18e813b036e17443868383055a4c9a2e8c13b0e0243342a88f7b055a05fc42241ef878228d451189cb05b2146430c85d1114207bc0f4897b10ee263c26b866e90ef22840f481ef149517461e08a351446272c16c861915ce1c0416c94870a0e12442c59267114250ec0378fbb063a480c6cc43c1946a1c0451189cb0a320d0c30c8877023a2284089811913d2077c0f4802b191206dc51385d1078219ba2e8c5d1146d21de51a870113960b644818a29125a083452d898f063e21dc4e582d90e0222840f789511259296e4e58a29114207bc16c8a35125a082c28c8a230c32292e271866e9453272c16c861914962b9a2e8c5d1145125463718950949728d44e582d90c322284496811f00dd240e51a8a2313960b649ce803d125a082c271890294834cac9dd4a37867a2f2a51ac519146718643344a29867a2f12513c33d17e5236e08b88da925b1c044964a238a323e4a056c543144602b488d4a238a8610fc387936093b70cdc44e417da2d605f2050c37101421c0479549d5a7120e424e5c51910af0cdc521430385c2215c6a183710e02360c18149c3866e2afa4bbc3371559230e19e89da8b5f0b644ea89d103d2228228cc6fd1396460c2cc859d0ac637942d7803d1142077c4bb85190ff61d7c4e145198a32230c8be83b51ea9270e6ca8623076a288a4bbc03d179116be4e586fd2306158c6f28a2712ee4a4c0b381b7145214543fa9171066e2a9454e8ac114e216bc4e149779396379451389771453140427f8337152d25de37e91830b3a158c3928977066e2a124bbc7251bca25dc6f1850a944f272c37e91830b32289c5144a2f8dfa460c2cc812494530cdc5484a278e4a0cdc54a4a1fa5261c9450349cb939620b445081e9143d288e19e8bbe943f26a450bc2d90dfa00f46f6866313a1059e386816693eb0cf44fa4a0f867a29da503c337067a2a024ffc337155527d619b8a7a8aff078c2bf49d585b227a44ea445fa4ee469c22f831f01a204fa4f4c2d911420464089806f24ed279ea03833d066e29e24edc33714e927569e189d193a249cc99c927693a30c7c18e938327e1272e4e589a892ef0ed4650862312ee32c24e5c6fd0c3220b416c88a1007a4e849748ded24ed27160d689c4845740341158ebc9393149438c49c186f204ec18d48af915e267a10dc21b138127169d489c5071e267a4e2c1b32755270661a8eaf1d55086e112821b04523b0a416c33717c5150e2a1882c937319ac2cd812493672eec3928bb69347326c3928c9c8d330b94953416785c20dc434c900082032c4c6288f5b02ce28cc0808a2e8fd309fc14181cd0fd11aee2c6811b0d75267e91d8f3893171b3c34a914d26ee3f5a4c1c599230925c637e86dd0daa1b6496945d18ba2145a4b0caad12c22a4a0a5c14b1a1231f4621457b83b615ea496d0e3020649da48acdb91575243e999815492170214040827e92071c0416c86e3131e2ba4871831f0c9e19249cb923e91cf0b6400f80c5284250fa440c70105b21b8c574898f0212438c18f820d0c9e195432483110e1a4aec1604779a84219243bc455d87fa1c042c6850727da045c2ae9405027606a489085e3089a0f0c89b485786e226623f5d283131a0c723c9c38327091bae1b888808d7750f479743d1a8121ed2051c5bf01460f422f7c1731abd027604e807086830d04236457786d64332079c43f088a221204ec0f30139142e0f28aba82e71c147c981b702e50dae0148f3e82e70d0c0b942d195ea2b9a0b9c1731abd08fe3c9823e82e705cc391836b0dc600f4285868105a21bac4e594610dd61b9441c8b1d0b6e253456d939b0b0645e2168c7051f2605cc285868106d600f437187230b6e2bd4168872b0aee0f3411e45778c0a1a0437185b7129a15dc5dc8ca50bde33ca168c9e905a24452285cfbf06d6))) (q (ReplayFast.packedGroup 6 0x9d41644335897639ea09bc13714362f3a103c2c9110603e4103431b81aa4e62180c03d054713645e1428fa81a1022115c7c9053e1da2106d2e527b9081e06a938083df074c736827a835f37e473d41818cfa43ba09bc2bf293104c62048407018629a2093c78d11bd046625b84b52165044e225884c821b111424c41018d3617740588d21218901be9779410803300640378087000a02ec040800f22423662063c087010a04c44d240ad870e2692037c06f015a040406386610032040400780bb018a01bc05680c7021a0b6438088e70c1a1b7c6a78ce70986153408981c11142154489086330c62441c5d4833f1235044e1a188f4821b031c32f806e818f0b6400c80c9018e031405d801f12b250843ec4101815a006403783350cbe02b400c8335018a02ec0808de5038104060568019066a02ec06480c5018e256403786df130e267c4b881ef22820e0a056c01900de02b432f8921020102b60378019003e02b401e810d036e2ba42cb85b51f463632086c0ad0032008450b834310b902b600c80ad02030d0c4ed40ad815a006405d800f2242032406280c712b2020c800806f0102008439e81010cfe22bc6d841018176032406380c512b2003c01082cb03ee086a056c019003e003c02d822b0032032406280bb018e25644c38dad010e0c6c2f28023068a003c890806f01020214332918509f2167c3e8943911d60e3c09393d3020214740c0406f803206bc19e88ef035e0064010806f142e0d0c4c4406f835e006419b88948033043400c81190e221b4438182d90d9e0a3c386806f114207b405681370cc200f44408e2907fe304408994030639044e08682d900321c0c08c88a10da21b3c024828f0e1a448c388806f03da02b409b8661007a1464164846d1102044c71483ff1822464c2198633253a496429c80570bda118c143807d05fa083432783830c7610bc25a838b031e4bcc1b441379276162c9d340ad821a0a3c08c88a1009201bc330865f224602b45b39270815b0434147806f0cc200f408e81be80df00640d7806f0756379439a406f821a0b6400c870302322284368804922461c3414786390a5a00f433183fd0a7201bc0f487eb08c602b409b898f09ae0a8a09bc03d081a0e2417e8113035a1e6c8c9839308660fcc3ea87d7227e4bc48e4813706d210f42178315040e115a056c8770ab901be01e83fd05b21c0c45086d10d9e012489187110dc64e8403794371542270487183770d0a49fc9b6898b24f24ddc3509057133a02b48a34119851e006408681190c1a383c45041198032043416c86e3051e277428f8049060206bc0868119051e006416c88db08be147c02483ab0dc64e84164806f1a0e438c2a68663242214a42c0842482330464086828f00320b649ce88a10dc62774180c1e9229e00ac324847882330434147801905b2236c01e83fd0cc64e7445086e30e0606bc4a392e9286e2b9c36a90e31fae04642a692790d424ea4890842515a60c02147c10d0032146c28c870305b21ce438685ed11420124147912305921a6c231846d0c761f0c1c5842f2406446a3e1c70d16d22d8c3459204851f228416c87030a321c342f6852d05fa00f41479267081a11e418e845708c62f7c45c839307f214e425a83ef243a1f0a39cc10d0a36006428f8699809207b434c8e0e8a37146c00c81af1be60eaa294c33d1779146e00c810d007a0c0e6f68668844b18cc4504019844a0064181865f1ac50c0e0d782250605117e19e8bc6860714a419e8be8844b0064086803d0cc20d0c08681af003200f43318d1880330d0c00c40a1836e38ea00cc10d00322284050863111420b64089845f0dfa1b1c45a40a191420b64089845f0dfa089200cc3430a360c0c08680190a3e14640f6828f1ce602849d887391a421a6c8ce9411136626b464791e0905b033c7c9451f9142043228dc3031ac514660f888a08607006408686fd05b227440f688a08033043400c81af06060eae1a1833d17cd0c0e16c86fd0b5e045c22f88a080330434151803d003219a2151c10d11420a8c0f481af142e4102151c03d05b206bc5738793208109ce2a1851f122d07be36480ae821b20b4086801910ad0436139882d1bca29fc0db81af105a09cc6f281ef14fe043405081250cfe0d0462384910c66048401281dc84e70a8c41683ab14fe06dc15183ab021a20b40928a7f035e07bc36f867f06061c042da8d3307b609cc28c919708d6146c00245198da64b543f5802524ed09ce369867f0e024fbc1eb9197024224b44b981030c9e09cc160831e875706bc32f883b0e4a1462151c82d05460eaa461c69b0c750eae336810d0cd620b447e89b50d3606dc1d589f52526230c50383eb0d16390a47eca2f105922be23c8008908b143494e8e490ac120ee19b8ab08f27166c8c247738cfe360c10892e3018251122e8cd8324e60d4a28ec5d11e3508ae115851c8d331b7c36a86cf0c1e094a28dc38f0a35094e3818d7704a600aa312c13908f247c410843db8cfe07cc1ed88fc8ba3241c20b841d21a1150e33f861103d618da28fc6d51376269a28ec34312ed146ea34944486770cec058422b8e4e1cb41154519866e2ad20f7c34303dd130e732879288f31c0c34c446187ae130a086c34302190eae19b8a0e821b287c086822b0e4a270a1bcc3d3122d043608681b7145e) (q (ReplayFast.packedGroup 6 0xcc7a2816511ca20a42d5817702e23f6a019c0e71d8a414407c80f720962ec4822803308e20e5c64883bd044e1d720e4c0f901ee412c06c84dd08e611c47a2904501d640ec14681ea817302e40f941a181f203dc82580e520a219342d240b981ee412c82784a901f2036403c80b91f1a014c0ca87910fda1374237847308ca412205cc0f72096413c25480d90186030405d80ef01723b1481d805102c641241d181c90fbe06847ed41eb976241420d0c0bb0436042c6ef8de107da068438185512199072607c80f7209603643f684dd01ca11dc8288165976241120b1cec5005e014481d807901ee412c25480f901b20304239825109ba095412c87ed043640d43ef87531ad63f6c1a8904281f303dc82580f9209a10840e240f982c603dc06181650c9a03bc07c416582c6030c6ef8de102ca0724822886107362d6431c8aa90a963e340f5823981ea40ea0f5c1eb03e703a47a241eb81ee412c82886ab051a413c02984ab01b2030c03c8dcb0ba61d148218693069e4dc44cb41c981ee412c20e81c581de3b120b2c0f72096058c20680c3111215148228403083a00548a18ec482c7103407b904b124a411c20791cd2089057e153903482af10c43e64097812e025412c81771af240d207ccec52096249420e8861208903ce00c81731b3d029e3f4839080fb198c01e407397be006a034cd77064500d6388870d014e11bc33f825500d2263401a81eb04ce18cc1369283260228e42509331089e4534267863d0d1a486c270905b08da10dc31d84b5006e071497a40358e1a01a44c680a70da61b3c36386d108de19fc12a86a1079e0f242b7905b08aa115c02a8073050610dc34a803509024cec3f285cf0c76064414b40738e1a263422b8269043211b2034c6cf159e029c33f80690502352c1c6816302c901a638886cf0d8e029c33f8633093e01a4039827f147212840ab914d097203e431e863b0a72035c3b3905b08c60a7c22b865d085e18fc1a38b7c80e718cc053846f04aa48d403e91cb0c7a441400284e120b6118c2d485d724fe0b041cb824300e6115c3f08671047d01f604f80a7246a19fc3888633093e1b3c5678255092e01f40af9121229a486c227905b08c611b42e7868d240e115c31d84a703921314244842f068e063c37b407d8e2218cc33f8497229a113c05392350d0a03cc16092b509c2416c231846d085e2d142e7868d240e0d1c0c7807c81e71c44319867f092e4534227809f014e48d43678acf08de448434286c70d9e197490d87990f721c3482d846d0b9e1a3422b80f30d56257c31f922e82bf0c2495a863a80fb237403e40f3968a204c2e7406981a601a4013819d24f901a633f87110c66127c3678acf014e130c079923507261e643dc800708de06740cf819b000a01a41d191cb02be06fc2f4830508da10bc2eb8e9d168a173c4e792070ea61dd20afc19b0da21b1c0cf8561033a001422780690362448c346905b08c611b421785d7168a173c90383470f9e17d2079c0d301a218cc0f887110d8e1b4433f827f147212841d188830c7a44140cd81b10bae15842688dcf0cca0cea053c0f303e6029c0148027002a0f2472a92370bfe0ea46ff40a781e6029c33f86df02be139c88391ed24f907ce05981f10eed057e053867f093a03cc0f980d50dbe02cc18d884902be24320f9c67f15d503ce0598df903e616fc11c80a70dbe0b7c30583f721f6498c9b88f8f08ce4c3401381af01e637fa0f9d1ef01ee1392059c7b3016607cc3199237110a12e40db8461004e0ea46ff80f31cf51186059863311a502ce3cd85bf014e118405947b38f360b7a059c67f0dbe1c6436886c70d9e1b4c05982fb0d420094846479b810e02ec06481b709cb47bc91b83cf09f10b7e33f81f105be18dc1e7803d0eed028e34084e5014639523c6c17d23bd0a9615c912903c20a9239ccd831ce51bbe69287251a5116be37e803d0dd6198c3c985ae8dd737b401e46d5a18a2c0c7d946a18dbe18dc38786da8bdb427484a8533213508ae16d822a8a7b18cc1ee44758aea14f20aec39708ea090c4b780948283149c8464131881a04c48fe840725fa009c0a0815c8bc3004c42a454d8dbe19a203bc37105c201dc37545298a52280c0f289f68a53280c529451f89b200f400c833714c906ae0d58c1c89b300649e44329988a509426c8bc1007a2a0c28f8af9061e0ca4619451f8a3e059c5ba432999d230f2187c30f0a522a0a187cc4506520c3c5ab432980320ca457c430f8a9a2dd41878c0f1bca484c9bd8af902ce479a2aece210eda053a187cc451bca484c37789830b324b8457c91830cbe0ca409a86cb1872484474b812b1ea208141878aaf0c6628948c081ee8a9b311416a8b010a3e379457c921306520d946d487b30f4e374a187c2d3040a0c3c8944529807a479a28fcc4500322b7426c8727178230ac01e89831bca2a0c6078e1f24250c2e1b2830a86930d941a4451d91c2409421084151d69146e007942689af43642f08600898707cc0f5802a87730ee4653429381d23fda03ec07d052636ca252c477081e1d443e5921f072a1fcc1de863914650cbe00c832f16b5086e10d893e89070074127445f9dee3bf42d58ea883031b7c0c043f389d632ca1d5c3fd0dfe4f6a1c5c38b22c623921c5c4a508e21f121c3c48324450da60e391d4867f) (ReplayFast.packedGroup 6 0xc7c680531e8a037c0198ddf1bc2012c421904300d206ec9ee81c702ee061c2fb8fdb0e32413c07e84a9000223648249035073a0a6c1358d69049d01a66ef80b9208a027c293804b1bc201a42fd81b70e32048c41f863504ea4e82034c09f00063e346ef8033017241142208ec51086410c0c980531e8a037c6f081bd02ee05fc6a38fdb01fa01a482784a911b240d414d826b090501a606f80790066222482384a711b240d414d88711aea4144824829925b61172001ce670336102c23c852d0336027c05c90451e8a00cc0258a1301ce01a40418085010e3f6c81a9049000605dc0dd8121071e0b648dc40039d8a00bc06f84cf08ba000c3a89051243e2ec482389252585039e762802f009614b42678de1073e0e841ce839b1262412482389252686452a034c04b108601a204fc0b9208a3d140198a131d8a00bc073817701d6413455784211cce4a9404f852d1bbe3784717839b20924cbc823409f81ce00cc05c904514263b14075904d02fe3f6c5578e67254a1c0c296804b020610840bb8f45005e014481d80791bbe378407c842b208e4cbc82480871aee027c283854f03460894827947126aa0644237881309da414204fc0871bbe378404f40f99bbe378407c88cb023a148410d81338f2a15da075c0e702ee00cc05c90451426149c0759367043503ae21f8ec51e8a411c07c808f0cd60e7431c8e4f2091039e01980b9208a284c81d80e70d564144075843f0ede03e6319821a81d700cc5098ec51bc22abc7338103254a012c88e91850a0e048416c89310bbe1ef44508d8d0c5619a2073cf45006602e48228a131d8a00bc6ef8de101ce103421f8aaf033606f47338103254a012c88e85e9294a141c09087030f7a0f3426b88a1102e412412a825081cf00cc05c904514263b140358328817f161c98440b9806602e4206841d00ea3b1205ccf4508ee0ebc26780e7017202fc42180ea817f02fc762805108ee037c03c8ddf1bc2210c82180f904aa28343ab92490eb21f142f4820d02664e240c5819f03364b648278f8d155e0a4443a826b208e1c6421a803d0e9504ce12a8a0d0e9a410c05f8ddf1bc206b4099829104d6351a099d04301be01e43c88193031e3e347ed810b07da46e41708a1081f3210c82180bf1d8a014406f8079006603e40bb88290e9a0b2c9ad828505361e440c9818f1f1a3f6c0858cdf07d903e64219043017e3b14028847701be01e401980f90fda0b2c14287910ea6064c0c7904f1f1a229c7ed40f98f8a17a451640eba086020c04280871b423f6c81a8499068e233205cc0e71d8a3d1481d80eb0f96039c762903b1e8a03ac113921f00a211dc01b83af00f2133c05c8085001e007c04390352092126412c839711f603e412883bb208e15f421a904c81d711dc3a887f10f5e1254281825504b23fd40af9050817340ec762805108ee00dc1d780791bbe378490f821b044e012407580f9208e04cc9528e670e0602e42a8854b226a21a434f8dfe826701446ef8de11f1a2abc21a8133102641449fb9369072614341d389fd0a920ef417c86190aed04ce0ca8133209e151490940f9872a129c1f8815510660ef437985110a5a180c0918e671a6a05fc7c6882b1fb60634409882e81d7014401380fb020604147c68aaf1fb60634409905127ee411c1ca84a707e220cc1de86f30a26185441740e79e8a00cc03a844b087241343a0904681cb1db40a940bf895612a48288beb209d00ce05f80c101862d947a280ef1d8a00bc01986cd0db203e407b904b0176377c6f0810701ca039c0e782f9219a0e4c0fe81f70c3218cc12a904508ee28343a783bc81cf03bc07a821a81cb03d407780490435036623b89a11051025e04b8aae817315142a98aae812f0fb41709284806707cc0778ec5012e413401980f7209602fc05c9045155e1d049199046817302ec0618033018232ac0778ec5012e02fc6ef8de1155e4fc408185550a9e1f8c04fd0cd0435025e01980c3017e17dc2f1403381ee412c0618ddf1bc2413c01985eb209a025c8238435013e4da42048c492275027e21a85490a824a5a04bc0bf0182030c8278b651e8a02e4824809f017e03040618b651e8a03d481d8097017e030406180f720962d947a280ef1d8a00bc02880f5207617ac82684a901f203643d787510eae487c3ac821b09be0ad40ac85cb10660fd482286390c6610fc33540b981ee412c07a903b017e03040618b651e8a03bc76284a901f20e6423980b928521d443a6921f0f1e4b0c2e284588173030404bc25504ba09647fa8a45206900ce07b904b209e03e4019904701d23d1407780f51d8a40ec01780972092058c1598250812f03bc76280f52076025c07b904b095203e406c809f09ba1fbc10d92490f5e095412c815e813f03dc82580c308de11dc6fb9044812f414411c807900ae03dc82584a901f2036406180bf1bbe3784158828d01ca1fbc3f692490f221d4c3ef80ef043606548218fdb1d8a058c7c6802f2092042c04b846f08ee04f4822831724f644d48734033a09e02e40199049074605947a280e701d640ec146828720a240d4a0a809f054e086a0b2c1650eae1d640d0823882cb413c05c81c50066412411c83a3051a4144a0a846f05661eba019c0f7209612a40e487f10fde1f2c6e69249047203dc825828b051a0a1c8219051206a))))) (q (q (q (ReplayFast.packedGroup 6 0x348a18cc72706310ba617487e686472ae43928ab686331cc46934317840a0c9c0d2800086131c945a342e9836e2f8a16fd19708050b5e1af8ad6858f1cac4c242c18da24c3409542bb83c228ea126c025022a041c12642b5968e0fac59242b3865a0cf45764033820a4a140bf8032843f0acc10f915685674f3400042a790323be214cc1f105f50a5e10280e6851b365455d428b8caa39a2143c021001e07da140c6030fba07946eb427f8032134213cc863008d09ce2dc8e4684db00f433285ae84d31a643068e0e8007103c00141ef9cd207ba133c3d304e502be36480ae84a303dc27a41bb8dce06ea079c0f3289106360c688bc83b31bfc0ec424f893e25b202fc50d00bd02be36080ae84870134304416999ce05a2006c00d0c3908fe16c831d063e072c11f92c8834b39b49fc839082031a6c84440778a4a01dc08083e10ab606948e14089811219b20d7c5ff035d08fe16d870d0dc6174418a831913ba266211ec31b108d08e60f28e4c8457244c070c20501c107ce0f282bf045e4f2c3c440df97461c945d040d981be03620e1c3cf038507ae8d9913c83d3274c8a841c98b6e4faa04fc3d30b6a165c024809e838f071c25784b721b9071e86d84b121c9071602492f8837b0d4c1ab82e9262100d601a8e4683771bb43798cd483474a2480e41a1a112407c1138efe833f50b4778419b8dbe4f7a0c9c21d11ed06464fc8a5503c22ad2049c093065a0642049c0190125064600c834316a9063e00c833714d9060e00c833d15e105c608f867b005207a4a4f416d968e05963928b4881271c940494163848a0dcc1ab415f808604140c1812082bb238c2ab4157a54a051a0aac73316a5054e5a98b490d0e2d3a09ec2db06d10426163822a81fb06741c240f99dfe088484440eba5723bfa073c9130001038619680008173067495640998c0e1a3c04c40b3885647f2055c1e313e5026611a82d70691025e0f882c881270cb45a8408587aa2c72028c4bb02ad00ce0928123009219ca017c56912c1000e419803708ee243a000c001209602ac7628085209a2abc73392a50e060144001918516ce141c26d8e7a800700cc0558ec5010a2abc0cd904d02064a940498fdb00a2399c38180031e8a00bc06d80012096377c6f085f9209e02540bb81b7220e025c04c88a105f2422c42194212076510c8db8b6d20a24114146815d0e8e4124823838707463cca04ccde10002412c04280ab1d8a2abc73392a50e060144019819b020602546ef9107012e05dc04985f9209e3f6c0018f45005e036c7a5908d208a057482483871e65025e2fe85f9188e141c24784db27c502560dd803d2801024e0e3817f00ee05b2028c0ab1d8a021455792a50206066c000904b0066025c274809500a2020c0bf837b02d90146049903b01563b140428aaf03360004825809709d200cc04a8c1d206a0a1c2fc904f0bd2399c29692a500063d1406d80511bbe37847ed8099209238bc48040958002412c04b85f9209e13ac2f48093207602ac7628085155e399c29692a50206066c0018f4501b6014482191b924960a2c04a40978002412c0558ec5010a2abc0cd80931cce4a943818103012e491c84584db09ee20e4004821a812f02ac762808500662abc0cd81bd02fe3f6c0c381770382399c95287030206000c7a2802f01b600048258ddf1bc20ddc189871921d64124882904f084e0574822848f211a0f9431a88a0812702ac7628085155e066c000904b0066024c27584e91aae210c000904b0bf2413c2f480ab1d8a02145578e670a5a4a94081819b00063d1406d8051208646e49258291012b025c2328fdb01324122049c0ab1d8a02145578e67254a1c0c081819b00063d1406d8001209600cc0de894102ee05fc821924721163f6c26d8d5709ee40d441c809300123fd2042c001209611140198001209617fc042941303790216000904b0bfe000c7a280ab1d8a00bc06d80331bc205dc04281af09f213c406a84a3097612e425f846f0b7e411c824809507321d343c7845b132e120c0598b04815700cc03a80010892412a04fc125024204242954085800211148254003830a00048258033060a3b1400181bd0bfe2abc8c084eb013d000e1828ec500a2000482580ed208a37840c58199033e06747ed904f208601ec4b19181207611bc24380e1051641241cb84af08a2090a000c0b9010a00040198003037a16dc0554003810a00046f0819d000606fc4b18390800700041828003208e066c7c6819f209e14ec0428001099e37847628925155e46049018af5024a165c2c59212817300049018de11bbe000404280b904f21c6413b821a81732b1c88c922a810b0614000400380020c1400084cf0066377c6f08ec5000646049018681010a027c557806909161c6204fc043030a0aec01e914a810b00049018043030a46040018033010a066c88e823d037902167628435155d01a69018043030a46041b785250f7e48d441f40038002377c6f08493230100066ef8de1017241140018001018a034c0ce80851d8a2abc025852700d20e6c2148b591196451420285410c1a43f491f814080d302e48228003010a3e3400081991fb6067c82780d31e8a133c82389250a7601a49c99048810b02e48228033142501a6239888a8003000c05c9045006600045578a131d89000605c9045013e) (q (ReplayFast.packedGroup 6 0x31a02fc58d0e06141c3708c471cde1c440249135025a185c1fc815d00be50140d487d3089904b62c685070dc201b49f68d53027204ec89b85e2814f029c09680770e7a19a2096c0870b1a0064283806d03b204b426841d9810e1634283806d027220e402d87030dc2308412486bb1b923c7c98390010e2e0762124c0870b1a141c036813b02724fb4450800f019247dc09041d983b20772043c0770e7a19ba03bc05b052624d43088507033619fc39e87030032021c41c83d3122e1f049fa86290ee6011c0ee8077037d021e02d8293126a183c308850703361cf438180190dc24f5409c82d10b6a16ec04383db04a5021e33f800f0176032428d8a8f049213cc316808685a30a4c72342b58e7a19b2149c7110f821b3c4dd801903fb450c268408f811e04820ecc0130af502966238f9281130bbc4c2405b85c20b8c02d80890d0202940248f4e8113016c24882e105c60ad428393070e2e16f438e81dc80b70b9417182d900b600ac04491970e7a473a044c089014f1cf46b1408985b21cf404482e305ca016c09086bb0cdd022636b867f00b60b9436985730c6e519ca1c829305c61cf437080a701ea17cc16881d90111016e36980c500b607f433f94392712242a0fec05b0e7a0b8c16c81fd061219ba0fec71703fa2a3a184c58d019203142838e6f0bc610ac44d405b8da60b9416c85b51c8e016c17282d90da61c0c28386e10266252a168c13b0626275215ac58f1f25075e2bf8a50811f04e4381808f03ae10ac96741d7887e023e008801f004a006404781d70ede2bf4a3582b483af023c09c8703259e1d6c008932d26920b42047c139004e004400f80250e06450c0eb88cb13ae023c08b92cf10d2131c184870d0e1e1a4493e937125064fec70943098dc204e438192cf022e16ec3fb850f05ca44ea168c50f05ca006423c84d10cb5075e00891430a1e04e417280270e06006436f91f108f213440cd81d685774ad426842b58dbe0f643168d1c810f021c0408e8b009e23ea05cc0b9072108e62528a0c808b072c022422b90820d52114c1d31cda09f210bd10b1925080602a903683130fb433c855882a718cc5b64131867a1ae411c40ab80b202ac54d405983ca0aea020c7311909003602c94311b0e4614020803d1456244c9e7866503be054c098800d02e2062469e88250ed608ac10b8b28801b054c0209431230a244c02c800d01c22cea006c731001904c60a9800d230a08040988b84840301048c186cd007a199436386cb036e2b9c3da85b51cad06260708b4280830034020918502621c9453641538e4a0032098c05928624614100400d80820164a188d87230a054c006818914d62ac409a866502620ca20c4c03d122619940708b3e801b054c02c91830d9650c48c28603031208a401e8a2b12264f3c0ef80e1167206dc0068b1905a213fc30d8b0a801b271c0b887b5140a0034585422980820164a18918514d608060d280e082630fac2ba813125c23f1a0c4d185286201640208727158208ac5a9415380820164a188d87230a2c941158a9c808301040a982ed00b2460c3658d87230a0624100820516a62c9419b8229024a06dc59c85c9225a4302114c12b17322b42100d1852862069419b80008313054c02082ed00b2460c36594311b0e46140c481b7025604920c4c317164a15c459c41139cd60022020c30902a60bb48c186c7230a080459f82b50cca18bc319830f0082044c0db92530249044e6c3943123fa01648c28b2507d6460c3638b39022615b428e818904523c4a15ac30902a650c46c39185167e28143328633061e47f415a81e1066e4052184c3af00b2187c0f288270f0a0ba619b82f682a71c9402c918528620c5c0a942bd891e13c20a9cd87230a2ca415e86650f6e15d402c8d87230a2ca433287b707d60bb4a188152857b46145a1805905da07940c793d6842f368c58e4153831e42c46b681532185080e20384090052085a100d18528620c5c02cc059061107fe5a4816d8e4e2cd20b2c7271691044e278848d129d016602c82ed23061b1c36594311b0e46140db82e9025616d41a3804b0242465c0b28025020a519c72388090226194c15e91af0f76084c0b68d69071e086a0b6cb3703fe05b40f2820283ff2cf4671820082cb016417691830d960ba409581b70096048401281ff068e1b1ca1891850dba499c109821b075e16d417688ab0e3218bc0b28b4714ae320c101416582ca0b4c19382030472078452742e9a8620ba464d82e900b250c46c39185198e442c5a3432399922d2464e8c3b09fe159c1938d8a85d30164a188d87230a1c946648b492216327202cd43105d2268c19193cf03be00f43329183230a50c45158309036e0cec365812b068e05c448c83af262a0d3c02c8b3d13be293c1a48c6480b3188c41387830e4a31ac4f28a59057201621a7cb4718d2278c52b8349826a0cb47944323a8620c8a1a3cd87230a4b82184d431061234043928cfe86130ceca188d87230a0c241a38b48861350c48c28309067646146c38347a5c204d419685711f5d0ceea188d8706310ba6a188d8705d20c666648725198d0ba6288943109fe0ba401e93cf0cca077c18c833b19fe3444168833d18d10ceea18803d0cca4f3c0ef872506750cf61db8fd30a2d0b4601e866523061b3436381b705a10cee689891d1b2a) (ReplayFast.packedGroup 6 0x101420186bf0582521a0e8c0250042004c1cd81a787c62f7c450400b87360b640fe800b034e04148ac400b8736339c3868e5f11420744005936683fb0e6c67382d90a3202a448486f4834f339c028c04b00550056028801505b21b8c00c81fd0446238a039c40524fa0b64371913b0aa21954994405180e6014432a88d480a323544108019179a134437182d921c615440284073a422006426882d9007a01cc0d3866b080e101406480d501a609a433991850706514a0d3c01909a2397c16c86e32276191c32a90df248e438c0d38551027d01ce00c84d11cbe0b6401e86e30cda19bc3068d4f0caa0a6486f9247059250849d180731251088e37e86510cd904c61db81e5008204c210bce690451083e0f08b7880830cb402041fb8cae4dca0f4c1e9072104261bf9017021107ae0b99378808301040c1c3430125010600c804103062d4c159800d0b3a083a0c1c05f030600f426c4041803207ac00c81830a3e00342ce804083d71ccc3928af083d319cc2d887688307060c02f412b8b32227c0954183881a00f40c180190e4a0aca0ecc24315ea14f20c1c40d00be00f40c141a9922219aa0c7c5c70b9a2c820bdc727016105e639280b082bb1ca404641578b320032011c0230019045e8858b2a818b2c4410b8c76816311a467a80b10177023455380c5166211a467a80bb184a16542cd9167196103160468aa708d233d405d8c2500323e145ec800d02ce1e4c2ca8b9d1916387c658408d88d233d4046826d1f210236598832d011a3e4205dc0bb08d233d205dc1170cbe3e446728cf30176103401e800d154e017c0f28621018a322a08bc40d24223e44206803d00be01ac6798ceb0d3633bc3438efe818b16643988ce08177158c2c48cf5016300347c8408d85fa11a467a807d01120814675408980fa039a041c26f1cb501de4788088801f01dc007808302e202c2041c15b00ee02ec686400f80fe020c06280c9023a26fc67388e910e625940ad800f00ee254c2f385cd01263faa007c989001e008444381fb03c6364c6cb407fa946047403f8ce70fa2221c4398965126602b4446407f823e045c03f850917be527a03fc3d3122e3e4a03cc0790e461cac4db407980fe01e443f89b680ff1ca403c88f300f221fa03dc08d001101e603f8157001a167401e859900f601e40bc888f00be06dc435815d119e059c49388ac82f300342ce803d113200342b185930b3a00f40bc805f02ba05ec3ff878523be06dc433816710c905ee0068563172a164c6d1894482f305ec3bf87a90ff205e428a86b900be0bc20bccda31121055e4de8725135d01fe0ec815700fe01f4136891313261c9c0c7407f835207a4738827100fe01ec0bc90e9172e255c006858f128505e600686dd00f601fc03c880b101a20443cf87610f021e1c0bc88f90446264c11681eb0456163c43588cf11fe182c48f84d308f907ae03f85050b8a07ac23a88a902ce2322116c00d00fe166c2ca88cf126e059c1244223845a198c111424983d622b2111c00d11fe088c2c79212845b003436e807f00f21034111822b0b1e21ac467860b123e134c23d83b30cbe24f2115c93711a2493c4364223801a01fc29681eb0b3e088c451924f10c9088e0b3886711d6484413f41e9801a158c5ca41a9801a158c36e80791126017c0f489450b1e165449c890504e2057446b8167116206a43c68923223e21ba0d4c07f00f206a20f4c05f112607a40ae88d683d3224c0b39295116107664bc895b03d22524282807b00fe088c2d98be310221e1c47c81d901bd088e03e826d1226264c07088b683d300342b181e883b325fc006856302ce22dc0ec894903d3163c5ca8c9283b300342b1807b0a7d06a6269879c831f0384462415d975623e20abc7271379007e00f802712124e82099c8a1273a350c1b887390e0608fa096c0190e0e1acc3578dd6817705e4403916880db164c5f1405f865a0cdc00c8a6b0e4a063a011c59d17c5005e00b812d00da484439e805b0046357c1bf8aef02ad008e00b8507025a280403680bb023a1cf402d86e10046274c1e586ff0ccd008e02d812d002e008c2de8507140202ec08e811500da1b8402f90cd1176391c0f4405f8dfe01b415a40238a0e03140db885f045a1bfc8e140178a0e04b450081150e7a05fc08d805b002e06cc0118d6900be1c2c1ba81b7254641ba011c50714020454011839b109e1b341f0822b0ab217647c94017802e017c1cd884f0d9a0d54a378cec825b162c063c73d1f2502ee39e817f00da016c283870d0176162c29380c7065e357c57794a0818f02ec36786c70e1a06cc90880c7044600144ba88d3035a4a9442240c789c210cc0bb83e90a9615148a6868d087a1e8c91b818d10361dec2e780b711c902ee363870d161e0014385837f166e156c0db8e60814f3eb477c8149217501b602d947700d9021e28383aa80db01b41e9830280ef016c463811700da0f4c2c685070856213c37d866880db311c2c6806d27ea311c0df406d801a3e4a02fc02b05ce4c6a02dc05b00ee029c043805f00da013400c912309a101b6043805b00ee029c02f858d0e06141c370897d00da04e405d811d026502ee05386e100b601dc043805f0e06141c89a858d12fa01b409c8bfb017601341e1913727da04ec49a873d0bc616d404787d30c9619246c682751bba))) (q (ReplayFast.packedGroup 6 0x23400685630146068c05d85990b2602fc5338a8d152e368c09a805f088d02fe0bc800d0176164c65680bf02f2442c59740bf801a02ec2cc80a30346158c04680bf162102ee05181a3001a158c04680c50b1e02ec08b8be31656324c8ef82d300be1eac3d68d9b0ec61dac1da851519ae1ad466e865f01ee336208bc727017503de3458d84817702ec00640c581ee031405840f78146068c0468a97163e32a48ef805f22d9031639380a3034600342b1808d17c62cac05fc05f23be04d43d6874902a1028e006859b0b3a165407b80c50162028c05f40f7811a008a05fc7271951028e3938116811b03dc04680a30b3a003405f40d98e4a0462046c04d22e60232051c03d0e5e00f406c808d014604ec020803d034601ac5e483b50b023e8209dc03d01b219ac37c8e77037d0366026808d22e6199406c40f781ee02343938cdc82331ca45ea40f78e4a023206cc03d017f02340ae8f6281471ca45e940a1840a0222026c7230161011603f800a805f499c01740318836068a017c02f008200c46a28041014500c601881ea805f1b7c36e8669017e00bc02082270142371a017c02f00621c4c70b86551c220114026827d03a60064703404d806200bc32a8e111c2e01146e186df0dba1b8c29480f31c0d011601886df0dba1b8c0269357008a07e4706802d1ade095411c404d809a4d5a017c02f268e13a499b402f817e0364018802f0232089c07b41198062065c6e140f7843a376a017c0d9268e00bc08c80f7117d0466154843b00621c4c13e81190e2a1b7c36e87130dc601040ce8b650a5204ec6b140bf817e3512017c02f0dbe1b74222866e805f03640178118832f08846de41198082371a017d347023207f401886bd0d8607041008d411a92354421d8d4d043234ec3278d61220a35742ab81970e4200bc2f485d4840300c411381eb8082381a0e0c0311ab2089c70d41198dbe1b74218866e81b300c405f8e071a8a0284051c221000100c60189346814301249ab402f8dbe1b7437086e3005e15940f2837d198100c637086e3024a07ac050817701ea02fc05192e526a207040188e3d01b235cc418933d043a4b0400040d9817e03641008e3481b317a42068435088a10fc2fb81191c62036471342018292399c6c841eb817e028c36e86e103d5028605f80a30dba1b8450a8e15087211241828201014238d2100c0bf26824d4c99f8e3483d706dc05085a08147028c05fc6e300bd028e35e86c503d6028c05f831c8277093c19c40bf871e0802051c1eb04021b1411181eb0dc21b8c09c80a30012371a051c6df0dba077c33781eb062a080407a81fd0caa38ac3278e3d1c4604e409d820b053a0bf41c486390a5a1b743708713081a488416587d5151e3c249789005228e3c1c0518e390672151c71a80bf07721a249af4223871e2eca0f5c1eb268e080416282c312aa1b7411180d3200a3e4a111c20112aa3c240d686e10dc604920f5c2010dbe1b7437181f903d614a46e341eb8dbe07aa100c6dd1ac507f636e854c83a3074434786871a3507a668782411a2107461e08d14835f16e483541a38652330c56e82a3001a0c0419487250a3e164c2cc92130346059c5bb8a851c3e304a0d1cadd054600342c992130b320c0419487250345069e31c83168347304c88487b6825b068c80f41278592402203bc70710a61e9c395870500ee2a7a087c19d23e5040e31f90b2806b16dc01a40cba692473431b40959abe1c147c9872b0032040c06580190e06377404a88a1273a0b6495a81b709a209a44a3850715cd0256391872b012a160c08740958e562a7c00c872301960e0438381270d624de46528341294a011c2ed81b916be06dc04a410f994a124462381b7011d040e90788510e0d032e0db810f02061cac00c87230e0a27b40658cd300b63eac2c1917927361c1a093c1e70259043e3828d6305c21cb439580190e461c141b8906f1a16043c38386e7241e349c0938fab0d6207a454f412785c21c3437085070922016c1268d5a821f0b848378d430e1a21443818583194a1b842838491188e016c3f181db049a00aa081c72b14dd032e374937480f301e410040af80f21cda039c07926b9017603c92d880a301e494d401f98da28c411a8b80802b507c15c82bf1441002e1808015001600f400c801f009e06bc093401fa692228200ac225003e1c048e6801505b200f4371801909a2012c08193bf0a421b6c3bc8dc8803f0894335401585b200f400a870121c60c7ca1082fb04161c0400c91cd09a20b64371805d02a60b64a26801e802b0b6400a831f0dfa19b200ac019239a134401e94210cda02bc16c86e30dfa0c843f19273234e51c400991850a4e5172005c10f034e00541cd803d03a2002ca108050801700541cd803d05b2397c00581a7021e032c0fe807281970e6c0058e5f05b200f406541d18736002c72f82d9007a0744065d36b01aa032c3a1832483a3002c1cd8e5f05b200f40e881fd81aa032c200924483a3473413f86e3276e4942087c01500160e6c72f82d9007a1b8c0fe81d10272043c9b586590db6032c00241d1a39a00640e8855109a224c20fec01503fa191c8fe41fd802a069c09c93b70736012c89b41a7834e00520e8d36b01a604fa0d3c0250042004c1cd81d10a4e069a0e8c02100160e6c16c81d1023a00f4a06884b037e) (q (ReplayFast.packedGroup 6 0x99c16280670b1e003439a406784ce019c1d78019061e1adc3028abb05e21eac3af850b0c450c3e16282670b1e003461b826700ce0ebc18742c59bca099e0dc804b014907761a689ac837b1c9c12841018cc204020cdc70d03363e4a0dcd1cf1f2504ee19e90b6813f19a433f866d013e2a3c133813b0cd200d40db867f2786077209dc2c50cd219fc04f8a8f027606e40d8884101ae09140de409f8cda19a40db81f1013e04921a4c2f306850b1633482c5069219b40648267036e07c4092434f88ee283495f87c4858b0bbc4d68607019219a43368267006a170c2ec804d058a0b7433a823a86930bbc4d686070cda13a4334803505ba1a6c1a4860f009a11ac26683e907f606ec320882b106a36dc11d434989d219fc31b8a19078a11ac26643479f561eb43b5917c868709f40ef881d05650d068d0809104750ade39282b6867b42f42d58fe884171ca4105433b87a62002081c10321890ce620684dc866f10341df432f881a0fba0d1c40f03450cb620a81a28657104c0d14329882e068a193c41903450c8620e81a2863f107c0d1431d8b02068a18bc41103450c5621081a2862715d40d142d987d6068a047c2d91211012e025808e813f01fc04f431180824972185c041229107ce02081f2845f0104185422d808208ba087c39f045903a61c7810e80ff199403f406981d201a20c9c04103250c3e19b8dd4833f01040cf41a180820682186c0411ee90c2602087da860f01044e6430380824d9205dc60d0e0202ea180c21900010bf626981a282030b74080401b80363462022c01b0089007e00d801e801f006c007407f803601fa179c01b13850bbe00d86ee8477006c11d40ad803602b2172c01b1365052e00d814a85c7006c3aa42dd80363482168c01b15dd0b1e00d9260858b006c72042c380362272160c01b10e50ade00d89b0856b006c4df42b380363342151c01b16190a6600d8a308527006c544428d803631c213fc01b13b109f600d89ea84e3006c52e426980362982132c01b110d098e00d8d0884a3006c6984235803631d2107c01b177507d600d8cd483d3006c5aa41df80362eda0e8c01b16a1070600d89ee82e7006c51f40f38036343206cc1d103d102ee38682e101e5025604a8a57057e287204ac2b705722fb203bc2b715d9011e2db813a804f2e941b28b3e8037006c7df4011804a0044013862480370c1c03b80470b6e05cc33e872306861c143958381135a04ec5dc801b14864f84107401b861a006c0e04077808e00d40b9404782e6011c0ef8705009a01dc1d6809501760b1c0b983ad0e4605cc1a187050e5626b47d580d916a614040d1832b0cc2181c6b3409582e6011c03b81df02e6025442987a7075a0d0c38282f7148501de183872302e6011c0ef870500ee0254429872b1e5a0e044d68d630f2e27b40488263046208d46a18bb880ef1c8c0b9804706861cac5a980771ace39a4102800080ef05cc1a1866103460c3403b80d8838319f41e7910f272105ce0b993788137026c0e0401b83ea006a0b9c173003217ba0b9c5ef012a214c40f826510b2077c6ca827104d2142436c817304a2371448442518bde0254429881f04ca21640ef825084d317bc132885903be09a404a8853103e188c1d782710766068c48b8d9513561c14134809510a6207c132833903be188c1d782710766068c48b8d951fd909e616c8701057603ca128c7a704a109c62f78fdf012a214c40f826504d20b740ef885884d33cb4132c2650bde025442987a702e63efc94c872b0e46028c5dc42658bde2a7c04a8853103e47ec6ca81df114102c6450939d016105ce1c08d5f02e60254429881f0e461cac6df8d2c84a30bcc146404f834624ac128804e849f0ec40d1405da3d601720e3c967095a071a04dc70f04ca026c547870d04d23d3c0098029224202a4127426984ca1b4c18284d105f6017a132d2b504a70104268424f80be1342126c59d001909262b381a28487165400642418d0208fe2db815c84731c34340882c845b1484465406b80d6068a115c1a3076231ca114c03d05b600cc8ea4225a152428c2d58fe483cf079c17b4223975211340d141c98a12184c0e4420b979e1c945e8402f805e45920a9c02f02a5018e0178062840300bc1f241fd805e291a0f5c02f102d076e01793ea839f00bc7bd41c9805e0c420e0c02f07ed0676017923e833700bc9144197805e30820bdc02f1bd105e601781da82bb00bc38c40f3805e1b6a021c0f30086246436591e481e7010c2cd80cf801a26a2021cf9300861a0435640438b760fcc02183cd122e1b442cb80f3019e0f42079d18d1f25024e079809282a300bc305413b805e253207bc11b2402323203bc0f706860c348ff8fbf005e16d40ef86310c66253462388510dca01da08cc19b0cd9045e017828703ee19b40e78d5a81ef47fc0238343061a1c1407b827927de158c7b6870710a61e9c391872b1486374c5a940f786860c340d180d98e0a0994352404d809a3dcc0db817b237d031620380b30749028602080a0817f16140d140b182660dc4380823e811b0ed40d1404d81620364046804d23c1028e01781c8811b02fc05181670f26068c04680c5237e1cc48e88b9a811b023421680c5801a166405fc08d0249028e0bc80a2817719fc929847f04ce4d241a184d08147028c0268cf08147) (ReplayFast.packedGroup 6 0x5c28882310466000c7a18f651ece00e412b8057072a0cdc7ab87c726b64ea48f180af01f600847b584b3065e14ec09f8b9e8043005c2f3400387a6186400b851104b609648119029201e00dc02b839526b64ea419b87c723c602bc07d8003205e38042f390308007010c00b85110b2e2fd42f2813f205a40c47c3853b00050076035822c801f004401e807f002e0074007809f0cd1003e00e8011030600f403f800f0a1219a4450861304f1003e00e8011023a02c401e808f009a23b400782c0803b3e4c008803d008e007415b867b002200f40108170808f00f42da811d00fe010c24293150cf600a472b8045808611ac9339446803b004400b803d25c20ad41718171002204740e0803d008608d40c193151e5209a2008c0471f3200440fa856b00960b8c0208b0680230444023804b03d2358c0088f93003a0bbc3348069046a26b444b804c803b358c0088111003a011c1348045041e0ae401e86610126006a025c111008e004400e82690572358c450939d009602640888d63007a198416e404b9ac604444508047008200f400e804b2752029433081ed0266157c12582c720f1029600e80111ac60444450939d008e09a415c80998036396c6a1820f012722944d6404b9ac60444450939d008e0104008801d04d20ae40258e5b1a860b1c836404b9ac6044402380410022007413482b9020200f201ac0d1230d00760088725009600d47cc82351ac6007452189210036029446089ac8097018c6b140478e4a004201ac0110e4a00d40238d63003a290c11c820f006a070401e844f1f261a04120804d09d61e640ad9127060a10ca023c9ad1f3207046b1801d148608e4107803d00223e4c0348241009a13ac00d879902b618146da86a7132900d604d8d62803b06e41768124802300740088d63009606dc04c898504fa060c33e804703be00d413892990f4a013492d815b03b9012e0088099130a16dc7d5801b009603dc0ef81db04e2024c3b8804d068e079a07bc2b3130a0bcc70f404b9ac606dc026827d1ac63eac2db804b03be02644c2850102b603dc04982510e3e0d2a07bc27d130a0bcc3fe40998b6e358c7d5803d09d60264052804b009a16440db81df0c0209f48c585c302b61df204ccd6300d209447d582b309fe02640db80a304fa01340ef8da302b6173487940998566358c334809903a2027e1e388a0813309447d58e1d009901a601e812f00d2198418282dd118500467d580f70022368c15940119ac63e4c0838111013e01140ef811505de09c4128801103a202644d640118022358a07bc11505de358c7c981070222027c12887f50f6203dc02281df045e0744008d39d036e004409140f78fea45c4128828d056603dc02641159ac6044401e8661020d027e490809e8223358c7c981b70249041e00d8251051a3eac05285170ff61fd43b29171009a26b430284530e3636ba07bcfc913590296280804c80d313ac0e1404f814a198c37c800d02ae013c5fa85bb129e21ec5fa8cbd1aaa39ec0a880c909760e4417f81c9039e03da027c66300fa02b4006805f02ae041c034804f022a005c02f80bb0cb2044408bc17f0276013208ac66300fa02b4006810700d2017c0278017017619640ab804d022205fc0634111802e451c16f40698cc6005c03e805f001a02b408380bb0cb201a424c41078a4e0032063c2250642117a05dc067023d02b6725800c814f017c90884d0814b198c9088252813b42cc7f385ab2159021e18c85cd2881019e0338ef306524282033c1a306423bd2031c09f1f25016e00d86050615012e02281b90e1a391c33486ff0096339c01e859107fa02c40c4816102c62902025c1b9002e0492022c1b900b6012c0e88f9304a21bc400b8fab009a140402282d305da1c344d682f31ba60cc43d2873b0c0e1814177801b030208ec330824e8097012c02dc2e10e06358c8008d4306e213ec7c98325036204e40b7404b808a1c34392826900821c940f4806f1f2626b46e987ab0ebe0a9435483410302006a022ca43002e358c16d93c322b251b49dc401f8656425200bc73d002e012c337401d837a098a00bc01d008a007c1eb867d0e7a060c00e80490096141c00b811d022a02742688116803f1cf40258063188e052c278850700b6045408e801f030600740248e33022d018e319801c80b70074022c633003a007c0258c47037e00f40e2401f8e7a060c00e804b0a0e005c38e9211003d007639e8d63009600f400e873d0a0e060c063849102424844083801f89a2046200ec73d00c62f8408d8115003a005c0228df1023a1cf4025818300c65164278814b00b6149c08880870056141c03386ff02f2450c901801e810f1cf402282eb03fa019e16e896880b71cf40258063003a005c0228df128b2052c278805b030648440534063836e1cf4025805b0b160074022837f05a248440a3401d802e007439e819b0c5e311a02dc0452549012e39e80c7294a19a42c68087008b1cf4033805b0a0e07ac05283d3239a018c03380a51ac601140db804a80c70f5c1e583d3008a0cec0a585cf0cda02ec306819700c632340fb82c304ca02b40f0900282231c3c08841eb89223e4a00fc11f20ea152c2328f5b003d047e8528ef9065642ba033c70300b6141c033811f1142006415d81ea80cf019c13385b50b1e033a133d3af00cf)))) (q (q (ReplayFast.packedGroup 6 0x112c07585dd007218e410a80010daa18fc110819320fe0e3c08440898002001421a92bc80d301a4039c6390d3501a601c8639042a01a40448001086a01ca044c003007218e410a8001000a002c00681fb257a021e263923880d3002c034843514920014218807d213a426c2f5909880fb000c006803901f901a601c8639042a000400292bd00d201ce22580eb000a4af403988431c1101ce31f884301f101a6001805d801a03f2022c001019a040c29a85331f5100e60018045053e01cc01c800d00aa4c8c00082ad01f210d403480030016011403986eb00fa0154006829f055a1114970831900ba1c9c5a484231a4d017659a842319fd015601e801b06fd01160058045007a369a029c32921290116002800b00a200d484e80d102863e940ca8053008a0a1406a80c100e6275401c839102ee05a477882a1213e12dc0c292851eb23f8c06d805d031901466f68002808b000c005804500fa369a022c04500a201540058297010d011600186eb0089014606880d50016178c002909d053e4c8c84380510001015602a80030dd601ce0058da680ab034406a800b0bc60154002909d2646000414f9087001601466d3803904423bf201cc0ad00050016001800b06b60114375807d072203d4045800525d600e4026805100aa01cc15080410112040c0ff40738082000c00580450dd601f41ad808b000a0e4407a8039009a0144039816d00aa4bac0448103098a1a8a039c00300160114375808b000a01340288055089e00f4006859b0ac616b458e4055831e466459d40518006002c02286eb06b60e4407a80050072013404592e100fa069407f80a1010d00b65998731004d00160268041000601141ad8391000a014401e800d0b36002c02a85c11b1a34bc07a82cb04ea20fc016827704d6095421a86eb270e451c03e855f088a071c04592e108963a7421f938903164c940d280890522117c09d8e8b01c6056410e8f3c80ab000c022803d001a0d6c002839112c610fc08640518006011401e800d0b3600cc026804100060114375800b011e00d401e800d01164b841ad8ae501220e44150829b050a01f41c4808900aa112c21f844508be08940e3813b01c601440398289016e024c0438205031e0db2049c0bd192242e2048c003008a00f421a800c811f000c022803d001a10d4022835b072203d4165800306b60014022807d011628ac01e800d0152023c21f85a6811f000c022835b07220bec13a896a811709b4001407f8cbe000a03bc72505ae2bb2037caf1057e2d4a034c63f1c124ae2031c721210d016e74b8ef501d6012e29b8318808b26a4005c003009601141ad80630b3a19948c186c70016398c3b48ce7020a073402484e30056020c92086448017000c031800b0096198c734804500b628240208001040a0534399823680c7000c022805b0016012c6f2801b2422168c1298041062601ac77d859909fa018c505808d03b23bca031c003008a002c02d801b00d60104908804b03e2197c16489fb1cd2282477080e1057201da022c04500b7000c126803c808b002c022837f202e04f2022c0031bca012c00580450116016c12985fb067e057202dd2e1028d015e778909b064e0c7c84a91fd2125002e00191850b3a002a022c0030096379402d92e100ae167490882530bf6011202dc00300b6379497080570b3a48441298af50006012c17c80411c4a067c00080e710fa1be433189e11cee080414580ba80b7012c8ba81cb00820004933819e80af499c0a3404b8006012c2ce93ce8097000c339803d00164844129804b0df2197c8c1859900ae13f4505804100d602347588ef303c60f7457a89fa80af000c005804b0df2460c2cc865f0ce600f41bf921100820c1c0238655053a1cfc4418e850175012e0019211001600f43398de500960d74020806b1dea080c204831b0435012e01e9211001619cc1bf8913060d011e0208ef12022089c83d401d88be0cac04e401b8006006c00e40458c62057200ed43505b60bec319801c80873b8418f907c80370b6c17d870d0e12006c00ec003007a002c114811d025606fa00dc52702a500462da80cf0005003ea0682af27c6505c2f340039ac601347c9800f0022005c0228a43036e000c00d85cd0e4a0d2200dc0031f2606dc0078a430382083c02092ae800700447c98003135a003c52185b50e1a391c02d4003a34215e4023823b0006006c380902100320114282804303c201bc17282f70ffa1eac2e6878b003a094200dc1830036010e0078a428037012c00880451f26005c0f082e90f561e2c00e825103a217341a1870d030226b4674801a803b0784008804305720072025c047001e0a4c13f828d05460d0415240478af2003c521806f012207840be82e8808b004400b80f2807300d46ba40379df6429c19590b08007018c00140218c66088a001c2dd0d3619b4008800300864602001c0110cda19a40108003086210d47c980170b6a0de443c8600804300443368669001e468c3188f930b6a01140ae4003802219b402182ef002e26b4303800304d205cc14c88b30099000e17780110cd226b4303866d002e06ec00780030cee20dc41e87a10f06190c01080371486078412f4037935a0bbc3038677106e1ea4007825d05d2290a010c9ad0cee20f43c18f43004208647ab402185620982001c3d30c32) (q (ReplayFast.packedGroup 6 0x1c18d40ad800e4b92054c007051d000e8c28002814f001c32b40a5800e168a050c0072819027e9fe8002813b001c505409b800e282204cc00713f5025e00384fc8127001c9734091800e281a047c00706c102366f280028117361c00140898b3a000a043c6f90005020e0038ade80fb001c1bf4075800e2f92039c007059901b60038a7c80d7001c5404069800e2bb202ec007059101668c1800280ab001c5784053800e2fe2027c00717dd01262cc8002808b1994001403da056089c848401d800e007201cc0070412085a007c1411e4e000c384862703390026002805f0072001c001800500be499c77c800f007a011400b8de50272369c106866321064704004821106024062022ce67007b001c001800500be499c77c8fad029242ec2ce859b1b4e08348e090830cc6084410f400f800e003c6d3820d2106018410f822710fa4062007c003001e1674002805f007348440358ef8801f000c6f2800500be42ec8c292e11f5a05249338ef8801b000c00380390cd6005c2cc85b5001a1b2c2958f5127a606bc0074039800e26a400186f9001900d601482e7048e0d4a019c00700820054093402f862a3bd2016c011002e0312011c313017e32ea00fc007135100763948a628033001c105400d9cee000a005c6630005001e0038005005e0492003c00b0e4a000c00f800b036e001c0a8801d000a00bc006802319263f3426a805f0031008e398800a803f002c3988003005a090c0038167036e008c65d801f167500b6392800b805e06dc649800500be000c0db800d0016001c0a88563005a1c9c62f824f00d63e82016c003036e002c0038151003a00340028d0b045631cc17e8019a2b64292005c003000e059c0db815100461994005801f161604c459f400b8006198c1218023164a069c18c4007800e1c9c00380450006001c0168019036e00cc00c802f1926000c01182d5001a158c70f8d9b011a090c9d94007800600b400c802f036e008c00685631926037c16a80350016435c6cd80071976090c7e6808d122233ea01ac019036e000c01182d5005e324c00685630016435c6cd80070e4a32dc121824f011a317c4888cf6805b00d43928035005a06dc01c872718bd00e6001802311e200bc0db800d0ac6001402f80391926435c6cd8cb70486093a01cc727006900b601681b30136307c4c0402d805a00d6020802f036e00d46498003004600f400685631d42366c3b6808d0072053a022c731177100f616a82d315b500e60018023048600e470f93b480732b6c09a8b92806b000c02081b7006700e417a402d800601040198663034a000400681b31c0600f400e8005005e00b408982a6805b000c020803d001a06cc70180330486198c0d2803504aa4b8421f8435000a00bc089800300820694000800d0366380c268802304360e3c1838295005a079480990151efa126c4b18f3c805b06dc0164035836606dc011800503f2086c1c782cb006a04b402c801f13e100ce0208032807b000c01cc665006701ac001802f036e008c00685630016324a00ec003001a111400181ad036e00bc006859f0366445c38484f102a213e425d85bf09720134019809b000a01d434b8911102a1a0c02f801c80674644287810b0ac1008e0018005004600140178125000600cc01785f1001900ce001800500da0032017c003001a166c01e805f005e473402784d10a464f4c0ae402f800600340198e15005e055c05c4033800600bc0ab800d002e166c027803d232e101c02f8cbd017500be001800d0b36055c0278033005e06a4278402f800600342cd9211007a017c027802f002e02ec1f380390099007600e82248073000c00b859b017619640bf80c7022d00ce001800d0b3600f4053402f800616f4006859b007a00bc0538814805f000c027800d0b364f4a00fc003026a0b4c002805f001a158c2ae400b9d420392002c00b000a022c4d440058082001401c801f0ce646c200fc003003e198c01c800523624ad4268801f008a000c02482db0b3600cc332870906b2020c0178815030e048a022c00300720174002c06900aa001402292e11f490116029804500aa0c6409a816480d3014c0228055063200140058b3525c24f4202ac0031bda007a029c0030cc6007e0018039000a484402a84d11de201a437c805302f6197c08790930caa007a029c07300aa00149088ef1007a00e4000807d2126067c441831b21324dac029407d80aa00149088ef100160cac1909095066a4262039c00300d2015400292111de2005c039909300fa426419490950cbe0ffc465407d800a01540399093001613c415e848d242213446c6407380d2015400292111de2002c1958321212a42642008e7a80d3015400292111de200f401c8215000201cc849832100d101ce002805500e6425401e800b1bf2200a039c039042a000402a800524223bc401e832900d34264441819e808b011402a9211007a00e431c8215000200143358307012e067a022c0031bda000c31c8039000a01a4039800d008a1a8c32b84cb099217b2022c07300d2002c0228087000618e40348073008a4bac0068039000a01f40a2869d1fc6425c84e85ab009901f60348073000a01f484d8fa50a6a4272022c003001a00e431c82150002001400592bd0d3a07ec022407380d200e431c8215001601cc9708089086a) (ReplayFast.packedGroup 6 0x10400680d101164bf4859800b0b9a0132006c0d1003e00240068041000a000400a801300ca0a1c8d18b5f007e031c0154013801a19ac000805d0082000c0458013210a0c0c05f80950132025a009c009001a010402c86c90d96022c1968031002642844ae83e70035004e00680090082473400a400d8002002c002805d000601140fc8041000e00342bf9009012a1ca4034828100d90046002800103f2017404580ab017e4022006c72900e9001e392800a8003000c002805f01164b8400e800d01a2004c00380a7101e03a4000808b084a00841a280df00b60c64110941a800f001c068869a800f03440458005000e004400b8f4b06890086002821b008a0daa008c007003e131c25d80a0800f0074009800101a2022c00580210046001c899802700b5001e01680d30046004c068800d000e007404584bd044601142ee84d101460164366835306aa00bc0ae8011005100be009826f043500b600980d1001a001c6d0801d0116007c0518059008a1b341a98355048a066427780d70446179c97d809f005302d49884027801603e411080628047004c0688007015a02bc07a8d57004d00760688013003a02b4057809301e202e46ab81750046001c013c3530d9a0162011c4390019001e000800b000e00860458fa5257a4254025909a803b007c02c86c70482007c2f4800d089200242218439008a4ad412a830501ba497c13d94170c0203bc4388027003a05d4010401d801200340098001001600746ba94191d160ce401187ec803b004c00080d100160014122809b003a02740f288f6804f029c0d5402380f20d8c1b38082800f026c10280068043426c84a8f5921263f2c7d2400d81a2003402c866b0d9219fc065400d81a2022c00a800925fa0034009800b003e19ac31980590d96008405680bb0172028c7a88057011e0294124830c8043034400a800901164bf4006801f09a219ac13980ed0c664f4c1414015811600ba009c0d1002a000c01080810116002c002821327f239a404c92df25da004c01a8041004e008c86180cf2036426c48a803b03ca011404e40278016001485a907f202a425448a822703ca3bd404e80450075008e045800b000a008c48a80272022011c0f280b30075009e04d80a5018a1a2c347852f008a009c7168b4a8047022c84f806b1f65008614e80b6802b000c06881ee801b00e401b400b801a005400580050122000c736800100ee0082006c08b000a02440118015003e000c02c80871cda02b405780930172102484d80cd1572026c00683228047005401180590d8e00a400480bb016208fa014c08b01a20054002809100620cb401780f11e9a01c454590a08047022c011401581a20052012c32d062e0c9c004907d233e3b8200ac0150043013c3998d26802b00540228005012200a400082050042018401e40218042001404880290d36037a010c015008a0014014803301aa10e410d836b068a023405e4015805200cc06a80c1000a0244335802d0152086c01286330012010c01c89e1002a0b3c91b8020805300cc15480d500060144002809120f6421410981d50052360c0458353068a4bb4a0d80a480a300cc15480d50006084c014927d03aa004c73482ab1b060014048801500de0d4c0f7808b068a4bb4028804500aa208c0048053216a427c7d990c300d714dc052405381b21aac560805306662ee202ad2ed1cd200cc15482ab000a0c240d0804706220364052806b0a6238b2028c01301aa030400280910cd6007c038854304e60c2401280ed001100ce06d800501220004102803300c200b4022803d80062d4c5368b4303e60152016c00501220004102803d0606022c0018b2900de0b64124907f005a021201ec2050cd60014048863d00ca18cc00480c30b4a01f431f808b000a0244204800300de41fa019c69b084a086c00280910002081407c80df01c23b8401e8045086210ac1b5800920fa12ac028803304aa038a028c0510689038e00284c70982421c84085eb07160d3c2d58f5302be3f8201ec03d008612ec40140e1800601ba06fc00101f203ac31f8e08806700140fc81910065036e001821481a3021c02c40cf884a39a418440b3808a0362054c42500ca0c0a04cc213042a00a4a2a409785b242c203ed0c3006242aa017c09700fa02cc01790b0812f025c01883151de5025e85383211df501f619683291df500e601c8ef5063e428201cc317064e3bca012c031062a0cb477988031de9006e90886010b7201fc001801b0043022c054401b8036084c01080da803700a400d807f080a49bc050801e803701fc0018025002600e400d80cf1d0a0f7c0b58128807b002418a8ee08073031c00980cf1d0a01c403e803d07be18cc01c80de807b03840688315065a3c0201cce6d0cfa025c01e831d1cda074c0718ebb1dba3bac12b80390131038e194908f044e409a01ec31d007a3c6206fce850c66037a070cf03218e0c9c86540df818e004c03880da80d74a4403540db80120c3418a832d00823bd2068cf0506524322067c0c7002601c411140c7800a007c0da85e0814318040c380a0802f004400b8345100a14242954077840a055402a4007800e01da037c00700dd02560038094818b001c1ae40bf800e04da05ec0071b4d005600380148177001c11e40b9800e47ca05bc00710b502c60038206815f))) (q (ReplayFast.packedGroup 2 0x3a000c007000a0004005804503f2003422484310006004c068808b002a010406780110436405497685370621005664181d68017002c00f401380020172005c00d0bf2000402e80d10026005400582d90129005602080252109002e005808b0031004e000800d00ba0104068808b25fa004c05f907e8027) (q (ReplayFast.packedGroup 1 0x484400085ff00120004002805f09a2012404680891e96000c03384070806021c03f86550192035406180730c8e086c0ce807b03f1000e00080050112) (ReplayFast.packedGroup 0 0x2801f0002012409280010112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39629 : (runProg 6 (evenMask 217) (s39629,get4 s39629 0) p39629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h92 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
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
  have good : Claims4 f s39629 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z7506,(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R Z5214 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1808,(R Z5659 u117 117),Z1808,Z1808⟩,⟨(R Z2501 u128 128),Z6480,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4239 u117 117),(R Z7691 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5351 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6718,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4476,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1347,Z5455,Z1347,Z1347⟩,⟨(R u57 Z2089 57),(R Z5846 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6849,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4672 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1602 u127 127),Z5540,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2257 12),Z6088,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3456,Z7207,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7539,(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R Z5246 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1836,(R Z5680 u109 109),Z1836,Z1836⟩,⟨(R (R Z2585 u54 54) u58 58),Z6532,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z4313,(R Z7741 u92 92),Z290⟩,⟨(R u71 Z1165 71),(R Z5389 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1976,(R Z5784 u117 117),Z1976,Z1976⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6761,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4516,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R Z1391 u92 92),Z5474,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u74 Z2171 74),(R Z5864 u117 117),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3231,Z6880,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4711 u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5569 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2291 u76 76),Z6232,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3545,Z7237,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7587,(R u65 Z65 65)⟩,⟨Z1047,(R Z5285 u109 109),Z1047,Z1047⟩,⟨Z1859,(R (R Z5704 u117 117) u127 127),Z1859,Z1859⟩,⟨(R Z2634 u52 52),Z6572,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R Z7763 u92 92),(R u71 Z321 71)⟩,⟨Z1206,(R (R Z5416 u120 120) u127 127),Z1206,Z1206⟩,⟨(R u71 Z2016 71),Z5805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6806,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4580 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u12 Z1413 12),Z5497,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4926,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1739,(R Z5595 u120 120),Z1739,Z1739⟩,⟨(R Z2396 u109 109),Z6356,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3611,Z7267,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7608,Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5312 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨(R u116 Z2695 116),Z6640,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4408 u117 117),Z7824,(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5433,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,(R (R Z5822 u109 109) u127 127),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6829 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4639 u109 109) u120 120),Z620,Z620⟩,⟨Z1560,Z5515,Z1560,Z1560⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3388,(R Z7000 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z875 20),(R Z5047 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6412 u92 92),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3668,(R Z7343 u92 92),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R Z7512 u92 92),(R u1 Z17 1)⟩,⟨Z954,(R Z5221 u127 127),Z954,Z954⟩,⟨Z1816,Z5663,Z1816,Z1816⟩,⟨(R u57 Z2521 57),(R Z6496 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,(R Z4251 u127 127),(R Z7696 u92 92),Z247⟩,⟨(R u7 Z1135 7),Z5371,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z5766 u109 109),Z1957,Z1957⟩,⟨Z2827,Z6723,Z2827,Z2827⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4486,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1359,(R Z5460 u117 117),Z1359,Z1359⟩,⟨(R u121 Z2117 121),(R Z5850 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3105 116),Z6857,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 Z696 74),Z4688,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1606,Z5549,Z1606,Z1606⟩,⟨(R u12 Z2262 12),Z6180,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3509,Z7215,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7551,(R u65 Z33 65)⟩,⟨(R u20 Z984 20),(R Z5257 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1846,(R Z5689 u117 117),Z1846,Z1846⟩,⟨(R u116 Z2590 116),(R Z6540 u92 92),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z294,Z4323,(R Z7745 u92 92),Z294⟩,⟨(R u71 Z1172 71),(R Z5399 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),(R Z5789 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2887 64),(R Z6769 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u74 Z491 74),Z4532,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u12 Z1397 12),(R Z5480 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u74 Z2180 74),(R Z5868 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6907 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4719 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5576 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2308,Z6252,Z2308,Z2308⟩,⟨Z3566,(R Z7250 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3835,(R Z7591 u92 92),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1060,(R Z5295 u120 120),Z1060,Z1060⟩,⟨(R u116 Z1863 116),Z5708,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2643 116),Z6588,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4375,Z7778,(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5421,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),(R Z5810 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4595,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨Z3337,Z6974,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R Z5614 u120 120),Z1744,Z1744⟩,⟨Z2407,(R Z6364 u92 92),Z2407,Z2407⟩,⟨Z3633,Z7275,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4076,Z7627,(R u20 Z160 20)⟩,⟨Z1105,Z5321,Z1105,Z1105⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5744 u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6656,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4416,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),Z5438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,(R (R Z5829 u109 109) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3021 57),Z6834,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,(R (R Z4646 u109 109) u127 127),Z628,Z628⟩,⟨Z1574,(R Z5520 u127 127),Z1574,Z1574⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩,⟨⟨Z895,(R (R Z5053 u117 117) u127 127),Z895,Z895⟩,⟨Z1765,(R Z5642 u127 127),Z1765,Z1765⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3675,(R Z7357 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7522 u92 92),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5227 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z6506,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z4279,Z7723,Z267⟩,⟨(R u7 Z1143 7),(R Z5379 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z5772,Z1963,Z1963⟩,⟨Z2839,Z6730,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5465 u109 109),Z1378,Z1378⟩,⟨Z2136,(R Z5854 u120 120),Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6864,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4698 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5557,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2273,(R Z6194 u92 92),Z2273,Z2273⟩,⟨Z3522,Z7219,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,Z7565,(R u1 Z38 1)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u116 Z1850 116),(R Z5694 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2599 116),(R Z6550 u92 92),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z298,(R Z4339 u109 109),(R Z7750 u92 92),Z298⟩,⟨Z1182,(R Z5405 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R (R Z5795 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6796 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4544 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u12 Z1404 12),(R (R Z5487 u109 109) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2193,(R (R Z5872 u120 120) u127 127),Z2193,Z2193⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6913,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4724 u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1723,(R Z5580 u127 127),Z1723,Z1723⟩,⟨(R (R Z2319 u46 46) u61 61),Z6268,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,(R Z7254 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7596 u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5300 u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨(R u116 Z2647 116),Z6608,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4387,Z7800,(R u71 Z330 71)⟩,⟨Z1235,Z5425,Z1235,Z1235⟩,⟨Z2031,(R Z5814 u120 120),Z2031,Z2031⟩,⟨(R u121 Z2959 121),Z6814,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z4611 u120 120),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1487,(R Z5506 u120 120),Z1487,Z1487⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z4994 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,(R Z5624 u127 127),Z1751,Z1751⟩,⟨Z2423,Z6380,Z2423,Z2423⟩,⟨Z3644,Z7284,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4111 u120 120),(R Z7644 u92 92),(R Z190 u84 84)⟩,⟨Z1112,(R Z5337 u120 120),Z1112,Z1112⟩,⟨Z1925,(R Z5750 u120 120),Z1925,Z1925⟩,⟨Z2735,Z6676,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4458 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5442 u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R (R Z5835 u109 109) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3031 57),(R Z6839 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4662 u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1580,Z5527,Z1580,Z1580⟩,⟨(R u12 Z2249 12),Z6060,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3437,(R Z7178 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z908,Z5193,Z908,Z908⟩,⟨Z1788,(R (R Z5647 u117 117) u120 120),Z1788,Z1788⟩,⟨Z2482,Z6448,Z2482,Z2482⟩,⟨Z3691,Z7489,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7526 u92 92),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z5234 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,(R Z5676 u117 117),Z1827,Z1827⟩,⟨Z2560,Z6516,Z2560,Z2560⟩⟩,⟨⟨Z271,(R Z4303 u120 120),(R Z7736 u92 92),Z271⟩,⟨(R u7 Z1149 7),Z5383,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1972,(R Z5779 u117 117),Z1972,Z1972⟩,⟨Z2851,Z6755,Z2851,Z2851⟩⟩,⟨⟨(R u74 Z483 74),(R Z4504 u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1387,(R Z5470 u120 120),Z1387,Z1387⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5860 u120 120),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6874,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4706 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1672 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2280,Z6208,Z2280,Z2280⟩,⟨Z3530,Z7226,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,Z7577,(R u1 Z45 1)⟩,⟨Z1038,(R Z5277 u109 109),Z1038,Z1038⟩,⟨(R u116 Z1854 116),(R Z5699 u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2613,(R Z6558 u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R Z7756 u92 92),(R u7 Z317 7)⟩,⟨(R u20 Z1195 20),(R Z5411 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,(R Z4559 u109 109),Z535,Z535⟩,⟨(R u20 Z1409 20),(R Z5491 u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2200,Z5976,Z2200,Z2200⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4728 u120 120) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1732,(R (R Z5585 u120 120) u127 127),Z1732,Z1732⟩,⟨(R u126 Z2390 126),Z6284,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7602,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5306 u127 127),Z1079,Z1079⟩,⟨Z1893,(R Z5724 u127 127),Z1893,Z1893⟩,⟨Z2658,Z6620,Z2658,Z2658⟩⟩,⟨⟨Z334,(R Z4392 u109 109),Z7818,Z334⟩,⟨(R u121 Z1265 121),Z5429,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2047,(R Z5818 u109 109),Z2047,Z2047⟩,⟨(R u121 Z2963 121),(R Z6819 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z606,(R Z4620 u127 127),Z606,Z606⟩,⟨(R Z1498 u94 94),Z5510,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨Z3382,(R Z6992 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R (R Z5631 u109 109) u127 127),Z1757,Z1757⟩,⟨Z2432,Z6404,Z2432,Z2432⟩,⟨Z3651,Z7309,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4197,(R Z7651 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,Z5345,Z1121,Z1121⟩,⟨(R (R Z1945 u46 46) u54 54),Z5754,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6700,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4467 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u74 Z1322 74),(R Z5451 u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2081 u120 120),Z5841,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6843 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z4667,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1585,(R Z5534 u109 109),Z1585,Z1585⟩,⟨Z2253,Z6072,Z2253,Z2253⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩,⟨⟨(R Z912 u84 84),(R Z5207 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1793,(R (R Z5651 u120 120) u127 127),Z1793,Z1793⟩,⟨(R u80 Z2489 80),Z6464,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3710,Z7495,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7507,(R u1 Z11 1)⟩,⟨(R u20 Z919 20),Z5216,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1813,(R Z5660 u120 120),Z1813,Z1813⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),(R Z7692 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5360 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1952,(R Z5760 u127 127),Z1952,Z1952⟩,⟨(R (R Z2821 u117 117) u120 120),Z6719,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4478,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1349,Z5457,Z1349,Z1349⟩,⟨(R u57 Z2093 57),(R (R Z5847 u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),Z6851,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4679 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1603 u127 127),(R Z5541 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2258 12),Z6092,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3458,Z7210,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7545,(R u65 Z30 65)⟩,⟨(R u20 Z978 20),Z5248,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1839 u52 52),(R (R Z5683 u109 109) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6534 u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,Z4315,(R Z7742 u92 92),Z291⟩,⟨(R u71 Z1167 71),(R Z5390 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,(R Z5786 u120 120),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6763,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4523 u109 109),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1392 u92 92),Z5476,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2173,(R (R Z5865 u117 117) u127 127),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6903,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4712 u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5571 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2292 u76 76),Z6240,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3550,(R Z7238 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3824,(R Z7588 u92 92),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1049,(R Z5287 u109 109),Z1049,Z1049⟩,⟨(R u116 Z1860 116),(R Z5705 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2635 u52 52),Z6576,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4366 u127 127),(R Z7765 u92 92),(R u71 Z322 71)⟩,⟨Z1210,(R Z5417 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2018 71),(R Z5806 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6807,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4587 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5498 u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2219,Z5988,Z2219,Z2219⟩,⟨Z3325,Z6958,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4949 u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1740,(R Z5597 u127 127),Z1740,Z1740⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3927,Z7613,(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5314,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5737 u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u116 Z2700 116),Z6642,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4409 u120 120),Z7827,(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z5434,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,(R Z5823 u109 109),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6831,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4640 u109 109) u120 120),Z621,Z621⟩,⟨Z1563,Z5516,Z1563,Z1563⟩,⟨Z2242,Z6028,Z2242,Z2242⟩,⟨Z3390,Z7003,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z877 20),(R Z5048 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1762,(R Z5637 u127 127),Z1762,Z1762⟩,⟨(R (R Z2451 u109 109) u127 127),Z6416,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3670,(R Z7353 u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7518,(R u1 Z18 1)⟩,⟨Z958,Z5222,Z958,Z958⟩,⟨Z1817,Z5665,Z1817,Z1817⟩,⟨(R u57 Z2522 57),Z6500,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z259,Z4254,Z7707,Z259⟩,⟨(R u7 Z1137 7),Z5373,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,(R (R Z5767 u109 109) u127 127),Z1959,Z1959⟩,⟨Z2830,Z6725,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z5461 u120 120),Z1363,Z1363⟩,⟨(R u121 Z2119 121),(R (R Z5851 u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6858,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z705,(R Z4690 u127 127),Z705,Z705⟩,⟨Z1611,(R Z5550 u127 127),Z1611,Z1611⟩,⟨Z2269,Z6184,Z2269,Z2269⟩,⟨Z3512,Z7216,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,Z7557,(R u65 Z34 65)⟩,⟨(R u20 Z987 20),Z5258,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u116 Z1847 116),(R Z5690 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2593,(R Z6542 u92 92),Z2593,Z2593⟩⟩,⟨⟨Z295,Z4328,(R Z7747 u92 92),Z295⟩,⟨(R u71 Z1174 71),(R Z5400 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6793,Z2888,Z2888⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z4539 u117 117),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1398,(R Z5481 u109 109),Z1398,Z1398⟩,⟨Z2183,(R (R Z5869 u117 117) u120 120),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6909,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4720 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5577 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2310,(R Z6256 u92 92),Z2310,Z2310⟩,⟨Z3568,(R Z7251 u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3839,(R Z7592 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨(R u116 Z1864 116),(R Z5713 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2644 116),Z6592,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4376,Z7787,(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5422,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R (R Z5811 u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z556 12),Z4602,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5503 u117 117) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R Z4965 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨Z2408,Z6368,Z2408,Z2408⟩,⟨Z3635,Z7278,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4083,Z7631,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1106,(R Z5324 u120 120),Z1106,Z1106⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5746 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6660,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4418 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,(R Z5439 u117 117),Z1282,Z1282⟩,⟨Z2067,(R (R Z5831 u109 109) u127 127),Z2067,Z2067⟩,⟨(R u57 Z3022 57),Z6835,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,(R (R Z4648 u109 109) u127 127),Z631,Z631⟩,⟨Z1577,Z5521,Z1577,Z1577⟩,⟨(R u12 Z2246 12),Z6052,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3430,Z7035,Z3430,Z3430⟩⟩,⟨⟨Z897,(R Z5054 u120 120),Z897,Z897⟩,⟨Z1773,(R Z5643 u117 117),Z1773,Z1773⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3677,(R Z7359 u92 92),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R Z7523 u92 92),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5231 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,(R Z5671 u127 127),Z1822,Z1822⟩,⟨(R u121 Z2547 121),Z6508,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,(R Z4283 u109 109),(R Z7733 u92 92),Z268⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z5773 u127 127),Z1968,Z1968⟩,⟨Z2848,Z6750,Z2848,Z2848⟩⟩,⟨⟨(R u74 Z472 74),(R Z4500 u117 117),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1379,Z5467,Z1379,Z1379⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6865,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4699 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5558 u127 127),Z1659,Z1659⟩,⟨Z2274,(R Z6196 u92 92),Z2274,Z2274⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7567,(R u1 Z39 1)⟩,⟨Z1030,(R Z5267 u127 127),Z1030,Z1030⟩,⟨Z1851,(R Z5695 u120 120),Z1851,Z1851⟩,⟨(R u116 Z2602 116),(R Z6552 u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4340 u109 109),(R Z7751 u92 92),(R u7 Z304 7)⟩,⟨(R u20 Z1183 20),Z5406,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1995 7),Z5796,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6798,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4548,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u20 Z1405 20),Z5488,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2194,Z5956,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6916,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4725 u120 120) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1724,(R (R Z5581 u117 117) u120 120),Z1724,Z1724⟩,⟨(R (R Z2320 u46 46) u61 61),Z6272,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z7256 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7598,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z5301,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u116 Z2648 116),Z6612,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4388,Z7808,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5426,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R (R Z5815 u120 120) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6815,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u16 16),Z4616,(R (R u12 (R Z572 u10 10) 12) u16 16),(R (R u12 (R Z572 u10 10) 12) u16 16)⟩,⟨(R Z1495 u94 94),(R (R Z5507 u120 120) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2233,Z6004,Z2233,Z2233⟩,⟨Z3376,(R Z6982 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z5626 u109 109),Z1752,Z1752⟩,⟨Z2425,Z6384,Z2425,Z2425⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4116,(R Z7645 u92 92),(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R Z5339 u127 127),Z1114,Z1114⟩,⟨Z1928,(R (R Z5751 u120 120) u127 127),Z1928,Z1928⟩,⟨Z2738,Z6680,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R Z4459 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u10 10) u58 58),Z5443,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2078,(R (R (R Z5836 u109 109) u120 120) u127 127),Z2078,Z2078⟩,⟨(R u57 Z3032 57),(R Z6840 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4663 u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1581,(R Z5528 u117 117),Z1581,Z1581⟩,⟨Z2250,(R Z6062 u92 92),Z2250,Z2250⟩,⟨Z3439,Z7179,Z3439,Z3439⟩⟩,⟨⟨Z909,Z5199,Z909,Z909⟩,⟨Z1789,(R Z5648 u117 117),Z1789,Z1789⟩,⟨(R u80 Z2484 80),Z6452,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3696,Z7490,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7527 u92 92),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),Z5238,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1829,(R Z5677 u120 120),Z1829,Z1829⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6518,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z287,(R Z4304 u120 120),(R Z7737 u92 92),Z287⟩,⟨(R u71 Z1158 71),Z5384,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1973,(R Z5780 u120 120),Z1973,Z1973⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6756,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z484 74),Z4508,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1388 u92 92),Z5471,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2164,(R (R Z5861 u120 120) u127 127),Z2164,Z2164⟩,⟨(R u64 Z3219 64),Z6875,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5563 u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2282,Z6212,Z2282,Z2282⟩,⟨Z3531,Z7227,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R Z7578 u92 92),(R u65 Z62 65)⟩,⟨Z1041,Z5279,Z1041,Z1041⟩,⟨(R u116 Z1856 116),(R Z5701 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2625,(R Z6560 u92 92),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z318 71),(R Z4358 u120 120),(R Z7759 u92 92),(R u71 Z318 71)⟩,⟨Z1197,(R (R Z5412 u117 117) u120 120),Z1197,Z1197⟩,⟨(R u71 Z2010 71),(R Z5801 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6802,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z538,Z4562,Z538,Z538⟩,⟨(R u12 Z1410 12),(R Z5493 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨Z3319,Z6928,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4730 u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1734,(R Z5586 u127 127),Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,Z7264,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7604,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5307 u117 117) u120 120),Z1082,Z1082⟩,⟨Z1894,(R Z5730 u109 109),Z1894,Z1894⟩,⟨Z2659,Z6628,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z4396,Z7820,(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z5430 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2048,(R (R Z5819 u109 109) u117 117),Z2048,Z2048⟩,⟨(R u121 Z2964 121),Z6824,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z609,(R Z4623 u109 109),Z609,Z609⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z3384,(R Z6993 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨Z2434,Z6406,Z2434,Z2434⟩,⟨Z3653,(R Z7322 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4208,(R Z7688 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z5347,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1946 u46 46),Z5755,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6708,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4472,Z387,Z387⟩,⟨(R (R Z1336 u92 92) u94 94),Z5452,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2082 u120 120),(R Z5842 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3047 121),(R Z6844 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4668,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1590,Z5537,Z1590,Z1590⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,⟨Z3449,Z7204,Z3449,Z3449⟩⟩,⟨⟨(R Z913 u84 84),Z5208,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1796,(R Z5652 u127 127),Z1796,Z1796⟩,⟨(R u80 Z2493 80),Z6468,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3712,Z7496,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7508,(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z5219 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4243 u120 120),(R Z7693 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5362 u127 127),Z1129,Z1129⟩,⟨Z1953,(R Z5761 u109 109),Z1953,Z1953⟩,⟨Z2825,Z6720,Z2825,Z2825⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4483 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1352,Z5458,Z1352,Z1352⟩,⟨(R u57 Z2095 57),(R Z5848 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z4683 u120 120),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R Z1604 u127 127),Z5542,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u12 Z2260 12),Z6100,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,Z7212,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7547,(R u65 Z31 65)⟩,⟨(R u20 Z981 20),(R Z5255 u120 120),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1844 u52 52),(R (R Z5686 u109 109) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2587 116),(R Z6536 u92 92),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z292,Z4316,(R Z7743 u92 92),Z292⟩,⟨(R u71 Z1169 71),(R (R Z5394 u109 109) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R (R Z5787 u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6765,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4524 u109 109),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1393,(R Z5478 u120 120),Z1393,Z1393⟩,⟨(R u74 Z2175 74),(R Z5866 u120 120),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6905,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5574 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2293 u76 76),Z6244,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3563,(R Z7248 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R Z7589 u92 92),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5289 u109 109) u120 120),Z1051,Z1051⟩,⟨(R u116 Z1861 116),(R (R Z5706 u120 120) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2640 116),Z6580,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4367 u127 127),(R Z7767 u92 92),(R u71 Z324 71)⟩,⟨Z1222,Z5419,Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R Z5807 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6808 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z545,(R Z4591 u109 109),Z545,Z545⟩,⟨Z1459,(R Z5499 u117 117),Z1459,Z1459⟩,⟨Z2220,(R Z5990 u92 92),Z2220,Z2220⟩,⟨Z3326,(R Z6961 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z811,(R Z4951 u127 127),Z811,Z811⟩,⟨Z1741,Z5606,Z1741,Z1741⟩,⟨Z2402,Z6360,Z2402,Z2402⟩,⟨Z3620,Z7273,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4063,Z7615,(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5315,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1919 u109 109),Z5738,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2706 116),Z6644,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4411 u120 120),Z7831,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5435 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,(R (R Z5827 u109 109) u127 127),Z2057,Z2057⟩,⟨(R u57 Z3019 57),Z6832,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z623,(R Z4644 u109 109),Z623,Z623⟩,⟨Z1566,(R Z5517 u117 117),Z1566,Z1566⟩,⟨Z2243,Z6036,Z2243,Z2243⟩,⟨Z3425,Z7015,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z879 20),(R Z5050 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1763,(R Z5640 u120 120),Z1763,Z1763⟩,⟨(R Z2452 u127 127),Z6420,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3671,(R Z7354 u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7519,(R u65 Z19 65)⟩,⟨Z961,Z5223,Z961,Z961⟩,⟨Z1818,(R Z5668 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2535 121),Z6502,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z262,Z4264,Z7713,Z262⟩,⟨(R u7 Z1139 7),(R Z5374 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1961,Z5768,Z1961,Z1961⟩,⟨Z2834,Z6726,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,Z5462,Z1364,Z1364⟩,⟨(R u121 Z2123 121),(R Z5852 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6859,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4691 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1615 64),(R Z5551 u109 109),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2270,Z6188,Z2270,Z2270⟩,⟨Z3517,(R Z7217 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3787,Z7560,Z35⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5260 u109 109),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨Z2596,(R Z6544 u92 92),Z2596,Z2596⟩⟩,⟨⟨Z296,Z4331,(R Z7748 u92 92),Z296⟩,⟨(R u71 Z1175 71),Z5401,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R (R Z5793 u109 109) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2898 64),Z6794,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z493,(R Z4540 u117 117),Z493,Z493⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5484 u109 109) u117 117),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2189,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6911,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4722 u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1706,(R Z5578 u120 120),Z1706,Z1706⟩,⟨(R (R Z2316 u46 46) u61 61),Z6260,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R Z7252 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R Z7593 u92 92),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5297 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1866,(R Z5714 u120 120),Z1866,Z1866⟩,⟨(R u116 Z2645 116),Z6600,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4380,Z7798,(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5423 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2024,(R Z5812 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z6812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4608 u117 117),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5504 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4977,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,(R Z5616 u127 127),Z1749,Z1749⟩,⟨Z2413,Z6372,Z2413,Z2413⟩,⟨Z3641,Z7280,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4087,(R Z7633 u92 92),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R Z5326 u127 127),Z1108,Z1108⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6664,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4420 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5440 u120 120),Z1288,Z1288⟩,⟨Z2069,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2069,Z2069⟩,⟨(R u57 Z3029 57),Z6836,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z646,Z4650,Z646,Z646⟩,⟨Z1578,(R Z5524 u109 109),Z1578,Z1578⟩,⟨Z2247,Z6056,Z2247,Z2247⟩,⟨Z3433,Z7175,Z3433,Z3433⟩⟩,⟨⟨Z899,(R (R Z5055 u120 120) u127 127),Z899,Z899⟩,⟨Z1779,(R Z5644 u120 120),Z1779,Z1779⟩,⟨(R u64 Z2462 64),Z6436,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3689,Z7367,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7524 u92 92),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5232 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,(R Z5672 u109 109),Z1823,Z1823⟩,⟨(R u121 Z2548 121),Z6512,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,Z4292,(R Z7734 u92 92),Z269⟩,⟨(R u7 Z1146 7),(R Z5381 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,⟨Z2849,Z6751,Z2849,Z2849⟩⟩,⟨⟨(R u74 Z473 74),(R Z4502 u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z5857 u117 117) u120 120),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6866,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4700 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5559 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2276,Z6200,Z2276,Z2276⟩,⟨Z3527,Z7223,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7568 u92 92),(R u1 Z41 1)⟩,⟨Z1032,Z5268,Z1032,Z1032⟩,⟨(R u116 Z1852 116),(R Z5697 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2605,(R Z6554 u92 92),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R Z7753 u92 92),(R u7 Z305 7)⟩,⟨(R u20 Z1189 20),(R Z5407 u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1996 7),(R Z5798 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4551 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1406 12),Z5489,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2196,Z5964,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6918,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4726 u120 120) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1726,(R (R Z5583 u117 117) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2386 126),Z6276,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,Z7259,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,Z7599,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5302 u127 127),Z1076,Z1076⟩,⟨Z1885,(R Z5721 u117 117),Z1885,Z1885⟩,⟨(R u116 Z2649 116),Z6614,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4390 u109 109),Z7809,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5427 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R Z5816 u127 127),Z2042,Z2042⟩,⟨(R u121 Z2961 121),Z6817,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R Z4618 u127 127),Z599,Z599⟩,⟨(R Z1496 u94 94),(R Z5508 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨Z3378,Z6988,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),(R Z4998 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R (R Z5629 u109 109) u120 120),Z1754,Z1754⟩,⟨Z2426,Z6392,Z2426,Z2426⟩,⟨Z3647,Z7289,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4118 u127 127),(R Z7647 u92 92),(R (R Z192 u76 76) u84 84)⟩,⟨Z1115,Z5340,Z1115,Z1115⟩,⟨Z1931,(R Z5752 u127 127),Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),Z6688,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4464,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5444,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R (R Z5837 u109 109) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3033 57),(R Z6841 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4664 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1582,(R Z5529 u120 120),Z1582,Z1582⟩,⟨(R u12 Z2251 12),(R Z6064 u92 92),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3443,Z7185,Z3443,Z3443⟩⟩,⟨⟨Z910,(R Z5205 u120 120),Z910,Z910⟩,⟨Z1790,(R (R Z5649 u117 117) u127 127),Z1790,Z1790⟩,⟨Z2485,(R Z6456 u92 92),Z2485,Z2485⟩,⟨Z3707,(R Z7491 u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R Z7528 u92 92),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z5242,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6520,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z288,Z4308,(R Z7738 u92 92),Z288⟩,⟨(R u71 Z1161 71),(R Z5387 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1974,(R Z5782 u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6757,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4510 u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1389 u92 92),(R Z5472 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u74 Z2166 74),(R Z5862 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u64 Z3220 64),Z6877,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4708 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5565 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2285,Z6216,Z2285,Z2285⟩,⟨Z3533,(R Z7228 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3809,Z7582,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1044,(R Z5282 u120 120),Z1044,Z1044⟩,⟨Z1857,(R (R Z5702 u117 117) u120 120),Z1857,Z1857⟩,⟨Z2630,(R Z6566 u92 92),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z319 71),(R Z4359 u120 120),(R Z7760 u92 92),(R u71 Z319 71)⟩,⟨(R u20 Z1199 20),(R (R Z5414 u117 117) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2012 71),(R Z5803 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6803,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4567,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5494,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨Z3321,(R Z6949 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4731 u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨(R u126 Z2393 126),Z6350,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3608,Z7265,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5310 u120 120),Z1088,Z1088⟩,⟨Z1895,(R Z5734 u117 117),Z1895,Z1895⟩,⟨Z2665,Z6632,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z4402,Z7822,(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5431,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R (R Z5820 u109 109) u120 120),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6825,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,(R Z4624 u109 109),Z615,Z615⟩,⟨Z1554,Z5512,Z1554,Z1554⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨Z3385,(R Z6995 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z859,(R (R Z5032 u109 109) u117 117),Z859,Z859⟩,⟨Z1759,(R Z5634 u117 117),Z1759,Z1759⟩,⟨(R (R Z2448 u109 109) u127 127),Z6408,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3661,Z7325,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R Z7689 u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5349 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5757 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6714,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5453 u127 127),Z1341,Z1341⟩,⟨Z2083,(R Z5843 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6845 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z4670 u127 127),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1591,(R Z5538 u117 117),Z1591,Z1591⟩,⟨(R u12 Z2255 12),Z6080,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3451,(R Z7205 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z914 u84 84),Z5209,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1799,Z5654,Z1799,Z1799⟩,⟨(R u80 Z2495 80),Z6472,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3713,Z7500,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7511,(R u1 Z16 1)⟩,⟨Z943,Z5220,Z943,Z943⟩,⟨Z1815,(R Z5662 u127 127),Z1815,Z1815⟩,⟨(R u57 Z2518 57),(R Z6494 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7694 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5370 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R (R Z5765 u109 109) u120 120),Z1954,Z1954⟩,⟨Z2826,(R Z6721 u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4484 u109 109),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨(R u121 Z2112 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6856,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R Z4684 u120 120),(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨(R Z1605 u127 127),(R Z5548 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2261 12),Z6172,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,Z7214,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7548,(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z5256,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1845,Z5688,Z1845,Z1845⟩,⟨(R u116 Z2589 116),(R Z6538 u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z293,Z4322,(R Z7744 u92 92),Z293⟩,⟨(R u71 Z1171 71),(R (R Z5396 u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R Z5788 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2886 64),Z6766,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4531,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u20 Z1396 20),Z5479,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u74 Z2177 74),(R (R Z5867 u120 120) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6906,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4718 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2294 u76 76),Z6248,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3564,(R Z7249 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R Z7590 u92 92),(R u65 Z68 65)⟩,⟨Z1054,(R Z5294 u117 117),Z1054,Z1054⟩,⟨Z1862,(R Z5707 u127 127),Z1862,Z1862⟩,⟨(R u116 Z2642 116),Z6584,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4368 u127 127),Z7777,(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5420,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5808 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z554 12),Z4594,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1461,(R Z5500 u120 120),Z1461,Z1461⟩,⟨Z2222,(R Z5992 u92 92),Z2222,Z2222⟩,⟨Z3328,Z6967,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),(R Z4963 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5611,Z1743,Z1743⟩,⟨Z2404,(R Z6362 u92 92),Z2404,Z2404⟩,⟨Z3632,Z7274,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4067,Z7623,(R u12 Z159 12)⟩,⟨Z1103,(R Z5319 u109 109),Z1103,Z1103⟩,⟨(R Z1920 u117 117),(R Z5739 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u116 Z2713 116) u120 120),Z6652,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4412 u120 120),Z7834,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,(R (R Z5828 u109 109) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R (R Z4645 u109 109) u127 127),Z625,Z625⟩,⟨Z1572,Z5519,Z1572,Z1572⟩,⟨Z2244,Z6040,Z2244,Z2244⟩,⟨Z3427,Z7021,Z3427,Z3427⟩⟩,⟨⟨Z882,(R (R Z5051 u117 117) u120 120),Z882,Z882⟩,⟨Z1764,Z5641,Z1764,Z1764⟩,⟨(R (R Z2453 u109 109) u127 127),Z6424,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3674,(R Z7355 u92 92),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7521,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5224,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R Z5669 u120 120),Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z6504,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z265,Z4275,Z7714,Z265⟩,⟨(R u7 Z1141 7),Z5375,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1962,(R Z5771 u120 120),Z1962,Z1962⟩,⟨Z2836,Z6727,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),Z4492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1365,(R Z5463 u127 127),Z1365,Z1365⟩,⟨(R u121 Z2125 121),(R Z5853 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),Z6860,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4696 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),(R Z5556 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2271,Z6192,Z2271,Z2271⟩,⟨Z3519,Z7218,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7563,(R u1 Z36 1)⟩,⟨(R (R u20 Z996 20) u52 52),Z5261,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1849,(R Z5692 u127 127),Z1849,Z1849⟩,⟨(R u116 Z2598 116),(R Z6548 u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z297,Z4334,(R Z7749 u92 92),Z297⟩,⟨Z1177,(R Z5402 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1992 7),(R Z5794 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4543 u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u20 Z1403 20),(R (R Z5485 u109 109) u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2191,(R (R Z5871 u117 117) u127 127),Z2191,Z2191⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6912,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4723 u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R (R Z2318 u46 46) u61 61),Z6264,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,(R Z7253 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7594 u92 92),Z88⟩,⟨(R Z1073 u117 117),Z5298,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6604,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4383,Z7799,(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5424,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2030,(R (R Z5813 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6813,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u16 16),(R Z4610 u120 120),(R (R u12 (R Z569 u10 10) 12) u16 16),(R (R u12 (R Z569 u10 10) 12) u16 16)⟩,⟨Z1484,(R (R Z5505 u117 117) u127 127),Z1484,Z1484⟩,⟨Z2228,Z6000,Z2228,Z2228⟩,⟨Z3373,Z6977,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4991,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5622 u120 120),Z1750,Z1750⟩,⟨Z2415,Z6376,Z2415,Z2415⟩,⟨Z3642,Z7283,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4091 u109 109),Z7639,(R Z189 u76 76)⟩,⟨Z1109,Z5327,Z1109,Z1109⟩,⟨Z1924,(R (R Z5749 u117 117) u127 127),Z1924,Z1924⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6672,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4448,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5441,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2074,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3030 57),Z6838,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4654,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1579,Z5525,Z1579,Z1579⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨Z3434,Z7176,Z3434,Z3434⟩⟩,⟨⟨Z907,(R Z5056 u127 127),Z907,Z907⟩,⟨Z1787,(R Z5646 u127 127),Z1787,Z1787⟩,⟨(R (R Z2476 u16 16) u46 46),Z6440,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3690,Z7384,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7525 u92 92),(R u65 Z24 65)⟩,⟨Z969,Z5233,Z969,Z969⟩,⟨Z1825,Z5673,Z1825,Z1825⟩,⟨(R Z2556 u117 117),Z6514,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z270,(R Z4300 u117 117),(R Z7735 u92 92),Z270⟩,⟨(R u7 Z1148 7),(R Z5382 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1971,(R Z5778 u127 127),Z1971,Z1971⟩,⟨Z2850,(R Z6754 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z476 74),(R Z4503 u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1386,(R Z5469 u117 117),Z1386,Z1386⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5859 u117 117) u127 127),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6869,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5561 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2279,Z6204,Z2279,Z2279⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z7569,(R u1 Z42 1)⟩,⟨Z1034,Z5275,Z1034,Z1034⟩,⟨Z1853,(R Z5698 u117 117),Z1853,Z1853⟩,⟨Z2611,(R Z6556 u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),Z4343,(R Z7754 u92 92),(R u7 Z315 7)⟩,⟨(R u20 Z1193 20),(R Z5409 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),(R Z5799 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4555,Z519,Z519⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5490 u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4727 u120 120) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1729,(R Z5584 u120 120),Z1729,Z1729⟩,⟨(R u126 Z2388 126),Z6280,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,Z7261,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7601,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5304 u120 120),Z1077,Z1077⟩,⟨Z1888,Z5723,Z1888,Z1888⟩,⟨Z2655,Z6616,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),(R Z4391 u109 109),Z7812,(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R Z5428 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5817 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z602,(R Z4619 u127 127),Z602,Z602⟩,⟨(R Z1497 u94 94),Z5509,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨Z3380,Z6991,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),(R Z5001 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5630 u109 109),Z1755,Z1755⟩,⟨Z2427,Z6400,Z2427,Z2427⟩,⟨Z3649,Z7308,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4190,(R Z7649 u92 92),(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,Z5343,Z1118,Z1118⟩,⟨Z1937,(R Z5753 u109 109),Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),Z6692,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4466 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z5447,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z5840 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3034 57),(R Z6842 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨Z1584,(R Z5531 u127 127),Z1584,Z1584⟩,⟨(R u12 Z2252 12),Z6068,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3445,Z7202,Z3445,Z3445⟩⟩,⟨⟨(R Z911 u84 84),Z5206,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1791,(R Z5650 u120 120),Z1791,Z1791⟩,⟨(R u80 Z2487 80),Z6460,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3708,Z7492,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7530 u92 92),(R u65 Z28 65)⟩,⟨(R u20 Z975 20),Z5245,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1833,(R Z5679 u127 127),Z1833,Z1833⟩,⟨(R (R Z2584 u52 52) u58 58),Z6524,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z289,(R Z4311 u127 127),(R Z7740 u92 92),Z289⟩,⟨(R u71 Z1163 71),Z5388,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,(R (R Z5783 u117 117) u120 120),Z1975,Z1975⟩,⟨(R (R Z2874 u117 117) u120 120),Z6760,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z486 74),Z4515,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1390 u92 92),(R Z5473 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2167,(R (R Z5863 u117 117) u120 120),Z2167,Z2167⟩,⟨(R u64 Z3221 64),Z6878,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4710 u117 117) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1694 65),Z5566,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2290 u76 76),Z6224,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3534,Z7234,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z7584,(R u65 Z64 65)⟩,⟨Z1046,Z5283,Z1046,Z1046⟩,⟨(R u116 Z1858 116),(R Z5703 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2632,(R Z6568 u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),(R Z4360 u120 120),(R Z7762 u92 92),(R u71 Z320 71)⟩,⟨(R u20 Z1200 20),(R Z5415 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2013 71),(R Z5804 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6805,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4579 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5496 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2212,Z5984,Z2212,Z2212⟩,⟨Z3322,Z6953,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4732 u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1736,(R Z5594 u117 117),Z1736,Z1736⟩,⟨(R u126 Z2394 126),Z6352,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5311 u120 120) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,(R Z5735 u120 120),Z1897,Z1897⟩,⟨(R u116 Z2694 116),Z6636,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4404,Z7823,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5432,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,(R Z5821 u109 109),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6828,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z618,(R (R Z4636 u109 109) u117 117),Z618,Z618⟩,⟨Z1557,(R Z5513 u109 109),Z1557,Z1557⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨Z3386,(R Z6996 u92 92),Z3386,Z3386⟩⟩,⟨⟨Z864,Z5042,Z864,Z864⟩,⟨Z1760,(R Z5635 u120 120),Z1760,Z1760⟩,⟨(R Z2449 u109 109),(R Z6410 u92 92),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3663,Z7342,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R Z7690 u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z5350,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5758 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6717,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4475,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1346,Z5454,Z1346,Z1346⟩,⟨(R u57 Z2086 57),(R Z5844 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z6847 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z4671 u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R Z1601 u127 127),(R Z5539 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2256,Z6084,Z2256,Z2256⟩,⟨Z3454,Z7206,Z3454,Z3454⟩⟩,⟨⟨Z915,Z5212,Z915,Z915⟩,⟨Z1805,(R Z5655 u109 109),Z1805,Z1805⟩,⟨(R u80 Z2498 80),Z6476,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3715,(R Z7502 u92 92),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39629 ok39629)
